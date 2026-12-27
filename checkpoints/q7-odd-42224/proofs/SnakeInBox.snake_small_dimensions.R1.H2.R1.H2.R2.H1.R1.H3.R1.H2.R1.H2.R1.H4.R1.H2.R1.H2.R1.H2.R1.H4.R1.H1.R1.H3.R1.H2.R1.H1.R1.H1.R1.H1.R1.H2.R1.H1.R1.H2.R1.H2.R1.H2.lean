import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2221899 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 7181131819) (lf 120960776315076) (lf 3187075)) (node (lf 3422724115) (lf 3557179412) (lf 139103053717709) (lf 3219847)) (node (lf 120409073901723) (lf 1581121) (lf 132506789404873) (lf 102266661453876)) (node (lf 2886000675) (lf 1925339) (lf 132507192107217) (lf 131954818023496))) (node (node (lf 1630343) (lf 7449485359) (lf 122060220711062) (lf 3260687)) (node (lf 46730922074117) (lf 1531963) (lf 123710025195735) (lf 1695751)) (node (lf 6375612447) (lf 565315) (lf 16040943787) (lf 13423263816)) (node (lf 3557105701) (lf 15906611405) (lf 1007699) (lf 117661971955796))) (node (node (lf 900812294115631238) (lf 16040583343) (lf 6376104027) (lf 3178821)) (node (lf 118208171548823) (lf 105565801365684) (lf 53332622835744) (lf 92369177608216)) (node (lf 14966841503) (lf 98531217785703672605851654) (lf 131957302051020) (lf 117660227125306)) (node (lf 10847144904496058220550) (lf 53331750363153) (lf 8523833403) (lf 138553901154406))) (node (node (lf 3288473613) (lf 91882494649641645491159056) (lf 53332555767885) (lf 3342673)) (node (lf 88520954929289) (lf 140200686117051) (lf 1892515) (lf 98967321215016)) (node (lf 53330676293649) (lf 114912455614601) (lf 140203907735783) (lf 139650862661696)) (node (lf 216195324652584968) (lf 5839167571) (lf 2089087) (lf 216195324652584968)))) (node (node (node (lf 4630585349) (lf 3288686629) (lf 120960574849172) (lf 3260675)) (node (lf 3025491222364862709779) (lf 103915996881045) (lf 53332690034775) (lf 11275395112)) (node (lf 2214813709) (lf 4362584096) (lf 131957033582792) (lf 12080242740)) (node (lf 11476967587) (lf 7315529805) (lf 132507057856721) (lf 14228774996))) (node (node (lf 22541666230281) (lf 7449468967) (lf 123709622509769) (lf 3227927)) (node (lf 5704687637) (lf 549473243359428634) (lf 123710025162911) (lf 14362001415)) (node (lf 4228112407) (lf 5167980613) (lf 7584194667) (lf 14362787926)) (node (lf 2751766533) (lf 663631) (lf 1040503) (lf 138552693194836))) (node (node (lf 1671309) (lf 4362477615) (lf 4501428942933745877018) (lf 3211591)) (node (lf 963857191877664902) (lf 35738356244527) (lf 123710025212065) (lf 105563317338136)) (node (lf 6509830175) (lf 1035945575865442438) (lf 69826572574827) (lf 138550948364346)) (node (lf 100617059377319) (lf 101553901283135817486237712) (lf 68727664902236) (lf 139654889193596))) (node (node (lf 3288604689) (lf 106114751733905) (lf 6510321741) (lf 3244383)) (node (lf 720660063086346376) (lf 140200686117039) (lf 884772) (lf 11274838056)) (node (lf 106113677861009) (lf 7969930299079227113608) (lf 140203773485231) (lf 14362001475)) (node (lf 128104447402149) (lf 5839151123) (lf 572024230805094494) (lf 128104447402149)))) (node (node (node (lf 2508919334607006007301) (lf 7315267621) (lf 531476438915366934) (lf 3350935)) (node (lf 46730922074131) (lf 103366241058964) (lf 53332690001951) (lf 1491079)) (node (lf 17593931038732) (lf 106115691421873) (lf 7449976939) (lf 123157382692916)) (node (lf 1400995) (lf 7315628109) (lf 1085498367919587504) (lf 15034081376))) (node (node (lf 79790579942186610048679940) (lf 11879702695) (lf 123709622493337) (lf 3211559)) (node (lf 14228324501) (lf 104466222637226) (lf 8265145767599913156766) (lf 15435874311)) (node (lf 10805829783) (lf 5704818693) (lf 925805) (lf 16912924796)) (node (lf 3557072901) (lf 1712335) (lf 8523800663) (lf 131955757547606))) (node (node (lf 1433745) (lf 3288670225) (lf 122060556427418) (lf 3195211)) (node (lf 144128933447761928) (lf 69823350956063) (lf 123709890896033) (lf 13892780056)) (node (lf 2214797329) (lf 44535120453641) (lf 69826438324327) (lf 12885549120)) (node (lf 127005875364007) (lf 132505178579145) (lf 8389492828) (lf 127005875364007))) (node (node (lf 11879456905) (lf 1080961229026295952) (lf 8389369941) (lf 3162479)) (node (lf 972865490711134344) (lf 140200551866551) (lf 1892455) (lf 116559507521576)) (node (lf 864779649745617040) (lf 8560262142083443753096) (lf 9372022478413690945710) (lf 16912449603)) (node (lf 1044931881915957412) (lf 51132995510293) (lf 572022031244836926) (lf 1044931881915957412)))) (node (node (node (lf 581639) (lf 59376849469452) (lf 122060287959238) (lf 3326217)) (node (lf 1677893637) (lf 12752183446) (lf 69825364418591) (lf 12886007872)) (node (lf 50579682525196) (lf 106115624304800) (lf 16040960235) (lf 139650057355316)) (node (lf 2751766563) (lf 15906513101) (lf 1085497268139327664) (lf 16912449615))) (node (node (lf 110511187435657) (lf 12819226795) (lf 977398781112287384) (lf 3309873)) (node (lf 47830836387863) (lf 106115557187765) (lf 53332690051105) (lf 16912449543)) (node (lf 12819095707) (lf 14228750533) (lf 1024109) (lf 109963645616186)) (node (lf 1368103) (lf 1712209) (lf 8389615707) (lf 131956428636256))) (node (node (lf 1695919) (lf 7583703057) (lf 6510321755) (lf 3178833)) (node (lf 17593863929864) (lf 11732696719070832476190) (lf 1013431976714698912) (lf 126454038577176)) (node (lf 6509830161) (lf 43985364631560) (lf 110621361578709332567638062) (lf 123158187999296)) (node (lf 26940786663461) (lf 132505178546321) (lf 16980345020) (lf 26940786663461))) (node (node (lf 14027202705) (lf 3959840803) (lf 139103053766869) (lf 3309935)) (node (lf 3959676955) (lf 140200551833759) (lf 531485236082032678) (lf 131952670539816)) (node (lf 1008911880453030032) (lf 1794253) (lf 62129789829168) (lf 116561655005256)) (node (lf 1400875) (lf 50583239688212) (lf 17114579134) (lf 1400875))))) (node (node (node (node (lf 1335431) (lf 102816082649251) (lf 990910679573102740) (lf 3195139)) (node (lf 5570207763) (lf 29140413874196) (lf 1008927827197329612) (lf 10200743943)) (node (lf 12483543195) (lf 35738356162593) (lf 132506789404841) (lf 105565196386356)) (node (lf 3422871587) (lf 128657491869900) (lf 132507192107185) (lf 138551887888456))) (node (node (lf 1122313) (lf 4228243499) (lf 123709622509781) (lf 3293455)) (node (lf 46732801155093) (lf 279255615845777434) (lf 140202833862875) (lf 1695879)) (node (lf 2080595991) (lf 581699) (lf 1941613) (lf 1491023)) (node (lf 335909) (lf 14832738445) (lf 1007667) (lf 123159530176596))) (node (node (lf 139277) (lf 8781505959783715651750) (lf 6241869907) (lf 3195205)) (node (lf 118209782161559) (lf 138551351550138) (lf 53332488618016) (lf 98966247473176)) (node (lf 1318945) (lf 127008023060679) (lf 138554371817676) (lf 123157785346106)) (node (lf 10847144907794660253702) (lf 62127843385361) (lf 8255266875) (lf 139653412798566))) (node (node (lf 2214731785) (lf 106114751783081) (lf 68725987057749) (lf 3227987)) (node (lf 119307280507017) (lf 106115691372719) (lf 1925283) (lf 12215189544)) (node (lf 106113677910169) (lf 128107668906183) (lf 132507192058031) (lf 13422362691)) (node (lf 22542538801160) (lf 6107603027) (lf 69827243663455) (lf 22542538801160)))) (node (node (node (lf 4630618117) (lf 2885984269) (lf 990910679573102740) (lf 3285391)) (node (lf 1220629) (lf 12617949348) (lf 69825498701915) (lf 12080021511)) (node (lf 6241394715) (lf 35738289045536) (lf 131957033582760) (lf 13893009460)) (node (lf 1351843) (lf 6241755205) (lf 132507057856689) (lf 14362001487))) (node (node (lf 40133852274697) (lf 7449600047) (lf 123709622509721) (lf 3277079)) (node (lf 46732801122309) (lf 549471593488007194) (lf 140202833862815) (lf 14362402902)) (node (lf 6375596055) (lf 5704851525) (lf 8389501035) (lf 15033876576)) (node (lf 3557072901) (lf 647239) (lf 974951) (lf 139652204838996))) (node (node (lf 253969) (lf 35737416622121) (lf 14967087323) (lf 3227975)) (node (lf 1253401) (lf 35738356244511) (lf 123710025179297) (lf 10201096216)) (node (lf 35736342749209) (lf 1646665) (lf 62129856929839) (lf 139650460008506)) (node (lf 127005875314855) (lf 101553901350691461298487312) (lf 8389607532) (lf 127005875314855))) (node (node (lf 5436088337) (lf 132504104607913) (lf 8389402717) (lf 3277151)) (node (lf 7969714099905612644488) (lf 140200686117023) (lf 7248314404) (lf 109962437656616)) (node (lf 123705863905425) (lf 8560226109437932765320) (lf 140203773452463) (lf 15033172035)) (node (lf 97318121824393) (lf 102157552558725185994768402) (lf 572024230805094462) (lf 97318121824393)))) (node (node (node (lf 73735) (lf 7315267597) (lf 531472590289027094) (lf 3178761)) (node (lf 3556941843) (lf 105015642742935) (lf 69825498701855) (lf 12482723847)) (node (lf 50579682574356) (lf 106115691421857) (lf 8255299691) (lf 126455917625396)) (node (lf 1351717) (lf 3984911095072614285324) (lf 8892402629997261095088) (lf 15435874383))) (node (node (lf 79791760533807327459983364) (lf 12819243183) (lf 119311307448473) (lf 3227943)) (node (lf 14228553877) (lf 104466222637210) (lf 9371954918371161129118) (lf 15436144742)) (node (lf 12819112095) (lf 97926090784102505085681668) (lf 68727060930637) (lf 17047142526)) (node (lf 99517145063587) (lf 1695943) (lf 7986798679) (lf 138552827412566))) (node (node (lf 1302663) (lf 7583703081) (lf 1810525) (lf 3244363)) (node (lf 17593863946260) (lf 69823216705583) (lf 123709622460577) (lf 116558433779736)) (node (lf 4362346521) (lf 44535120437257) (lf 69826438324271) (lf 13893107776)) (node (lf 8486285992611741450374) (lf 132506252353741) (lf 139104127525053) (lf 8486285992611741450374))) (node (node (lf 14026940553) (lf 3959857203) (lf 8389369933) (lf 3211631)) (node (lf 972865490711117960) (lf 140200551866543) (lf 64878568857670) (lf 117659019165736)) (node (lf 1008894837821472912) (lf 876635) (lf 1974385) (lf 17046683715)) (node (lf 1044928033423917192) (lf 50583239802948) (lf 140203773386943) (lf 1044928033423917192)))) (node (node (node (lf 1122439) (lf 59376849420300) (lf 999917878962077846) (lf 3162383)) (node (lf 3556974613) (lf 12282282134) (lf 105784551419033653416149022) (lf 1105987)) (node (lf 1302559) (lf 869299194305052832) (lf 1941739) (lf 12483739706)) (node (lf 3557072931) (lf 14832738501) (lf 1007735) (lf 16913129596))) (node (node (lf 110512261177481) (lf 16040452267) (lf 1008925627905540248) (lf 3244351)) (node (lf 10256524826167014998022) (lf 139101174472891) (lf 53332689952801) (lf 16912539772)) (node (lf 14966579355) (lf 1630279) (lf 893005) (lf 12482895930)) (node (lf 56627600613411) (lf 53331750395977) (lf 8389615675) (lf 138553498501216))) (node (node (lf 927837191354318982) (lf 35737416572945) (lf 68725718605909) (lf 3211601)) (node (lf 88520954929301) (lf 106115691405495) (lf 1013431976446263456) (lf 131951596797976)) (node (lf 6510092321) (lf 43985364615176) (lf 132507192090855) (lf 126456722931776)) (node (lf 26940786663433) (lf 132506252353681) (lf 139104060407996) (lf 26940786663433))) (node (node (lf 7674638256168252833928) (lf 3959840787) (lf 123709890928845) (lf 3342703)) (node (lf 3959644179) (lf 7084410014100092207262) (lf 16040911047) (lf 138549740404776)) (node (lf 1335331) (lf 1925325) (lf 62129789599792) (lf 117661166649416)) (node (lf 3959808043) (lf 121510599237829) (lf 140203706269886) (lf 3959808043))))) (node (node (node (node (lf 1327238) (lf 129205167022243) (lf 120960776315028) (lf 3227907)) (node (lf 1812127763) (lf 29140413874196) (lf 1135028616763703500) (lf 10201653272)) (node (lf 14631026843) (lf 35738289045536) (lf 128108608430249) (lf 12080144436)) (node (lf 225203073663139875) (lf 5436448837) (lf 132507192074417) (lf 139651399532616))) (node (node (lf 22541666164741) (lf 7449468971) (lf 119311441764553) (lf 3326223)) (node (lf 3556941829) (lf 549473243359494186) (lf 123710025195679) (lf 14227767303)) (node (lf 4228112411) (lf 680003) (lf 7584194667) (lf 1695926)) (node (lf 29139809902597) (lf 15906480269) (lf 679987) (lf 126458065109076))) (node (node (lf 106501) (lf 1450033) (lf 8255152219) (lf 3227973)) (node (lf 118209782210711) (lf 138551150198964) (lf 123710025212121) (lf 12215058456)) (node (lf 2214846489) (lf 963883583378350214) (lf 1957999) (lf 126456320278586)) (node (lf 100616656707747) (lf 62128917192721) (lf 8255135803) (lf 138554572243056))) (node (node (lf 3288473609) (lf 132503030849705) (lf 6510321749) (lf 3277139)) (node (lf 88520954912905) (lf 106115691372703) (lf 15705358498) (lf 102265856147496)) (node (lf 123705863954585) (lf 128107668971721) (lf 140203907735727) (lf 1695811)) (node (lf 26391030841352) (lf 5704933395) (lf 69827243663423) (lf 26391030841352)))) (node (node (node (lf 4630683653) (lf 7315218469) (lf 1761367) (lf 3293443)) (node (lf 1677893651) (lf 12617949332) (lf 53332690034719) (lf 12080701492)) (node (lf 2214764557) (lf 35738289045536) (lf 128108541313192) (lf 116560312827956)) (node (lf 11476983971) (lf 7315497029) (lf 132507057660081) (lf 14362992726))) (node (node (lf 40134926016521) (lf 4058562945784431853606) (lf 119311441666201) (lf 3195163)) (node (lf 117110136316053) (lf 4501284809600976371738) (lf 140202699612375) (lf 15033171975)) (node (lf 6375858207) (lf 4899512325) (lf 893035) (lf 15436529766)) (node (lf 434213) (lf 778319) (lf 974935) (lf 123159664394326))) (node (node (lf 9961593105864873607174) (lf 62126769446959) (lf 14832853147) (lf 3342663)) (node (lf 18143619768341) (lf 69823350956091) (lf 123710025113761) (lf 109961363914776)) (node (lf 53328528793625) (lf 44535120453701) (lf 69826572574823) (lf 12885450816)) (node (lf 100617059360931) (lf 101553901350691461298454544) (lf 8389607516) (lf 100617059360931))) (node (node (lf 5436219409) (lf 132503030800529) (lf 68725718556749) (lf 3318163)) (node (lf 972865490711134356) (lf 105015911309487) (lf 557092) (lf 11274936360)) (node (lf 123708011454617) (lf 8560262138234951729288) (lf 8855513644349823500462) (lf 15435874371)) (node (lf 128104447385737) (lf 1744981) (lf 572024230804963390) (lf 128104447385737)))) (node (node (node (lf 188423) (lf 26391097933836) (lf 531476438915268630) (lf 3211529)) (node (lf 5704425491) (lf 104465886920854) (lf 69825364451415) (lf 12483354682)) (node (lf 50579682574348) (lf 106115557105825) (lf 7449960491) (lf 131953475846196)) (node (lf 2751766563) (lf 14027432133) (lf 1085498367919390896) (lf 15436734566))) (node (node (lf 79791760605864921497911300) (lf 16040468655) (lf 123709622395033) (lf 3309863)) (node (lf 1237015) (lf 103366643761306) (lf 9371950412022486253726) (lf 16107044871)) (node (lf 14966595743) (lf 117111747322053) (lf 8389533805) (lf 105565599039546)) (node (lf 11275640994) (lf 1827023) (lf 8523849851) (lf 139652339056726))) (node (node (lf 1433759) (lf 4362477585) (lf 53332555817045) (lf 3260747)) (node (lf 13745371906056) (lf 69823216705567) (lf 1013431976714764496) (lf 117657945423896)) (node (lf 6509830169) (lf 43985364631620) (lf 69826438291503) (lf 116561118134336)) (node (lf 8486322024707295297670) (lf 132506252353737) (lf 16980476124) (lf 8486322024707295297670))) (node (node (lf 11879587985) (lf 3557187619) (lf 123709890978005) (lf 3244399)) (node (lf 1269787) (lf 140200551866527) (lf 64878568857638) (lf 123156577386536)) (node (lf 1008911880453079192) (lf 12175328519692063703106) (lf 62129856946257) (lf 13422420040)) (node (lf 1044931881915957384) (lf 50583239802900) (lf 17114710238) (lf 1044931881915957384)))) (node (node (node (lf 1237127) (lf 3288719403) (lf 122060287959190) (lf 3211535)) (node (lf 5704458261) (lf 104465886920854) (lf 105785658228184424664121374) (lf 13422362631)) (node (lf 2214846487) (lf 106115624206496) (lf 15906726059) (lf 12886392896)) (node (lf 303139) (lf 15906480325) (lf 974931) (lf 17046683727))) (node (node (lf 110512261243017) (lf 12819226791) (lf 1008925627771322520) (lf 3277119)) (node (lf 10256777031044682629126) (lf 139100906021045) (lf 53332622934096) (lf 17046683655)) (node (lf 12819095703) (lf 56630687899719) (lf 139104396091627) (lf 13893058618)) (node (lf 56628003282983) (lf 62128917192781) (lf 8523833451) (lf 139653010145376))) (node (node (lf 1187857) (lf 62126769446953) (lf 6241869909) (lf 3244369)) (node (lf 84122774184073) (lf 106115691405487) (lf 1013430876934635680) (lf 138548666662936)) (node (lf 35736342700049) (lf 114912455614661) (lf 140203907735787) (lf 131954281152576)) (node (lf 26940786647049) (lf 8265082710607389065360) (lf 139104060407996) (lf 26940786647049))) (node (node (lf 1543675923) (lf 1482805) (lf 139103322218709) (lf 3252619)) (node (lf 6107389979) (lf 9371810785588751483038) (lf 131407143297191) (lf 139649252048936)) (node (lf 2617548835) (lf 1794255) (lf 62129655382064) (lf 123158724870216)) (node (lf 3959775267) (lf 121510599237781) (lf 140203706269886) (lf 3959775267))))) (node (node (node (node (lf 2483101701) (lf 128654538793122) (lf 118761551593620) (lf 3252619)) (node (lf 5570224147) (lf 3557064724) (lf 1826911) (lf 11274616839)) (node (lf 2214813717) (lf 4362584112) (lf 132506789159081) (lf 109963242962996)) (node (lf 11208532131) (lf 6241787981) (lf 132507191877809) (lf 14227767375))) (node (node (lf 40133852209157) (lf 4228243495) (lf 119311441764505) (lf 3211543)) (node (lf 5704425477) (lf 549473243359494170) (lf 140202833862871) (lf 14228185172)) (node (lf 6375596059) (lf 1613893) (lf 68727060930667) (lf 14228570196)) (node (lf 3557105701) (lf 1695823) (lf 67078128812082) (lf 131955623329876))) (node (node (lf 630797) (lf 3288719401) (lf 6376087579) (lf 3342661)) (node (lf 819742003801809030) (lf 1564735) (lf 123710025212113) (lf 102264782405656)) (node (lf 4362346527) (lf 1035941177416278150) (lf 62129856929895) (lf 131953878499386)) (node (lf 127004935774371) (lf 101553310987325458780586000) (lf 2072701) (lf 139654083887216))) (node (node (lf 5435957257) (lf 132504104607919) (lf 68725987057741) (lf 3211615)) (node (lf 119307817394325) (lf 140200686117047) (lf 884804) (lf 105564391079976)) (node (lf 123708011454623) (lf 8560262142083443769540) (lf 140203773485287) (lf 14227767363)) (node (lf 26391030824968) (lf 6107619411) (lf 69826438225983) (lf 26391030824968)))) (node (node (node (lf 4630814725) (lf 3288637453) (lf 531476438915366982) (lf 3326211)) (node (lf 29138736029715) (lf 12148048020) (lf 69825498701911) (lf 1490951)) (node (lf 6241394709) (lf 4362469408) (lf 1925227) (lf 117659824472116)) (node (lf 1368227) (lf 5167947789) (lf 1085498367919587536) (lf 15033172047))) (node (node (lf 40134926082057) (lf 11879702699) (lf 123709622493385) (lf 3244315)) (node (lf 12080840853) (lf 105016045559963) (lf 140202699579551) (lf 15033491552)) (node (lf 10805829787) (lf 5704884293) (lf 8389533805) (lf 16107618416)) (node (lf 303109) (lf 909391) (lf 8523800679) (lf 126458199326806))) (node (node (lf 1302673) (lf 4362477609) (lf 14967070875) (lf 3162443)) (node (lf 13745439023113) (lf 69823350956079) (lf 123709890961617) (lf 10201194520)) (node (lf 53330676293663) (lf 40136939708425) (lf 69826572574767) (lf 109964048269376)) (node (lf 127005875298467) (lf 123709085556937) (lf 68727664902236) (lf 127005875298467))) (node (node (lf 10805715081) (lf 132504104607889) (lf 6241820749) (lf 3342687)) (node (lf 972861642219094152) (lf 105015911309471) (lf 7248314404) (lf 13892911144)) (node (lf 123708011454609) (lf 8560262142083443769480) (lf 9372026984762365821102) (lf 16107044931)) (node (lf 792726454291169416) (lf 46734814781461) (lf 572024230268092478) (lf 792726454291169416)))) (node (node (node (lf 319495) (lf 59376849469476) (lf 122610110881943) (lf 3227913)) (node (lf 46732801122323) (lf 12752183462) (lf 52232909938719) (lf 12885426183)) (node (lf 50579279872012) (lf 106115624304816) (lf 549499634927362090) (lf 138550545711156)) (node (lf 29139809902627) (lf 14832771277) (lf 1085498367650955440) (lf 16107823216))) (node (node (lf 92919001391241) (lf 11745452199) (lf 1008925627905638600) (lf 3326247)) (node (lf 47830433718291) (lf 104466155389082) (lf 1843297) (lf 16107233392)) (node (lf 10671579287) (lf 13691846853) (lf 8389501005) (lf 12482797626)) (node (lf 12080947362) (lf 1958095) (lf 8389615723) (lf 126458870415456))) (node (node (lf 1695903) (lf 7583834161) (lf 68725987057755) (lf 3342667)) (node (lf 17593863946248) (lf 11732417495893935505438) (lf 1013431976714764448) (lf 123155503644696)) (node (lf 4362346513) (lf 40136872591368) (lf 110620845065368920025317422) (lf 117660629778496)) (node (lf 1384489) (lf 123709085524113) (lf 16980476092) (lf 1384489))) (node (node (lf 14027071633) (lf 3557187603) (lf 139103322218715) (lf 3285391)) (node (lf 2080595987) (lf 140200551833775) (lf 64878098825254) (lf 126455112319016)) (node (lf 1008911880453079184) (lf 1695949) (lf 62129789829200) (lf 13893173320)) (node (lf 1044931881915941000) (lf 46734747664404) (lf 17114710206) (lf 1044931881915941000)))) (node (node (node (lf 1368199) (lf 4228259887) (lf 118761685827734) (lf 3244303)) (node (lf 29138736029701) (lf 104465886920854) (lf 105785658223678075989245982) (lf 13422878792)) (node (lf 4228128799) (lf 106115489988768) (lf 1958123) (lf 1491011)) (node (lf 3557072931) (lf 13758931085) (lf 974899) (lf 17047347326))) (node (node (lf 900803498022609030) (lf 16040452263) (lf 1794139) (lf 3350935)) (node (lf 100615985504407) (lf 139101174472885) (lf 53332622934048) (lf 17046757502)) (node (lf 14966579351) (lf 98530627489893313900199942) (lf 139104396091597) (lf 116560715481146)) (node (lf 10846892702916925472774) (lf 62128917192777) (lf 8523833435) (lf 131956831289446))) (node (node (lf 1140957193) (lf 62126769446929) (lf 8389369947) (lf 3260753)) (node (lf 119307280507029) (lf 106115691405471) (lf 1925351) (lf 139648178307096)) (node (lf 53330676293657) (lf 110514274869385) (lf 132507192090799) (lf 138551351017536)) (node (lf 26391030841380) (lf 8855378520966094717072) (lf 139104060407996) (lf 26391030841380))) (node (node (lf 1812111379) (lf 3557179428) (lf 139103322218701) (lf 3187075)) (node (lf 10404369013426501148690) (lf 9371806279240076607646) (lf 1071984270166769830) (lf 12215287860)) (node (lf 2885984291) (lf 1925327) (lf 132507192107241) (lf 126457259802696)) (node (lf 7181000739) (lf 121510330671253) (lf 3162371) (lf 7181000739))))))
set_option maxRecDepth 524288 in
private def p2221899 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26124eac0c30835274e48580f293a3007400f8294939f00f407949cd8b7623724e5c55d0bed27262da85ce938f069c36049c585ce0a724e1c0a3050127062b084fe937f028c49549bd8a3217da4ddc105056526e60c984e8936f126424a8826936b0fbc1f949b38ac216424d8c4bd069a103a4d7c54d09e918f631e804c8c4319dc31049ad8b521cca4d5c44d056526a62d68728934f1d0c3a5848f0e81269628085610b2d268e011836e93430f841f9499f8a5e17421f7c3ef09d9267622985d09337223c4ccc6b300091896312897e932f00ec4c58296932b165c2cc83a10a320e0a4c9c13d00b52646225841891eb16a447a498f816a10421cdc39b072e0d9a4c6c0b50539262e17282e300b52626054891690a309a442848cd885623324c3c29303dd2616431829693070bdc17c805a919b129c4664981818603c24bfc03700f525f617c896a92f70edc1d8859692f306b427449778b9a16841f9497587c2104a4b9c299003a0012414c299052e00744144971916e09fa4b7c8b70ff925b614b81c900b625ae05f829892d3072c14e496783960a6a4b2c5b50b99258e45b828092c302d4243841c92bf1484103495d84da256e01d81f492b30a4c0fa495787ce122420749558b6a17b22ffc67f0bfe0002322c67d0c89254e05a84128c2f19f430b49518a7e1752072c06f01ca00fa4a7c0a90f552536054892992520a024a5c5bb129311ac2e646578cae0dd24a3c1b9053d25160d381e69287093c48c494188f2114249fc3c106b1216e14d8299047a216a49ec6bf10ed24ee0e4829692730efc26149378146036249ac0b501a524ce2d185ce92630cac1fb436d807a0db2497c5a107e924b619584e692570a0c494c5a507e9249e2438420904b07144124925867a13da30ec61d0099248e12b891892430cf4279491f849e0c3a48ec0ad0519246e0e582969233056c187491787c20fd248ac09d11f1244e05a889a8ca7194c1ba491182a60c22487c0c3083d243619584ee9217008c0f3490982be034a483c46511fd241629884e89207097418749018656212a47fc32b07f123f612b830e91f70b1c14b48f982aa23de01780d891eb16ac3e148f381860a62478c0a307ed038607081ee91df141c2cc4899886a226232ac1c5052d182e1ba860b0ca923b601780d4900f059440348eb81860a6a474c4790811239e051828691cb0b6c15948e3889a0412470c16904d20c7246fc2b905150b6602682d90c7b188433b863c91bb14bc2e548db80ea016a46cc55d11af14f42c748d5894617d2469c14306112346132805a919f1384002426784de099c02d48cd81861072327c075046a016a300c6010c9e0dd2465c54d091e17ba464c6810c050f161e2857c918f0d24282834482f316d42e541398272040a0bac175009e05e2462c51109cd230e1f0841091830d5c03383548be30a042d283f68bdf17c42cd85ee917f170415248bd8b3e168c2f648bb8aca09942cb48b98aa217a245bc5a30b9922d62298408916715342bb48b181620a32457c65106e922b629185d4915709cc14242f585e60bd402d48a9894e17e243dc43310f5218616e8860914f123c2f64239825e0acc15a8133047122960e482ed0529228e29c85d09143019418748158d0a205244fc2c706152276440833891370b1c14c4899879e137244bc3d5086a137244ac507111d224e18c889185d20bac02d488f83ea061c0fb488d85b60a62445c2f1053108e611c805a91130e6c19c4887831e0012442c5231107114c2ea4881873a0e6c2ea487f839607ca43ec5610bed21ee21a842d0f46212c3d6487989c2142243bc7d7051d21d61a1841e90e716d4438c5390b9521be23885bb0b9921b6232811890d70b9c14c486983ea20a40fb4867838a07ba432c2e70bed218e0e2800490c30b7c02d48578392215a42fc1c505292176119885b8266016a42cc1c50535215e171829490ab02cc074485384c607240fa485184c6016a0dbc1f703ea061c0db484f83660a2a426c2bf05150e561b7836d072a0ce2425c3e107ed18b6340862c8d6f1adc00248498d321f5a423c68d0009211623283f890870f541b748418d32001241fc69f0fad20f634a800490770afc2ec48398862102e056840a906f10d40b680f08bbf0afc2ef483584d6165a419c13b020920c61cd8336905f0ff42ec482d800a20ae0c5828a9053061c0024827809a0dd430e86810ca1209614b829b027a0322411c327080d2086163881f890e17e240ec0ad10370afc146481988ca205e0ad84be902b1f5c14540c7826e031a409c48f097d2046127880f82a60c3a406c5230bad202e17385f8901311c42e6480782d6016a312c3a30091184e02680350c3619fc3094611809a1844312480588d612fa401c1ad04fd200619383f68fff09cc3fec1a704fd1fee29c84e88ff30f842d347f784e60a023fac47508f60e0a3f9c15f06111fc61ed84d88fdf056c18447ed820611423f5c18b09c91fa608c8113008a03ec07c87e78002013430186810c391f96139873905e21c82303c0010c0b181c30247e384e609fa3f0c04f00a20bea3efc00106ea181433e86528fbb11f42ea47db857e175a3ecc5bb0b95183e00086110c1d1f5e0d980048fab140c0e581f48fa70cac1f947d1831200123e7c3bd08d2130a3e6c459091212fa3e5c257060d) (q (ReplayFast.packedGroup 6 0x29ea51dc3b907aa1e0c0178a3a94f71e643b886b90c22183430e8a8514f628643c183d509b2121c25387b307c22a744614a9f956e057c48488f701b2009454f824b15452a9635d879b0b3a16a42d685ab15321f243d987310f82158455288f702be1eec56ec4a70fe2260c2fd4aa58f9215843d98ab70ae61e6435c85f5094e1eec0af8a6315492aae51b87c4950b16842e185c51532195a3fcc09d028a2a440698add0f910fc63fc8a85032a2b2a156c1e702fa0792121c32f06560fc455541f98d761e6c2cf859b0b5216ac15687c90e621f040fc89830aca07441214a918b522a42570c2cb02960c3253fc25b049629fa56fcac30db92a8e0af8aa294ff18443068607033229fc27685c30b8a0cbc32b4a7b83322b6c53d4add8e6202d44354adb84f6181a56cc4e30d452b5e3cd838295ab054c47e4ad38f120e0a568c25103cd2b3e529853f0eb92b36014815101b12b2e2e082d3048e17ac11481de95931e5c1c14ac78b5a230a562c0b505312b0e0af830e958315e42a285f7157f0b1c4ff4abd858e17da55dc6ab0ca505360a68ab98252034a4a3c2c7128d2ade014815d01b12ad613982a69567077c00381e495630b344ff4aaf805e078a556c0150026035a555c3c909852aa61c3838507f12a96552861b0c42196433583c9093e1302553c2790b4d2a961258aa385920c32550c3a9075a130254fc15f14c62a5c30d861d0c42183432c866b0c562a8454c8a9f0b86198a550c3e107ca02f254fca63152e2a641e484c1093e2a762d380b704f2181a54dc025001e079a1dec3bd08c212f254cc3f507160fda3fcca970b822a0c30e8a99150618843158a790ff12a6613c827b0c051fe63fc80bc951b0f8c07e845d151a112224dca8d09352a5e192832107ed2a560a582cb06112a4e12582c9060d2a462e0812114be034a547c14b0256034a546c3e308820fd2545c27b14f12a2624780bc950f0f8c22a848b08912a161f083e51193232405e4a5f8b8204ac52f4121823e04842f64a83875e0eb42f44a7f84f229fa540c5c10926297a53fc19907de169a53ec5c105a6153c2f54a778662180a292c52514ee13b253dc1990352180c53cc3e50b4d29de197866294eb1bbc1c14a7384ae0c2a538c2cd0bd929be1668a2c94db06c42764a6b85ca099a534c1b9052d299e166830694cb15342d785e88a4b14942744a6387c611541fa44bb8af612ec2f74a618a4a15e252fc2d50bd9297652085dc94b702742328113097e03d4243845094b30b344884a578a8a17da52ac1a11209294e3a9838294a317542918a4e81ab005400980d4949f069c2744a4d837226324b0c96101a5292e0d0828694930b3c168860c8c030f243008658948f17041668a24948b1c2c1c14a438baa290629189fc947f14642b64a3d852e0a6c09e80c894770cac1ad4a398e4a0e0a51bc1a3120928d604e8a3388ca0fd2518c23d03a528be2e08a24945b17045114a2b864e13b2514c45508c2195a513c3c10776285a512c5b1114d288e2d78a218a9a17aa50fc60d0c960d0250eca190f05286e0d38a19865613b250bc48b0926209a50ac4bb0af9284e01781e6942307f40c24a0f87ca0fd2506c09b0501282e298890c94131f0427086a2940f1454502c04d0cf2155a501c6d909c21a12500c193051527fe127830692c3258425f49fd834613a24fdc2570af927e629184e893ef013c13849f58346079a4f9c76b0f1e1ab43f34995849a149c41348c78b6a255418483070b9a0484220849b00d2184433748af85e20ada355c27504ee181a11cc5d10b96117c23985b70ca5014e02982388d4f1abc00246a38d760012342c68500091a6e34880048d131a9c00246818d56001233fc6bf000919f634480048cef1a7c00246718766231a336c0210009199634d800486930ecc1a4434587660d121a3c3b3068d18fe351800486830eac1a0433f87560cfa1a0c32306810cfe191833e8c6f18fc31b46198c7e1862026c66d0099000633680008c1319dc304465f8cee197a1f5c67d07d518ce33e86328c5319f4314464b8cfa192a331c681115d180e34086028c871a04321461b8cfe186a311c67f0ce10fae33183ea8c3f19941f5404d8c46013230dc61b0099183630f804c8003183400046098c1200024bdc97b13290dd61d783748473015c11c46138026184a4aec50712b906fe00b81be8177005405d41c1802e07020e1c01703850fae19283ea8ab30ebc2ac43c987520f222abc3af0aad127e1d6849e89370eb424d449d875a1272199c321066500d600980348067004c0194031802600c21a0c01906810cfe00c833e878f0ea41e343cb87520f2a1e6c3a9079902f600a80bc93e30bc42fe464f876e193a020c01b008100fe00d803e87bf0ec41ef43dd87620f72064c01d0191074e00f81d28adb0edc2b641d5803e0752259c3b5096515be1db856e896b0ed425a44b1876a12c22b8c3b70ae1257e11d895e81cb006c07240c7803a031a4f7c92f0b9927b6173831c86db0d0c1b646218c420132464c0011192189a4f5c4630b9927a617385fc8c7b18f416b49e781461fda301c60300012796195835693c70cac1aa49e18fee1c6a42ec07510b9277e25185f893bb129c4edc3d508521352328c69903160012302c0010c0a18ba1bac3750aae1944340867293b3031414c49d78d32) (ReplayFast.packedGroup 6 0x1f7241bc8370d8e026c5cd48378dca069c41b873914361cfc54e874912161d0c13f828709da022c5c14a9d906e1ce450d873f034e1a4c39b873b153a1d0c13f828709da167c2d2827504ee022c05283270652181c55e865308b22e044d8c48913612a760d38431171125c62ae8864906f20dc3a181a712e2114c232873f08662e124b8c1a706961a4c39b8971050e09fc27484ed0126029413a838d0bfd25c6054892a9047208c27645ff8bfe1904199490b88d625c241bc8b50e6a069c39e8695173a114c4b8874908fa1cfc05489170e821c6c54e80c3048a242c41b4b9d886a069c525808b01521cfc515ca2b08052e6e52586e497330d0c216890e972f11944a64b9590be20f25c9c06505b12e4605f80f0971f050c1874b8d81e604c40774b8b871a0cca5c1c32717052e2623e8b859456100245acb85035a1a4c39b827f050e13b413a8277011602a404d80a5064e181c39f86c70d261cec5c1874302b60c2445a8b87843e130c25f806d025a18325c2c1ad12321d0c13f828709da022c054809b064e1cfc3638b838862100c229847d116e1d225c0c741084e101a5bfc91b0e352df6049828096f7067c3034b6d8ac22db25bcc26b03e12dde212841896eb0f542cb4b738a7a175a5b8c06500ce15f25b7c2e706320c5c5a1864e96db129c2fa4b6b8ac217d40a085f680c7019c03184c096d305f413f43f18b6e0fc25b3c65302fa181a5b2c19f04fd2d8e19e841496c3115c233866296bf14bc2734b5d867a25d25adc0910142180a5acc08d0c0d2d5e163830696ab168c2e54b538a9a1d1a5a8c5b90b992d3e2e685cb0722115c3294b4d89da022c5a5c193051d2d26143827f013e1aaa5a3c61d0c1a180c355808f05012d160648298968704c414c4b418a56194a59fc2cf05a2209a59ec32708112cee19e85b309ed149e2938b3a932b09344ca8827167716dc2e54b398a5e15e22a7c54f0a92209a459c3bf11652cde0aa8804966b022c1474b33837213e2598c07d01752cbe20e829b047a050417e4b1f8b5e2c7a596c5b1165715344904b2981161012289c5130b4d2c9e2978178964b02b41474b23864e139a44fc143113d2c861df84c0963f15342794b1d852e0b1c2f74b1b815a101258ac5bd16292c661f0840e962f05841874b158b7e209a589c4ed00462b8a588c023048a07ba587c479080929a653484f4961b16642c782350ae12c2e2988578961311e42ec4b0787421762582c48f09792c0e22985d8901b20342744b0184d20c7a57fc0a315fb06b41434afb8a36150257cc13509692bde0aa80d295eb14642ea4af38a3e17da418c83108092bc6440833695df1c6c2dd873095db053c1844aeb816603ba574c08b028603ca573c23d047e17da572c237031a081a468c26d11a12b8e193836895c304fc0644adf867e192c3294add87aa0dc256dc33708012a760618a9d106d2b2e012809901b12af629689fc954b0f9c1f487de9547194c24b860c953f02e405b87e6953b05b401c898b0639190e19986430c29272e17889ca953715a42fb4a93858e29a2548c5b1091e17a2547c53913f90d9626c836509ad29fe07e8a8694f711c44b242ab8f1e0aaa4f7c09d08e227ba53cc4710ba129ae2af8594823b047409584be94b716ec4384a438772137251dc2290442077a4f3c22106e926962ae85f491db028c5254801849e2b0a3fcc24b059e0c1a0d4c331035213b232fc46312c9154e0cb860287e314ac2e543a994a6138c42042ab8d5a1dac413415d82ba0c3a121c3a9075a12f20fcc32506420fca084c08b1001033606681090dc9076e166830882131bc436086fb03b61be40fc81090dcd07e652c86fd0baa14fc29e8a7502a6244452d82c713be1bd20edc6c10df62b5437386f10d82042641d89e70dc1033e2a384f2819b290c36e87a90e92033455580cf0ebe027454885c10b521aec3cd87990ee21ae43988a8d03b61eec121831d048a099c4ec87b310962a6c0fc810884870b1c4c585ed090e1fc20fcc5c105a62b2c0fd85eb032a0a942a985a504f62a643ef4109959a1834084827915b50426566860d0c5229e4303819503fa169c10a82ab07c2042405e80d283b72b342d48a3508ca055408c80d3008a0fc20a5c31f14d60c62067c75f0dba1fe404e87c90ae61d7c06787bb0e621aec3cd82e7063a0a6413380b5027e23b454e40cf959a298c51a846502aa24541f084c3097e2aa424f83c90cbe19aa066ca430dba1ea43a48aab02962a540668ab10f91033636e80a101221e643b886b903b629fc36e80a101221e643b886b915be1eec06684d907aa1e0c01781e703ca05f43038a93061e057430640cd890e129c3d988c3016a033c066873103ca251c18641db8dba028404885730d761e6c3cc87710d7216b42d587b30e621f042b08add0f76057c0ed825b0496186c30686590c0e066412184ec83b72af4186414b94861ea455586dd0e922adc53d811b151e0b2c0a58ae1152223dc06980d9048a1f243c180b9024607740ed81f90f6623dc276832f134a13043dd8a3b094e13624d2c7830ae60ee41e489a50cba1f04325833f09ed07e635d879b0b561f044d283d903f2016a53dca430dba1d2452c8a7a953b13641ea878294f7290c3d486dd15561ae43cc87490ae62a9454f87bb0f922adc51d84d9094e1ecc42583311526))) (q (ReplayFast.packedGroup 6 0x175a2efc9e90f3e123c0aa8191166e12fc3cd84530bbd0ece3a98c090da20c543c883b30d421c2c3c48c550f3627c44f546a1876623b43c443b387660ed420c8421084a02d43bb802f18ad0e9e3b286a1074e25bc3fe83f108ae119c55d4945848a251262bc15501ad0c563cb83b103220edc2ca8c090da2315c3cd831508a611f43c4809d11621c2c0d0892a91630afc458431587620ed418a85da98af27a4439879e862b0c5426c4c0987620ed462b816d13d213643cf8453181225943cd4c579812315c3cd4c098f2e0ec40c883b70b2a09141be837f06ee315438581a10ffe077c604867098af27a43cf89c50f2131560c887da98a70b6c18c419194820642628c5a9188927a61da83b713d1313e0c781d2989b0b343f749f186fa0dfc1da8377076e16ec2da867113e21e7a625c79509c218fa0c8c1910ddd2f9e12a88268323064439281c50c7d06460c8837f06ee150a0c8c19118962f9c02c80570e4a22dc17e829697cf1cf45f382bf186a1c2a5f3c73d186a2f9c3854c4b989a312c15a4c4d8a460af44bc870a9897015c47185d898930af4427419180b20dfc0c88206981306e46044c47925a1c1a622c3b7076a17d43cf4c4397e6301c02d4c4188c617420f0c2290442078261fc5b10e1d30f611a856e987707e404b8602897712ec1864c398e2a09743704c3781360a1a583cb070bad24fe2cd85ca805b00b449f4a0f814a1aaa048c091141d30d6139880298672a942794c318b2e0e642c84c27984e28e2617c1ab0d5530b62f6822b0bd130ae026867898530c7c18c826f1121309e271869a984b062434d4c238a3a0ac24c9c01b063e0c64119807113253086310862b017914de29b84670ba1069600f88ce832f06940cb8606983f147415b4c1d88f2175260dc52312f12fde01b80e8954b0c8c552499584be26525c3caa1170d2fd61908bf6944f0eb45134adf8b622fd22a7c3af0a9d2a7e00a8a9e95470eb455149b7875a26da546c5c51519285e1d68a1695bb16cc2794aa5875a2b7a2ffc3210bfd216e1928aa4904b007c42d400380062092506c273141929fe2e28a7e942309e45084a878b7e2a1a029c04f00a519c639e838280430084338434980420d221a3c021068d193621a8adc819f0f8c1f2860f019d06360c681d2819f193432b833f019d306622584b4982f022c0774553850209fc0528552982b0af42ec4a6d865a29b2609c79f07053046427867e85bb0b7415a8189040d265e4cb826904c6302a1b1c42106c6107256fc48f09162b7a4cbc1cb0a0a265a607c01d0042107a1a2c02106893036028803f10a5302e4c589d900b5302616d8296980f07241768296919713d454988ca980b02744834c03803e0012600c1b313312ffe1e0816109852ff61e084c0969f0fc45a74bfb858e2fe632a868497ef0ca419687de97eb123c51285a1081d2fce14d813d052d2fc60a0842097df16d42f44bed816a25d25f5c2f10bed2fa6100851697cf213c31f45cf88e2173a431c86305352b8614c8ae10bf12f9642786a2906320c4203401f803a007c14d4be388d617425f0c1c905ee0a5a5efc655108d2f765d0829a97b70a5c431c01f10c52ec609880c8932f2ec44cb4181830206fa5ecc5af059e15542f54bd7873a16625eac465097d2f4e0d9868497a321241454bcf909e1a9a5e6c28b179706cc3404bc9836619fa5e3c2bd05652f161458bc383661a6a5e0cb9512be22ba5dfc1b30d6d2e8e5d18296977b06cc3534bbb86d62ee61ce83389767095c3ab4b1d891e2ecc2a681b916392ede12b8754976b095c3ad4bb38a9a16c427a4997932e07d25d8c01b003e07d25d7c2db062d2eb60d986a29757124c2f64ba98b5e26ba5d3c1c50d012e960e286a6974707143514ba1838a211a5cfc5190ae12e7619c8366973700f40fb47e7807607da10ec16106060a940bf821d0fcd2e5609b80c89713073c14d4b83808203c25c0c471122d2dfe0f8807103e52cf6054809b0da527162da894893630cf42d884f291b704bc46d49638a0a0d0c27f493983421b8a45bc3b7076a17d22e4c92f0b9122d61738316906f116424584be8d2b064c27a81b903dd14ae5918400888f14ac3a1844708ca1cfc22981ad050e13b40458b3c8c0b026c57e4447906e22d439a84470b3e1c6c4e28a0d0d8d111e29587430d261cdc34a86c701360554506828701a6044c25f827504ee06c408e84470c091a5641b88b50e6a1cf434a871b13621d1445b80371316246a45bc6950e7a22d439a88370e3626c43a281cb170214ac3a188b70e721f543a383bf127212f40a18b7f12c60b9c4d34b8184d2098c4c5805b053b02fc14e48b78396141401e88b703e926c6278852b0e861c6c4a6873f0d2a1a4c39b873b035a13a4276827f050e0e3429685a504ea09dc05285ff0c0e0d2c329834713621d045a8c0c3084e107a4e2c5ab0b5a16a43a287410e96072c06189c4968314c44bc46058c0a03fa4b1c0c301d203c4045842d084e1ce447f873e921711ac04d8962916f1cf434a826904c6262c02d80bf172914ae34987370e76242c3a48b81033e06c445b82810126181c11c85370a56194c22fc45f16a122de2d188b70d562d025c0c28704fe024c05285a304ea22dc3038b418b96117c2398b4096ab06b429c8a9d96aa09fa485c1ad050e02a4274873f0a46) (q (ReplayFast.packedGroup 6 0x26c62e08a70805b00b40e9c6fd0ec2250c3de402d834a074c3ad87590dce31c45438755084e10cc05687570e9e0a340168735057a2712016c9b10aaa123c19e86970ea2032c540840f082a00b41f48caa950f06940e9875918e22a1c32f875e950f1a5c3a68751019611945f88757091e0f8456384bf097a0fd41f9811d1662056408383850c4e18ac54386630c4216f46164bf1818610b4601829b05320d1c11e8bf083a7074c37a86ad0ed61e3c0d287b718e231ec64cc7bb0b6a2f644b28473193131ee64b80df0d4e093c55883070e860b1c15e8cb90529074e4a18c7103a61bc421380ad0de60a3452386e5057a31ea0e9c94303a632de32f86fa83a7250c0ad846503a6204c37941d3928631c40ad86870dd21bb40d286f7018610b4601829b05321bac372823d0b82074c17e817b18ea022c65b4cb9830e0a2a65bcbd917fe1fa2601c2bd051a0a2c06f829b030e300a518c29b14620a6265ac65f0f8132ce1958237835a13b20c6c297046e0632658c9270bd927164e2875e995f27143d44cad86460c943b4848f081d08762e082cd04e60872654cbff097e12f42f685ef029e0eec2aa8b1498e306940658c710e061d4434b87610eb21d6c6548757091e26243aa84330e9e0cf44d88bfd082a103c2aa85a107d228940948cab8c4218ac05d4ca98eb2109c5cb8754994f170413985a6993b0d1c2104c7198e21c443de878f0ed61ab464386f498e3327406180b5034a31c438c86bd0ee61e7437e87c30f6a2e5c5be89190f56096c12584330f0a320419e860d09221052638cc9d018602d40d289430dee1bcc638848f08662d8c3754c8796fa32043fcc7f9190d321638786a90f161da40ad8b7d12320c246408c84994b005400c841499471b9452386f2994309541874c9f861a0b74260825b0c0130a600d8c28993b0a6c0d28299047a313a5f8cbf105f9326e00f88769933117c1f8891f0cae051c0ab8610992f0a3415e8c90992b123c5634c93816a2b1a648cab10e8526262328988931f1d5c24781cb131d323e2708846991723ec184498f991616844c7829a991b201c0f74c8b839623ec5124c89869a23125fec15917f9154e5be85a30b420a042a984110c4e2cc2643cc83061e0c24642c25b1491320e0a381570c1932060cb83b696fb09dc5be4c7f8152292a22ac4bf05ba11543314aed85a22bb250fc3ab143d31f600a801912ea1aa263dc9c50df531e65248c77835a0ede1db827e936b0cac4da88fe98eb013c099804101d131ce0e5829b17e6038c6284c3d89fe137c61e4c718de60ec43784c6f985a0dd42f44c6d951e1bd210ec1db060e1fdc3f1809701560872635c6ab04fd30fe2cf8c3f0e3131a606188591331319e1738c6591c2310a631c66d16a1318626f838298bf05a40b1805a98bb0ee41ad4c5b8186223262cc4ad0be9315e07680f3018200dc02d4c558baa30745b24c5190ba1f52625c58f00f21642622c05b0f362762621c01f0f361dda10ec14f043930a601c805a8bfb12c42fe4c0b8eb613844204c098942304a5bac50716e9270628189c096df0bc44544b6d91ba1ee25b2c4810705167e2cf880296970d9c19ac33507052c5e240847918252bc61e484bc959f15741c14abb8ace2192534c3d912f5299e5b683468767129c1d94a0f8dee138433e49f18eba14f456743d18a7e0f442c749eb8f3617e42fb84af13d3159402d499790ca007c5b74993858e0c224c5c21f168d260e2408a5292db11e431f4025804a310a46dc02513252346012899690a300944284893804a30a23fac0250fe9224601288da90c30094605485d804a23420a5c02502950e0e0128382904b00944c54807804a21723cdc02513050bd601282f48f2b00944484777804a25b23b2c0251049099e01282668ea70094403473d804a224a392c02510c1016e012805a8e17028c484463f95e210022a4c4e10d110e9e039807903e90e1e27086b686ff1384353437789be1f0216ec4bf070e130202cc32b11e10096628802480af0cf456e402585ba152438580590e4a0e9c3cd80250ae60dfc1bb80570e7a0af43b240578542015a02cc5490e160b743bb872500af311439e8753004a016402b85e114de0bf431f87948eef1d4c0128257074e1e6c15e8b570eed25be0af88fc8a932d0401245178d562d921dac5490a2d0b7662283b5058e009416e873d145a312a16ec2dd076b0ed4392479f818e10821dac025076a1e7c31f8795128b153453448b7807a20c201fc03f03dd1e5e5a584e88f230cf42074789865e139a277c32709dd14ce29984730ba118fe31f829685bb0b6c39242b385ba0aca3b2c5410bb90ede5078286876b0ed41db85fc8c7f073c31f43b1891e20621bec0b508290c560c98a188323179c2794025804a0e9c3cd8765076206441db87970b2a09141be837f06ee22dc3cf8a670ce21f743c4831508a6175c15e894d0e150c561d88191076e1e5c18a85948f1b01b4413477780ae238c15947658f2200940ad81910f2e0ec41db830f048a1652377c2bd05191b4652485df84aa2c5a1d9c42308310e9e39289f110e10c561d883b5048a0c3c0a184d8804b06443cb83b1076e1d4c01286ef04d61652012c7250ea6302418a879107661b443c685df0e1606443cb837d06fe0ec41bb83b70b2a251401287ff074e19c43cd86a18576) (ReplayFast.packedGroup 6 0x1c0a0cbc48f0b82032c5408ac7152202d42a88a8b01da02ec0a184550c4d0476075811d0dde271208ec0eb0dce00b42a987570e060a8434b874d0ea2032c08e40eb8c760ef401680eb011602b41af88b91946065c51848b98e821fdc387435f81862cbc14c40eb8c760ef4278802d01d60d7a376c453145518ee1de863b015a022c45389a712861bb437486871171269e3798a4b0e1d229e061829b003e221a31dc02d0aa618ec4a186f30df61a1c37486ed134d18ee01685530c761bb4374868711721bca31dc02d0dde154c642848f194a32b40ad8aa111710ef61de88a70c7528c65238700914f00b4061841f018619b40c7829a877b28c40168adf077a229a56fc0c3083e0a6c19d81b909ed28c651889430de128c601684f113e6250c1d886f293e7030c20f8a3105360a641a381cd030e0bbc6148aeb12af0af414548a78f0e1a943b387a1134e1ea21dec3b1077918ee4a186e50de6170416688a68aa7030c07780ed00de1d9216bc48f082104762478b7d190218ec08e8c2d144a2a4416b8551029220dc4ab411d891e16842de85bf0aa610443298469023912ce13a8407871a17fa075c0c301d50d7e0ad81db0e761a4c39b88b90e8103ae20f8347083a1014203844b06be12cc09a80ea9173056c247830f15da0c2426082dd0f9a22e24d3c5b5091e2594233845717b22fbc5768551104e058418781d980da13020cbc15b06120a1c14085a304ee2a0c48c825b03b213dc00c8323032e29224abc2dd0ca522560458a4a81c7096c30640618772130a016c061034a00b44f987b50f861ef40718719112a10cc3d583e1134e00b403080e3127a1c6244ac7b50f7a1e743b98785086e0cf4056828f0326255c49284f309da13a411483290a6214b433186730ab1038e03087610f7a069401689f30f6a1f0c44a87ab08661e144a387c30f5610cc3c2833d016a02fc07184130b4a13dc0dc8adf0d7e07bc0f9885d0a11251e19e815b128e0c225a9c17d09ed2256030802d13e60fb444a84369667141c5a087c6912b1d8401e867f0caa0b1c3e583070f8e091444a49f38186216433f487b936e299210ec2ef003e016a030c02d043a01844f980df10f527ce10e84bb005921ee5de828e80c308743ac86ad0ed61e3c0d287b7005a1c4425d80b5018602fc07187ad166610cc3d18ac7092a12640548b7d0fee0a04143887b0b4609d40078bd90c0e27cc3178c8301fe0c3c030811096671eb438886af0efa0cf42098add0b4a153427b87b9037221740f78adf832609fa519c8a50d5e071442f82c705de016c3e5895d0f71249e16385e716660a5243bcb7d050e09fc05285a304ea2f6427b87d38c0618c40df44bb90b21a9a10ec02d043a12ec3e980df10920a3a3e9c4bb034a1d6c01687d30eae123c43b84330eaa0f8449389a7811628ca493c4330eaa00f424780e902862f5243bc7570e9e0cf420747d3834a109c21682990eaa0d1c3a782c708ca31c43e944bb843a00b425d801d01be21da44dc1b30d1113e65e5828e8977087401681a5124e12ec21984f90f5e226c52387449137123c3d2889b196913e6016803d08660694493834909f2123c3d08adf134e0b345a9815b08ca0b342e08a6f0bd60c2c26187b10a8a09141dc8bbb0b252b7e21987a108ca26c44b287b293630af45e644f9886626c427c8a4710321cfa4d8c89b103232ba44dc2bd109e206434444f990321e8225dc21d124e00b40d28437015a0a3414781b309f212ec247868089f31ebc52388730e8a0af43e044bb843a249c25d84f9058e0b3414a8741150e1ce225dc21d124e10dc056828d057a226c4aa878309761eca493c1a5084e10b414c8347124e0b1c4d887a50ef21d9c3528787195211ac2f687a90b82300c39f49b1936217b42da85c10f82300c3a249b18bda17bc2e083af15be300c39c86930e6e26c256fc5ef075e25543b886b90f0626c62328ca8843b069410e89b1090e123c3ab80c3085a32724d8c21d034a1d6c4d880b501861d5c56f875508662d8c3a74adf958e1d5a207c40f0b4217b44a3c94709ed26c610e802d0f1b2164420419b833606ac303469580ba1dda10ec21d005a069456f80b5003a030c05f80e30d2a10cc3d087a5091e10442d08a650f4e141c42e888f0d111a563c683ad091e1ebc38786a902b6246412283090bce1a5412a8a488d2b1da43548695076d1e363c687130d621db43c9877f0f5e056c5be841106122ff42d28a49050209fc0528b7a8f1b32b44d88ca5082210542d083e7075617b42f48bd902b60b442a8830f09820b743c649b18ef6056c5fe8aed06120b3c4d848b9859e01b458a88b9104d2b7e0ad889b06112a1e0dc892493630b7455086a9162a184441b85e90aa2195a27cc5ed0b821ce43a084bb867a2b7a1dec65f0f6508760168a8718f6007405f81a5085a02d410e8c950f5d08766568c7d077a0eb4247870f097608743a044bb891e0eb41a58c0700b6017465587b10a9a12ec1638a49052e192c0dc833f09f112ee2a6848f176612ea1dec3bd00b62b1c60389b10e810ef602e8cad18fa2b1c3c58cab0f62153453283bd0bde16f42df8b3e995700f4283885d111e1a0263dc86300592d4e2838b53091e269c53787b096a7141c2f685ef0b822d4a638c5a119612fc62f58bd90aa2285a543c02d07da10dc538c0c310c5)))) (q (q (ReplayFast.packedGroup 6 0x2bfc3d1409f81b22c441864059803605f41928aed00b21b4c3c3815f0fe60c3c0d6809e88c301940038b46813f057c13f8287169209d413b809f1492180c03280690c4e2a2406b405980b2057c49b89c311ce1c2c18781dd009501660d6801b0d9e09fc143827504ee02ac30386d108c1012e2d2827504ee016447883310c061854313803500962a2403149e58b7e122c2f64325864a0c843b388f10d9505f600a86a50e161a0a00dc01b02fa1cca071c30f023a038a431c147138916f629f892682fb05f443140b3816603b20bec01b0e3a006c43489e502fa16f4502801c93cb006c4f286fe940b27940be85bd0036109c37f8729128e291c38d49e58036056c391871f0d1e0c2418782d1059e09544e2cc770c1905f60be801b0e4d177e427867682fb177c00d817c931f1c544c2c531077e27ea4c1c32f0a760e4a344c84f0d111fa61d783ad0bdd177e00d871d0e4e16f42ef86ff128e00b40ad871b061a2f0c232815b0e461c7c347824904aa1a6c147817b01161fa22efc01b0bbd251e15e8bc48bbf1c74391871f0d1e2bb423082cf035a09fc143827504ee02ac30185df0c39118657683070612092412a860d0c3a251c23084b9162a17b24a3c9290156145c61d45bd803616f439549278a7a0e0a1d4c47909020ea2492c18b0cf920b615e882c91a70b1c01682bd0562309414548cb8a7a2b4a2dec01b0e3a006c4a186e282c313b4195832f0b7a2fc40b0886784aa0c322dec5bd0bc630ca0a7c5ed0bde16842de85bf0aaa153464f814f10cd225623c8b6490d321cc398486782c2184458a8a29097a0e141f9486380361caa0ecc53d14e901a603481d88faf068c276478d875e28121bfc33109d9074e0d18a1882fb197c398402d859a1c6a00dc01b03a61d843de815b005a072c645402d80361d84016837f03a6007438c87bd02b605f401e8a2b06920c3c122878d01160a1c33f819310cd1e3601e801d0e3203cc5c6817700ee2ccc1b7417d8f86007438c815b0f0a0d1c5a887b5067a0c24163817d01160a0433f85a512a6217a0bec01d0e32056c184833d16fa24643b986bd128e02d420985a5080a0a0413f84f708a602940be8607170d118e18782570f8d101e1f885cd16c218721d8c27f050e13b4274827504ee0034203437f80361eac00d81d3005a1ef423289830f6a0f841bf808b07e90dfe00d837f0e3224f40e9437f80362e5c3de41d38036074a0d2c463114503ae1dc8ae2803700b4075837f0036007625d801c8037006c3ac80eb005a1e3400d875901d600b43ad81a5007a1d3c1a389c51195069601680eb00361d6c3ac898306921d5c24789a70e9e21a458e875c80370dfc075802d034a006c25d88cf076112ee01e840e876300b407581a5007a0d1c487802306fe0ec43db87a30efa1eb419e89e4876300f425d848f07621e944d3877889771a0442c80dd09f106961bf80eb005a00740d284ba8d5f022c480401d815a03bc147801d0fad12ee25d802d01d60dfc4c1834910d21abc3dc87b7177a153427a81b903de091458546af8d5e123c43188190f49218e43188950f4d218e2478ac7016a218a434c50707291abe1a4834b0f161aa43b487af0f4213e4045815b08ca0e5434083f90a0e05ec1fa84c3070a0cc406787b089770d1c01680eb121e1abc3db87a30efa1eb419e8975016a12ea357c02d01d60d1c487801f06fe21a4357848f11a61e943bf87bf077e119425e48d3938a2c743c0487790ba09b405f8765172121a643487af0f4a1dfc247832b158e212c05a8c1690d31abc247886910321de2434c877017e21a243bca87053521a642e8925037207bc0c98a1911351abe3d0877b065613b40c98b35120d1a664618a0e86ff1a641bf86990e221edc3ac86af0d5a1dac3c780eb03ae00b44c787a314561eb443b877d130a02fc4348b410f7121de5be833d134e21dc24a88d300460d5c1ac8385001e13cc27b855116cd234e4d3833d11a602d42098add0b4a179c1408ae90611234e49388d301e128ae061885918c5263e5be80a9129a0a04143846f08ba168c2d2827517b20fdc007860f0002195c31a8551037e13d24c2c03d01de022c35387f714661d0a34cc0eb005a261434c878d9306263a34cc0eb0eb629c43ab848f134e1d3c34c878d016a02fc20888690b4229943ae4869807a21a2507c415067a1de24f9c5070e292616075801f02b60c24163898490d3141c42e8868938b0cf4247837c934f0cf41be49838186243c418c8590cd9103e056883086fb0df420748cb921e1d5a44ac54d119503ae0758895034a1eda45cc4791305229e0948410912b22540758c0a912b250c0758a0e90470b1c3f7463b989a1d12155c7870d4a1d9c6434197991e1c4a075c0eb0dea1d64648802d01d61d64155808b0dea065c38880ad0f4618ec48b845308e21eec15e8a5c8c771ab43c784f10f5a030c4f982990f760b1c2da8bd9118d0aae37a86ad0ed61e3c2a987ad0c761d0c2e082cd190e1c445ec85ed0bd6325c1838495093215443dd825b12ca11cc155463b8dea1ab43b5878f032e1c443778c98832f1ab43b5878f190d04765be8c8081d703ac373811d114e1d5c0cb808b015a1d541afc465122d065e44a8702823b03ac373874d0ea200b408e87350aa61d5c0cb875506be115614783bd8326208a1afc7350ffe) (q (ReplayFast.packedGroup 6 0xa1c16882cf034e1ba44e2410b84be0b4416786830d9e1b2c4e240a185a20b3c16682c7118e002c25b810b01421b1c39d86931062246c3a0874504ae0c3c0ab849a81430b3416380a111e6246c226870f0e26097c384868b05a20b3c00584b709360c0c47e449b8c3619642a68b2b0af215ec1c483c6889b255c14fc1931209028605086c282170b3408586e5053e0d3e0ab891e853f0b3416386c711e61d0412e86930e6e1cec16882cf14920a7c156830e853f0f8434987370e760a7a156c6290c2e0ab2085c2c7118e024461c8a87058e113404887090d160b441678a4901221b8400584b7061e18a430b87090d161c14085849b055b029c04a810f1662181c4d08975055a0d3c019449b87c20a7e48b8a9908ba153c530882682171c2434587050e1e030c14f81b903be2acc0ca8607012a0f94085838e889b1134361446f88a611742ee854f14c90e3e310866b1462126c2f48a890a9e11bc1c783f895130f8c22e84488143171c050895684bf097c543c157061d26fe1db89bf05010e3e1c78116946316845184a658a4615e2518ca991629231e51888730f8a231c3e5494582a6027406948c7858e1cc448d89450f810d9643987c514620d9438b86b90f32231c3b8824c945302a4140436590e61cc451888730f8a1b74463800b141220c451485eb0f660df419e836494531aec2a688cf0f81231e163873112361f0424cc54d0bc5116e2da85eb001612dc22d83070442231a22dc96508b611b42da89550bd60c1c24c82211451297648d876c949b1a0c4798c7c8eef27443bb4a33949a035a518ca3115561bea518c5b511ba289e54786f890c7146c272424d860e0c2412f824d10c5288e15e85d70bb22c1c29e8a2188ee0e0a4fac4990c19275e19084e6937f003c35540278b2e166429e8570802301140d78027002126ee283885d0fce07240f847e78a0e21743f3805a92d307140f8492f88fe17520dbc435007a141c43b81b690870d24421464d807a141c1ea864d17720ce41bd8b0c921f25a440380f08bc7095c585437d8bc60df2075c301001620c43bf83490f5e10d401e88430f7e2ed4487853101d615f2494c4350ea603b407980bf1851042e08583f4921f2d3442545df8e720af42ef43658b8213c441883490d761e0c3a48435007a210c3e2854d135e17bc0dc848706ca03cc0b5802486cb10d401e86bb07da022c49783950d46114c0d98365191a2e8a418c0c31062243a433c4f100160d244338435007a210c49483e118fa1fa42f58bd90bda288c2a8849509321dbc5df828f01162a641b08826925313c4510892a90cf1d8c34e877b07c217ac5ec85ed0aa20d844db882d88de0cbc1f9436182ae219a17ec4350186007c14c829b105a08f43a982fd01e212a4494836109b526c6036806506b1243e215890e8d5f0c544d845e38bc613ca18ac3150d5e0a3a4d8cc7d0fd21ecc4d887690e820cac276892d0b822a2c0d7819d04222f643038c83061524ae1a487b11087141c421492988562752478c3e10f2121b622d85cc82fb2b941c089ba81431b1c49486dc80970af4507400b8142002c2f0830107da012c388801b0dae05f44884613849228a20bec2cd0e860af40be400b8142002c37a85e106020fb40258351979e1c420ffc9b70f59002e0d185e106020fb4050800b02fb29ec3dd40a18bc20c041f6804b003602840be86c302be0c3c107809d10d905f63f7865f01421784180801b059a0b1c0c981ff02fa1b1c0af828f01160c3c107886c82fb255c0be86fa83ff0b3416381ff10021b1a0ffc19312ae1b740ff8ac50e6107fe0af80d703ba0c3a0e1c2c702f9053e00a8c208143178418083ed0036002c050814f058e197c0becba30e61053e3f9817c8143006c005817d100232da030c0610b29024615e80a10561002e048800b029e070c15e8a590e85070e048814f0016054c48f8bcf0de906265f9885d03dd0616612829081430a2c00f87d0812311940a7818902be2ab4650815f097e179c24784c3154202440fc82cf05a2292430e86290c6602f448480d701422d6c561824f0c260d4c513835107e607fc27985a5038606121bac24f13e906263f9814e801706240a7804b0e22057c187809d08ca211408c8257001618620c4c14f00962004388416197a60a3a0a7c01b00961b0c36b814f0d821fbc16686c7057a20520a7c01b00961b0c226816100361b5c47884650116298c34186cb0d9e0fe41fa85a10bd626d40a7832f09d228ec288837482c3006c02586c302c20b1c16686c7057a06241484929857a062615881890d09058600d86d70d061b2c3678a191406053e0b0814e91e3012c00d86c30f96113616382cd0d8e0af45e385d70bb22c1c2268c2307050a0e3088a170cc22bc202cc22709e9012e141804b00b2069c373871d058e275a25cc46512550a0e00d80590d92239c3aa404b80b2006c3ac82830eaa1b2405186970e9a23c414088bd0972069c02548f180361b2405189288c330fe426180d900ce2aa41a983c9006a1864330404b81a6012c06c428380b2006c36487590eaa028c34b874d137e0a0c2d185a504ea09dc45e8a2511e2124c25c893701a600244644a2987e22f9a507cba30df528163228332864b176458383248e17010c08846d1938630bc47343259356120a0bec65f0db9016600d80590dae) (ReplayFast.packedGroup 6 0x257c2fb41fd843e0c3a0c0c46d065e25da07fc5b910d9010e021815314f6251418480b5058e0a64398408584f207f445f40438086054c4a28309016a0b1c14c802c808706041508153013a2514184830f155a036416882cf00ca0bf404280430e121874091862d01fe245a021c5a9013a2a5c0a98aad0612270c317804285fb02740888213041e13a20c0c2bd02a6027418482c7178e03d45818112815702ac0d582868097145c303403380961b4c019800b05fa1d9c352878703021c340d6830706120edc1248c8283032a4c3788689057a1c9c39f85c10de21f2c3d386a50f0e16a441887a10a921e941a4836d0ef206044d38bd906c218cc4fa418197b2060459d8279037d0bf601989fe836f1e0c283803d111e1a8a025c033009627fc362800b0dc616a453d8731069e126c38d85c10bd629ec398834f09361c6c2e080130e5e1c7c34787230b5217841b08307061208840a3804d0c3a19e40db85570a2a231413d827914ed06de27882ab0c9a1c82075c37715ad012e1b2804b0066002c1e6834f13fe03ac370868d05fa06dc38342fd85560c1a075c7e90b52004c2f08301060e0c24122814302ae051c15580eb112e10d41ea824908a611dc26d897b090e141c28085ed0d0e1ba417e88670a9e2c52075c5c70b521bac34e883104921dec2ef8c830b82192c39d834101d625d405a89668ce30a2c22dc19310190f36019800b00960d943f483cd00260d3c38a43cd8b8e004c25b89ff06c21be418383091062091412483cd0f7e072c64d896701ba2efc0f743cd828e004c35a861b0cb21dbc2d486af0e760f345188b15021a043c4c14365809600cc0058ab300261b6c2d48a230d8e17042f583071562151412286c105562dd436642ef8a0e165a155c92d04222862025c2ab00160bbc0258447062b02a43fb404b88b6012c53d8a0885df16a41b28315015217c453d87830d761e643b886b9086a321c37d892b0a0e0bba18ac31508b729ec38b43158b520d94368804b14f61aec37d87c10a0631cc177891a85571b7436786cb0d0616a422d803380660b1c43487270da60b3439f80910e1a1d9c3528787059e0b44005825f0f4e0aac3b386a50f0e1b4c3bc8c870de223cc4e2891b0f42055c3d2830f067a26c212fc25f138900ce434803311a60d3c37f4191888e1c02019c00b058e0b344348adf062a0644019834f81522bf2019c34b058e0b3418a80130e121a2c38a892b0dc21fe430b834f0fae068c12783310066079a0c8c2c7059e0b440c880a90be20a1c3ba87630d3a1a7c0d389c50d2a1baa0c8c5a90e0e0cac0c887d70dc1064616388f312361c3c0c88712862b024455483150122004c3a389d111e617841ea843515c6114c23f8477122e19c4045853d125201542af84b50b2a136c1228b8e95c710d400980910e8e0f542d4889709aa050c243891f16321b9419d836c862b0c5439c4adf802621a4166800b0d8e1b6c5118ab38d862cf457e45f1865617c2434c869001716a42f083010036002c369486995662b7c34c82c710d21c9c3d4870d0b6a172c29787a7055724ac15586f090d321a42d48365058e21cc3cc87710d721c5c4958c870df52b7e5598a9310e61e0c659871695672a4c43482c700961b4443987c112361bea554c6c711e61d02549c8730f512a2626082dd07912496492828a9507062c4cc4a65866a1002530c2570df122f63e587a681f3170407c8493117a0a9a417c2bd105e1bba52ecc490d6d293644d8956856b147415a4a1f873a176a4dfcb070bae176429e8479148925ce30d86590795256600f80030009251e283885d111d07360e6829485df0bbc176885d0ea6016c01b895901e124ae21a803d11e6246c4214191867a06441914181854a2cec5ec8180870f0e1c3df48f1890211e45b98382918f000c34240eb8b5203ac37b46d183460df612789ff1526077a025c5a906ca002c34c86d1009613c42d485b50df620c41a487b306da1e0c19e837c86db10d4283836c8097012c53d86fb0e920b3439d48678de61dec01e892a809729ec37d873b058e012c5f2473b8b52002c41886af10cd006600c801709ed1b4639d85b50d721e64368473b8b522a0c40486b90da31fe430b81a90346093c48f8a1903ce055c019469990e61b7228ac5eb0aae145445f4123824602140a7462f8b462a0a021c2d1012e02740a986d10c5e29240218111023203fe22e80fe8c530af42cec84f12e5004e12b880f0b52004a2a7c32f1341126e4a386fe802715cc00940cf87c2033a008c09900210db601e849a850714141b6424384860a0a067c59d019d00461968010893700741ca4189803e0622237c59d18e111362d98698871f04f463a4025803e00921b6c42d06d90c8e2d988f0855b006450f41e582d22fda0c2c2bf109d004e00987ca821700dc0f74097812e028613b828080270b3446380130e3602844a386ff04be1a3c38f872318f10286371891f02ae1c8c3478a49058e0b3438d871f0dc6321c37f82bd05622f1c07a825d05a20b3c00584b7061e02841c7808b030902861f082ad153211bc1fa40138142042c163801311e6293412f82c7123602a414085a3150609d40eb82cf149218cc0df80a903ca26fc42589af0f5d079619184f714b9004e05482810b462a0c009825f0899004e00980170d0e09740f2444d8152))) (q (ReplayFast.packedGroup 6 0x178431786f70036200436c462f8eb618b44cc81b312ae18ea316c75b0f8623bc316815b0c5e310c01b815b1802266432a81c5058e062453987be8c5f247c37b462d8c5a248c3df462d8f861b6447a87f500861e940af89090a7e14f41c1862d0c5e244e17c8103128124263e185d5183a12041c1899315e523d64a186f691df1d6c3e088ef0f0e1b62477c7c1151e1bdc600875b0f82056c54786f71332195408582c7048a0c2a3c3c7870fdd234e541828a81f30b5407c410b838a042c62148bf93b6128419a853d0fb911860a9809b12220a0418782d1059e09d4143846101b1228616782d10f261db4358809b02a6271445080d88337066c5a447518eae2e643ad40a18d2e1d443a6808b14c621040bd87de811f023c050418196aa1d7a07fc3f1030203fc32943b58b8208041da439f873e0ce2454c59f194d225e18f831702d21c92443c169063d149e293845f0a66209c4ca8a86910b147413f48718b3e16b4387486d93fa1b9a434c9fd0df9219e2b08bea9067191432e4831856208ec2fb481f815e101240cc48f0829201616a82a7024e17b23fcc6c1057e1ffc36147f585e218a23f8c29712ba1e6a102c20512bd1fa62978a9c844b0b4c15282250bd51e761bc83810a811e661bc83810a851e2e25184770fe11e1e0af846b12ca2b0c10f8aad12962cdc2618aa1025a01b416c4775811a0362391c1a30dcd1aee1278a608d5f068c509469f8d3e12c2346c16b18be006a27dcb230811101e1d78c2b0ab10bf639882fd0e561fcc561824904aa057c391868f0e3e13ec38d8aef080d13ee391868f0bc20a8416c812d10090bf617e873087672d5437f42fd840e0bf452d81531352178434787230e520c3c12a824906120b64094812d0822168443842fd85fa0c0421184a7083a303c1d984fb115217d43f0813d0482016a27dc4a7115217d4179851f09f615b217ec4a7076626943fa89dd14cd081e02187a90d76010c3d4868d0d5e032c00182fd0f46081c3d385350f96172c16385bb053217dc5e0873e85fb010c3b386a50f0e032c3f98ac3058e087c12a8299172a0bf439f85bb080f2a5420342fd85fa22ba35dcb550e191a3635780430f52007c5f08c45009e1aec17885f90bee0a5c25683650d19081e5f080430f520c0406587750006081c35dc73f0b761aec2e5420791162e544e58207115d1dd65b782c30d111cee17887268e1312b44a0417f82fe181a367c18f14791afe0e589c08d7714e43d446af80861c9a34fc38109c91a5661883828d1b0414457464d86e200841b4462f895a000c431462d8caa218a2f8c3d911dd010e0a980428b3b14642a0436388420d8c1a3451d84e61c6a0fdc1fb0459010e021830888db0e0c29e87b888c704cc17d43ad865624b444283f886bf00ec1b54325890e2b1a164c79b08d9028e05185f0819b0bc414b405f83da01ea021c043019a017c20686bf01961ccc4438a3c829f114c48b405f819a010c02f87190f3a1af40a9835e82471fdc3a5405f8086033402f87bd07da0b1c4f787c9064a1d2c0af851d123e1bf448d88f5013a0b2c164815f019a010c3b9879d0d7a0c3c48480d900ca18440a78a851515017e066804313de1f2416381530a3a1ed402f81230ba6010c4f780cd0f920eb447e87c70a7a302429189db125a1e121d6c53f08c5048e2ce85d9160e1bf423b8c13120614f43e3405f819a010c4f787c9013a0b1c1d6874b02a60b242ea845301b20334021879d013a054c4a281130232017c091451d8086033439943ad857a176458385d708ee308c60940cd82a614741d680cc8a9314fc1c143ad8b3e15241af83ab075a0dda290c36d115d14760a985210f161aa428e45218a4203345568aa106bd148616388a90f1e1ab428ec0cd06bf028c0218281061e09cc10f8517172624da0fec09d06bd0336066851d03fa18b42904325857a0c92290c2c70bf2121c40c872a8477148411d856c8c5b0b1c2fb89df15aa1cbc2ae814d1471177e5738c4e8a3b03342ef81fd858e244c40f8ac6819b0b1c066872901962b820a6c53f125d0336066814c82eb0f8c1fa40cd82a60b1c0fe8bdb11520a844f783ed0602032c0ba80cd08a617e424384bf123e1bd20fec8a90e56057c2fc8465090e12fa0cac195037628420a6c14d03fa1c3c16388a912de1c420fec14d058e07f43a088a912de1d0a0fec14d13de0b1c065862d03fa1ecc5e38b95053107f628e82c703fa27bc4b787ba8c5b1ca42ef82c703f9177e4f787308a3b27bc16388a90f660af458385d70bb20ac428e8a20829b0b1c4f7862d0d1a05343e287150f621d1c0fec2bd056217e42fb8b07095a14841c1414d93de0b1c34a814d0e8617e42438818829b0274163804313a20534384868b0e22057c4f5805d061e087c2ef414d93de0b1c1f6862f0c9a0b1c02189ef141e1e6435c815f156e05340fe82d88d1b1cbc16389ef0d1a1a563d9870f0e820af42ec8b070bae26ac493468d858e27bc316871b13de0b1c1f687310dfe193615e85f90bb22c1c25684828c5f1eec15e85f90bee2c1c2568ace8c5b22a43d9870f0f62288c3a046138276113c25845df8a2e0b622a7c05d055915262068c7c8a2f047c55c4515958a2b1a236c5f90bee12ac4f4415d87e2184c0ae8826879b02745c043778b5a2c621b6c44f10650d962908ae485fb) (q (ReplayFast.packedGroup 6 0x1fc2412c01f112d1d1600f8744900f007c4a347e7803e1f9a402c01f13751fd600f88768ddf007c37746b3803e1aca3f5c01f18bd1f7600f8c568d23007c34847d5803e27aa31dc01f0c751f4600f88508f9b007c44947c3803e22423e0c01f10c11efe00f885c8297007c0a547b7803e20923d7c01f100d1e6e00f879a85eb007c17a4795803e1e52327c01f0c9d099e00f82668e7b007c39e4725803e1c9202dc01f00b51e9600f87d08f27068c4864493802a2322090c493024212fa3c5c09b15ed0d7e28383d906bd1dfe15f831e800b007c00246d98aca0ba42fd428588e202a4499828489e313c436c421789e2085a0c6c4f1031908ee278823a8097219c025476d98c2012a3adc4f110611d4e2788a3e86c713c41b146bf8d7e012a3a2c90f0095009e27880268e5b13c4431471392ce012a37bcc3d00951bbe639804a8d67233c02546b19712012a34fc91b00951a46628804a8cf72aec02542838506012a31dc8d1009518ae5cc804a8c13258c025457190fa012a2b6c87f009515ae5b5804a8acf26cc025456390ea012a0e8c1d1009513f627e804a838f071c02541cf839e012a1a1c343009515862b1804a8ab715ac025450d8ace012a285c55b00951386270804a8397072c02545038a06012a282c50500951426278850c8a03140402544ff89e215b20eac4f103a9139627f804a89bf1584025434989e21faa1a3c4f109c90b2626f804a856b13c41a4425f89e215c20a6c4f10a1503fe2788508817713c41a340ab8faa012a04fc39d0742100204bc53d0ba9007e00f86908097053402580970ded012e025808b01fe1edc05d875b029a19ec0b6809f0e261acc055825e8097027c38980bb0eb6053407f87b70cf605b402580f301da236c15d82b484bf06b445587448097027c33d80ff0f6e10c43d280bb0eb605b438986b300961f0404b86f701560c543a240ab8576225c18c82690e49025e07f87b701761d6c33d816d013e1c4c3ff87450576314c396404b813e1c4c33d80ff0f6e10c43d280ab0f261db43588097009502ee05d814d8d3e1f0205dc0bb013e1c4c3c9876d0d6205343e182c90f7e1f2c167825e859303fc3db809f0e2611f433d84310f261db43588c870dee100431f803d117e210a0a6c0bb01fe1edc3ee852308fa19ec21882c9029a1efa164c0ff0f6e23f40a18a4313f5053633d80ff0f6e1acc0a6853d0dde0e0a05dc0ff0f6e027c38987a50cf6032c01987c30c761db435882c90f7e23f43a9827504ee1cb43e580ab119a0bc408f86090f5e17e4315848701762b1a3a9c09f14521c4a164c7a50cf6032c01987c30c761cb404f871301fe1edc33d86b30592272c0b5878b070611fc44c8cb30efd1bbe23b84a311aa15942c0875309b11b66120857084bf0b4412f467b8db2027c30287128c7314c427343fb807a030c31c885718bd05261fd83ff01e503fe0a487bf013e2d04389404b809603fa31cc42d130118b615d85d884c30b6c1584149813e1c4c0a486f7034e09843f187448aaf0c6418f826f0e490b7e0d387fa84c318b43ad826105761f0429c809f0e26052452786f684c30984316875b0d66099c16f831902620a6439642618c5a1d6c5d7872c82931cb40a486d90c5a1d6c135809f0e26242c3e08a0d04c21d1210bc3d900a2141c2cb8b9f0be10526316875b02920b9c3e182db0e8a170404f871304e61acc412805d058e15cc2cf87930d620a941128805140e17aa0a4c62d0eb631943e181490c5a1d6c135803d0a0e266a0a4c77f0c5a1d6c135809f0e2615cc2cf87930eda1ac463487af091e2ff410b8745029216d43e0826185762eba0a4c48f17fa28945488c2d0c7a052409484c10f9a0b7440c8c8918dd085e0eb809f0e2618b42b9859f0f261ac413985c1150208945488611009a19ec31c855704c206b42888201042d18b604f8713060212dc2cf862d0bc2006c36c88a10fe518b604f87130f261db435887c30c5a1b6404d80648d3f027c5aa87128c77027c38982b58e8a0ad43f1462d92321fbc316824f0ded18b639682c7096e310c634804f0caa1a7c2fc42b5813e06b43894065850209d4143815f01a60364184830f02520194003898a813f027c39642b392ae0b7c47182b50565177e3e888de831b0ac4314818c82bb0c7c18c82e510a1027e4698999013e05743e182e7031f063c14b415d813e0afc43987c0813f1d6c04f87a500861b640ae862d0f6e23342ef462f913a0da22efc6b30c5a1edc3ad809f0f4a010c36c815d0bbe2f843a98c430f5e30044cc828f0216216404580df00f2053c26e45df8eb6057437b824f060e0b1c2ef8296813f1d6c31787c1151e1bdc600828f011602b44cc86d9038a054c04f462f82ba18b43db875b08fa17642ea82bd0c76146c31783828c7711f41ce853f0f7e2b5441c86d88c5f128c48989de82bb1f0c3ad815d0f4a0e46021803282bb1d6c0ae808b015a266436c8153072206cc0e2809f8db2034c05a8295058e027a1c8c75b02ba02b436c88110ded05763ad87c30c5a1edc0ae86d90862007437b8a8f15620e443e0415d8eb61f0c0ae862f0f8113be29184ee8c5f29641c8c6ef0e8905763ad87c30f261db4358815312ca0c3c184845f02f20e4410f82d102b918b63ad84b70c5a17842d4801b0db218bc3c387c08c5f18b42d4875b096e) (ReplayFast.packedGroup 6 0x11861d5846080cb0eac032460187561802293c3ab0a4d1f7e1d587de90eb0eac4b9424d87560932433c3ab167d216e1d589c481c70eac071485187562c52425c3ab190d20ce1d58c82819f0eac067482b87562d3a413c3ab17e920661d5885a8feb0eac54f47d3875629223dec3ab104d14961d585248c170eac30546638756198a32bc3ab0cad18461d586108c3b0eac30e404d8756013230dc3ab0c35194e1d586528c1b0eac3064239875608e216cc3ab05b11eb61e984dc84e709fc14382730f591eee0b787b68f7302a439347ad81521cfa3d1c05513ed08b6116814a8f2b0f5c1b4478f80861b123c5c4a7085610623bec16700b500ee0d981c50caa2fcc3db87d1007607ba3b6c34308520d9a3b5c3d5085e12841a182c916951d6e1e9847b09a91d661ed87948e870d0c5bb407789ae01dc26a472b894e269231ec0970c791c4623f868c87571acc2d583aa8deb0f542cc46d788fa20ea367c4a713a91ab605686a788fa1012346c477070519ae23f84770ed919a623e85d88ac3016c13385610b2d199e21a816d09b914ce29785328b5f16bc4d342258b82089200bc0170fa518f621788668c2716cc3c845b18b62206226dc133168512de028868c886f12dc21b443d896e10f20b9c4b702e505de25b8176890712dc241443b896e10ea1eec4b707b912c625b84b08017136c00544d989b2002a26bc4d70015135626a800a89bb1374005416b82d6002a0b7c16f001505960b2800a82cf059c00544a18942002a23bc477001511d623a800a82db05b400544cb8996002a211c423001510ae215800a885310a40054435886a002a268c4d10015133e267800a89a7134c00543db87b6002a266c4cd00150f5e1eb800a87ab0f5400544c98992002a263c4c7001512a6254800a895712ac00544a5894a002a251c4a30015129e253800a87a70f4c005447b88f6002a23fc47f00150f3e1e7800a898b131400544318862002a23ec47d001510be217800a8bfb142c46b425d84ba15ea1d7c2bb04d620921d5c3ab075e13ca2f5cbb70f4d16d60e58a3c89272d543e4406389c60012003c08f0b3e1e2c506809b02aa0a0406c82870b4609d400385b50926123c5128063185a18f22dac517175503863f581c901c2215a2cdc9f90be1154e178875a882f00dc62140e58a0e2e6a00dc41708a1002e0058c6d0aa6002c2e380e50eb2006c36b853910e6172c3de85bb05fa03343a145538016154c43987bc8aa7006c36b80e50eb2002c2e3853909d2068c35386f5038a0bf20bec1b916f10396072853900150396072817d0f79071e0d981c70a062de2072c0050aa61c442f581b30b6a03940e2872a81cb166c13581ef16f2141c07289ed0e5517ae4fe86f48b6b06cc1474385870a0ccc41983c68b371ee42cd877d0aa61c442f586f5177a002c29a801b0dae2b543ac828b057216d22f5c01b0dae173612986ae8b6b1f643a1459b8696002c3dc85350f1e1dac299c4e709d217442998239001e11c450241ff8f9a0c5c0b487948037006c39541e1886600720bec8730015006e0be81e10f7a16a400d41e182fa1d640f08297058e07fc4ff86f483ff154c38881e1052e1e6c0ff800b006e2ef40c48b6c83c32e940f085530e22002c2e3817d0eb21bd41be819305860a2a0f0c88b05e207820ffc17d0016166c2dd801b0e860bc444580cd03c323cc05f81e1115e184c2fc41e5806e07da0f0cae506ca0e042fe417d8aa61c4400581e1017e07942dd85b50e861ef416d82b9019a05f413041e58016154c38881e5051e2ef463641e58016154c333871083c3002c2a9871110d61ef42d485b50ed61ab414c82c705b60b8c3db87430fd6017433481e5051e03b407486f50326008c2e6847108e61e8c2f5895507e2109c0f081fe8cd3002c2a98711015a21bc3d14667815a20243d141e583ca1edc14c46218d7e1a4401e83448aa72d54005454b839625743db869e893b08ac2ac446d817e2e0a1a8c6cf00090c2e0d18a0a8597146c2eb422d90a2058e0b182668017002c3ac87bb05961c4435382bf1055002e00586f50da21caa0e0c4270aa5051e26f85f480170b2c3888bbd05961c443dd846d06a20af43a180cb10ea1d640eb86ad0ed61e3c147808b015a1a9c3d1800b02f61ef439581c51886195442c810b00ba00dc5bf82c7016a030c06f82450fea01e43d680210f7216b41f08ac712ea0c2c546884b1532051c193849d06d219a4333866b0efa18cc3318621067a0704100854b04590d46165835088db11b443a875915aa1b5a384c50309c911b643a87590dae1eec16587110d4e213c15e874308da29643de446d8f760b2c38886a7109e0af443a87590dae010c3d1846d00061caa236c7bb0f72138c44a85d50a7e1c24236487585961c443dd81850d4d1c262568709027304e42fc4867912a2992431cc2311292186281826b0a7a142c2c842cb90c21eec0d682cb112a27e42ea42cb89c61a9a111c2cb028e0c2210ac223042921863dd8c1b0baa114c4a687a290bb137c28185f70bea1644625814105ea08cc3cd82fa8f870aec16d82b111ca007c5d7822f0f8521460a5831705c61faa421c7b7063920e629186a0906302fc02d415d977e237a098c319046204c403a805a803f007c0ae43fb803e0fea2abc01f0aad177e00f85de8d1b007c34647f1803e))))) (q (q (q (ReplayFast.packedGroup 6 0x1eac019875511a20afc34d86f082fb07fc3d480e702f215c40be82c7057e1fbc3aa41ff82d21ea407381790ae6224c15f875500661eac0a384a31196175423f887682d31ea40bc857302d207fc449817901ce1ea437885d30f560afc3aa866b11a9174e2818571028e15ac25188950f7e23320ffc1690de21ea4073817911a21d540ff82bd0e7e31343d585710b370b1c48841ff82d21bc4468875502be05e43d480e702fa1eac18482c7059a1cfc314872682fb17640a385d70896232a0b4c7a911ea21f43aa41278c02130a073c1270da605a40be8755049e2b0c0b4817d0eaa093c0d180e70ef205e41ea81ff0f56166c15a89fd0a4614e409c87a90baa131423b847f1155166e1ea8429094e13544d2845311461ea42a9c47708fe2b4a138c1670952002a0bec16913fa148c29c87db0f5105a60b4875504e205e407387790de2141c2d585530b32165c291854509d213d40c9817c8aa71bc40b4875501ce1de40bc83d511a2148629c8be282d305a437881270da605e4103852102be0c2416385530772130c2608453090e17542c085fa8aa705e437885ab04e2039c3bc85070b32165c291854509d213d40c981b903e114860b486f104e205e407387790a0e16ac1ea85970a8a13d439381b90fe109c637881270da605e4122826b101e1d520b4c6f101ce1de40bc825302d21c9a129c26d042d07fe09386d302f215cc43987a904e2224a0b4c7ab024e1b4c0b4875510e61ea4138868882d305e413587b704a60c5a093c0e70ef205e40b483d90e4e049c378852118861eaa093c72703fe1eac4be81268a43032c019875510e623420b4c1690f5607fe06580330eaa05e4129822d0e4d05a60b4897d0e4d05a6073877902f2049c3788507007a1efc2a981f700b6064c2cd412783fe016c093814302d2247c3aa412783461fec09381790f52250c3aa82bf0f9907fe0938051151e1ea40ff852112861d52290c2bf0e7907fe09381790f5214843aa8267057e07fa290c30102ed049e0658179024e1d5401987ab0a4205940b5805b0aca1c9c3cd85f68aa7141c45d452182f2039c3bc83d5086a137422988a30196049c3aa80330f5605e4073877907aa10d400584a7056a12ac26e844b0f5211fc4658ad30aba16542268c290c5d11361198a9a82732c4c0f3412782f215cc093817901ce1de421a83d502da1374005844b02720e5e54786f0869321cc3d541398a0e09ac4bd41278f520afc44940e78e4e031609387a1018a14e443985cb0ba21eac2dd873f05e211ac44b40c5818a1d5409387a1069602ec0bc87a9089a1eac3ea8349057a04e42ea84530a42154c4d285f915a60b1c1cb83a313fe244437886d304da226c14789d501ce25fa2a9c487102e129a290c4770896264421080c3087904e646585d3095a04e4228434982f20a2c2eb853d069111363d480c50eaa00cc3388271857a296439f40c5824e1e840bc80c50f5621cc3d482bf109a0a340a5822d0116050c36988f711361bc2062c86b018a099c45a89ed05720afc39f87a90b762524253816f0db21f02093c72704e205e42b98126854b11fc2ea41278f560cf41a585ab0d4a2cec0dc80cd05360a5c39f80b5058e1e6c279844d0826017411485a50b420a9c15281270402101a138c727067a16ac13885210eaa13cc2d785e7122114863938271019621cc45887a8861b123c2d7427182f21b4c0198755045a094e15f8a92847706bc19684ec82f305e43934053862e0c6402987d082f305e439f823b04a60b6c5d7831909b601d43e8827104620a5a129c7a70eaa094c378892306a5094e11d81790e7e094c3d58873149a1ea2129c2f10aa61a7a11dc1790e7e0af415c87a90eaa2a3c378823b058e22f211dc7a70d3e2c9c3d58beb0bf208ec29041798f4e14c4472817904a60c343aa890915821eaa186c2bf151e1ea20bcc7270f4e05e437888e511de273416387a9057e1d542f5815b061923be34f89cd0f520afc3aa8a6f0bc6295c3d5417991ca1e9c0bc82bf139a1ea20bcc1790de21e9c3aa85eb12121eac40786d30e4e1a7c4508c4282f3239416381790eaa17ac18348a18b56017429884e909ce15f40c981af070a0d341a584f701fe06e45bf41798f4e14c415f87a9114205e2472c8e511dd242e3db816f003d23963d388e506a503f607d80fd0fbd0d4e29881a304a6079c275857d16e200241a9838492130b343e548f583460df439348ef8d121bc2472c7a712461d543d389cd0f5220ec3ed8b07090715041c0848291c70be425585f882f305e43d548db8852135246bc16702de016a46ac7a90066234c52c870d182a1cfa469c6a50ece1182465c53f1195224e3d385d70bb22c1c29e889291a31ea415f8688919f0f541b748cd87a60f6c02d8ad30abe14f42c848c9894e106245fc3db001522be1ed84d3108522ae4d28ad291430b9c39348998b0217d237ac5070de9225e25385f8912b12ac2f987bf0b2d224e23b8ad288db013c2364891818605b407880390f6e23ca3b6c4dd07a62b6a19cc3d50a0210a41a185610eda13741cd83388ac305bc0b385608ed70d0c5bb85010ed521fe021876111da1c6443ec2bf0d3729042eb4643830a1a6a29ac3330a4f191432940358c8600d208fc30f023e14d42bc822b0a4d21de1648ad28757128c1c140078756001a299c3ab0a65) (q (ReplayFast.packedGroup 6 0x1d3c009877914561dec2a687630d3a1f2c12b82cf05a215ec1878579071201ac294885110f507a634e80e10e9e032c0f6870703d219dc1a482370f090d26085826d188508de0d6803315fa13b41f6800d035a2bf4401823709d2020425941e983da1c1c1a481e90cee064c070874f0d3a032c0bd83fb0f0a00cc57e84e909da0fb4006838d0bfe09dc13f43fb852e1f9413f41ed907e0d240f68677038a06220f6c0e10e9e032c01b81ed188610da1a4c0e10e9e032c1a4870707f600dc33b8c43036610de3c28b2500650fee33b83a3838a06cc0f94349869200dc136888f0ced0d261a487bf00b607240f881930fc6301c39c434981c21d3c05f869d035a2bf461a823704fe13a439c834904ea02041c6888b0bfe22f43c2418b896a112c3db83db09b90386002818b01c10b6e1ed80fe853b0b9414e426382da18a445f87b6842f189426e41eb865214ec273412389ee17ac56e40e1824617740dc86b30b56098c07081eb07f626bc3c041eb842e2e9c2ee40e1842e17740e286810d66098c09180e1106607ac074808b01e217740dc8a2b085623cc16382db0b5626bc3d342db869602ec1d142638bba0714633867e8247038441981eb01d2022c633826b063a0b6c13180ef02461c62131c6b318ce03842ee81c5106607ac07880e904d6039418e82db01760b1c045846f1192098c21b83a30ef111be07085dd038a20cc0f580f1042e10ac34042638176022c4648263086d0e8e232846f07e9098e237893102d21cfc454870c842f098c2ee81c50d6e07ac070801f18ce20cc078821705320c443db840d115e25fc02483a310d507ae2ee80e1006e07ac4214269807a10d407842178d6620cc070801f18ce098c134803d01e210cc10b831d04d61f1c3d3865f0f8a21344c48714842f0b1c3db82db0622085c3e38a2f0e8d09a613485dc906717740e488328bbb038400f85dd0fa20c4414e4269838a09a2419c0bf0526238402d4269881a319c41986b284c7319c35982690bba06e40e2826284d3038400f826906221dda131cba90cfd038613180e0919302ec5a888338d0219dc186867e8c8f112c25845dd83de038401b8842823b30d45aa87c5023a0d3c3d385dd08fa2ca457e45dd823a0d3c3d3876f0d6a10c436d809b08c2203c488824904aa145c16c421f88fa177208ec72f100609dc13a8afd035a0d3c3b786b502b624643f7811d014a026c48f821f058e183c36d80170c8e23cc34f823709d21ec459d8b8a842b108c46441a182d6059402d411d8ede1ad437c86bb13fe247c0d08a4b023a043410a8832917b0fb41c842f58bea17e43cd82f50482118a45dc47f08ee2b2245ac4a711561e6c44b48ab82d60f5c00544ef89de175244dc2550492183244ac6071065224e26c84d707aa10e243ec42f10ef0f5426e486b86f20f4c26c81410969213e2b084d8902f02b401947d5886a273a3e0c3d50b1d098e13187ea8c7f18fc25f43af8d861b841d787028e7b0af415f8734875f0ebc38a4689807a10cc0794685830a001233dc0ad0d0a1b240c286c08cd7213c002463f80d612f2314c16d063901a624780688c03007c48581670fa20c5a2efc26b12160c5a2bac32f0fbd13c63f580f286371c9418d44b78b96168c2db85b90502139c2e88a7901260e2c41385fe81df2f2439984b701de1b7c14780050116054c48882c7126a217a25bc76109e21f2425b87330572177c13044f18c521d8225bc7610e96252c2dd8733139a1f1c13585750f6a12dc2c4816f07b60c742cc85950a06147c27845898f6e24ec3e044b7896e1ccc077860107b6162460687c08c031ccc2e388090f563044211867f0caa0c4c26e847b09c6150a2bac40d0e6603bc001867e896f09ac39985070a960f5437a85970a3213c449d825e872f108c2024323867a0cac1918975167613cc49688c106aa04ac11488c50aea101a077c63f0f0a00f430083970f5603bc193867b0e7a1f343e384b708e219ac3e486290ec2095c344857c896f18fc3c2803d01de0c9c33d873d0f9a1f1c1cb87ab06620cbc3b986bd096e022c33f891707ea05ec3da80cf050512de300863f0f0a19ec01e80ef064e1cf43e687c701e6050c25b816d0ec229cc39982c70eed1f3628383d506e11cf61cb87ab08ca1cf445187c88e7b0e5c3d5863f0f0a19ec23280ef064e00f430086290ec2056c261868987720dc41b485050676008427b81b911d61cca33dc63f0f0a0e5c3d58435085a1ed42328917011624f2338c1cb17e61a42077c63f0f0a139c01e83970f5619ac1f983f907c2022c3da842d01de030c39945678a7614b42b3466b8a460e5c3d5845308e217543e4463f872e1eac3b986bd065618fc3e4892d0a4614ec29688830ba518fe1cb84db0f5518a615f8c108c0316ac2d689ad039623ac3da45eb8452101a2e9c3f307f20f8c1f280a707de159e0ce87de89b714e4496439797922c921a4c00f001a0a1a103c47d0c7d07fe23e85d483cb1cfc0b48c350e19047e08f830682fb0ae40a58baf09b6099a0bcc4a3028d05a60b485c702fa1d5443987ab02f21b4c103839682f3039c0b4817910e61eac29c8a8f0de2140c2e584e90b76064c2b8856b0e7e0bcc3df81e500b505f60b4834902d2039c0bc817d04d60e5a0bec4df0b8e2a3c37885030ace30c42a1867b0e4d05a60b487a902fa) (ReplayFast.packedGroup 6 0x21cc16684430101041e1638441020e2fe2221c1ad18d5110637986c116a21bc2209c6d308461b521b9c249061d08ae374871f020e1b2a0c1c52d0a76198a00bc0170fdd02062218730802f2464124815b0b56247c115832d06520c844c2818306e62bb4096812509820d3427b84f3002e13a429686630ce6127200bc19d041e06fc00b81110c62020404185130cc5060e2d583c1030611021b9c5ab003208ac190891904920954306863302b6247c1b9832908261ef21b9c5ab0032246412a82490c2219bc0ad891f045613dc59d84f5069a0dcc26085e7093d110e371849b0e3511061a684f2882714b4274819d037d0f0622084c286e708ac4c28309030716ac1e08373003218943198413080e179c2f284bf0982110c1a685a709ee060c1cf44138b56123420984bf09821114221834d0b4e060c27b46258cea1f4c2ac43c197fe0f04220c4410981104e09684c1069a0e7a026c5ab067a13cc1148019073e005c31a83e9009a04ae209812b0f2108ae0ad862080b308ac02c462189ce13b4108830e844f089c0df45eb8a7614b419581f90ba515ae2b584df0a0621743e8859088bb0f8c22e83f2878b09641e245dd96821bfa2bdc9fd0dc115b63ff873e832f22cc0cb455594c61f7a278c43502da03ca258c0ad007213c209dc44f027612c2006c333001a002406c4511815a1a2227dc08b09f513e62db85b90ca5052618c84f9062d04261f0843500a200e40a4810901e50c7e0b6843511220c6418f82e705ca1edc03c88ab18321372098c131062d13e60b382668467072c2828232896710bc40f449585ce2f6a237c6d911ae136221bc4810ba9105e0dc84f503950e8e1d1855887f7153458f84e7069a15da1d3c42308010e8e1158221060d0e7e27984f7045206fa1c7c08f002e09d45b4421d96760874490438d83262012091c43502450dbe23c840086c702d41b1435f84a61eda1abc42308310d261a4877d06390d260b7831c85b70a545d8831c853f0b1418b4137826e1142149c4a509b108f60e585050d3e08ce17287b70fa2256a0f4c50703d1085e251847709b107b654787c883b71b4437e414980b630a40b5879501e20cec5f64123852608f402d8c2903b503a605f829901d2032c40b813301d202fc065838f01da10cc01940e9817e0a644be8abf0df901ee091823302d600dc02780cb029200cc38c80210e1a0f8420681ed0e2a18843df83db056a16cc03d839f06be1c1c19e8217053e254c074429f81be2f7210bc16b042d07b6010840d02460524386823303da18e2119c0cb02920d220f6c037064e0cac383843507ae19320a4c1230042103414f835703da036c119819706de0b6c15a8431042e09b407f83690292137216dc3d705b50dbe0cb823306ae211c0e283ed024607d4122826d11421c52119c12306ae211c0f680bf18861c6402d88730e2e11f40e284310eee08cc0f78193170907b61ab8123086207b43b280f086af0a7c423817b0e0a008420681d7004600f401b80dd0e0e310c3588c3f0e320cf42d7849509ee13cc1ab85550aa20ca40df86370cad0a7e0918431053e00dc1b7805b017e0594076436f853e2f8438c812306de0e26439871686df00f421880e108fa100c60383370582287a14fc123086203cc0b58c430e3221cc353871683d300f421a88ce824700845ee80bf016a048c38c829f00b600dc1b781e903961a440fa86f7067616c21b7c02102461c6424785ad17ba02d420885a1152217b4163836e853f00840918719091e16b45ee80bf016a0a7c2088a470b421c0454882ed06df1a7c186854d13e61c1a14fc021053e00f43838847061a138214fc1c903e607d40c987bf120a1c52091cc43024600845ee80bf081a00dc0f486210ada0a7c38a41e9806e00840f4840d056a0dbc3838b3b037207d4136898e86df00dc219836f108e07141d341238246141c38a88470caa056c1638a72824700842d685e117ba02fc05a868b081a1c1c1c487150c421efc59d833d03722b7420a84911886017401b812303de14444dc4389930a1c1a0f4cbdd17be0a4c42380cb17ba1c3401080330e3216b405a8655058e0e2438a87f109c22d740f443898b5a14c412b8a73142a230a1a4c0330e321e6c5ef42a38546168c154429b8e1a0e4438c402194e20082083c1070042030c21588eb0392072c0f6876500b609a40a080bb13a907b601b81db82d603c2083c8f30043041c00281c5082e03343a080210312064c5e581da8043008419386390f61008601087b1174e1a040838349019a064c5e581db0e8100865d381070ae607b435980ff007a0084621829b16821c3c5e581ef00f20da406f828e83db1a040838c43006e223c1d1826d0e1e2d043d841db8fc61c3a083c0e10eae1ed406581070e1e00cc05684f8820f03843ab87b507121da435481070862056c18787ef15da0b3c0d5c25510b5041e07087570d661ed40f680bf0d0201ac3a087690d52041c187830904aa0924168885a820f05ec0a1810701160a0414385a304ee06ac5ec8894820f03cc603803700b501ae0ed806b020e1fda0f6c68110be0b1c184814301e203b401b808b0fee07b43a0438987221e8211bc42b0d9d0876114801683db229410e406b8b820b3455a401380261e1420b81e90f020a7c03581c50ced01ae0f480ff03e5004e0f4878101c2))) (q (ReplayFast.packedGroup 6 0xafc15d849f0d850d3615d8496868f094c2a54161882e0a5a066c04b0d92058406686c282c3075c33d881a819b012c36487c3186a1b1a025c16100961b6c5a086c280970d1c363804d0dbe0bc42fb8545009606ac27a81b901990d1e0b08c350d8505860b086c1128603120b0c161018a013436f881502b60a241a388fd0db50d1e1a382f9100a0d321a3c5f717c21a7c165855d0caa0d1a165c5f715e613fa062c6c5001e1b7c06286db0596225c2fc84870a2a0fb427983530d81145636286d50a2a1b4a165c2c7059513ce062847d03fe146c2a08881074e231a165c0c50db613cc16582bf0f961b22165c00f0dbe031436d85d70bb21c4428c82cb0d92095c5ab800f0dbe175c2ec89bd0e210b2e43286c4801f13cc00786c9107613cc00786c9057e0b2c38844f389e61b0a289c4a109ad13de250845109ae059c08144f3818a2d0436d449d89ae01dc17a421787aa14042b040c5818a1b7c00786c9042e20ec36181ad093a0aec24fc7e30d8d0d7e1af823285b7072416d449d8bb2085e06286df0e2214f400786c9042e175c35084978ff21b1a10bc7110a7a031436f800f0d9209ac37a86cd0e2214f423e86d308a6031436f800f0d92175c15f86c3167a23fa062c497018a1c4446c84c7134903162ea853f0a7a0e0c251849d09aa085c0a384970d8a03142fc86cd0f3610bc214806f056a2eea24ec53f0a7a0e0c2518898892f125c2ea853f0a7a15fc1c184a30be9125e23e86d30e221cac36a84970d9a16b42f0868306460b2224bc7110e56140428382b50e22157429e83d50b2a091436089a5098a068c09c446b8e221752030c30f048a0182209c01706c306b41d8434d8d9a03161a686dd018a0d8420980170d910d36062834d05e211aa1a6c0c506c214e41a6446b92961b1a1a6c4e70fb21b1c5f585f90a8a121c20c834d08d612f221bcb550d8503161b08437018a1b741788a5b0d8d10de2fb88970a8a10da248cb550db903161b084130d9203140ff86d306561242062c4130d920d8429e853f0706128c23b85f50a8a160426c814300ae0312248c5d508ee11fc05c83830e561b52209c361101625c4432854508260e0c256843780ae1b52209c53f086e1f6c3618b3d0a7e1a843fb86c686df0e0c23f895086c3012c363836114b61b721b0c4df06962194364836f068a1afc3608a4106c10dbe26f8c590b7a0d862b882c70ad627fc36041ab8b56280a026c04d0d8e0b343f7800e809b21cc36e800f006617843f782c70356176443185d6801f1a64501800f09321b6a007c03307da1b2c0ff85230a7a14fc27484e70706003c0ce832712f2068c1b786c3085e104c41786cd0d8e2cec1668361009912360e28bf3100911161c184e7064e0dba0d5c1ab0dbd018622980608357056c34186cb061e2bb418482cf059a1b1c15e81ab0d85110e3b087c712de1b7a220c651051508862be82210aed107e60e8a44883316ac279436d87aa0db220ac07b0dfd101e1ea866687cf15842cc84d9094a099a1e1cc1505f50e8e3e787bc83ab223c0ea42ab86920aac2fc438f8b5613d21b9c491114d0db60d0800a86bb11f420084a708320d7426a4359857619a2196cc2d0c7e187217ec48112a10aae25587d084531e6c14b42058c7e30b412140cf86560cbc067412b941a111a083ca0d0e9502e611d84ed067a230459d833d0b5613cc114819d002e18e419e85ab003213cc2738355118a14ec40c812b10e900c61278031035e067410884e716760c84026403189da041c19683290642092412b824f067a16ac00c84f309d20d642968205006202e44db83a3080e19cc24b818281730cf4309841507ce02e43de42058a5a0ca419086150c2e060c55183e70c25041e00b825706520f2c32c86230cb60c84124833d0b56006427984e910ea14b40c18559092e16fc16885ec81cf031411d891f16760c3c12a80e7033a08444eb804c81cf16ac1878255048a0c24155821d06e6031448f810701ce2cec11d833d09e6005c27487fb09da148c190804d02f60bf4062891f040a1ada17ec2c70a8a0d2c2c8850903fe1cc42fb80ef0bce16ba155c0c50476247c59d81ad04fe13b4187827506420954026421d86e603142d5891f020e039c11d8b3b002e1c141878255009a067427487fb0a4607fc2d587710e2e06b413f827704ea0872115c0c5123e08ec59d830f11fa09543e2876f0a7213a40ce804c840b08ec59d82570a6213a44eb857d033a0f0c02640e7867a16ac27985450476039c3d581e517d61c9a073c767167600cc1c780e70e19041e00c83ed07220c8a062c0c505560c3a062c0170b560d2c00c891f04760c3c184825704aa041c06287b10f421bcc3b482050f6a21cc16687b30e8208ac230870e840b0b1c00b85ab040908ae15e8668840b17e42fb84a30a8a15741c184f50372081429f81fe840b0a5c17e40c5858e005c44b82c704aa095c1228017069608ac06280ef0f561c645aa8c3504090316163823b002e0d2c3e98873059a08143938767018a110c38642058176108c102874908fa107c1b68396840b02ec102811d0f8a1cbc38a818d857a06321b6c08b1269081621182070832107c25080b501a6022c202847b098e2b5c1b68c1f056e08142ca422b8de21bf42118873040e1bea083c0bb020e1b14115878b0e5108ae11587330fa6) (q (ReplayFast.packedGroup 6 0x11c445144f98dce0afc15c86fb10de1b92275c2670c5112fe37881a50df60afc3738493872201940ad84650fde208425f445d8dd61a1c374832b120224b422e80a7088702542b384ec870f15c40324285858219a20bcc17900c9085e0d68284836b21cc3af410781c21cc2077c4dd1832002a058c4770a25019605887190926041c07781b50dbe019422140ef81621c6407786fd0e6603843b081b50d7a2e5c3f782c708261a7a083c0b10e3203bc37e873306021f0c083838683b710d401e8b910bbd06d60588719186a076c3a586df15fa022c0588719129e03bc37e81b50e65076e0778065071602c45a08718836b10c460380ed834203cc0768037106103be39980b10e3203bc3e381a7050e155c4a740ef8162295438c40b181de1bf40d181b5042e02c43c2832b03b61d8415f85d70a4613aa10bc1b503b61d8415f87ab0c3a02c43c280ef0dfa01942e687c683db022c0a988f6836b1f2407784f8816303bc37e80b103d9061e217821710ed02c60ed876101de1bf415f8617016224743d540b18e660fb40ed876101de1bf40f682bf109a206c2f5808b08ca06d4058818711d6245c3da461d923a1b7a30bc6df00ca28dc3e341db81de076c399455783da019436f81d70c2e1c645288b1708fa155c29e86a112861d8230bc1db103a1d822abc7ff088d12c62ab814886bb01442584215842a108c1ae80ba8c2b13a427381af033a17fa08fc257023d071e0e380048b8b14ec3ef45758b8a15d427645eb863e22c2084c8e30212177c3cd8ae70bf20a542438c928bbf042402d4123804203a4479812311d509c61388266887309040d0406580ca1f2421c84f9951e1bf221cc0650f9203bc5aa87188337108c1d384dd064e3172047c4dd09b2128421c4065811e1eac43f86fd00ca054c3b081550336177c399419b811e1eac43f86fd01de1c6403281530ec20aec083408f80ca05540a9876108fa20ec27c871880cb066c29c87c900ca1c6404780650e3203bc37e819b0a721f24565887f0f5614ec0d186bd0f0a19fc0bd85eb0f6a109427683270802138c58b45eb8b7e17fc27645bf816e0dd604680d28337019438c80ef10d1023e07786fd005e23dc1ba808b10361d82032c19b00ca1f243b986bd011d01960cd87730d7a026c2df80650ec116fe2bf86fd141a1d2c3e187328aff026c525419b83362bfc3d544f9986a06b45aa874b09d21f2415d8523043d066e0d68b5509d21f2429181fe811f023c0cd84f886f3100419b837907a61d6c57c84dc8aaf1c940b785568a6f22bc2cc413182620a6227cc82b0a6e13e2131c2b90afe20941378724831705b423682670c52062c131457f8632058c412456b80421ca222dc2f103f50ffe36e80430f510f7e36680430ef107560ea81f48107020c30f438b800e1be21c3c7610dbe038437e42cb87fe2222155c453081a0ad41f08697122e022c191874f07e610d401e87d5064e13441b4422b87ca02541fa41fb8e3a1e3c39340cf8662033a0aec47b0705037e08580df0f89042e1c3815d0216001c37c81fb0db61e9c1c887c70d76068c50c8781086a08ac15a81df02721cbc0dc83d7045108ae21a88b50e5d042e0fd87a70456042c3ae422b8db61cbc426881b01161adc232818711d6245c3d841fb8f4e037c3e2804302bb1d7408ec2bf08b62132014c02915a1037e0038a2680b328ec12381bd00b207ea003c387000e04743e2815d01bd047608e86db045616fa11cc3df001508ae35b81b3051e14e408e86db015a29e43d3415d823a15fc36d411d823a181438a411d823a1f143b7815d0eba010c0a987fb045614e40d784e7047217441c58a0482bb0574003411d800e04742f5875c823b001c08e80df94ba1c52003c76f0d6a037c18082ab0ad61c5439780e10db6001c3e382e717c20b2c34f456b8e8e0aac06f856b12961f12155c72f01be0aac30a87150ad61f1443987c68c2b1d1c06f80e1141a1b6a27fc24109fd0aae1738be10555037e3ae80df02171cbc0ad861681bf1d7408e87150c2a1e9c02183910db61f1c30e872f17c206846218bbf000a0a3c085885901be01e426e84e3117518763a3886f0f8918563ae86150db6054c39786178d6e264c0c746158eba047438a8431003917ae3e1872e8bcb1c5408e875c8b7f1c542bfc11d0eba0384397408984f603ec04683e9011115ae0c286b6850b14e4142452583de07c401e80fe867f0cfc2ac84188a2b1c7401086e689e706ac36e449f8ebe27c40ff4497815a0e5a24ac81d087905961ea843508fa02b443e84d5161e059425a443d82d21c321a6c47b15ad0d1e30886608357007c36240cd857e23c441d405d865617ac273404b809a1b2200fc0c50d061b2c0d5804b0d920334369801f0db6125c3e186c7068e0d3421e86df14fa2a0434f82c70f6e279402e85250c3910f602586c9092a125a1a6c04b0d92125c1a684950dbd0d3600f86db00961b2424b87c3069a1b1a1a3c04b068e1b221a6cbfb14590d1e0c9884d035a1b0a00fc04b0d92007c1a3834d10190d1e0c989c7109a1b0a00fc04b0d92033436980c503561f0c13586c708ca127c00f8997062e1b7c16387b70b820d1c03785ed0d9a10f40558487091e26d405d86d50326261c20d449f80961b243e186c7019a1b4c15f83150d85033606684978d82068c02586c90d36) (ReplayFast.packedGroup 6 0x2d41ea886d009f141c389802704a6013a09ac097008211dc03285d50a4601d4051816907221d5c43684a5013a2404274838d0e9d028e03a80cb008211dc2ec85d50a46305404b80a307aa21f4217814309aa1014252828902e201443f38109123e21b2051c0650146054c187824f02120c2452c82c7005a1ce4073869e8147032c38e84e912b21c8a03ac04108ee025c06280750862125c0b2837880eb03140208477182a018c04b8065087e00cc0b4874d0d2e01d409a80a30326039411d874e826b1284215845109ae04bc08140a380ea010423b85d50a46018c486874f03d20ad428183d503d200f42cb84fd03e901d602084770baa148c2ec89fd0211018e04b8065008211dc03a80630baa1764291858d09ba136425287bf0212028c11780c48147010423b80630bb201d42ea858d09b212943df81090a4620444364063812e010423b8207026a01d411487030eaa028c3a7806307aa0a4c3df42298c0a0a6a103c135008211dc03a824503fe163426c84a50f7e203c031413580ea010423b80c5026a10c443e8206826b025c059c31500c901d602084770bb201d40208477016604d40b840b3808211dc05985d50b1616342c18523012e019406581a104ca08c408482a509aa121c2508b1b0b5200cc0b4875706a208a419d8b1886a31d5c1f083450e9e1e4427242a5819608be2188435006605a43c9874e81671ebc04b80650166032c0d0822f05820a94218831580661c0c1a78754854b010423b82b7089e13542c685d48167010423b80b3026b04bc09a8450816701d40b840638e061c8c61b40418b7a0102027c05502e1010623582c9009e010423e863c808302cc04b8065008215cc0b4839113e2018c235418b89d214b410a818a85031a5c3a684ed09ce03060d785668167030429e804103fe025c05980648183025c0328041070614fc0ff80b3818202cc3aa40c180ca0e441a78702809f01041b7809700ca14f40ff80c10722013c3a7850903ae175422988ff013a031428a832b134103063aa816901671c34352876708c200ca027c09700ca14f40ff80bb07221d3c02781d30dcd013e04b80650a7a16a402785990b1e09942a285d508a623fc045809d018a02cc49087568167068421587dc809f0cac04b80650a7a02cc2c887bf0baa0ee422984cf098e013c3ab833d06a902ce1ed83b9012e0194195853d0abe0d5402d833d0eae12a42ea8453099e013e20d80c1001e02741fc4041812e01941b7853d16e60aec020800f009e04ac0ff82f50fb610f4383809d110623fa027c09700ca003c0278b73057616a429e81ff0fb6143c05986e1087a1c1434587010b8208540d1818b93fa0dfc0ca8a8b0b8902ce04b8065001e2cf452582a4809f2dcc15d853d03fe1f6c430835102561b8421e81d30e0d01061b782c902da0dbc5b982bb0a7a07fc020842b0a7a1f6c02786ff0f72147429e87db05021bfa027c0c3016501061b78b73057614f43ed81ff089a038418a80410ada1c32020c36f089a116c5b982bb01c20c5404b80650b5214f43ed8c7f0e1e1c1c19e8bed06de14f40ff87db089a038422d8097031605b402082670a1214da020c0e1009e010442a445b82da14f43ed81ff012e0f5421a80ef017e02ca18ac53d03fe1f6c37086f1062a1b92226cb73057614f40ff87db0dfe1c9c05489e0888b1bfc28e893904fd0eae04e891686d3235c2688a6a86a30f5428085fc85eb09ac37a42af8a5a13a210ac09d1519051e0d38884812f025c10a853f07560abc0a3846f0eb217e2157c2150a7e025c34642a5941a1b9210ac09708d5051e10a82a5028d085629f8147828e025c1c184a308ee12720a3c097028e128c2a48147098a17520a3c147099e17d42c085d4828f051c2fc41e5857a040a0a3c147012e171c2b982f503ca088c26c816b06a21d5424f82af04290d461f6845b012e088c02785730baa1fb44f841e585ea025c0f28043018a05ac38884d883cb0bd404b81e5086205ac2a984d883cb025c1a88c550e7607921a8c2f5028e025c29f8383042a0bc439382af8cd20abc4a042158fc2079410a835085eb025c38882f509b1088e23b847f14a5025e2ae85f50a7a07fc2ae872b0956088c46c8595089a1efc02d8071012e131416482b50a1222241b442238a7a131c2ea4123924a042608486e7057e1bec15c8a5b0dc90426111834b02461b9415e86fb0212110e37483f188be0fc429c88a30ff611cc0d7853509cd0d9e0ce8606846f225c03242238dd6048c37282bd0df608dc360815301ce088a11bc1230dca0af437d853902121bc405687968447054c47e838b122221cc1b3412382121bc411182370886048c0ff85230a7a14fc222412382121bc4111823708860e2c23e8ad5024502e600280b909c1110e11181090de210c4360844315aa0e2a221c22302121bc421886c102a610bc37580e708621b040a9830914b20d9e1638386846f0a8418082c28447313403282230dd6005c48c86bb104615c2111c15b0d0e0d2c48c82550492095c11187ef0c220b1c33085f9090e2a22091cb1b0d81042627c810900861b041f6839100ca1b8c37988f301860b1c3f7867d046e048c05d86b0821304241f684be84770cac49683ad0476110a114c89d06cd04261f684f90722019402186c108ba1b8c2d68109034205ac57382288a27)))) (q (q (ReplayFast.packedGroup 6 0xf5441a42cb886a00f43ea82cb0f990e4e28181cb03e100fe135831d069205bc0b381c9100a00fa1c8c253063a0d24264838d84760b5a1bfc51900c9073e47580bb039e19b21bcc25305c10dbe1ea850106e10db60078798827f27243984137827e04da023c53b08d2011c194839286cf16a405b8c2d17fa1e321b1c4e90a461a84223435f88f213bc47443558152241a1a8c46500b90d1e00b86b283e723ec51641898eba003c3af40dd9082071432880dd0e9e00f40f98507068e1d7206ec34b10820714328885901ba062443c81f2868f02b41a1cb410e050ce61958b5e865b08a4384431b884602cc20e4315885a0ad2188c5010f810bfe10382da827704ec170409f813e2b6a17cc54505ef0b1c16d42f380ca13fc17042ef8f7e0bba178c23b05b50bb62a2805704510bae2f082fe84bf178412f42e98bc215ba173c5e1096901962fa806485c317e403242db8bee019216bc5fb00c90ace25580648553143403242a78ad20192152c2f300c90a6e175806485270ba4032428585ee019213dc2f900c909e6256806484e712bc032426d8ab60192130c2e100c9094e173806484771594032422f8aba0192114c4df00c908762f98064840f0bc4032406180c2003a101c121065908062d9832283cb0aec15940b78b5217a2044c0b7011100c612a8030839b1dac19c409b8b86026a0c5c3210a6905c621a836c82d70b9c1af41658b5a0b5a01ac0090069057629483b48217003c085415191a20512029c2b900a5052e21a88aa829309b42f840d5872203520a2c0d50ea904d62ca858f0f7e1422098c431081504be007810b0e2904ae303889a8227128c0324093814a024c3ef40458226046402280fc820304c414b40f5857e0c5a077c3d317ad036624980d58d4a1acc06a84130879035618080d9010a003c06a87a881b314c44bc843c81ab2d5421e40c7884a14043a183430ac6121c05a84c101ae0ee44d140b3894e0192013c431004d00e621a803902d603ca051c3470791026e2968be8812f1edc18883db0b31023e0a587bb0291021606f85e480ef0ae4258404f957a1f7a020c4d5079e0e0a019c47502b900ae1ff875e804f11d4202400f808211dc019862d010a00ac04b806500ee003c013804108ee00cc41d85a9087e04ac0274085804e025c0328077001e010423b8033107600ac2508451010a0ee41ed80ef0b1a026c063841d09a6028c210833b011d028e15d831a8137010423b8033010a0f6c250845101360aec080826100b6080c002409b810a00cc077858d008211dc45784f6811f04ac39389e30e0d02160208477115a028c0198027008211dc0158077011e050c250809700ca003c41d80850a0620ec04d836301a5028e0198027008211dc0158077011e059c13388d70942114404b8065001e20ec2cc85610a4602ec0428c0d0f3d021604d80850e1a292c378408595fe311a013c04108ee0f5401384a111b5009e0208477006620ec015809700ca01dc007809b0b52009c17a85db0576021409580d50e0a10f43708701034617040c5408587aa00cc02084770a020f9a013c523010a028c1ea80770066025c13585070a960d7c16d8026814700cc0208477107625e437f409b813a026c3864085808211dc019883b0056148c051834f0af501de0208477006620ec04b8085085630fc20380cb00560c0421f80650ae601dc21e8707009e0aec1d785db0346148c48640b18fc6111a042c04108ee17640208477006620ec015816d080e02c404b8c3f087e019415d804f035a09ca027c7050d1610f4380870f0e0e17041f0832b07ee029c04a8aa70c1e20b4496852d0cad00ae019804108ee00ac203843112d900ae0208477006620ec04b8065001e02cc259804108ee00cc41d809700ca16a433482bb03fe148c4b6842302561c04383868b009e0b54042802b09f60362059c04108ee00cc41d809700ca003c33482bb03fe148c0a1814502a221f44b68423010b16a409587050d161c04383870f0b82013c169860d00c6169c274801107d20d9a031c27b04f20044303404f8b8210fc04285ed090e250407a82a7055209ec2738201104d00ce027803300ee1bfa019c09700ca013c03180b300660e4409740b3809e1c0c03bcc1b01dd018e02781ff0a4602cc020806300ee04d40b28298826b10c45ca8135094a25020b2c077012e0194218859b001d04d621880c881b708743834077808211dc02780770196207c03b804f012e019407780db0eaa04be469870c81b7148c06d40ef808211dc2ea40db872202ce4bc8702814725e438640778082028c25280c500c6013c04b847700ee0f5407781a101660a1420282ed01b60734002407780ee0192051c04f012e0194020847709aa0f5403bc96d0629018e02084a100c60314061842b0839018e065804108ee1284228804f012e17542ec852305820404031807589ae01dc0b84063884625e414d8702809f025c032804100ea013c23b84a108a2028c0588423085205a41c8809d00c5028e2ec812f03c9018e1d6874e809f01d4065804108ee1754291809700ca028c0b4839110da07ec020847700ea032c09a84870146224c5d8809700ca05a41c88757013a018c480874f07aa013a09ac0750196028c0208477012e01940b483910eae1c7409a889307c202742ea852300c616a41d684110e9e) (q (ReplayFast.packedGroup 6 0xacc0b8430181860c6a0f6c1ed0fa106ce135850303650b461da82da84670b1c51682328227044c1bc41e5982a0794350426784ce221a075c0eb09b90b3e219835c859b0b5c15984ea836708a42cb83db036500ee01d80048563050c189898d01ad04061298100853b05bc5804291960e2bea138c2070d3d09be0568829051d00e601c805a84a308bc17f424d840e0a62121c285052d08161b2829683db0acc17041598b7e1f7a090c1210409019e07c85ab00b2090c128815903ce019c26141df82aa204a0d9c3b5070d06362d68106801b13a400684ec820f008439840bd817a181c19e81bb16a6078a023c3bb008d02ae23a834c814708bc1c1407b84de0c72036c25305b501ae129831c80d3038418586fa80c30c940a5404d85722f92018c4270f6500b608386dc804b0354016804d0d721dc438b86050dba1cc442586fb0042009411f80310b5e179c02b40318d720fb41b040258e2e181436e86b90ee21cc41f6884b0df600840308749060e00940188360804b0c1c12283010396009401b80ab049a1792030c06b0e2d0136016804d00c201a43838347001d01a618085e500c21c1c06a83ed0602095c4c28353061e1b840a986ff00f6012a030c06906022d042f280d5035a0fb40ad89f90baa120423c838300c21a7420982c880c3005c285806080d30c040078b410bc901360168301009a003c2f28b410602003c2f280d507da0d4c24c86e10f960b1c34f86fe809b03540168069009a181434587050696028c0af818d08a6120423c84c3070620dc48c87ef06da143c036853b10cd06362128401064e1882051c6050d16057c387848f09820b7447e80a280d30354016815b00d21bfc03d891f0dc101a62d4806903661a3c0c641b387da18ac00c84130c5506361f6808188261aca034c0690e5201a43b486a90042212c379406982b616a4206848f061e32b46528aed0fde01a4167885a805b00b40ef808101231fbc183800f04ae0e2a040c9ff005b06cc0ef80d5058e020404887210dc600b415e82b103da0632048c2c701220b3406a83ed0dca247c0ad800f04e107b605681ed0099087e0178a33155d06363d282908103075c16681b303be09f404082cd058e1a7c0c68739002e039c0078153000e2cb455441b383be035410f829d05a20784026815f11fa0c3c00382450a0e06cc00242d183be087c14e80d503ae09f416882cd01010b4618083090fe6050c288804a853b003c00384990d65087e0ef829d01aa0da410f852308fa10bc295429d83be0da414e804d02be0c0c5818812814724643f7806904920b44051430386d20a7406a8303009a057c48f86f286071094181808b009a057c581896086d30a74026881102110a7614e8369128604221b4c91d01a90a7606a84330d5909c61a9874683bf035413886fb053a250c1f6835303be1f1214ec27105390c0e1de8290853b1bec40886dc82730ad409c427184e21e0c181830f060e08fc00b84990f8a077c14e430384e21e0c1b4823f0606039a1b4c0d506d202b45d6828e86d30c2414ec1530db909c606a829d04e20c3c122873109321f14194c50703661a8a006c53b001906ce0d98968853b08fc18482718286054c28886dc847f0b1c34f873083bf003c06a8431015a007414786fb0326093c187814313a505d6007810681d7045c005859508960b9c10e40c181d605b400786fb022e03040ba87830a12074c3d4843107a608b404b846d09d505d61a581de81d7003c11f80eb0f5211ec23a81750a3e2b5a11fc00f0dba030437d81a3022e1e0c28481d3005e1ea423d847507a62b5c0f38245011e0da404b831c82eb045c1ea8175085e09c20efc00f0f0603ac3d4847b08ea2b5c0078ad882eb030415a800f0df6068c07587a908f611d456b842f07aa045c09c82450b2a0da4117800b0e620b9c172831c81d7003c1f680eb06f60e0424240eb87da0f54060800f08a603ac0ba854508320cec0ef81bd0a0e161437d8731034604e412783910ebd077e21a84290dba0eac3d941bd87362e720bac453022e03ac00780c104560f543b886b90ae6163c2ca8507048a1bec0d189fd03522af40ef853b037606f43ef860302ea19cc04e85590dba106421a833b027103ae1f683d50182003c08b845301aa1d7c17a86fb03460fb406a875f0ee21ae44fe84ed0a5a14ec198834f04561c5c0758595048a099c0ef8731037206ec14e817d0fbe1b7410a874881d7097c398823f04820a5a060c00f0d72045c22980eb0f52030411480d50ebe01743c183d50a02073417a85990f661bec12281a3122e022c04e86dd03ce008c27840c1801e03ac3d487710d72045c22983110f060ca419583f307f20f8c1f280c107dd03ae007847b08ea03aa138c2710b290db62748309061e06740d782cf05a20954107860d022a046403f86068527110c37d413f91ae0a4c09f43298f0624b43d4420b8166019209fc4c9071a235a08bc3a107cd00fe01f83a106da0eba01fc52308a62724007845304fa0f3c21e847514820e8429186dd0d721dc43c18ad70df613a4008850f033a01dc3a484e7065203f409f819308a60a3c01f808b058e045c10582a2879f148c229800f13920f3a1f3c00f0a36150a1e9c00f0e610f3e4968782879324b439043af801e0ebc2188484876b0a6c149805a875f103c24243ad8a0e) (ReplayFast.packedGroup 6 0x2c1bc87308017002c00980cb00060acc059873104a62d12009c0030a722a3c371801312f21b82009c1090201002e001801306ca1cc40b68253063a002c3e280c100a9002e129816d063a15cc3d18b410e2e0a5c479829904621ecc05a805b00f201c4034800b090e0172034c431086a1ea4034878280bb03cc0568ac70f51004e0098a8f0d81004e001816d151e1b8c12983190212004a02ac4eb059a0acc2c384d8808308ec036403385520b6a013c47b0f5900861eb8666802705b4129831d06320c4c16287a3040a044c0824003804e000c009800f000e095c18382f90bc5004e01380210c0a004c38b80550e61004e29c893f0042032c00980270006054c019807507da01041a583f112b21c7a020c53902a60c3c3ec8245049209544888aad0b960b642d0812d0252010420880e70ef500ce47e80068043009c01086c500661b0c02ac66b0586081c5ed4033892200860098003004e00cc20a8b41000e2d54398802101560bfc61a84468067004c2188027015a22dc20280f30066068426482a700c901060bc82290a060b2434a40138006009c0a280430082003c06280071682004c206802109360152009c0270082003c003800304ae14c40a28043018a15ac2d6857d0bc60ee42a28013021e10d4005889f05ad004e1f083c900ca121c56380b50e26184c009405581de029a020c0030082042c0a24041828a009c0208055081a041a02ac02700821034010842b0166136c15b80070e42017413281708083000c0138055031a1ecc39880b1012a01043c14095865602e202ac02700aa136c05881a1012a001c01c82cb06d900e61a280130071025605880210b5a237402085bb002609c439c4055856e001c02a84db0e4101561ea805503d20bbc15a822880df08a4281859680bb0f5419286f4808306840ed802080071c7402e8027000601bc007847d03fe1e7408680b30846082c020809e80df000c38e805d004e1d7c0378075000e025422088410586081c32a40958d2e03a4381406f8e3a01740c08703088203b416140038e3a01743648027028a02543af800f000602cc10582e10482081c13d873500b62834381812f0baa14643a9854103960e6426c884900de1ebc0f7412f8e3a009c02e8145012a1d7c001820b0a3e088a001c02700ba1c740a280950ebe1b2404e812f0baa000c39685b4825f053c3ab40958d92085c38180950eba04bc06e84db026e1d3a097c8090b761cd4076c205172a093206ec27b13b1010628c804080bb009c02e84310e3a03740768051050a1dda08fc8491649029e00780b308560dec10582e108fe090423187e1047101760a2802703ae029c02e8021025e1d7c00780070a6224b43a7810f0296047c0328af505e504be0a2802700ba00843a6812f0696085c29987030eba015409bc849100904be20686970e9e0d1419c875d04020bb40e5870880bb051401381d7014e01743af800f000e14c4496874f086a0d3c3818bd1057a03bc3ab810f023e175426a839906fe150208fc1d7014e088c15582a900c9043e1f0803d086a121c58c8411067602d413484cd0c5d03be059820b05c2090423182fb027a09a202ec0270e9a1a5c2e3847100ba1d3c2998435007a1d7428383d500aa1f3417787bf01de08bc2a186f4821b000c42040e98a5e1fa40cf81b1096d02c60e48242814f16b428a40958a5e11c404e85c88073072c1964027804e00e437d800f07160254334810906c1025601380390df6003c1c585310dce1aec34386e9028a2d0437081090bae2c1c2ec854108a6146410586f3122e268447e805d13f60254053810d065e055c1e382190cba05fc10d403986060fb42e380270dce2d54370803907160214360807502a61bcc149830905da0bda042c109123900e634386e9023d009e09b8027151e20441b24027810a04dc54780b1015a04bc013800f08fa07fc3978131073a03a401c826e804f02b4013810f0e6102c65478085025e17940078717034e1cc418087b3016202ae007822f04760bb40d08783015621f2058c2ff016104be1f68352821f02b4074828d058604141024085826e0514042810b8086144c1b24085825e051409b8a8f037a042c042810f041610ac059823b04521cc44ea81710175043e3d9810f0f0610d41ea81a3049e079c01181390299043e1f0882d0ee21ae4195890105da268404a80a7021e13b40cc86070cba0bdc182825b03ba0f2c1ad41bd8bc6151417b89fe829b08a41b782c906220e742a1412f826e0534059842b06060c6c38b812f04160b8412081a105e1053609b8145060609b418d87170e1e003c0978c39060e0b1c16d82e10a8a121c12e837707720cec4818143086a003c26e8711037a0534154431b98fe0512136c14504da0c6c042800f18fe1c5a18dc3e118fe1c1c19589311342043c481426d8e1e286c3bd414b80ca0b840a5826d04f6016a181c51302890ade238899e80730a1401c8336840b0bfc1038205056d04de547875f001e28dc3ae407581660c6c211875b06060e0c23a813700e90c0e117820a80ab0154181437b8166082c26b843905c10db621a887686d3181409186e086cb031436e436196821b82178c0b30016082c1dc854504b90a9615282f086bb0d1c1a6c06b0fa20acc1bc434784a624ec46b4325822e1352189c22d09d60b1405f888c8607))) (q (q (ReplayFast.packedGroup 6 0x75c01a802b0d9100d6298815509d2067427387cf078a015430a80350ee901560678a3480572d04381874d0d2e00ac298846509d2064c0ce84e7019e2cd41fa4045802e1a5c1a580450d9201c43818001000e01540868001002e037409b4071835a239c1d84045800200f4003804500ab005c38e4053807a001c056851108662c3c5c689f100e1011603c80048087014c0a24021972e0ec200bc00312460084001815b0002001c021804500aa005c281822900ea148c29d85390a5a1ae43b88919048a092412a85930fde0ee426083c1025a1ef203ac0170fde2f8c11f40558f061e1c36640458002001c02180210006056c02a8017008a1a741ef86cd061e0c2429183ed0422175400684530c8a2e1a02ac001000e075c1c382c70121011600b83df07da01fa021c003000200843598017007100860018923004100ae0f081448043000c02a815b0002010c04080210a7201d2010c0210696056c022807480430fb4010802a8103000c00080550086001c283815b007a07840a280810a7614e429680990ce21cc2040c03d000e141c0ad8465012a1aca021c0070a0e0d2c0ad808100860514359807f061e148c1228c1d0baa164424080a280ff056c2d584e9061e0c240d7820f0492095403f845308d200642738333064e1904204861b01160494088407f8b56056c18484e9033a06bc1078115023200644eb812500fe04aa021c3ed0086007c0fd40818a0e00f40408145015a14442198b0f080a2e343df8a6902ed020601e850708ca020429d852d0d66026623285ab003207e426185d307720c9c0354081807a141c04087bf012a08a41c3814100c90256273832709860ee4035408193720392038c14902ed01ae1b8831506d501560008003124601c402a806b0dba181438b4071800603641f6815b0002075c003808100e21b0c34589bf101e0b041248255054202441638387002e036c16c811b0a2e04b4152805b011a0b740a485230c2901c6302801f00e102060008007000603641f6841503ae167c04882c7070e00642094079838a2fcc403407583860c22022c539008901ae29c80d907da01ac1a580458ff6172c2e881af008901c636286050dfd01ae21b860502be1c1c07386b280731c84538803880ab03641f6841516aa1ae4040404588ce115c2db818b09cd0086620814480030004373802100060114491838b00aa1b840848b090bae2c1c0ec405582b60fb4343841313260e1a022c0d90dcd00060108003000228dc40081a30d2e1d3402a81450afe1c0c0aa80690e7a29042ea84531172143c16489fd09da14ec02281950132023407e85ff022a084c35740698bae2c244f840558eba1d3434b81a311da1c0c04e891503fa1194276874f0eae0cbc34d873d055e011411482c900aa019413c8382808b05540ca804480c3068c04e84ed065e119448a8155159a298c15781268003000c4a1800080bb2c1c2eb84830bb10156114850107a1000601080030d921c8c02a8001028a02b438e81c106be28dc3ae89f10baa22e411782db00ca09ec32340018042000c364872300aa1d3434b84650e3a27f4291853b0a6214b43ae85d70baa1cf402e81d30b5606a40ca80fd00b208ac2ba87df0002180c1f184490cf21924244833e80bb08a416d806504f6191c06186b1108101563818033028a1c744fe85230a621d742eb85d50582094445c405387521752019c0a9097100860108369151e00843af8801000500860108123004200c637d8b550dc100860198021151e1b7401880ad0e620a3c0c9837c80631b743b886b907da000c38b859f034e0ec453687fd050e13b42d286ab01160c9c0ad89190fde092c5c380e308a60dcc0188402804305140018021034a1bea010c0210da200ce3738a8f0ebd0086371800b951e1cc2001c0030016003c010800700660afc02983470bb9014e001800b00420d3401982bf00b900ce14e83b500a90086005800f000601a415f82bb032200840628a0d00a50086001800b00ea0de4159806d02da01ac11a805b00f2027c03a800302da01ac0058379056601b411a805b00e2003c089809500d20afc05386e10e2a10f4019802106161c1a019c2370e1e1a2c438847f098a29140788033016a0c8c0308706814f002c001806905760afc61a8190813f10c423e84dc80eb000c005807500d10256005800300d2094c03ac2bb057e1112034c0030016003c02a806905221f6a02ac05505b501a6001826104a6111202ec00f0bba001a029c6e1146e1c52009c5d7160e1672005c00300160d74398800b00060174009834703da01aa009c05d0016000c034800704d6014c1a48629063a08ec09f82d70166132c26685950a460a7c27383270d8a004c1e6840102d1004e27383270e8216ec200801280d30174005800300a601a4170816d028614bc05988dd133e13a42dc85bb0b6e11cc0ce81af0e6e1a4c36381590e8101a602e800b00060c7412287d105660b5c2a28b3880a7014c1d9405d8016000c1da816f00d214e402e800707b6267426c405d8006094c130805c80d3000c1da816f00160a6c3e8825304c202cc10e89a900ba001c0d983db075a165403486c50e521c6c390833d0022022438f868f03ae1cb40bd86030c620e7a034c7d112fe0e94024405d95de237202ac319062e059c32740138b9e1e82005c0030026) (ReplayFast.packedGroup 6 0x340908195091e1cc431587b2804309ac34286b906a206da00fc00107da03540da800107da03543a6801f004201843734021803e075c009c09d108a0cc4009401f800e00041f680d508ca012c00f8bd10dce005c11581a9157a0284146401f80020fb406a85a90e9a1a5c1a8874f08ca001c39e85c1003e042400b8abd0242003424781950ea21c7200fc00107da035434b83510e9e075c283803d0d6600042e083ed01aa16a434b83510e9e119453f8a8b05020c9c03583b9160a1452004c77f062e079409982eb00a205ca003c0010012001c38a800f0711001e0018007001218141b24007800600240008025031205b40d68007003e1f141c5872f00421e0450d87a7086211f44b6846d09ae0b9c0e78b5080430c7c15d87e30321007e060816d001e1bec203878314361ea4218876c800f05d40034009800221cc004401b861a011c00f801580021704329860b00c6169c11283eb01061ef407d870a801b00042328a7f035208ac3ef4009802a000401287030e2a1c5c35987050d1616a400486c302aa20dc37f800d0dc215ec0d18061157a2b2c291853b030613b4329818b0c4e00bc47c86a101ae01f40c88a5f0179003600080250e061c5c35985a902aa20dc382868b0f8606442e0800d06a2011c186801b003f154404d401b8ca6182c03185a70c3e020c04380d2801b0004012870304d61c1c006850703262e840f8401382aa119404e8618801b000401287030e2e1c1427482af0026003429d85268013005400080250e061c5438b86b30e0a1a2c37f80e1045a1b8415d81a313fa2af40c884ed0a7600241a58351061a02ec3868b510e1d00262d48a8100b2019c22c846503161ef40048ad0802b148400081ad002a006c00f87e306c5006e302804a802b008400081ad0b52200c14387e309da0abc27485a30b4a09d413b8191064214ec0188c5b003600540b286a88037029400d809280630d8c3984021800200940d685a90e9a1a5c010804716fa09fc14383b7055e168c13a80a50ca6006e301848b08b2080a00bc53b0f11004e13580010d66003c2748a19055e148c29d870708ca141c2cc85910772151425e8aa50831000e43980018d6600040018013002e006c019852115561ae436e877100621d240be87308063055456589fd0a5a14ec0d184ed032a00c400582530532087c05a83750bfd00d629886b90dba1dc40aa803509d20efc0088193033a011c46f8b2107820f142bb857d04421d242a3820901fa1ef409682a28067000c000801b0a421bec398852104a62e8a00dc01700021f6c29189fd0002005c3428122802f004c001801700362d5400fc6050db9005e2d580130002000c00b81d7003e1a2c38286c3146e1c542bd85230a7614b40aa8acb0dfe01b42a2822f09ea06ec018870d05fa107a018c465013a08ac2aa401f802615fc00f8038802f000400980170dc216ac018825300da15140b0403180261bfc00bc6050355004e0008013002e068c51b87fb00f21f1200bc0130006010c00080e10026011400140138002004c00182bf002e017440e8000802f01cc18b81630631004e00080030026005c5a0801b8a421c5a00bc0170346006c3fd87168037005c16f873100d21f1200bc0650061004e00980010006005c2b98531168203fc38383bf146e13a437081930afa09140f881f7037200dc59d83b500361c3a00bc001002e00cc38a80410dfd00ce0d18001002602ec0018033007201b402085450f021e9c02b8b510f6100e600089fd1072051a00bc001002e1b8407086fe802f00041c5806f00060004009838b002e0d54070872705fa25e42918c1d184d005e01c86ea802701c429889fd0006005c00980438a421bea009c043002e042400180710ae60004009805d059e0b42038c0430002000c03881a300ea01e429087c480f30104005407593f21f6a039c29b04ce0ed2021c0170086000c000807100e601d4020871480eb068c019807480d301a411682a5058901d61a5806d00ea1ad41d84075847601a2039c34b0dfe068c00180330d1e0ec2038c001002e0e2c037c6e300830104034c2530fd601ec4b5805a808714c45a0857a802f000400180170086019607080458a421cc2021c6850001006e00082db05c21514139838f0fa206e42924017800203840eb80170bba0e2a00bc001007a0384135850703aa223c11d872d0b2100060018017008a0004359874f077e14c43a68697168213a40c9819d008e139c49683c50aee15f411081450a8e083c00d86c902aa0f0441387bd011a03dc088401b964a1c0a000c003002e0114000807100ea1c0c00d80430a421d7a021c0070452140c1c3806502821efc037859118620f7403989f100a219c422583c28037005c00180450e9e14843af801b0a4601c43648c050085006e00b80450e9e01c403a8703000614843af80010d9230140a280690e7a004400d8757087625b404489f10baa22e4287875703d61a5c27484e7033a209c40c84890c25006e03a870300d20af427383270e3a037400284e310b222e408185d50802006c4f840758c0a1b22038c003002e14843af80010006005c038814500d2047c160871d1456081c09d820480e3005c022874f0d2e0d440014045802e0004001804500561aca02ac46509ce0c9c14187571312245c381808b0f2d00ae1a5874d0d2e)) (q (ReplayFast.packedGroup 6 0x12006c00b000e00343c1803b0e610036003800b00120afc30086428017002400080250e9e1c740058001004a1b9c0018573001a1a7c0e58a3d0c120b2412082e8801b001c00080250dce1d7c00185a90a6215342748417140207cc39e400b800e0004012871d0dce1d7c0018bd103c21cf40a28841001a07140f940098012001c00080250006002c3af86fb0f061cc411e80e10069002e003811d000e000401280030b5214c43a686970e9e1b9c005804b078a110439e815501f2003c53e88370745002e29881e1028a00ac02a40078006001c005801300221b840d18a0b06a500460008025000e002c38187170026000c008870d08fa1bfc07080150e1e2cb42da4015815e0e5a009c0030a62065c0004011800614c44964007800e002651b8002800f0004012800b0e061c1c38b800900061b84008870d06b21c0437f82330d3e000400185310a9a13a42bc80070aed004600586e10002009438187070e2e1c1400480030b5214c437f87c301c21c041b2809d001e08cc54684e7065e194c3258633002218ec0e583410e1e2fb414a40118006000429884e9145a2ea40ce8226801b1b9c28281cb07da00042d48515086a00f41ca81f506762fb43a24009800628dc001800d0012000c00085a90a62002c34587050dc21c5c37f87c301c21c043618a8114fa0f143068633002206740d781bf175218ec156870f0fea16c2008c9050005003e001815d000100365a0870680172d040014009800200941a18002800f139c0d782590709001615f85ea8007000c0048007000200940c4800501be1b5c3e24005800200240128189000e003c00580cb001a030437d81a3002205a400281870f0600bc0f181b90e62023c158819b147900160038009000200940c4801102d2003c00686fb0346002c06080050f06142427484ed0d5e148c19382450b220e9c2a280570f6500160038009000200940c4801102d2003400780c110fa235c39882e3031e0012008c009001e003437d81a3143a0044004800f001a1bec00081a3004a062406083d5039a140442787b3090e2b1c2748731016a148c047809705310046004800f001a1bec00580010b522af40d481a30ee21ae40128189000e13a4398853b02fa1d242e08195042a2a2c3ef400d800e002400080250312071c004800f000200940c48007001a05a4008800b019602ec3988013002a059c46b80c910ad00560038009011e09ac0078001063a1edc17282e307b603ac00a82e709b200fc23d83fd012e012402f828e802b00041c0879904be04d2009c00f08460d5c2c484a102de1a8c01384e315ad0046004800f00020f541d682f5022e10bc3cc851910fa135419a8167074e0b9a006c009000200940c4800704d6002c04e800f00ee1d243b886b90e6200343c180110026162448087b280270cac0288349058e139c276853b0a5a067410680fd05450036135809d0a0e05ac1a4831d10ae214c0a180b500460342005c009000200940c4800706ca05b40058169086202b401380f30976030420383370261002e0008009001e00940c4836502ea0304203878306561f5c37d40098006001c00480df07da0e2c00080250f8a1d7400586db02aa004c397881b01161adc06980b50d61002e0048001004a1d743e28007103a037a004c003001a001c0058009002a05a400b86b30027068c0aa80010b52006441b8acb09da0c8400940178df620ec23c80171076120453a40178a7a1f6a00ac009001605540008025001a1d3434b87230dce2b2c0148abd106e1c7400980150e9e1abc023821f048e279c1638a170bdd00560008155106e2b2c0a2834b018e1d5c0ef8469031613b2009cabd13fa13b429d865303162abc47c81bb16b100260058007001a004c3598155000216a400c883700121dc4398804d0e922a0400a801b0f0500561358328801300040aa85a9106e006413580cb057e061400b8009051605f407a883d03260b1c33b866515020abc51780470029002613582bf0011005e283826b057e005c3bf831707b204cc0b940138016001c0068001004a1d7c38e84410e7a004c0e58bf30f7e19441c940138d2e1d340aa80010b522a0441b801300361d3a009c0010b821a5c0a281550696141c0098757091e2a4426082dd0a8a0ee42c7852301121852009c42508aa1104144848d1081002e003800d00260074010801f00161aca010c6d3019a1b72005c007001a002c010891d0f51008613e84948017001c0d1800d000216a415c82bf0d721dc43d4800b0e9202b42e081c10f66123c18680b709d21e0c2a8853b08661bb4090401f8de20214360401d8026001c0068001004a051434b875f00961c8c37380ad003a1c7414681c10e7a1d5c2e0848f145e0b1c16a82d305320a5c05a80bf03a22af42d8805b06ce153a00ec007015a1a5c3a680010b521c7414681c10e7a1d5c2e0848f061a02dc27485510a4614ec44181208027001c00986850059004e0008025000e075c00681510ebe012c029874f00261c74377801c8027000438e830d0a290036006846503f20184009401784d620d42cc83170a32090412f400d800613cc00f800700420034359822d04c60a3423280010b5208ac00c80170e3e022c4228a6306621b8c38d8195009d003623280010b52001c15c82bf02121d2435c87710b820d443c18017157a) (ReplayFast.packedGroup 1 0x8873000a1acc00180010a620fea002c003146e0024003800b001a1bac37d86e30dae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2221899 : (runProg 6 (evenMask 217) (s2221899,get4 s2221899 0) p2221899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h27 h28 h30 h44 h50 h52 h58 h60 h64 h66 h73 h92 h113 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2221899 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u22 Z1032 22),(R (R Z2164 u105 105) u122 122),Z3318⟩,⟨(R u1 Z395 1),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2372,Z3868⟩,⟨Z641,Z1606,Z2679,Z4018⟩,⟨(R u1 Z823 1),(R u101 Z1901 101),Z2888,Z4110⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1139 7),(R (R Z2222 u105 105) u123 123),Z3386⟩,⟨Z455,Z1447,Z2409,Z3918⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1666 1) 37),(R u101 Z2742 101),(R Z4038 u27 27)⟩,⟨(R u22 Z875 22),(R u101 Z1939 101),(R u57 Z2924 57),Z4132⟩⟩,⟨⟨(R Z190 u66 66),(R u71 Z1175 71),(R u37 Z2278 37),Z3632⟩,⟨Z526,(R (R Z1547 u78 78) u86 86),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3940⟩,⟨(R u71 Z751 71),Z1788,(R (R Z2802 u86 86) u114 114),Z4057⟩,⟨(R Z941 u27 27),Z2029,(R u57 Z3118 57),Z4160⟩⟩,⟨⟨(R u7 Z337 7),Z1207,Z2340,Z3696⟩,⟨Z577,Z1583,(R u121 (R u113 Z2529 113) 121),Z3981⟩,⟨Z778,Z1851,Z2837,Z4078⟩,⟨(R (R Z993 u52 52) u148 148),(R u57 Z2067 57),Z3211,(R (R Z993 u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u22 Z1077 22),(R (R Z2168 u105 105) u122 122),Z3323⟩,⟨(R Z410 u137 137),Z1331,Z2383,Z3900⟩,⟨(R u14 Z654 14),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2694 u114 114) u124 124),Z4023⟩,⟨(R u65 Z843 65),(R u37 Z1908 37),Z2897,Z4115⟩⟩,⟨⟨Z158,(R u7 Z1148 7),Z2254,Z3425⟩,⟨(R u14 Z459 14),(R (R Z1471 u30 30) u157 157),Z2415,Z3923⟩,⟨(R u7 Z722 7),(R u50 Z1724 50),(R u22 Z2757 22),(R Z4042 u27 27)⟩,⟨(R u50 Z880 50),(R u37 (R u7 Z1962 7) 37),(R u60 (R u57 Z3000 57) 60),Z4138⟩⟩,⟨⟨(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86),(R u22 Z1184 22),(R Z2299 u173 173),Z3644⟩,⟨(R Z541 u73 73),Z1555,Z2465,Z3945⟩,⟨(R u14 Z762 14),(R Z1817 u97 97),Z2808,Z4063⟩,⟨Z948,Z2034,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4167⟩⟩,⟨⟨(R u7 Z342 7),Z1225,(R u14 Z2344 14),Z3753⟩,⟨(R Z593 u92 92),Z1588,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3985⟩,⟨Z801,Z1866,Z2847,Z4087⟩,⟨Z1000,(R u57 Z2080 57),(R (R Z3232 u64 64) u191 191),Z1000⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u22 Z1089 22),(R (R Z2193 u44 44) u171 171),Z3328⟩,⟨Z444,(R (R Z1339 u89 89) u122 122),Z2389,(R Z3906 u27 27)⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1634,(R u37 Z2703 37),Z4027⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 Z1913 37),(R Z2907 u128 128),Z4119⟩⟩,⟨⟨Z162,(R u71 Z1161 71),Z2262,Z3500⟩,⟨(R (R (R Z488 u66 66) u73 73) u78 78),(R (R Z1495 u89 89) u125 125),Z2430,Z3929⟩,⟨(R u71 Z736 71),(R u50 Z1732 50),(R u50 (R u22 Z2766 22) 50),(R Z4048 u27 27)⟩,⟨(R u50 Z884 50),(R u101 (R u71 Z1988 71) 101),(R u57 Z3011 57),Z4143⟩⟩,⟨⟨(R u71 Z321 71),(R u22 Z1194 22),(R (R Z2325 u105 105) u125 125),Z3663⟩,⟨(R (R Z568 u44 44) u140 140),Z1563,Z2476,Z3950⟩,⟨(R u14 Z769 14),Z1825,Z2817,Z4068⟩,⟨Z961,Z2049,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z961⟩⟩,⟨⟨(R u71 Z366 71),(R Z1231 u86 86),(R u14 Z2348 14),Z3818⟩,⟨(R Z597 u92 92),Z1592,Z2594,Z3990⟩,⟨(R Z805 u78 78),Z1870,Z2858,Z4099⟩,⟨(R Z1018 u92 92),Z2135,(R (R Z3236 u64 64) u191 191),(R Z1018 u92 92)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R u22 Z1100 22) u30 30) u150 150),(R (R Z2217 u105 105) u123 123),Z3359⟩,⟨(R u14 Z451 14),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2401,Z3910⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),(R (R Z1655 u92 92) u128 128),(R u101 Z2729 101),Z4033⟩,⟨(R u50 Z868 50),(R u101 Z1934 101),(R Z2911 u128 128),Z4128⟩⟩,⟨⟨Z185,(R u71 Z1169 71),(R Z2273 u124 124),Z3550⟩,⟨Z500,Z1527,Z2439,Z3935⟩,⟨(R u71 Z745 71),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u50 (R u22 Z2771 22) 50),Z4053⟩,⟨Z917,Z2011,(R u57 Z3111 57),Z4149⟩⟩,⟨⟨(R u71 Z332 71),(R u22 Z1198 22),(R u14 Z2333 14),Z3689⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1579 u27 27),(R Z2485 u128 128),Z3955⟩,⟨(R u14 Z773 14),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2830,Z4072⟩,⟨Z971,Z2056,(R (R (R Z3207 u122 122) u125 125) u128 128),Z971⟩⟩,⟨⟨(R u71 Z370 71),(R u57 Z1253 57),Z2361,Z3824⟩,⟨(R u14 Z602 14),Z1598,(R (R Z2619 u52 52) u179 179),Z3995⟩,⟨(R Z810 u78 78),(R u101 Z1891 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4105⟩,⟨Z1023,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3260 u123 123) u125 125) u128 128),Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1060,(R Z2165 u105 105),Z3319⟩,⟨(R u1 Z396 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2377 u78 78),Z3895⟩,⟨(R (R (R Z646 u69 69) u73 73) u78 78),Z1614,Z2680,Z4019⟩,⟨(R u1 Z825 1),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2889,Z4112⟩⟩,⟨⟨Z141,(R u7 Z1143 7),Z2250,Z3388⟩,⟨Z456,(R (R Z1468 u30 30) u157 157),Z2411,Z3920⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1672 1) 37),Z2753,(R Z4039 u27 27)⟩,⟨(R u50 (R u22 Z877 22) 50),(R u101 Z1940 101),(R u57 Z2925 57),Z4133⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z1177,(R u37 Z2281 37),Z3633⟩,⟨Z529,(R (R Z1550 u78 78) u86 86),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3942⟩,⟨Z758,Z1799,(R (R Z2804 u86 86) u114 114),Z4058⟩,⟨(R Z942 u27 27),Z2030,(R u57 Z3123 57),Z4161⟩⟩,⟨⟨(R u7 Z339 7),Z1213,Z2341,Z3701⟩,⟨Z581,Z1584,(R u121 (R u113 Z2532 113) 121),(R Z3982 u27 27)⟩,⟨Z790,Z1852,Z2839,Z4079⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u57 Z2070 57),Z3225,(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u22 Z1082 22),(R Z2169 u122 122),Z3324⟩,⟨Z440,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2385,Z3903⟩,⟨(R u14 Z656 14),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z2695 u114 114) u124 124),Z4024⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1910 37),Z2898,Z4116⟩⟩,⟨⟨Z159,(R u7 Z1149 7),Z2256,Z3427⟩,⟨Z460,(R (R Z1472 u30 30) u157 157),Z2418,Z3924⟩,⟨(R u7 Z723 7),(R u50 Z1726 50),(R u50 Z2758 50),(R Z4043 u27 27)⟩,⟨(R u22 Z881 22),(R u37 (R u7 Z1971 7) 37),(R u60 (R u57 Z3001 57) 60),Z4139⟩⟩,⟨⟨(R u7 Z304 7),Z1187,(R u101 Z2304 101),Z3645⟩,⟨Z546,Z1556,Z2468,Z3946⟩,⟨Z764,Z1818,Z2810,Z4064⟩,⟨Z952,Z2035,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z952⟩⟩,⟨⟨(R u7 Z343 7),Z1226,(R u14 Z2345 14),Z3754⟩,⟨Z594,Z1589,(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3987⟩,⟨Z802,Z1867,Z2850,Z4089⟩,⟨Z1002,Z2086,(R (R Z3233 u64 64) u191 191),Z1002⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u22 Z1092 22),(R (R Z2194 u44 44) u171 171),Z3351⟩,⟨(R u14 Z446 14),Z1384,Z2392,Z3907⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1635,(R u37 Z2714 37),Z4029⟩,⟨Z864,(R Z1931 u166 166),Z2908,Z4122⟩⟩,⟨⟨Z163,(R u71 Z1163 71),Z2264,Z3501⟩,⟨(R (R (R Z491 u66 66) u73 73) u78 78),(R (R Z1496 u89 89) u125 125),Z2432,Z3930⟩,⟨(R u71 Z739 71),Z1734,Z2767,(R Z4049 u27 27)⟩,⟨Z892,(R u101 (R u71 Z1997 71) 101),(R u57 Z3013 57),Z4145⟩⟩,⟨⟨(R u71 Z327 71),(R u22 Z1195 22),Z2329,Z3665⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1568,Z2479,Z3951⟩,⟨(R u14 Z770 14),Z1831,Z2821,Z4069⟩,⟨Z966,Z2051,Z3204,Z966⟩⟩,⟨⟨(R u71 Z367 71),(R u57 Z1242 57),(R u14 Z2349 14),Z3820⟩,⟨(R Z598 u92 92),Z1594,(R (R (R Z2615 u49 49) u52 52) u179 179),Z3991⟩,⟨(R Z806 u78 78),(R u37 Z1885 37),Z2859,Z4101⟩,⟨(R Z1020 u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3257,(R Z1020 u92 92)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R u22 Z1102 22) u30 30) u150 150),(R Z2218 u105 105),Z3382⟩,⟨(R u14 Z452 14),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2404,Z3913⟩,⟨Z705,(R Z1656 u128 128),(R u113 (R u101 Z2732 101) 113),(R Z4034 u27 27)⟩,⟨(R u22 Z869 22),(R u101 Z1936 101),(R u57 Z2919 57),Z4129⟩⟩,⟨⟨Z186,(R u71 Z1171 71),(R Z2274 u124 124),Z3609⟩,⟨(R Z514 u27 27),Z1530,Z2444,Z3936⟩,⟨(R u71 Z746 71),Z1765,(R u50 (R u22 Z2772 22) 50),Z4054⟩,⟨Z921,Z2022,(R u57 Z3112 57),Z4151⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1199,Z2335,Z3690⟩,⟨Z573,Z1580,(R Z2486 u128 128),Z3956⟩,⟨(R u14 Z774 14),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2833,Z4074⟩,⟨Z976,Z2057,(R (R Z3208 u125 125) u128 128),Z976⟩⟩,⟨⟨Z386,(R u57 Z1254 57),Z2366,Z3825⟩,⟨(R u14 Z605 14),Z1600,(R u113 Z2632 113),Z3997⟩,⟨Z811,(R u101 Z1892 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4106⟩,⟨(R u22 Z1025 22),Z2154,(R (R Z3262 u123 123) u128 128),(R u22 Z1025 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1067,(R (R Z2166 u105 105) u122 122),Z3321⟩,⟨(R u1 Z398 1),(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z2380 u78 78),Z3896⟩,⟨(R (R (R Z647 u69 69) u73 73) u78 78),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2683,Z4020⟩,⟨(R (R Z833 u49 49) u145 145),(R u37 Z1906 37),Z2892,Z4113⟩⟩,⟨⟨Z155,(R u7 Z1145 7),Z2251,Z3390⟩,⟨(R u14 Z457 14),(R (R Z1469 u30 30) u157 157),Z2412,Z3921⟩,⟨(R u7 Z719 7),(R u37 (R u1 Z1677 1) 37),(R u50 Z2754 50),(R Z4040 u27 27)⟩,⟨Z878,(R u101 Z1941 101),(R u57 Z2928 57),Z4135⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),Z1182,(R u37 Z2284 37),Z3635⟩,⟨Z538,(R (R Z1551 u78 78) u86 86),Z2462,(R Z3943 u27 27)⟩,⟨(R u14 Z759 14),(R Z1813 u97 97),Z2806,Z4060⟩,⟨Z945,Z2031,(R u57 Z3124 57),Z4163⟩⟩,⟨⟨(R u7 Z340 7),Z1215,(R u14 Z2342 14),Z3703⟩,⟨Z583,Z1585,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3983⟩,⟨Z791,Z1861,Z2841,Z4082⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u57 Z2074 57),Z3226,(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u22 Z1083 22),Z2170,Z3325⟩,⟨(R u14 Z441 14),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2386,Z3904⟩,⟨(R u14 Z663 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2697 u114 114) u124 124),Z4025⟩,⟨(R u65 Z849 65),(R u37 Z1911 37),Z2901,Z4117⟩⟩,⟨⟨Z160,(R Z1151 u151 151),Z2258,Z3443⟩,⟨Z482,(R Z1473 u157 157),Z2420,Z3925⟩,⟨(R u7 Z725 7),(R u50 Z1728 50),(R u50 (R u22 Z2760 22) 50),(R Z4045 u27 27)⟩,⟨(R u50 (R u22 Z882 22) 50),(R u37 (R u7 Z1973 7) 37),(R u60 (R u57 Z3002 57) 60),Z4140⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1191,(R u101 Z2311 101),Z3651⟩,⟨Z547,Z1557,Z2470,Z3948⟩,⟨Z765,Z1819,Z2811,Z4065⟩,⟨Z954,Z2036,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z954⟩⟩,⟨⟨(R u7 Z344 7),Z1227,Z2346,Z3756⟩,⟨(R Z595 u92 92),Z1590,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3988⟩,⟨Z803,Z1868,Z2855,Z4093⟩,⟨Z1012,Z2117,(R (R Z3234 u64 64) u191 191),Z1012⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R u22 Z1097 22) u30 30) u150 150),(R (R Z2195 u44 44) u171 171),Z3352⟩,⟨(R u14 Z447 14),(R (R Z1388 u89 89) u92 92),Z2394,Z3908⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1646,(R u37 Z2716 37),Z4030⟩,⟨(R u22 Z865 22),(R u101 Z1932 101),(R Z2909 u128 128),Z4123⟩⟩,⟨⟨Z164,(R u71 Z1165 71),Z2267,Z3505⟩,⟨Z493,(R (R Z1498 u89 89) u125 125),Z2434,Z3931⟩,⟨(R u71 Z740 71),Z1749,(R u22 Z2768 22),Z4050⟩,⟨(R (R (R Z913 u66 66) u86 86) u114 114),(R u101 (R u71 Z1999 71) 101),(R u57 Z3106 57),Z4146⟩⟩,⟨⟨(R u71 Z330 71),(R u22 Z1196 22),Z2330,Z3666⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1569,(R Z2482 u128 128),Z3952⟩,⟨(R u14 Z771 14),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2824,Z4070⟩,⟨Z969,Z2054,(R (R (R Z3205 u122 122) u125 125) u128 128),Z969⟩⟩,⟨⟨(R u71 Z368 71),(R u57 Z1244 57),Z2356,Z3821⟩,⟨Z599,Z1595,(R (R (R Z2616 u49 49) u52 52) u179 179),Z3992⟩,⟨(R Z807 u78 78),(R u37 (R Z1888 u5 5) 37),Z2862,Z4103⟩,⟨(R Z1021 u92 92),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1132 7),(R (R Z2219 u105 105) u123 123),Z3384⟩,⟨(R u14 Z453 14),(R (R Z1392 u92 92) u123 123),Z2406,Z3915⟩,⟨(R u7 Z710 7),(R (R Z1657 u92 92) u128 128),(R u101 Z2736 101),(R Z4035 u27 27)⟩,⟨(R u50 (R u22 Z871 22) 50),(R u101 Z1937 101),(R u57 Z2921 57),Z4130⟩⟩,⟨⟨Z187,(R u71 Z1172 71),(R Z2275 u124 124),Z3610⟩,⟨(R Z519 u27 27),Z1533,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3937⟩,⟨(R u71 Z748 71),Z1773,Z2781,Z4055⟩,⟨Z924,Z2025,(R u57 Z3116 57),Z4152⟩⟩,⟨⟨Z334,Z1200,(R u14 Z2336 14),Z3691⟩,⟨Z574,Z1581,(R Z2487 u128 128),Z3958⟩,⟨Z775,Z1845,Z2834,Z4075⟩,⟨Z982,Z2059,(R (R Z3209 u122 122) u125 125),Z982⟩⟩,⟨⟨(R u1 Z389 1),Z1288,Z2367,Z3854⟩,⟨(R u14 Z609 14),Z1603,Z2639,Z3998⟩,⟨(R u1 Z814 1),(R u101 Z1895 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4107⟩,⟨(R u22 Z1028 22),Z2156,(R (R Z3263 u123 123) u125 125),(R u22 Z1028 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z1072 u69 69) u86 86),(R (R Z2167 u105 105) u122 122),Z3322⟩,⟨(R u1 Z402 1),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2382,Z3899⟩,⟨(R u14 Z653 14),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2692,Z4022⟩,⟨(R u65 Z840 65),(R u37 Z1907 37),Z2895,Z4114⟩⟩,⟨⟨Z156,(R u7 Z1146 7),Z2253,Z3424⟩,⟨(R u14 Z458 14),(R (R Z1470 u30 30) u157 157),Z2414,Z3922⟩,⟨(R u7 Z720 7),Z1712,Z2755,(R Z4041 u27 27)⟩,⟨(R u50 Z879 50),Z1958,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185),Z4136⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R u22 Z1183 22),(R u37 Z2291 37),Z3641⟩,⟨(R Z540 u73 73),Z1553,Z2463,Z3944⟩,⟨(R u14 Z761 14),(R Z1814 u97 97),Z2807,Z4061⟩,⟨Z947,Z2033,Z3158,Z4164⟩⟩,⟨⟨(R u7 Z341 7),Z1217,Z2343,Z3752⟩,⟨Z585,Z1586,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3984⟩,⟨Z794,Z1865,Z2843,Z4085⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u57 Z2076 57),Z3231,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u22 Z1088 22),(R (R Z2191 u44 44) u171 171),Z3327⟩,⟨Z443,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2388,(R Z3905 u27 27)⟩,⟨(R u14 Z665 14),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2700,Z4026⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1912 37),(R Z2906 u128 128),Z4118⟩⟩,⟨⟨Z161,(R u71 Z1158 71),Z2260,Z3445⟩,⟨(R (R (R Z487 u66 66) u73 73) u78 78),Z1476,Z2427,Z3926⟩,⟨(R u71 Z733 71),(R u50 Z1729 50),(R u50 Z2764 50),(R Z4046 u27 27)⟩,⟨(R u50 (R u22 Z883 22) 50),(R u37 (R u7 Z1974 7) 37),(R u57 Z3010 57),Z4142⟩⟩,⟨⟨(R u71 Z320 71),(R u22 Z1193 22),(R u101 Z2317 101),Z3661⟩,⟨Z548,Z1562,Z2472,Z3949⟩,⟨Z768,Z1822,Z2815,Z4067⟩,⟨Z958,Z2048,(R (R (R Z3183 u30 30) u58 58) u190 190),Z958⟩⟩,⟨⟨(R u71 Z365 71),Z1228,(R u14 Z2347 14),Z3757⟩,⟨(R Z596 u92 92),Z1591,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3989⟩,⟨Z804,Z1869,Z2856,Z4095⟩,⟨(R Z1017 u92 92),Z2126,(R (R Z3235 u64 64) u191 191),(R Z1017 u92 92)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R u22 Z1098 22) u30 30) u150 150),Z2203,Z3353⟩,⟨Z450,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2395,Z3909⟩,⟨(R (R (R u14 Z677 14) u30 30) u142 142),(R (R Z1654 u92 92) u128 128),(R (R Z2722 u49 49) u181 181),Z4032⟩,⟨Z866,(R u101 Z1933 101),(R Z2910 u128 128),Z4125⟩⟩,⟨⟨Z184,(R u71 Z1167 71),(R Z2270 u124 124),Z3506⟩,⟨Z497,(R (R Z1499 u89 89) u125 125),Z2435,Z3932⟩,⟨(R u71 Z742 71),(R (R (R Z1761 u66 66) u97 97) u114 114),(R u50 Z2770 50),Z4051⟩,⟨(R (R (R Z915 u66 66) u86 86) u114 114),(R u101 (R u71 Z2000 71) 101),(R u57 Z3110 57),Z4148⟩⟩,⟨⟨(R u71 Z331 71),(R u22 Z1197 22),Z2332,Z3670⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1574 u27 27),(R Z2484 u128 128),Z3953⟩,⟨(R u14 Z772 14),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2829,Z4071⟩,⟨Z970,Z2055,(R (R (R Z3206 u122 122) u125 125) u128 128),Z970⟩⟩,⟨⟨(R u71 Z369 71),(R u57 Z1245 57),Z2358,Z3823⟩,⟨(R u14 Z600 14),Z1597,(R (R (R Z2618 u49 49) u52 52) u179 179),Z3994⟩,⟨(R Z808 u78 78),(R u101 Z1889 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4104⟩,⟨(R Z1022 u92 92),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z1022 u92 92)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1137 7),(R (R Z2220 u105 105) u123 123),Z3385⟩,⟨Z454,(R (R Z1393 u89 89) u123 123),Z2408,Z3916⟩,⟨(R u7 Z713 7),(R (R Z1658 u92 92) u128 128),(R u113 (R u101 Z2738 101) 113),(R Z4036 u27 27)⟩,⟨(R u50 Z873 50),(R u101 Z1938 101),(R u57 Z2922 57),Z4131⟩⟩,⟨⟨(R Z189 u66 66),(R u71 Z1174 71),Z2276,Z3613⟩,⟨Z525,Z1539,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3938⟩,⟨(R u71 Z749 71),Z1787,Z2793,Z4056⟩,⟨(R Z938 u27 27),Z2028,(R u57 Z3117 57),Z4158⟩⟩,⟨⟨(R u7 Z335 7),Z1202,(R u14 Z2339 14),Z3692⟩,⟨Z576,Z1582,(R u121 (R u113 Z2525 113) 121),Z3959⟩,⟨Z777,Z1848,Z2836,Z4077⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2060,(R (R Z3210 u122 122) u128 128),(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2369,Z3866⟩,⟨(R Z625 u5 5),Z1605,(R Z2645 u123 123),(R Z4017 u27 27)⟩,⟨(R u1 Z817 1),(R u101 Z1896 101),Z2886,Z4109⟩,⟨(R u22 Z1030 22),Z2161,Z3317,(R u22 Z1030 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2221899 ok2221899)
