import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1954953 : Store4 := (node (node (node (node (node (lf 286739) (lf 680003) (lf 7852564565) (lf 10201194520)) (node (lf 46731190542357) (lf 5839167571) (lf 3416479) (lf 647222)) (node (lf 4362346521) (lf 1826911) (lf 3227973) (lf 15301640271)) (node (lf 11216124826914795094032) (lf 7449976939) (lf 3473779) (lf 11216124826914795094032))) (node (node (lf 73735) (lf 56630687899719) (lf 8389615675) (lf 10469572636)) (node (lf 18143619768329) (lf 14765719765) (lf 3195157) (lf 16107044922)) (node (lf 1876141) (lf 1585318752055590944) (lf 3375445) (lf 138552693194836)) (node (lf 35737953558569) (lf 132507057627309) (lf 3441023) (lf 35737953558569))) (node (node (lf 1155085) (lf 876611) (lf 69827243663455) (lf 11274879016)) (node (lf 50031738724379) (lf 119311441764505) (lf 3375401) (lf 589891)) (node (lf 10920940892388331929608) (lf 129757943210180) (lf 3408225) (lf 139653412798566)) (node (lf 35738356211743) (lf 110620845065368920025317422) (lf 12886007872) (lf 35738356211743))) (node (node (lf 1433759) (lf 15906611405) (lf 141304358969585) (lf 1409096)) (node (lf 12819112095) (lf 8389369933) (lf 3391803) (lf 16912449603)) (node (lf 7449468967) (lf 62129454243913) (lf 3539303) (lf 7449468967)) (node (lf 35738222010401) (lf 9445818464107210014928) (lf 16107044871) (lf 35738222010401)))) (node (node (node (lf 1106053) (lf 1613893) (lf 7986798679) (lf 126454038577176)) (node (lf 30238247673875) (lf 51132995625029) (lf 3547567) (lf 15301640246)) (node (lf 106113677893785) (lf 6376054815) (lf 3375433) (lf 16107823216)) (node (lf 106114751766673) (lf 1941613) (lf 3187075) (lf 106114751766673))) (node (node (lf 1122439) (lf 963883583311200390) (lf 2072701) (lf 117658213859356)) (node (lf 10330320810210796666888) (lf 1761367) (lf 3277079) (lf 12885450816)) (node (lf 30239321546787) (lf 6913040483) (lf 3490133) (lf 131955757547606)) (node (lf 11585104751533025091626) (lf 139104127393965) (lf 10200743943) (lf 11585104751533025091626))) (node (node (lf 139271) (lf 1925325) (lf 14093884496544902398014) (lf 117659019165736)) (node (lf 85837127663781805736280084) (lf 136354006204568) (lf 3522857) (lf 14227767363)) (node (lf 1044931881915957384) (lf 108203214782563847118798886) (lf 3514795) (lf 16913465468)) (node (lf 34638576148527) (lf 9372026984762365821102) (lf 589831) (lf 34638576148527))) (node (node (lf 3288473609) (lf 909391) (lf 141304224686273) (lf 14362706006)) (node (lf 14966579351) (lf 139103053766869) (lf 3195197) (lf 1695816)) (node (lf 16040468655) (lf 62129454227497) (lf 3285391) (lf 16040468655)) (node (lf 11806208975238779568160) (lf 1007733) (lf 16912449543) (lf 11806208975238779568160)))) (node (node (node (lf 4630585349) (lf 46734143692805) (lf 140754200363224) (lf 139648178307096)) (node (lf 47832447000599) (lf 64327672045589) (lf 3326217) (lf 16912449590)) (node (lf 2886000675) (lf 105785658223678075989245982) (lf 3490121) (lf 16913129596)) (node (lf 8855301943827497320592) (lf 139104396091627) (lf 3416479) (lf 8855301943827497320592))) (node (node (lf 22541666164741) (lf 44535120437257) (lf 14020088513050138345532) (lf 16644276252)) (node (lf 87971199107208) (lf 12618104422856248573974) (lf 3473689) (lf 116561118134336)) (node (lf 56628540137507) (lf 7181459491) (lf 3424599) (lf 126459138850916)) (node (lf 68723839311931) (lf 1957999) (lf 11274616839) (lf 68723839311931))) (node (node (lf 647199) (lf 1053962173398220994) (lf 140754603065566) (lf 16644374568)) (node (lf 120957017759884) (lf 122060556427418) (lf 3309873) (lf 15301640259)) (node (lf 15704899755) (lf 130857454854310) (lf 3424613) (lf 15704899755)) (node (lf 69823216672815) (lf 62129722499121) (lf 14227767303) (lf 69823216672815))) (node (node (lf 82209907429036952849055752) (lf 1712209) (lf 3195139) (lf 2031788)) (node (lf 4362346527) (lf 121510330736797) (lf 3350935) (lf 15435874376)) (node (lf 1450033) (lf 132506789404901) (lf 3441009) (lf 1450033)) (node (lf 140750441922736) (lf 974947) (lf 92369177608216) (lf 140750441922736)))) (node (node (node (lf 13221568645) (lf 125908377182341) (lf 140754200363224) (lf 10469457948)) (node (lf 84023517546408279781031942) (lf 12544308434414017740820) (lf 3260687) (lf 589882)) (node (lf 1417385) (lf 1144036915530023070) (lf 3342667) (lf 125358553464916)) (node (lf 11437512784544570728470) (lf 132507057823949) (lf 3539325) (lf 11437512784544570728470))) (node (node (lf 40134926016521) (lf 12101532530700077006856) (lf 17181941980) (lf 11274731560)) (node (lf 972865490711134344) (lf 118761685827734) (lf 3326235) (lf 131954281152576)) (node (lf 26940786663433) (lf 13134604255219359170628) (lf 3244383) (lf 139653278580836)) (node (lf 1423205656265465884) (lf 69826572574767) (lf 442375) (lf 1423205656265465884))) (node (node (lf 1302673) (lf 7315628109) (lf 140203706269886) (lf 1409082)) (node (lf 6375596055) (lf 68725718605909) (lf 3473719) (lf 16107044931)) (node (lf 1062946280693907596) (lf 1908841) (lf 3408231) (lf 1062946280693907596)) (node (lf 105565935485086) (lf 13577312605488242360368) (lf 15301640199) (lf 105565935485086))) (node (node (lf 1812111379) (lf 7583965257) (lf 3285391) (lf 12885426230)) (node (lf 2214830097) (lf 995415378645057692) (lf 3473729) (lf 17046683720)) (node (lf 35737416572945) (lf 136905372803301) (lf 3539313) (lf 35737416572945)) (node (lf 140750441808032) (lf 811091) (lf 105563317338136) (lf 140750441808032))))) (node (node (node (node (lf 548883) (lf 811075) (lf 8523800679) (lf 116558433779736)) (node (lf 46730922074117) (lf 5704933395) (lf 3449251) (lf 1695798)) (node (lf 4362346513) (lf 6376087639) (lf 3211591) (lf 15302516836)) (node (lf 106114751783085) (lf 7449960491) (lf 3539315) (lf 106114751783085))) (node (node (lf 188423) (lf 98530627489893313900199942) (lf 8523833451) (lf 10469629980)) (node (lf 31338296188949) (lf 14497259716) (lf 3277077) (lf 2031674)) (node (lf 1876101) (lf 193520355475488) (lf 3391829) (lf 139652204838996)) (node (lf 35737953558553) (lf 139104127590605) (lf 3473791) (lf 35737953558553))) (node (node (lf 86321394720901) (lf 12175328519692063703106) (lf 69826975096895) (lf 11274936360)) (node (lf 10404368998033204142098) (lf 136903762043033) (lf 3408169) (lf 1597512)) (node (lf 10920940896786378440712) (lf 1892455) (lf 3440993) (lf 16644964464)) (node (lf 69823350956087) (lf 140203907735783) (lf 1597447) (lf 69823350956087))) (node (node (lf 927837191354318982) (lf 663631) (lf 141304358969537) (lf 1409103)) (node (lf 14966595743) (lf 6241755165) (lf 3440955) (lf 16913031292)) (node (lf 7449600047) (lf 62129454243881) (lf 3211625) (lf 7449600047)) (node (lf 35737953509409) (lf 8892402629997261095088) (lf 16107233392) (lf 35737953509409)))) (node (node (node (lf 1597573) (lf 46734412161093) (lf 7986798647) (lf 131951596797976)) (node (lf 47830433718291) (lf 51132995624981) (lf 3383707) (lf 15435874358)) (node (lf 106113677893777) (lf 8523603999) (lf 3408201) (lf 2031695)) (node (lf 106114751733905) (lf 68726792478821) (lf 3219847) (lf 106114751733905))) (node (node (lf 1237127) (lf 1035941177349128326) (lf 14020088513050675347548) (lf 125354795368476)) (node (lf 10330428900450345598996) (lf 12618104422856248672326) (lf 3375385) (lf 13087801408)) (node (lf 30239724216359) (lf 7181475939) (lf 3539285) (lf 16644751446)) (node (lf 11585104751533025091610) (lf 9298240007368016167084) (lf 10201653272) (lf 11585104751533025091610))) (node (node (lf 253969) (lf 1794243) (lf 14093884496544365527102) (lf 125355600674856)) (node (lf 85837127663781805736230924) (lf 6376087579) (lf 3309867) (lf 14228676692)) (node (lf 58827026554915) (lf 108203214755541699262988326) (lf 3539297) (lf 17047683198)) (node (lf 69823216705591) (lf 9372022478413690945710) (lf 1105992) (lf 69823216705591))) (node (node (lf 5435957257) (lf 1695943) (lf 141303956250817) (lf 15302230116)) (node (lf 14966841503) (lf 121510733455517) (lf 3244349) (lf 14227767368)) (node (lf 12819226791) (lf 57731139051561) (lf 3309935) (lf 12819226791)) (node (lf 11806208975238779502624) (lf 958563) (lf 16912539772) (lf 11806208975238779502624)))) (node (node (node (lf 4630618117) (lf 55530236715013) (lf 17181909224) (lf 92369446043676)) (node (lf 47832446984211) (lf 12544308438262509879364) (lf 3162383) (lf 17046683702)) (node (lf 6644097059) (lf 140202699612375) (lf 3195211) (lf 17046683727)) (node (lf 34638307581975) (lf 139104127639781) (lf 3441021) (lf 34638307581975))) (node (node (lf 40133852209157) (lf 12101532530700077023300) (lf 14020088509751603462204) (lf 138548935098396)) (node (lf 972865490711134344) (lf 122610110881991) (lf 3490073) (lf 117660629778496)) (node (lf 56628540203047) (lf 1876069) (lf 3490135) (lf 131956697071716)) (node (lf 68723570860061) (lf 69826572574827) (lf 11275395112) (lf 68723570860061))) (node (node (lf 647215) (lf 5436448837) (lf 140754603065534) (lf 138549740404776)) (node (lf 2214846487) (lf 1810525) (lf 3359031) (lf 15302418532)) (node (lf 11879686285) (lf 127558852591782) (lf 3457381) (lf 11879686285)) (node (lf 69823216672799) (lf 13577312605488510992464) (lf 14228185172) (lf 69823216672799))) (node (node (lf 11879456909) (lf 5436448841) (lf 3227907) (lf 16912842876)) (node (lf 35736342732825) (lf 139103053717661) (lf 3375425) (lf 16107044936)) (node (lf 35737416622121) (lf 136904835916005) (lf 3457393) (lf 35737416622121)) (node (lf 140750441922720) (lf 974931) (lf 11543969816) (lf 140750441922720)))) (node (node (node (lf 1155205) (lf 954875284410613892) (lf 8523849851) (lf 105563585773596)) (node (lf 86871620378758) (lf 12544308438262509764628) (lf 3293455) (lf 647226)) (node (lf 1384581) (lf 6376104017) (lf 3178833) (lf 126458065109076)) (node (lf 11437512781245968597014) (lf 132507057823917) (lf 3359103) (lf 11437512781245968597014))) (node (node (lf 40134926082057) (lf 647245) (lf 16980476124) (lf 105564391079976)) (node (lf 118757994471560) (lf 999917878962077846) (lf 3391773) (lf 16644571200)) (node (lf 57727649128487) (lf 13134604257418382426180) (lf 3277151) (lf 131956831289446)) (node (lf 1564735) (lf 69826438324327) (lf 1105974) (lf 1564735))) (node (node (lf 1433745) (lf 14027432133) (lf 141304359002361) (lf 12886310976)) (node (lf 86441664369572614550798358) (lf 6241820749) (lf 3506487) (lf 16107724912)) (node (lf 3288719399) (lf 62129454243941) (lf 3424615) (lf 3288719399)) (node (lf 139650795946142) (lf 13577312604388730732592) (lf 15301927012) (lf 139650795946142))) (node (node (lf 1812127763) (lf 5436416017) (lf 3293443) (lf 548918)) (node (lf 4362346525) (lf 1135028616763703452) (lf 3506497) (lf 14227767375)) (node (lf 62126769446953) (lf 136904835899561) (lf 3359091) (lf 62126769446953)) (node (lf 1597507) (lf 13651140118578578866258) (lf 10201096216) (lf 1597507))))) (node (node (node (node (lf 548899) (lf 1614019) (lf 8523800663) (lf 117657945423896)) (node (lf 10182728842672787832836) (lf 6107619411) (lf 3482023) (lf 14227767350)) (node (lf 106113677910173) (lf 8523604059) (lf 3227975) (lf 15435874383)) (node (lf 106114751783081) (lf 109412288176133265261609002) (lf 3252619) (lf 106114751783081))) (node (node (lf 319495) (lf 98531217785703672605851654) (lf 8523833435) (lf 13892812828)) (node (lf 31337759285257) (lf 14765695172) (lf 3211543) (lf 16912449594)) (node (lf 125355869667460) (lf 193520355377184) (lf 3424597) (lf 125358687682646)) (node (lf 31339772715033) (lf 139104127590573) (lf 3506559) (lf 31339772715033))) (node (node (lf 95118293049477) (lf 1679555) (lf 14093884496544902529118) (lf 13892911144)) (node (lf 14631026843) (lf 136903762026649) (lf 3424553) (lf 1597519)) (node (lf 89464347826477860678582280) (lf 61029808136231) (lf 3473761) (lf 138554572243056)) (node (lf 69823350956079) (lf 140203773485287) (lf 1105987) (lf 69823350956079))) (node (node (lf 1187857) (lf 647239) (lf 141304224751857) (lf 1695916)) (node (lf 12819095707) (lf 8389369885) (lf 3522875) (lf 17047249022)) (node (lf 11879702695) (lf 57731273269289) (lf 3391851) (lf 11879702695)) (node (lf 96716463925156082222497824) (lf 9445818463007429755056) (lf 2031623) (lf 96716463925156082222497824)))) (node (node (node (lf 13020217476) (lf 55530505183301) (lf 7986667575) (lf 16644243480)) (node (lf 30238650343447) (lf 46734814781461) (lf 3178761) (lf 16107044918)) (node (lf 725166411895472272) (lf 69825364451415) (lf 3424585) (lf 2031823)) (node (lf 132504104607913) (lf 68727060930661) (lf 3375485) (lf 132504104607913))) (node (node (lf 1368199) (lf 44535120453701) (lf 14020088513050675347516) (lf 126454307012636)) (node (lf 10330428900450345598984) (lf 12618104422856248672278) (lf 3408153) (lf 12885491776)) (node (lf 56628540153895) (lf 6778806307) (lf 3359063) (lf 138552827412566)) (node (lf 11585104751532957843482) (lf 8855504637150434525356) (lf 10469212167) (lf 11585104751532957843482))) (node (node (lf 385041) (lf 1925315) (lf 14093884494345342271550) (lf 126455112319016)) (node (lf 87971467575436) (lf 14967087323) (lf 3326251) (lf 14362001475)) (node (lf 58827831861283) (lf 131407277777095) (lf 3375461) (lf 139654889193596)) (node (lf 69823216705583) (lf 1974385) (lf 1105999) (lf 69823216705583))) (node (node (lf 5436088337) (lf 1827023) (lf 1157564759124345024) (lf 15436447846)) (node (lf 1318945) (lf 139103053766813) (lf 3277117) (lf 14362001480)) (node (lf 16040452263) (lf 62129453998121) (lf 3375473) (lf 16040452263)) (node (lf 11806208975238511067168) (lf 958547) (lf 17046757502) (lf 11806208975238511067168)))) (node (node (node (lf 4630683653) (lf 55531042021381) (lf 17181909208) (lf 11544002588)) (node (lf 47832447049751) (lf 12544200348022960848916) (lf 3211535) (lf 12885426234)) (node (lf 6644129827) (lf 140202699579551) (lf 3244363) (lf 17047347326)) (node (lf 11437260579666835849238) (lf 139104127639725) (lf 3473789) (lf 11437260579666835849238))) (node (node (lf 22541666230281) (lf 12101532526851584983048) (lf 140754468831452) (lf 139648446742556)) (node (lf 118757994471574) (lf 122060287959238) (lf 3522841) (lf 125357211287616)) (node (lf 95668787273862) (lf 107598678076773038304280644) (lf 3539287) (lf 16644866148)) (node (lf 68723839311901) (lf 69826572574823) (lf 1409031) (lf 68723839311901))) (node (node (lf 9961593105864873607174) (lf 6241787981) (lf 140754602934462) (lf 139649252048936)) (node (lf 6375596059) (lf 6241869909) (lf 3408183) (lf 15435874371)) (node (lf 15906250925) (lf 1071984270166769830) (lf 3506533) (lf 15906250925)) (node (lf 140200686117039) (lf 13577312605488510992432) (lf 14362001415) (lf 140200686117039))) (node (node (lf 11879587985) (lf 7583965261) (lf 3252619) (lf 17047060606)) (node (lf 2214830105) (lf 139103053652125) (lf 3408193) (lf 2031688)) (node (lf 62125695688745) (lf 136905372803303) (lf 3482023) (lf 62125695688745)) (node (lf 1153027620231053472) (lf 1007715) (lf 10200989720) (lf 1153027620231053472)))) (node (node (node (lf 1613957) (lf 1026932878448541828) (lf 8389615723) (lf 10469531676)) (node (lf 117658348609670) (lf 121510599237829) (lf 3326223) (lf 1695802)) (node (lf 1876137) (lf 6376103969) (lf 3211601) (lf 131955623329876)) (node (lf 93696104730989123407757334) (lf 139104396091597) (lf 3383707) (lf 93696104730989123407757334))) (node (node (lf 79791760605864921497911300) (lf 745551) (lf 140754468831452) (lf 11274838056)) (node (lf 1269787) (lf 122060220711062) (lf 3440927) (lf 138551351017536)) (node (lf 10920724719606218145800) (lf 13134604257418583777348) (lf 3318163) (lf 16644882534)) (node (lf 35738356244535) (lf 69826438324271) (lf 1105978) (lf 35738356244535))) (node (node (lf 1302663) (lf 14832738501) (lf 141304359002353) (lf 1409091)) (node (lf 10805829787) (lf 8389369941) (lf 3522871) (lf 2031683)) (node (lf 7449485359) (lf 57731273498697) (lf 3457383) (lf 7449485359)) (node (lf 1581121) (lf 132507192107241) (lf 15435874311) (lf 1581121))) (node (node (lf 15944596496403) (lf 7583965201) (lf 3326211) (lf 1597494)) (node (lf 35736342700049) (lf 1135028616763637916) (lf 3522881) (lf 14228774996)) (node (lf 62125695639569) (lf 136905372803241) (lf 3391859) (lf 62125695639569)) (node (lf 565315) (lf 8389566565) (lf 13087473688) (lf 565315))))) (node (node (node (node (lf 9518817198302440767492) (lf 1630403) (lf 8523800631) (lf 125354526933016)) (node (lf 1237015) (lf 1744981) (lf 3514795) (lf 14362001462)) (node (lf 88521223381137) (lf 8523604055) (lf 3342663) (lf 16107044943)) (node (lf 106114751766697) (lf 16040960235) (lf 3449251) (lf 106114751766697))) (node (node (lf 581639) (lf 98531217821735768159698950) (lf 8523833403) (lf 116558702215196)) (node (lf 31338296188937) (lf 120960776315076) (lf 3227927) (lf 17046683706)) (node (lf 1368103) (lf 193520221159456) (lf 3473749) (lf 126458199326806)) (node (lf 35737953443865) (lf 130307497500845) (lf 3539327) (lf 35737953443865))) (node (node (lf 112711552966797) (lf 1794253) (lf 14093884496544902529086) (lf 116559507521576)) (node (lf 1286173) (lf 119311374647448) (lf 3457321) (lf 1695939)) (node (lf 10920940896786848227336) (lf 108203214782563847118798918) (lf 3490145) (lf 139654083887216)) (node (lf 69823350956063) (lf 8855513644349823500462) (lf 1597575) (lf 69823350956063))) (node (node (lf 2214731785) (lf 778319) (lf 141304224751809) (lf 14228488276)) (node (lf 12819095703) (lf 68725718556701) (lf 3178813) (lf 647240)) (node (lf 12819243183) (lf 62129454227529) (lf 3211631) (lf 12819243183)) (node (lf 11806208975238779568176) (lf 974965) (lf 2031751) (lf 11806208975238779568176)))) (node (node (node (lf 1089541) (lf 55531042054213) (lf 141303956185305) (lf 138548666662936)) (node (lf 47830836387863) (lf 51132995510293) (lf 3227913) (lf 2031670)) (node (lf 864779649745617040) (lf 69825364418591) (lf 3457353) (lf 16912449615)) (node (lf 8855234388183685070992) (lf 68726792429645) (lf 3391869) (lf 8855234388183685070992))) (node (node (lf 1630343) (lf 44535120453641) (lf 14020088513050675216444) (lf 131951865233436)) (node (lf 10330428900450345582600) (lf 12618104419007622332438) (lf 3424537) (lf 12885549120)) (node (lf 30239724199971) (lf 6913024035) (lf 3408215) (lf 139652339056726)) (node (lf 35738222026781) (lf 9298240007367613317292) (lf 10470088732) (lf 35738222026781))) (node (node (lf 647185) (lf 1925339) (lf 115457101795695841518534718) (lf 131952670539816)) (node (lf 120957017759898) (lf 14832853147) (lf 3178801) (lf 14362894422)) (node (lf 1342130966160039970) (lf 130857454854342) (lf 3391845) (lf 1342130966160039970)) (node (lf 69823216705567) (lf 62129856716849) (lf 1695879) (lf 69823216705567))) (node (node (lf 5436219409) (lf 1958095) (lf 1157564758855909568) (lf 16107536496)) (node (lf 2214846489) (lf 139103053717709) (lf 3326269) (lf 15301640264)) (node (lf 16040583343) (lf 13282160193960349040712) (lf 3408241) (lf 16040583343)) (node (lf 11806208974138999439392) (lf 1007735) (lf 85772107743256) (lf 11806208974138999439392)))) (node (node (node (lf 1122437) (lf 97926681079912863791333380) (lf 16712007896) (lf 10469425180)) (node (lf 84023517438318590189256710) (lf 12544308438262509879316) (lf 3244303) (lf 1597498)) (node (lf 1306097770826088483) (lf 1004422578034032798) (lf 3260747) (lf 117661971955796)) (node (lf 11437512784544570728486) (lf 139104396091621) (lf 3506557) (lf 11437512784544570728486))) (node (node (lf 40133852274697) (lf 12101532530700077023240) (lf 17181941996) (lf 11544100904)) (node (lf 118757524684936) (lf 122060287959190) (lf 3277083) (lf 126456722931776)) (node (lf 1384489) (lf 13134604257418583777378) (lf 3211615) (lf 138553766936676)) (node (lf 1423205656064114716) (lf 62129856897071) (lf 1409159) (lf 1423205656064114716))) (node (node (lf 1187975) (lf 7315497029) (lf 1153061708313116862) (lf 1409078)) (node (lf 4228112407) (lf 8389369947) (lf 3424567) (lf 15436636262)) (node (lf 15906218125) (lf 130857387475110) (lf 3359079) (lf 15906218125)) (node (lf 140200686117023) (lf 111225344864161882050265136) (lf 14362402902) (lf 140200686117023))) (node (node (lf 1543675923) (lf 5436448785) (lf 3260675) (lf 475190)) (node (lf 35736342732817) (lf 1135028616763703500) (lf 3440961) (lf 16912449608)) (node (lf 62126769446959) (lf 136904835915945) (lf 3506545) (lf 62126769446959)) (node (lf 1153027620231053472) (lf 1007699) (lf 10201022488) (lf 1153027620231053472)))) (node (node (node (lf 1105927) (lf 1630279) (lf 8389615707) (lf 13087506460)) (node (lf 1253401) (lf 120960776315076) (lf 3408145) (lf 14227767354)) (node (lf 1417349) (lf 193520355475536) (lf 3342673) (lf 16644735060)) (node (lf 11437512784544503480342) (lf 139104396091565) (lf 3408255) (lf 11437512784544503480342))) (node (node (lf 756683911430455428) (lf 876623) (lf 2089087) (lf 13087604776)) (node (lf 32437673631771) (lf 136903762043093) (lf 3359011) (lf 139650862661696)) (node (lf 10920940896786848227366) (lf 15638241477) (lf 3375457) (lf 138553901154406)) (node (lf 69823350956091) (lf 69826438291503) (lf 12885426183) (lf 69823350956091))) (node (node (lf 1433735) (lf 15906480325) (lf 141304359002305) (lf 1597612)) (node (lf 10805829783) (lf 6241820701) (lf 3359035) (lf 2031811)) (node (lf 7449468971) (lf 57731273498665) (lf 3506535) (lf 7449468971)) (node (lf 35738356260921) (lf 132507057856689) (lf 15436144742) (lf 35738356260921))) (node (node (lf 46730922074131) (lf 101553901283135817486237712) (lf 3350935) (lf 589878)) (node (lf 2214797329) (lf 1135028616360984732) (lf 3547567) (lf 14362001487)) (node (lf 62126769446929) (lf 1080992019110461608) (lf 3424627) (lf 62126769446929)) (node (lf 581699) (lf 8389566549) (lf 10201137176) (lf 581699))))))
set_option maxRecDepth 524288 in
private def p1954953 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x137e2ce84de80eb01d43b344cd8b3a15ea121c2430782144c2c5856688ff053c121847f099900060618001029d16f61668454861f1a742de430d861e0c343d2483190620a4a41cc31f045a0aaa02dc05b00b2076a41bc3c508a520d61d883d89067106c21744998ad21262418c3f9051a0ce2417c42f105b0fdc149482b87e60a5a17fc27907b50bee17f824705f520a604382b68b7b16f40314827810e0c0415b4285850a0c0c155482588361122280c5850a01123e2c2848e90470f0c1a7482184660aac29685088a630c8c241c4830a61207e3a0840b0d252076397840d0d25206e1bb84129033061c0f84817900e134c056481585ca10ba28cc5190485122e2458806902709ec11b48118a860c9a407c3ff05ba0a5a0f2c1a3037a07943b18806901b0fdc14b480b811a022423a47e9841e1fa2404c30105791e26216878907b5201e0488805881a0662401c221069520060c4818300c5133e26780548fff154c19a478b8856154e3c58552896b0ff41c6842c895f161c2574489891212d224ac49500a9131e27b84d70fa1121624284c68ffb119c209475d8eba051a262c58709891fee04087dc8ff31e4c19347f7828e07b43aec75d09891fd63ae850c8fe709e419347f1835e1fc228ac51504851fc607981e88fdf0b7c37ec6fd0fc11fb6263857509611fae2a784c28fd30ca419a47e7841e0d9c19e47e5820202aa3f1c2df0fc10a6619c83f905311f8610782948fbf0b0c20a47dd81ea1f6e01d80ae8fb3119c21e4517808e034223cc24308f2145a0e4c12b0392065a259c54909651f5e3ae84ae8fab0f6411983b1043e0d5a3e9c36d04f208da3e8c40b025a065a3e7c023004a066a3e6c12d06ca050a3e5c37908d6104a3e4c1010f2e10b23e3c2e9054914b62ce852c8f8b038c03a80628f87070c0f347c18b1611c23dfc17f04fa0f6a14dc41b085901a620381c30535019e034806703d9113614082ac889711341f7844a8353109c0d447bd8b2614962c385248f77101c0e581988f730ed41e947b788be10da3dac51304851ece22d84388f63072c35f47af85e60a8223fc47f0a311eb618384488f5707540eb80628f4f0b7419345578f4e155a3d4c2c5016d1e8e22d84108977164425d478b8aea16523bfc5530aea149a3b9c52306411d9e0b380e100c51d5e2b7854f8b22153a3a8c39f086d120e24185428dfb0c9c291c78b0a451ba61d284368d97046433546978d9600322a8c5d30dfa018a294c5870aa1137634b85bd001906360c6814880c3018437584010ee5121e22283ed8f0a14fa030c529033e1bb403087a2833f0afc20a4061813e172c37486c3055208a40cf86ad0a52172c37486c30ea21dfc377800d08260ff400e86f7054a10dc3ab82f3070e0e441bf8357026a016c030816b021a07ca0cfc67f012214a41f683e70346121c37c8767033e066418084dd055a122429a448787da0f9c04881a30386066426d84870a660c1c15647a78b3a15b2269c4d30b3a12aa3d2c055048612542c585128f471da42ff448b89a6122c27981e88f430824151479f86f210423cec2f308711e6e1bc84128f330dcc20947978eda07ba294c5290dee0ff43b9479586461e4e27d85478a92151a3c8c40f067e0a8a3c7c2c5082d1e36191858f8b1e1e2e2c885408f131dac2b747798f0a15b22cdc7790b35156e2c3855a8ecf1d9c33f4787891213723c0c2df01f60c8a294c5290f011e162ce859a8f031bbc37a84010dd61b0c3c287810bfd1e1616282a105460bbc00e821c8f031e043c1c1190cc11e0637a84670d5a040422d86f908ca1bcc320817b034e1e043c181ec8f031bbc37a84670d5a116c37c84010dd60fa41f384f30916166c3c082bf0dda0c1c2248783838619fa3c0c4f309161bd423386ad0c82069c22d86f90cfe166c26983e907ce070c0cc8449010e024418082b70dd91dfe091800c8ef70d4437847778b42135e2c384d68eeb16841a6c5870a61067e37a83e708aa06ec228819f0332065c04886ed069a1904209837b082a1bbc15f8776869b04b43788413069a1dd23bbc4010dd5067e22883b109a6122c2b6877b0dee1ddc228845502de067c20983b10de61dfc37986e902f619843208377086e0e541e3477f87aa1df61c484368ef71364242855d07d60f9c1fe86ef08260d641b9837b0de2190409683488ef31674279477786b2104a3bac08701220af4376475985ce10ba0cfc19f06b2104c37a419f833e1bd22bdc57b07f5123602a803d09261624246449d8a0e120602a847f0939067e33f87590dee11441e186f10b961ba4361822b076211540dd86990842102c3af84130c820de409686ef07fa0ca41a485590aba1204242857d09b20fec0cb819f034a021c15e85ff0dda1da414086ea8ee71bbc294c1210cc10566243852882a305440ac476f82021dba3b8c76d03d11dbe0f4842f0edb13d43b5c5910b1d1da616284148ecf06f434c47598eb210da3b2c59d0aad1d8e27987618b3a134a3afc37d08251d762c384f688eb001c02a84710b161252239c00708ea11ca3adc5750aa51d661cf866089fb122427e475785d20bbc12847558b22148a3a9c007048611cc2c28514899f124c2c484ce8ea3046c006474f841e0a4a126c24d00190a6e09681a1032d0a5614a83ed0535025604a81c103310b8e13a82e3064d) (ReplayFast.packedGroup 6 0x13a440387d10f76065c1138089025211cc01880830d5a144e05780c10fa513a626d84d70a8e1684224844706160c141d9849908f209f416d8326878303d407780ff037213a424a4211880e04ac1dc81970eee111a0abc1670bf1001e0038671000e1d2435181bd0c1a1c7c2e180450d8a18c2022c0d102ae10ea003c0070d4a19cc022872082bf083c09087368277109c22381ad02be0e0c02a856b078101160de860f0b86011431980f301021b3c3f84045808a162a060c4bd0961001e2e186c7000e030434f85f70872116c23286a70d4204040e1817b03da13dc27d84af0a1a151c36986988183030402285888183170c21c80c1008b011406840c188ca116c0de80c1081e0404006817b03da13cc3b08101037a00340bd81ed09f6151c27b850d095e16043e886db080e109c0cb812709e613dc27d8785095e14342a38447076204ec369877a82770d4439d40c188ca03043b084f3037a04040f6817b001901e60618079011202aa060c46508b606f406087230e8e04040bd81ed09ee13ec257850d0a8e1b5a060c1bd0fa2201c2328407084e1eec0cb87cf010e023409580c10a2604040f6817902f604ec09c849d0e0e1b6430f80830de602bc10884b1097a08d2289c46509e613dc27c87850a1a143c223844906020c1421d826907120e94289817b07660adc366872506d20f6c3df856784ea1e92289c7290e660aec379821f00760dac28940c18e3a1c5c080817b03da1bac27984f700761e1428684490fa60c0410f82ba809b04040f640078b86001c30c869f0bee03cc21c845b08ca1a9c35081c302f61aac0f640078b8606f400385fb0b5217bc06081af001e10e422d84650c22182c203842702f61f0c279876109be1e143dd81970356112406c807b02520c1c2b340078872119422d81bd0b86030400780070d8618bc080817b03da13dc27d84af0a1a151c3698620800f06f42e886c90df6189c39181af0fe2101c21384f30ec2137c3c287bb08fe065c0d48447011201340948383000e132c0a7401b80360342363c6590be6170c36346e588ca1b8e1ba84128d8f06f421c84650d8e13dc27d84af0a1a151c33086670cde1b7e08086d28db71c8c3a381010daf1be4369c03b06da09e43ed8239051e0c9a363c66f020205ec0f645cf81ea0b7c2e787fa88ff072c20381a50f76187c0cb40c18b860304363871e8183162423f80c08d9f13dc25787db0ded11fe26e86c30ae9030634f86c90df61c8431381bd035e03cc3f8843909e613ec22d84650ec2137c3c285470e461c741718407084e06a40cb81ab088e057c1c18129018211fa363c60d0d4618c40de86c5810203cc3f884f7095e1f6c37a46c381e606f43f886ab89ee12bc279876109f6151c27a87550c7f020405780ab006200d416f8327052a098c0fe861f0c7e065a34bc03b0fa5187e095861e8cfb0c04191465f8d2a059c352405980b21ff231fc3e71055187e09487e68bfb119c20a45d38102119c23286ad0d720b7c07a87dd0b9f09e425788108b8f0f6c2628570893b099424e82268b8706840d185f08b5f18540d78658882311940c7c3750821059e233843880b30f7c0b381db00b2063a2cec407032d1646321863d08e907ee0fd84f108e915ee206857a801b178c006458b8bd6162a2c4c5ab0b11161e2f385868b0b16ec2c245838b82160a2c0c5d30d2d15fe2eb85808afb177c2bf45758b5e15f22b9c5db0ae915a62f685728acb16cc2b4455d8b6e159229ec5cb0ab909462e7825089e3173429e426b803e13c2103c02f040d07ee2e281fa845309ac114422b84d608aa2a4c5cf0a91089e1328226844b0994112422384ca088a113c1ff044d08960ff8224844707fc11142518b8e0942005c00b04a1003636d800c8b171b8c00645898bfa00322c3c6df0019161633e800c8b071aac00645818d9e00322bfc6d7001915f630f800c8aeb1b4c00645738dca00322b4c63f0019159632f800c8abb1b0c00645498d8e003229ec6c5001913c62e1800c8497092c0064207840e00320fdc1fb00190916122800c840b0814006447d89e211f2277c4f109dd12e627884b8892313c424840558a7a0152003c53d000d11de2b48476894f161425345058b0a141227fc58b0f6911c62c5847089d3162c27444a18b161282249c5890925132627f84c88937161c24d450d8b0e143224bc591092d0e162c8838489c3164427045338a9214ca288c5490a21143e2ba8572897f15d42ae44bd8aea143a08bc59d022d0fee2c083fa893f160c1fd449b8afe0fea24bc57d07f50e162b28384822f12fc08b40db897a036a038c49f00e1015624d80548927124c02a447b892e0152003c47b000d11de23b800688fb11f400347e78046202a14cc401053102562068094848709a4121448d804212323e2c4010fcd09fe131827e842f07f410b43c184d20f02188c267062100f6010803c844f009c1134225804e0892111c027044502660118098812f008c04b47c184da1f1210dc205043500fe014803e813b00ac04e409b8056026a1e3c26f078d04d60168134863309b418c421d840a08721e4c26f07910c5e13683168453081c11443cb84de0f2a115c20704551d9e1da832906911a76406842e8af70a0404882ac8933126402a4567812e001c3e084a488e311c40034513841e08d2272c4ff09c9)) (q (ReplayFast.packedGroup 6 0xafc15a46c5900e21542bd452b8d220b7c07a808110ca14ac39b837906f61d1437b85cf0ca514ae04080f505be1b14432852b0ca61a6437b452b90ca17ac1be83770e8a1bdc11582790fc214ac29284890a8602ac190808701220c0415d872c90cb069443286528d8b0b7c07a808110ce1d1434888690d8a194a434c8670e8a06942e786f68d8b0dec3624867881e1d7c1bc86530dee1cdc34c81a50d2121961be837b0e8a1b1637b86c50e6d023e25f84d88117023c04584748ac3102c1b2856107f21f4442a82aa8ac3102c09681a1069615843c387d08a6314c42bd484784f200ec1ff838d108e083c1fa83350d4208e2431c4450ef20f4a430c4af0a85217e32c811f09b92176202830708891f261fe838d0f91216e0d2884a90b30b741ff842f0b2614a4292820f06d620c641887e082db0d4c1a7816d0269215e107836b066a0fe414948558a66136a243c487063d214e090885182461572388c26304ca1c440af8236909f12f4293484d834a069c33c4797834e0ffc16e8796908f0e341b4803b041e211a425c1cb0ad61ddc403484988c6104a423c3ff05ba09e421582390a1a164a3e4c1a70f910cf6294833c8edf0ffc16e876e908b072c3e887770a251e5e21081b1020205ec3cb842e8f9310840d8817b0f9106260f981f903121eaa069c0d301b20c8a09fc16102ba04fa421c15d048521061fc834a907f14541968472907b16b430e87a48327064c0a2483b82e607140f342998a9e1d5410a8298877b0ef4223482b8bc21b643d240fd82f203f40f740ef81de023405644cd807608da08ac4cd022a06b2408c26304ce0c7a405c20103fa0a4a368c32d066d176638086d10bb21e9230fc1970c3e06623f2c30108911f4e08081e88f7f0e7c1d487098e12002c00643a5873e0e923dac66f072e19aa3d8c17b0cb501161ed804504fa12523d6c1af01f607a23bdc2d506451d4e011802101591c46131826907b11bf612a825305290e961d287328dbf098c13383248db71f4409d46d784d2099c22246458402080c26641cf884e0c2c0e7404587b60f5413a8044839b109c0e683b9088d000600086c689cf191427346d387620d42367c7bb09a61f9224dc49b0b411b1e31b811f0ac9139e005856480030004273869089d705ec0d3810109d607ba362c2790df9139e00084e70d1d1b0e1da84030889073e0e784488d7f05bc1e444e78002139c34246b9837e1fc2355c3b108a51aa600585748d4707140e3847a8d33020416f86990ff51a862a7850a8d3312b43aa87e089cf139c21c4683884e06fc020465f8d06002c2c2463f834e05ec08084eb03d9139e00084650d1a000427386768c33151c19145f98eaa16fa2e9c52d0955139e233800109ce19e22e1c5470aed16fe04082df052d139e27385f48ad7109c0204513884e001a283c59b009913ae27d854709ee143425781a70dbd01360d3804c89cf069c0bd845b0d2604040df81ed09ee13ec257850d0a8e1b4c33f44cb869e0d4c0b683c888fb11143ba82aa842311f40dcc2d505b61462022c3b309fd010620287ac800f100c1da84468003001c02087210c1e1a943a48045000101c6205812d06be01c20afc50d0ae10356096807186520d2a00dc36b041e0a62000c6bd003600043a685eb0e2207e40f987ab031219ca000c6a50396109c20386bd034a1c3c37085e900021d1403884d509b6135c3aa84b30b4206ac224844708261f2c1ba87370e7e1bdc1df83bb0fc20b6c1134071834a1f44371873e80031a940e58427080e069438786e10bd219cc00087d10f76065c39f808902521e6420986f70e6e0d6401d815f04f208e4284850b097a1e143aa807108920c743f040458e92011400dc0810c66006c2c540458d7a118c3a681cb084e101c2358745034a1c3c37085e90ce600043dd8197011204a437b803b02be0db413c82390a12142c25e87850eaa01c4224831d052900060d281cb084e084420384db0ec2135c25980d50b4206ac224830b0926015424c84e7099612dc0dc80008083001c020865f0d4501060038041008a10e2274c39f08790f060058586829f015424c84cb096e053c06181ac808b1c7c022860c844f0c1418587a4835700d407f80ae82af00ec1b6814681ab0b7c07a81a50422101c25585210a7e03541718323064e135c18285a1088e0ecc185827d0f49011635d84690e86069402285cf0de9011633880450c610106003804102ad06a6332866f073a033a06ac1a501ea18fa067c00b0ab902f614182968143119c22d86be80f3119c32d407184f2151425885a3064e1f6c22382d505b6020c1d98752808310e4020846708b61ec2020c43908ce1ac40d2846708b6119435f86b9078202842e981a5084e084435786a90b7e186c03c88070fa21ab401d827901aa05f406780d1017a01040d584e100e1035601d81a50f76023423f849d0106144a03cc427080e135426d84d709d2138425985a1096e06ac22480d5059601e2050c1a5084e084420386af0b7e03d407780ff0932015424084b70996141c00088070fa21eec113808901421ab43e9850909be1e140d584490596030a000c42709aa135c27085a1035606a4224844705960e0c00043c1834a119c22d86bf08ca1ae421382110d5e16fc1e084eb0ba606e2275c1a5084e084420386af0d5216fc27584ed0a0a) (ReplayFast.packedGroup 6 0x1d941e582ae808f011c0a844cb872610da106c36704f2106c1c6842b117e164c2ca859706161434287854707a60c9c1d983b901fe083210dc34f099609241c3821a845300bc11447e185ea10f23c1c361076a11f23b9c0810fc51c0e0d185848d570f343af8917023616140d18814888b09ec0818326886709ec192426d86ba0ca4401418b87ee23ba075c5c10b76068c2d540a7860e01041fb82aa814b106c222406380c6239408c866e80c7018c1ad891680c7018c48c8917014a1e0c1c680a701d6046433240eb8316247407581d583f207c40ea810a831704642db40eb82321852053c58f0366217a052c8750d95018e48c887500c6176c38187371126246443a8063122e028e35a81a30d11018e48c841508260d6440d891700c6062c21980a3014a09b433c86b706520f3416380a703ae0c0418b88b701d61aaa136c1a31221029e1748438814b1acc0d18686814710542098359079a0afc0eb830104da226413c80a3014a029c3b987e0814709e410783150472028c28683218a860c8218ac20f04f2213c3f0426d8d0a068c35841d788aa11440b788728317018c35e891680c7246448b806303aa075c0c581f78236162a0c5c41508260d6440d83cd10ea09b44498439086e015c2e585df05a60e241308119075a093c1c3845106020c5c15f82790aa2100410787e9067a15542a185110642029c11c418587622282031c919122e018c0c281f080c70f3440d891f082a104c1ac826d08aa114c18083b112421bdc39f8691065222dc39682bf062a1c84031852b031618cc08581f6916f102c1108091116e0d1a490c26d1125247e02f85eb08a621ce43983c6923b061c2db88fe85670acc22845578aae0f4a3f4c4010fd1224e3af887511fe1edc21c81f903e2098407087ab1126247408c83ac923b0984127838705f211440cf83169237114c22880eb062d154e1fe82dd0aa61fa248cc919122d20be3aa876b105d154e2a9843084bb0a8c150825d0439163e13c858e9233118c1ad458f81ea0b94193858f08610d6e08c835a8d7b1a440d186bc88671ab40d1867e886310cc1f48430877f100c0e283bf088d09be07d82df04dd245e08d8588922b046c2b44913839615aa488c11b0b09126e213849b0d05243e472866e921b1d1422d8746913b19cc22d8674902b160c235800c86b7196c0d18656866f0ff41c6832906b60cda137c89d064509b6137826d08a11f6e08081a70fb51aa6172878c8c4b106c40a455b8c4a1aa2291c523063d11f61108405060e156c1fa83f908f9242e20e838b0859242613c831e907f0cac41f49078176037c05b437186e20d02482c2f5073a10ea085c10b020a018a44dc2cd0b7a226c228484190820aaa481c2bf0541240615f841691ff062c0c284630f5607cc3e084548d3b1dac3aa82dd0d3923f607f817d015a0f6c28784b088eb04ac094847491f7087c15c40e9856a03a404d48f98816024411088f9055e0fe40cd808f069523e620585350f0e066a47bc3751045229e0d288a691eb040416e832291e7040402080ad0912169a478c16b026923be22483ed064523b615f8855057203a415082cd0631132603f808308e1064e0d284890992064c05648eb834a13240a148e9820207ba473c76b0985235623084128d430cd43508232850b107c14288d5085d2396230875e91c70ddc20b48e18ab2237e3aa829291bb0dcc0b648db86e6105a46cc179020607ba445c1a11115235e231876891ab1dac297448389060c7a181c30906061e92469c38d07b523460e281c70f49233e1b183b707b123361dc83b30f491e363c6842e91971e1441248c983d21f5c05648c786ee0d52427c84f0471227644e85408f130e341b38788918b0e3413c87e90f4e151c2aa48c386c2088411b48c18a8e20e414948bf8856163c18f448389060aaa3b3c35b0ecd22f618082b491770a6c0e187709173118c20a48b790f60ac212cc3cf04b6108c223404589ee150c2b885a103da112c02080f102060ee41d984250f4a011412d8259063d0ab626d84d70a66168415648b58f260c9210dc21b068122ce13c83248a47148c14945678846159a458c281055522be1198347115b1d9428448ab838a05dc0f64829897a08ca2b3c4250f4908361838227093a083411943e58ec20f86414819887970fe41a3425b84fa159a0b4c3790682096c1f283e102d20f2a454c7d309e614b43c282ad855a0fdc02048a787e6187a10dc01d0435225e1ae8329112d22962288453060206ec19288a38f2607b2450c30108a1227e13c836d07b122763aa82968aaf155c1a3489b83aa0f1a44cc2d30871225e297854f067122561d884508ab70d1c2af855b0a66168415583f710b91fbe04080f50fdd224e085818b03f1224614082970556223e3aa852e911b1dfc149488b82f6070c26387c2911311943cd488790ce0f522e1c2df04f203ec2e145d3855a174c055488588ca104a441c0f5015521de1f488768ac308842b04881872e10da43fc76303d921f622d841290f714cc2af487988b6114a43bc7d10eee001a43ac37b082521ce1c384368fdb0dac01d81470fda02b22e1c3270b860f6a438c45b082921be00e821c897b12f42a24157834e05ec0ab475d8eba07ba436c67708421a420e0c1c110d703c40f448698362217a433c50f09f121963b0819690ab))) (q (q (ReplayFast.packedGroup 6 0xcd6207833493131b9410d49878d76068434749858b0e047c33848918b02047c333486b8ec2070c3e845038c9a10e447e843705da0e4427344a3872a002c29e4477860e0b74460891c866b083c1408307087210dc169838911820a4c02082258a4e0fd419a421585020c1c341849b0b4e167c2d2832b0eaa14cc4b982250f0e085428182db10d508561408471042a0a4a238c197033204a4049847108ee140c2518225010a224218ec1970332024c23a41398272065a121c66b041e198209fc30b060a083c2a7833910620fd419582db063a111c27f81ed027e05e424a412b8256090a33bc1c3037e19da4bcc9790e3d260e09086709303097400e82a292ff142c11a497d805202da4bdc6690cc21e0c337496b860e1c9a456c3b10895077e20d8649060e191c4b582dd03bd1dee182877a8fcb22b411a43fb897e0fea220c11b0b010efe1fb87e50579089e22383bf0776089a1a4c3f508820d224bbc40112ed2236194820f111a0ce24bcc4010e6925de107889681e3106c18388330f1a0a142cb80f10206151c3d28273063d1c561c887148c4f18c41628626840307fc10086cd060e0aaa1cbc43b08720e5c23740c5818a03940664975860e1aa607d81b50d5110ce2bf811f0cd103e607c843290d70b5427f41c7838e21aa4b9c307116125c616f88308d4711ec351817303d925be4b784388d4b1cb434186a492df10ec1cf846e9063083c2a7875510610dc61b8839308de10da4b6c0f1064500fe00b803e91371c843bac41b11351136183856b0eea11324b5c64900da191a460c2810b3e16943aa85331181086e1b9821a92d30d6410d88ea8b371eb42cd868292cf046c2c3493587de0f9c49a4965882e10541ba846c888704041f783e705ba1dbc221878c8e471c8c202871692c71be420286ec92c3002c2c4495f8e9a1014396495d862611424adc1bd10bd2566161841892af0e4c0674955801615ca3a0c6130e8218da4a9c37306a5115e0dd83b10602115a4a8c79303dd227e0bd889e8e9f0fcc1f3874e903f207c20184070d151c561768714903b207420384050d0d253e30884070be925361bb822a859f10e447e84370c6a0b3c33a472f8e5e100c2028726878b0f141ab494b85da0bd432f494985da0bd41e0494788ba10e24a2c2ed0871250e17782e90e29250622f879c927f00ac01782b8886b0b4c21a493d879a10dc21c83dd072206a416684508e830bb41ca84e68e5f1cbc3a0493b87120b4c21d472f88121cba21ac38908690c8613c86970a1a03d419048b5820222d40f440e981d20ae22a4c301116507562a481d491ff152447f410b8a92042a0c4c549031120f62a4883c8017152400548018a92200203ac54900e91eae2a487aa859f0bb41ca8714818b033406882cf018924e617482ef07810cd63ad8334910f0ec444347eb8fd60ce249bc4110de50e6e1d2867307361d1249ac78d085e110c3b8425586460954192493385e60ba4177855a92630ddc3c742ad860e0ab23abc49d0eae0f4a433c86703d906460a48119032124be2338874891b0044246492d871a1e2a495c221055524a616182ba83cf05ec0f34767825a1d9a3c8c7910f1d249e3b087d0924b1d84403492390b6217a3dec3ff041e0e3414987bd0855045e196811690cf219c1ec46658b3601022a4c5490cc9077e0f081df11dd21be0e188a8867f0a9419f886e924304b40ca4549823e15223c5c3fd05ba1e2c24e41e581e60792294c7c506ce14a42b8827907a5247e1ff83fd0e3105060b0815d0281247620d804091d70f3448c83670c951936320864911d6193248cc91906d20db437749198e660dac379490b858608a2483c45b11fb10dc1308438902700e440948eb8c9e1e0c32a459d8396167246fc2e905de197a14cc083053102f603f80bc919f161408f8656919b1a2442c867e91970bc4175865e918b0d6420b47398e72070c34448a98fa6232c27948a788da1052450c41b0f6a0a6c217838f05ae1e9244dc2e501f60c1c477485d823e162a269c1bb08a9067605684d30339211e096803b11d51b4e09386d284b3098c12c4839806a229a2b0c3ff11410ebe202889a82d30e640b4425383421582060c0370181058e1b3884680db0b741ff841b085e16343c2885d0a5a0a0420283070556164c29282930b2e151c41c804102c6113406b826900460c8c18f806d08f6141411282530926146c1da827e87570eac12483ae808b0c1c02248a784fa23f230fc1a50c3d22861b088c491370c1c454433d88020cf224dc40509350c561b38314814f1014053455386ba154a449c24f1135220e13488cc84b7098c12d478987fa1e22181c267060511d6012847490af0804453408b8046022a186c26706191b3e200885684d7068c36741fb84d607ea113c267044d05462048150905f0ffc417469d87fe1a7241ec463031120ae383882a8fd3188c41e45918b6216423dfc175119d03f60d380fc8b2b06942ca47b587fa242a24ec35d0fd1009e013849c83531c340d44371872e0dc2386c3950f7d0e961d287b4819f199406743c18e1a0f02115c02f04551c5638a800b0ad121ce3c3849e909f11943a8431b84660c6c149480391be142a060c27b01fe08dc06080ac813b241c04e47e3872a10da362c09111051656096836511f10f2e27b81ec855f0c1c36241518a5a) (ReplayFast.packedGroup 6 0x70c096885f07d61eb2083c1a1038603ec083833509e613ec49385470e36104438e88b30dd5041e0d081c301f60b7c0ef810702721b6439d88db0e6624dc200820f0256062c149413985be06840e180fb02f61e540f64123802e003c020868502460c1418581390d22106c0da8415082e11b41bc88cc82730b7c07d841508ca1a340bd885f035e19dc213867b0b7207ac27984fb0f0a151c22381cd0766096c19341238082048c348841b07fe1aa2091c67705be03ec091868b0822236c3468689080219fc13c820f11de0fdc29141238246077c346412381f605ec1da844b0b4e13f40f581af10bd005e00b8615023e15d201fc4650f3d005e46781c3001e010400b803f0e42048c412891d06021c5c4b280a682471c8437d86c90ba206842d3859f09fa1e1c3b5885f10d2214c0e384770e3100fe00b800f02720c1c0918041114e010410a8211083600fc4b288690e622164378421586020d0c0534007800e1f4209cc017119e070c0078041020e084416e83ff027108464b2873e820f06840e1812d10be109c2ce8777089100fe1bc8416802f003c4678041007e005c08341df88ca1052083c41508ca02ee006811f0cdd005e18384330342070c0bd8301020e1d8427981ed01da02ec15a8017040d041e0d081de800f135c2d084d9097e04b41b18349000d02d6399884f0cd500fe46781a10386010442f84270892169c3c387bb010e02d405b8107007d04fe11488dc80d3070c1da844b0b4e1e1c0344139904a167c3b588691065003e35d800f0ca10156037805504b213440c040f986d625c410784d50a1604e411a400f801e261c34781c30e3e0cd427d854701f20c1c3c040f981f21caa049c30107c1003e328871f130e04fc34781c3013e1c2c36e85e50e560c1c14089830e6a25e411685a70f0e20140498587032e217c0078129093608442d387870fa22304238413f8ca203e638f80f90e92260c39a88690836216437a40f9930e1a3c38f804113061cd44bc80f90dea179436e870b03860dac0ef84d509b21d8426b848509e6168409f41df8602070c1f040f992f21cd438f86f506d603e42cf883102830b4c4b7867081f3070c10a8448814f08ac15a404580d60c9a020c045058a010435d4095825a09b2020c045058a19440ef8045050e0b0416286270d1e070c020872b0eea1d22020c045058a0b040ef82870c4e1a3c4c386f503861cac18382530e7a03ec0e183070e161b742f2829d0e6a0dac19a84f309ee13ec3b0852d0f0a13142a38095014e010422580f9064a095411781410acd0dc60bd88a311650a761cb829d06e224e21f5c7630b390c7e0b6840f087103de0bc80f703d901160ef80450cf218ec358861b0d760b0c48586b30d5a0c7c1f584010d6a237435b812d04420d944b9887b06950c7e18f81cb0d290c7e18382df118215ac34a412b8a4214942a187850ec21124493844b063e24242118425032e09cc095404583be011431c86470c26070c16f80fb0ca20b0c324830711de0856213885e808b077c22682c3008a08542f481c3034216b22f4c6850d221a1c20d83ff12e916b62f485ad11361c5a2d6c0fb05be1874370872d0dee0c1c140878104a623bc29f854b0a820fa421184250f0a13f43aa844b03da16b4149461d87fe140e0da8502842b185c31386330c5218840e18214808b0b0c02281a10d0a185c34383070f0214fc3c2822d8d06217a022c90b0586011433b85e9045a0fa430e87170cca0cd230ec3e901f60b7c20088ef060e1c944c4872710ee2224394422d8bd203ec30e87170dd60c1c129871b11ba1c641b5833509e613d427d852d0f0a153c2a38041014e0c941fa822d0671187607d82df066a13cc27d85470f020c1c37687f30e521b9443587268bd303ec33d86850d0e19fc16f830705020c8c477853f0a9615041f48423084a14b43c284fd0eaa25cc22581ed052608842d6c17b0416210a022c90b0586185c31385ad0c461874314862103860c1c14082530c5a2374315840106d6083c372862f02f609e4022852312760cf2281c771106511360ef86310d1e261c226885312f1113637a871f03860cd427a88530e6a0dac4b843358f5a217a100c82d088d065601180250329077e0ef82c50d76077c16282010ca2261c16283350386113438586dd0bca1d2448e85a70b3e13f43c3876b012a19c4090873510be11de1fe81b103921f0c0bc88a0889b0b04162872a866b0b14347420183be0b141798397054a00744b7812483bf0cb4100898512160b0c22686390c8e192432081df03860cd2226c1a1119d08064c2890b0586080431d86390c8e192432081c3042a0cd6329844d0dca2624327864b12d2100419a816c889b190432482150ca61934232850284032614100832d8b06047c32d420192160b0c46782011122048c19686f710d201b2196c1c302460c1c10a82530e7e237439b84010386085438785e90dc20a04183885f0d4a162c226849b1182003c049832d04230cac10841238e2e1bb4396841b10d215fc42c81230e4908561ff84768403233c0e1890b0586031c04f885f086622443e786830b4e16942d187870a2214cc287859d0fa208044b98853024e09943ea8061042a1bba3eac98b109e047c48c85730afa0034107817b04f21f524c5c66d0cd605b4200836b06691f3e01182ad0f9d)) (q (ReplayFast.packedGroup 6 0x9f43fc81ec8023040400880210b71004642f8101004607b421388ef06160c141338111006214fc2a585410ec21e142448755088e02bc14a815d002207f423d848f007a060423f813c807b07f4008817b1106082c01e403184020404193811110be008c0f6842711de0c2c133842900ee00c431c818102ba056c22387770b3900c60808023084e23bc1858267020207b40b98499096e1ae4182827f04d60224061806b006202bc255876109be1e1436d40778d7204040f687d3084e23bc182826702f609d431c863d00ee09ac2d3859f011212243aa814f015e004414a411190be040401186b903da109c477830b060a099c041807f040204ec29f876109be1e14223815d000a12640bd84b70c721644061859d022206b209dc101064e01fc041885f00461ae43e9842711de10a40a7806b846202d408081ed04fe1ae4185830504ce05cc3518499096e030c03540b58cba213c36c406b8a0a0c1c1858267084e09c423a847309aa136426b84e1097e168409d8227065e09cc111834b06be01ac05a414f864e07b421388ef06160c14133817702f609d41e783d10902164431e80770a320cc42cf814d0709008e21388ef06160c1413384f309ee13ec3b084df0f0a12bc2a384470ea6008c040808300fe0c8c1008005884e04e42ce816104e20014120814e8647109c22388ef06160c1413383b904ea0ecc14e82c9800a053a15bc861015d0a363aa832280d72224012c1210cdd008e193877b09e613d427b87850eaa12bc035402180460084012819c84ff18e409ec17b027104a603f8083045a051c09e812d0252132423985630a2a0dbc21184010656111c24f8381051a0cea035c753045a02bc14a83230dfa07f403542718272187c118c637109e193a09cc1390cad009e013808583861a3a013c3970282009a035c231053a0ada013c0270c620b7c1cb80810e160404138874300d6169c2cf85a509fa12243aa854703da22ac0578295010a01bc3f9817b091901ae1388743004e18c416f83970102179436e8101059213d427b84fb0eaa12bc2a38323015e1dec042832704ea111c035888284e3009c31882df072e02042f2870b02020f3413885a70b3e169427e84890eaa151c0f680af052a0214193806f00221bf4118827f066a146c0b9849284e30f34013863105be0e5c04085e50dba1c2c08083bd09ea13dc27d8755095e151c14a80af0ef60214193806b0dfa09c21dec02705920e5a191c3e910190b2631886b910bd09c611882b6804f009c23781b78ce210e43f189488283068c347402792ce009c3284077810a01dc0a08446804f009c37a4141884e108c21281b709de1462013c3970202069c013854b09fa07b40bc81730fa614fc3c2822d09121504063822f00760b240568087130605044bc873504e209ee1b58830804f0e5c01384f309ee1d84257827b0de90ade13f851d0a3613fc2498423077909ee36e81010dbe069c117803b0fb60b240568083010e0504192827b0c3e1a3a0a0c301060e0adc3954027872e05040134271885209c42248427036d09c601d81a70bca13b4277849904e211242d3848901de1a3a138c2d3084625bc32e81b8804f04040d381ed02f205cc3e986df0bca031c214808506460c9c24c84ed036e1bd408081a70bca07b40bc817308f6129c183803b1306009c2d384890f0e02bc056808300fe026436e847e804f1b742138447076209cc01d85e502f205cc138830702e2089c0138671073e0f8c1ac89790e6a083c418897e87f71e4c0f443eb834217d21f2c1c30be90e5e117839687c3245c2f843978be60d8e08f8588869308bc3064335852a0c9c057806b0dfa08c413f803d0922147a14ec447053a112217ac031015d0606267818084eb0b6c13a8326853b0c2c441429785ea0bb44b0428388ca241421c843705da0e444b0422f845e09b62b4811f0ce9096619483fa84ab21a40fb4195920206540cf41eb8d161a3434387830cfd06561be846c802f0b741ff88330b2e151c04285930a4a070c2c687850b3213f43b0819500de005a02ac58d0b32165c3c284fd0a8e111c02a81ea845f003c100c11b0232157204bc3010a45005e0cb801703310216185896c80ef07b402ac32702ba0152037c10303da01bc1934017845a01dc14b83f7002e111c2548161093101de1168077012e129425484a1093202140b08015040108b613482670895001e0d081c3000d01a61c487c4800f001c03442118b4a168c29984bf0421085646d898084230d94110884083bf0c1c4844041904e1122007c041001e071e429898083170ff44504139909e1a32095c93f0546048e00e8204820f03ec0da81e881f303ec172850281ef19cc0d88658801f003c19640a786ce083c40182328127220c2b38446801f003c363401785020a0c04b400f801e010400b80fb0246070c0d08093014e1c840da81e909e613d43b0876b0c4a247c3e888db0e35029e0d081c301f60b7c30e8211068603dc1808307014e1cb207bc1c30342249c29f8780812706840e1810706020c1c04983350e2e0f942794093820e0c1c18581c305be077c095841706b2024c39d88db126e1ccc20080f7106213d207bc401034203ec0f680f702e6009c07c4093860e03ec0e181a105be05ec0f684fb0a8e1fcc37680fb0342070c0bd81ed09e61d84049412b8342) (ReplayFast.packedGroup 6 0x654325415b81f6028c15f86ef001e10fc0d3803b0d121ce420388690105028e4348725001e0c1c202843f03ba1ce405188a880db21a4036414f81d208ac15f843f03ba259207ec17b0d2e1fd402640f1834e185c310803b029d022619284bd046d01b607d800f013e10fc0ee806d057e03c4074406d80da003c1008077887e20743248639060e068c437406d81f6003c0d3806d0dce1b042e4867f0386022448e80fd0dd901b6036800f01f601dc07ec2bf1301020e08088a9104e232203bc22900760dac21f881d00ee03f40418375026e05b2041c68d0db21c1c2f0808281fb177438286d501061a2a078c965045501de1fe838d02ae239c14d406d801e069c1fe841b01f6027c1a18403045603a403b86c10b9219fc37681c30122248426a876109ae1dac27985a1085a1ed407e883b00da2092074c2bf01d101de007835f0652100c1fe815b00ee05e42ca85b901e105e601d81a70d0e070c0b0c7cd124e130203bc03b06be07fc0fe80770cf5056e13482670dfe22dc34040f18806069c0788307115103ee07d815b080e24420adc15b01f703ec2038685080e1a44203800f03ba000c434844281f7003c0bc83cd00021bac39087190c8e1a1407d803b0e420dac36486fb0ba2020c0d8869e8107070c08081a707fa106c04488a911761d7422383050105053e0e1809111e503ee0e1810100021bac0d383fd083600ec1a181610b2a04b411585a70e2e0674043814f01f505e608186eb0e421c64323871d04f223ac1c6817b0b8e055a0adc001088104ae21f81030e45045620d81c306e61f0c27987610f0a111c1d88351024e065a078c1c506ca088423e811507760b840784115844211f40ad83bb11a2204c3fa88d881f70ca443987d08113169c2cf84fd0ed623640e0883b0315003e21f81dd0112003c07d868e801f022421f81dd022a003c1178407103e24c431c400f81120454162843f03ba04dc007812b103904560818089087e077434280fb880e08ba044c1030c0618341f080890c12085408a860f01121824372860b0bea068409b81c3057e181411485ff060e0dc407d85ef05e60c7a044c1150c1e17d421f894f068602242328179082904562fa81a1038618042fd85a9087e07742148869022a18244b282bf0c0a24742d3859f09fa1dac41d81c111b217cc0c581210c0d04562fa81c302f217d409683430bfe08ac0748605123a0c1c08a417983860afc30285ff060e094a0bbc9110c71040e0008407119d008e0818022827b0d7409e40078806001a0b9c469110103c620280f082d3103418e416186d6211a0aec3fd0419056e16b8284814f1004053403581fe00d20a7c3f3077d05362008830827b1004446413b88ba24f2094c3610ead045620482108223080c41f410f837e166a07cc40512e50256206809481c709843a040dd835e079206ac4030ecd000e426800280cf102403340c386660e6a055c0f3010202aa05ac77f093902be1d180ce8127128c33040898c1617d40038608810b09240b44083871e0e2c42140778fca0352037c03b028901ae3b6806a80db0e3c186406b87fe06d43ac4067850224aa032c2d9085d015610086c68097046c2ae40498ec21e142ce86d3088d00c62a387f2804f0fb4459401783ee194a000c43f03ba0a1c000801710ba19ca00bc43f03ba0a1c0188001045e0ffc20d82dd002e009c434842f0b2e151c2ff83eb0be21aac305846d0fe609e443a81e30f12181a013c0170023077400840178cee10fc0ee8287004e005a022c40104f500f604182f4802f08bc1f2822f0002183c1ff80f90bea21a40368016806300040188085069204040d3870b0dba17943a4841b05ba0ffc47783050616217c0d88055106500c611780010cee18343a48027883621a43b7402190d21d22000c397000200460d181a700070d6c31c40018cee009c1cb822f00220b4c001806510be00840004005895e0f2a000c4290402000408780e301ba10e400284650cdd0086213804b009e0124080817f03da13cc27b8785095e111c1d9802109be0b5416d82df010601fc14582910c8a06e428a84730972030c08a4021815e06ac01b82010c81001621d82d10e19000e1cb802700220b4c16f82db05aa001442f80030202080409c823104d600840468089087610e41c483a508ca00c40b9887f039100c63838401084e0b5416d82df1056126419584b7018600c42cf854f092e0a2419d4031884e111c1c181ad09c61bcc25787da8007109c0808201006213cc27b84df0f0a12bc11681cf088e07343a980930766000c1644031884e04040f688ab02f616c431c863d0c8609ac0468089053a1e9424c847b0b4e12dc24484e5018602bc0d6814d08e600cc3204005872e009c00882d505b60b7c080808300fe0a44100803103da13cc27b876109be1e14257822d0ea6217c21381cf0c8a111c14e800480630804148828b00fe020c16a82db05a6040442f8031027208c40108439007a1194383403d884e10ec05a83a508fe20fc4394031884e05dc0bd86430b6218e431e829d0b4e167c3c384970f76065c08987e68023040442f842711de0c140088031006a019c15b806e806b13dc27d84af0a8e011405740318202008c0248201046200d40bc81ed09e613d427b84fb09fa1e142a784c50a8e0c9c2228277027202d4094402382fe)))) (q (q (q (ReplayFast.packedGroup 6 0x9e01a802700d719fc01f86f6806b1a2c01f873e804f005c001808101e6003c01380070d21009e0018081001e00fc32987dd124e12aa00bc8e50025001e17381e9000e0a3427a40138006005c36e870b0bca0204079800f0002004434781e909e613d427b84fb09761d542578547004e1d0c055878105c60b7c3628035019201ec06c80cb0fe60a541658311002601aa013c45d0205005e0a0800301e6003c16f801703d213ec2a387f30de9005e0018017004e1d0a035c5390a6e14ec280847309fe126410b814b025e045a013c027000610dc00bc081001e1d2408184f5020d001e03581e88007000c0d3809f000e018c36340078282000e00b80030c62116c00781010c62005c00381e909f6151c317843905a61fcc31040078276104a001c0170006116c4c24003802e001c21c843705a60bb41c481b7011a000c05e80e302f60da408088e909f213ec287854707aa0ec433e8450817b1c343374003801e206c08d81d7001a14f41808002811b10e417682d311fa10dc007808d12aa04041c381e908a213ec1808618811b10e417688fd086e1ba44ab4007879a11744a3843705da001a032c37511a900fe08a808c806f00dc019803e802f01940078017017a1d14069c63f0ded02f600b8065022202662308287013e02640c7814f058d026637b803b0d22003c0b0873e802f005c032c065001e0454436876e80cb04ac1ff800f011a1a0433f810105ba00ec0f488c909ea13ec3aa80650a8e02f425480d30131053e230818f06ea0f0c1598822811b003c046826304ce22d2047c7d1011e01c209cc3fb0fe504ae095811502ed04ae007810103d213ec2a386df0402023431c411182221a3c08ac00f0227040424541118d1e1d24385808d801e000408082dd0ede07a41f7841f09e613d427d876100ca151c0cc853b11ea023418841038d3a1d22078c1af059d003e000800f0d2606f4353400f8022040c00780f0821f0b1c438400f801e116c4ad868e801f003c14081bb08aa114c180885f037a043c30b80f3010202ac2e984ad07ce17e2007c28103760244347845b10f21154180810f0c2e003c20086890dd2195a087c439086e0e1c4a5410390be06f434380f110be06ec0de868f08b621e422a8313120e10dc1c3865e81e303c442f81bd0d21032616f80c881f7099c07d40fd911e019a03bc4c900ee125a041c6ff010503ee13288b10dfd03c642f81bd01e2000434940f190be06f434781bb037a10840d883ff02020b743c6830108aa1184346879702ed020e36685d50f4901de1f88113033501963b580650eaa0ffc2178431105e202c20e825708f101961ff841f00c901b636b841b0e1d01260888338808300242c4403f832e066409981310fcd009e1cf8670801f02041374007872206a2000c0011309000e13c88b48003080400380030002040c32382bf0cee003c3d7861310be004431c87f1080e01042794001800e00040018027057e00fc00781a70cee10fc3d7885f084e23b41158373024216bc3e984f309ee0124262867f02ae1a32013c001000622240078001034e19dc21f802702061c740bd836d04f203f40808867043e0ed410d871a8003000400780030cee001c081864710be01b4232819e80db0afc3d78613035e1904080864f11d609e400887f1116a13dc27d83010a1a151c15a87f3043e0b4c07d82328003000c0368465000e067c03680030002213c3334001879a0004203813880db003c00386770006217c48c81a700da0afc3d780770c421eb4279867f080e010203bc2bf0f5e04040d3803b00ee18bc0d787ad119213dc04388fb02b501de21f80fd043e23b2036c919004e01b4081871c80db00ec0d3817b0105009e08186ea800f19dc001800f004e217c4448007020201da003c889034e03c4003806d0dd903c6394884b0d19001e0d3822911ba001c0f540778c920c1c3208229087e193c32688b306e60d3c29f87851159009e33b8003001e217c01386410dda216c33f406d82f6141c341402780da109c013846500ee19242028101060e23bc16984e90c6d01de03b84650f3901de0d3842700ee043c0784077909e19a2013c0770c92193c18386830202009a03bc1a70076246403b808382021fda03bc1a702f604e4425872880db027c04182c7087e01b4208872f0002191c38b81a710961a12036c12b00ee00043238717034e01b2041c43f12c6000437540778256000438e406d860e04041b84007887e1934003810112d60dc2001c985000601b40908672800701b408e8003083601b4007843f022a217c0df81b1002201dc476822b06e604043e984f3009218e433f803b05420b4c49a808280ef00440d8822900ed0456001806d001e0afc114885f0362004403bc07711ba10fc40e81b1037e1f4c45484f3060e1d8434387d10e4d01262038048800701b408e841b00da003c42f81bf0362000c3238101034e07a427987610f0a1a1420381150b3a111c3e8871d024e0ec438d837906a1000e0ee8001080e000c221411582f6101c44581150e3503ee104829e80db003c04f80fb029e01b20adc03b0a1a1e8411a40418f0a1d8421380410f7501b6036800f03ba1cb40ad86530d221af433b809104aa0eba0adc06d001e1cb421f895f034e1a440e180a381220ab44034005800a02b2036c0fb087e077403680a302b6) (ReplayFast.packedGroup 6 0xc5c2dd8091081a00ec0d285e70b6e03fc2558761033206ec05f40ff8492002405680ed01ea15d407f8516808f04dc2f385bb008e175c2ca813f0bbd011e08785bb034a179c06d8463026e009c124805f005e002415f858111ba031c1e380470fa201be0dd8452808f16ec09681a50492017c00484d909b61214259806f0ff605c42ba80470ab9043e2f388b901b5041e45c85e681b7009c2f182470bce044408785df0b960dcc2ed85bb01b601042f6805f00ba015c18c81070bae216c18740db8bce17b402e8009063209e408385d7060e02e416285810802083c140852305a60b743ec85ea817300242f3802b005216ec20380b901b604242f5857508360ff41c682e5117d044601385e300be09241e48247005e00b41aa80c7021f172c07c80410b7616542eb805d005e00ac18c82bc81f317b42f3805d005e00ac18c87831252175a042c0090222044c2c180010bd901261ac802f005a0d941a985de804f0f342f385bb00be017402b80290012009c2f680010b82205408885b3010a154407c80c70b96067c2eb85950b560b1402440f98bce009c2f68001079a002440a86e2810b009c2f68001079a179c0048815021e009c2e585e70bda00042e081110b6616ec2e6801f010a01040d287cb0042176a042c5ed00020d0c1e685e70012205401f82c30bae088407c8977010a176a013c5e7005e002423088f7018e04542e580270ed216043cd85db020622e43db8575058617ac17385d7050204f2013c009022a172c08985b30b7600bc2f388f7018e118402085950bae009c2c0812b0f96176a095c5bb034a173400f8020822f179c2dd802f008203a42ca85d6822b00242c1802f0bce16ec08988f7018e16cc230805f00ba015c3cd85db0b96045402085950006175c0138550822b16ec00485830342179c123805d082a0b0c2eb831709a6023a089c8e50bcd04462f3837d005a00a40c6410f8dc6177a078c2e901e1041e017802b0579040e0848029005602c207fc2eb05e2094207bc45f087103ce1c683d281e30bbc12840e39042061445740db81a6105206cc45b1235035e4a887f281a7119c22d822e81970b0415040c9858a106200cc2c50031031e336811f0af902fe2318454817b018c011408f8442023a00cc25d00320a8a01cc03902fa051205bc329041e10041b587eb0f9901fe18480bf05620d3406d402180761f34261801b86d60a64200854f0eaa011400d807f004101be1b2806e81570244296892502a2115c158407785ba0ffc203841b060e0a0405180910a6215ec0e981d101fe14d429784950f0e1d5403b880e813b0f14478883681331ffc21540198032012204bc7910ed100d6080803480871eac02180c4811b0a4c2908761032e066c0dd80d708b2096c04b407b848e093c1d64079857e0a7a034c00100f219c2024c09d016d00fe015897c8047000c011803f00260124323806188b6241c21b8439072a0ba427340138092004c324865310be06c431c81bd0225004e034803f0092194c42f84210362027c31c81bd0026192c03580610c9d01ae2308026802701a401f82a9002501a600180490c8d018625a81010ee1012608c8022807f008c08c8650807b076422a4023804618da01ac279106a2292013c2bf031e08ac0744023804600d4338802701e600f432b85af10be06f42458668807b000c04f8667057e1e8c4a680e8806b008c01a86150ce606d4330858f071a04743354035921e19c2013c0230c29003e229800f08a9008e00180230ce2116c21c82f30882191a011c6570ce20404001895b0cce19cc31b88e510d207a442f866f09e613d421087610ed612d4403866b002704742d98649057e0a8c10c8204801f0c041d888b68007000400980030d4e06c43a680f1035e18d4007874b122a008c48686550c7e1be2011c465120a10e438a843680270044009402185b60b5414780488027009c00980030046116c21b83890872241c010800f10be16bc0d7884f0dd20e54309862f0c56156c080817b06d20b340f6888708a1009e009802308b610e417680c7086e241c010800f01c6009431f8092804b1c340d483910cdd008e0108013001e194433880170e8618fc37a40218026259c143809f0042043c001845b086e241c42f85af035e213c1ca881b0ab60c4c0eb40218026259c22d843905da10dc1c482d3120e012c37483950e1a024c4aa81010fe6083c1b3833d0a85005e22e87508027005c009800301ee04643a28653001e034a009c0170e92000c00980990ca5005e43480028027239401040038022000c00080130e8e005c32a84eb0df1005e00080031229004e00080030e9600040018693007e1d344278674800f01a421b40038022009400b801300060204079800f004e001c01a845b1036008a013c025002e004c143809f08c20b1c0c740258026000c035802700470b7c079800f004a018437986410dce008c0f484f309ea13dc3b08755095e16fc01e88570cfd009616f80f3001e04e43278699004a1cca013c06b002e004c013881a80d7005c0a78012806b03cc348872d0d8a1f5c0f44017802e004c001808101e6003c0138413000e14ac0eb830105be00c63ca81e8804f004c001808101e6003c000845b03d2001c03584fb121a0b7c0184017802e004c0018027006a213c330866b0d3218da01ac4610f35)) (q (ReplayFast.packedGroup 6 0x2401581dd08c6119c40a85690b1600842c480770afe0b0c15c407788360b7414087830f7a01ba010c0090bce118c2b484670b16106c16e85bb080e077440a8279005e17142e6801f005606940b1807700de15fc1da8809090d001e00480210b12015c02f805d0aa2179c29e800702061f7c2bf41038bce00242b280490b760a040958221020600343cd85730802083c04a897700cf15642af80670eaa144418d41038b7600242c181a10092040a095c0090b0600042b485650b76068402485e7005e041c006810384f205ec0048583000215a42dd805f00ba00a401580b110be076407681bd08a60ec44334007801200842c48565000e214c2b940078012015c02f805d0aa214f40a785e700120b0c2bf8281041e100402480270b7600bc01681030aea0b7c14985210a4e14943b2875b0a1e150c04a8145001a09e40ef8569022e094400381f902e2217c095858b086e10e41c482cd112a0f5a003c00904f203b43d380070b15053e20a85e6804300242b2802102421572010c00900ae017c02e85510b7606942f385cd003e15cc29e814f001a00840a2414f841e00ec02485cd003e006e13c82390036142a0a5c5950afd031e04285e280df176c03780c6828b1b8c063409d813a031a032c065018d050647180c6827f086c063413b91ba031a08bc3c5018d045637280c6822724c406341118686224a087c81b018d041e47b80c681ff236c06340f982da031a075c34306fd036e1b980c681730ddc063407986ae031a023c353018d01061a1822a807b0dd406340378f32031a013c5cb006e009c12f82610bce017c02e8057007a154403c85d7008e178c00280f90081001604f80090b0603ac008817b00760012020c0470bc617ac13c80370b76179c02b805f00ba00f42a8802704c2097c03c85d701220e24124802f005a02342ed83ab06ce023c2ef80410b66069401d80ff0962143c1e983b106ad01062f3804106ee2122047c08d0bb60d9c04f85e70b7600242ca8783044216cc2b4806308c6036a046c5e70b76002403780c70b2a1e0c2d9856906f60442037c5e7005e00b44a940478bce015c02f805d007a154401b809f005e00b404285b3022e177c1ba8352807b009c01e808f0bc500f601b8027007a041c2ed83cd0852058c1d581190b6500f601383a70b6d00de00482470bce00bc2d580370b6601bc2c085cb007a023416185d70172178c08785db02262374023410f8b960a0405c85e30092009c1c480d9020f17ac07cc3a90b6d0366107840105ba1ef411282928173009c047c3a10b6d02362d585e7001200dc2d9806f0b02172c01e81dd004e0e24123805d005e00ac08385ed06320aec2eb8307011a178c40a839d0732063c2f585db018e106c3c5408d820e17b42e585e7005e0f3413c80f90bbe086c05c85da807b00242c180010ad216ac08a803c80df009c12f82610bce0b14153403780be017402b803702721542023c0f9018d00de2f385cb010a178c124824700be00bc016808f006e179c0428249048e017c231810700de043a01bc009004e179c2e580850bc60e24124824700be160c097800106ee0dec2b480c7078e176c24e80d90802083c2aa85eb02b20b74416892c804f092412385e700be002401385e3008e16cc01b8583000215a400885ab025e0d641bb837b018e0f1c2ed85cb01b217ac1c681390b0202342b081e10aa504e62f3802900561ea206cc87105860362046c20f080209e419485bb0816171400f82dd071a24b4350812907ee107c20e83b7068a0232097c05f00ae00b401481908023002400085690022008a01bc0370b95044642485e6806f091c02e8037062e175c02385b30bce009c124805f0082118c03783c708a1036e2f388750bb601bc06385bb081a02ac2a683368083178c2f3805f005e00b42f683c90f060102047c3c901f2010646385de806f011c2d985e70082118c03785cb006e16ac161810680df206c2f34037804e178c2f380470b66010423188750bb60d9c004819f0b02083c20080c706520ce42dd80090bce0104231805f0492009c1e380c70816178c02385b310ea176c1b3819f0b02083c13c809f00c617142e6854d0aaa1d84288823900de00da020c5e7008e16cc00480270bc60924123805f00ba00bc0168029005617b41e483190572231c42a82c3018e160402085cb076a023c2078149030e16da047c009004e178c13c80470b66179c43a85db0fde04a42ba838d0fc217aa023c009008e160c01385e302f616ec0d085cb011e00ec088805700be017400185510bce0afc06d41118012011c2c1808f0b9600ec01385e302f616ec0d0802f00560ae406dc5d7000b16ec048805f00ba015c0808005037a0c3a047c047004e16ac01ec03f0b9604dc12482470bce017c01782c3007a176c46e83c70012160c02e8317000215a402f81d908b100f600485830bce091c02e82c3062e175c2dd81a1007a137406381bd011d00f62f380090b0600042b4805f00ba00bc0168353081e00f2023c0270bce036c02385ab0226176c08382c30b96179c2eb800911ae160401385e309ba0444095c28105ba10843de41138bce118c124824700be1e6420a810f878e0b0c48d40478b96027c2f380db004e178c0178009008e176c08780e90b02058c088c7b70bd5043e087809f058e175c06d824700ba) (ReplayFast.packedGroup 6 0xd94373406f8e1601141fa83ef00de157c28880990e26029622d807504ca098c3ef86e7099a180204cc4270d3501d603a80898232198a03ac04500ea02b405280ea80eb02b4052870701121c2c37f804504d20dec32186e70f061c4c03a845b0ada227c35787b7087223f41c98111013102b6385887d0e2600043fe86ae814b1c2c052837902e61abc000887d0e25029638584650112011437f84090e020ca4037855f0a66029437d80ad06fa1b9c32180770ed21802056c8850e1502961338265116102263858359011222143834089808a0d8437340758812099c1328074808b1c2c02287130dce08fc11e823b00a6014402789070f66116c169810f086e190c1c480890df60454383836d014a00dc2ec40a58802083c1328263014e0fe4350408985a608fc11e823b00a60144027826704ca017417482f30c0202643f4832107221c1a022c0a50dce099c13282630e1600043578467021e1ff40a2864306b21c1c02286fb0ed2180401d8711011205c4055c0ed03f10116134826504c6083c294823307121f6428582d30089029611f804f00a608ec11e80510bb20004357870b0147119c01b4009880e002203fc07f0171026e22d8036808f027c0234099801613c2046c26704d2142428687850a86029404686de811f023c15880910d01023e296834d0a7e168436f806d011b040438984630d5d021e214800305ba1abc40884630a7e1c4c3c2806c80fb01f4380408584ce099413182c505861bec37f82dd0502120a03fc26904ca098c1ac837d06f61c1c380838d0652155a03ec26904ca098c194835d041e22ba03bc26704ca098c01d8365046e142403ac52d0eca0aac1fc806f84ca09a41a3406382ca04d202fc0ff121604fa02ec2c5038d015e14082590129012607f890b0275011e09b80bc8087026c07380df03e900160028122807f00140214039800a0752019c00511fd00be002810a805b00140c4402b800a20f2014c0051001009e002824a804700141264021800a091200fc00500e9004e00287aa802300143e0400f800a0914125824d0782001438180010ad2008c008858b0006160404f824d040e13742c2800f01d224cc2bf80dd02f61574427800c8023027c2c380010ad200440d380630ac900462c28207013e000c2c08587000203a42bf8091085215a400981370a7a040401d80110b2a02b400680f901b612c40bd836d04f215cc28788d28023161404f820700d6052c083400f800a0914125824d0f660f02004c4270396081c3b087850b3a1eec3e88807024e021c03c857f057a0ec4180844e800f0b741ff8367041e0e3406c83f707f20262002c0090bce001409b80290b1200442c18007004222e42b44007800a179c0048137005216240088583003e017c02e840f000e10fc2ae81db1031001e00f85e7081e002400281370052162400885830a7a031c13c800706f615cc19483590b76102c2b48063004e00e42bf809111f20884047800f018204cc09880ab0b1606ec25585091282217c4618575006603d4362807f00fa07ea013c5e7003e103c004800506f615cc063802707120e3421b858a804f00242b48027000a179c00f805700be01742a8853d018e09e41bd85730252001a013c009000a179c00f853d06f615cc02b805f00ba1544107840100520b1c031840f018e09e4003832906b216ec2058027076225741288453037600ac24e86a10a9a0d14432402b8bce007c2078009000a0dec2b980c7071a162c3f1855c8053002400280c70bce007c29e8279000e0dec2b9832906b216ec205805f00ba015c01f82c3058a103c2bf85510f060884107828101c615a2010c009000a14f400380c7005e00ac3c182b90afd007e004801f000a00b40148149030e157200fc005010a04ba003c0050bce00bc01680b9008d0016004853d0012007c0068005000e00e42bf85e70aca16ec09c85890b2a051200fc005000e00242b280390afe179c01385bb005e00b403b858b0042160c00f856911ae16240d2808d0b2a15cc10e811707fa0e3412880490376217c210880709aa1dac215884905a60cfa024c5bd0549007e00480770b1609e400280070aca01242dd80390afe10342f385c50b9a007c20d8783060e01bc3b483fd071a162445f8863034a024405182d705c20ecc1dc883903a61e9203bc0050b76002400380390afe179c2b280770ed2248c2c44077801201dc2c18007007215fc2b285e70b7600bc016856911ae16242ca811701e203da03bc00904f200140038565009216ec0d0800102f601dc2b488a50762227c433857709a6151c2a440058b76002400380390afe10342f380b30162162c23380d3000a1622059c5e70012003440a8461000215a2058c0070012159402480390afe179c2dd802f005a09e4010858308c615a4203841b0f060c1c037838d10c60ec403c40398bce00bc01582bf0571008600482790aca012400385bb034205ec010807703de13dc27c84c50a1e227c1ed8381071a01bc09687bf007201dc01081ef09f6151c00485e7005e171400f80d705c222cc1808855060615fa03bc0090bce00a401580ed0202162416280b2804300240d884dc800f00242b285e70b76017c02e8057005200ac2a880070a7a00842c181a10002000c2b4858908b611842c5800d05ba05ec05880ed10d2035a010c5e7005e))) (q (q (ReplayFast.packedGroup 6 0x19c400e865b06da004c01d8279003619cc32e8015006a199c012819f0a7e152c2a185450cd21d84244850d0a1e230c01b866b071a0bfc0b8817d03e2195c0dd81a501de006201ac853048500c61b68013007609e400d8673047214342a18025000e0222012c667004a0b4c002c0050549009600e865b0ce2199c0cf8669026e004c3f981df01da03d433a861503e6214c01f8124803b004c00080470cea18dc0bd866100760db400e836d02f6069c01a401d8026011c31b81010af213f402681930cad006e21480690036196c0008013013e000c333879d008e18dc0d386710cea04043d98907086e0b4c17480cf070e114443c85af060206ec018401b8036080431b401b8026006c30a80f50ce200f4335842900d2027c09b855d0cc200ec01284150082199c15f86690452195c00e81a50b2a024447e87c70fda002c0b8809d03e207e402d807480830b7c0408314804b006c30a8671007a19ac2148069002619bc03f843708720e2401282e90cce02d43b9401b8026012c31b803d085201a43ce8437128a199c00d8024807b19c4497842900d2010430a80130c6e195c0d28439086e030c01e82e90cce173c3304041886e10e4176803d872602ba009c01300ca19bc03480710cce17cc33880450cb6118c01e866b00be196c231867508360b7420183b50cc2020c0208279058622f424340458cae00f433585f3008a18dc338801300d20194337804900da217a01ec01300d20194042866e8027004c32d803d00e2199c02c86750ce217cc022863710fa0d6433080670cde09e43d887b3120e10dc16983890b860f6c30a856f05da1d542a780cf0d9e0e4c33540678be619c43ef86690cae01c433380450c6e05143cd866b0116100404340138ce2195c2f980450c6e004c033807e802701c42f98671007a016433a808d002601be3d9890700de1eda046c09b011a1ecc48387b705da255a046c439120e044417c40598ce200f403885f3008a000432d87df00b200dc3e5897a80b3199c21f80590cae199c33584010fbe19a418384070cb2244c460866080b30b4c16f8615021210f40f9805903f1022e44c803d807a0226429866a807b00f4339808580e2022201ec0710cce19cc2f986710cde021416182dd0cd21984140879b0cd6104c09e803c810f0a04330866b0486238404a4085882a19c2038c5f300ba19c2034c6710ce601a444e406580e219c2022c671008a0df41bd866f0cc219ac0328675010a2274003805d0ccd01960328671008a0dec335837d129a0d64000865b0cde0ed4201866104f225ec16185fd0ce60e3420d88bd10c50116338804510fa19d40348412808b19c40328673008a022c32d80870cce03244808082810f023433a83fd06660b74043866f08d6198412189590cd20a0418380fd052502362318084811719cc0228671000219d404284610f1e19bc044c667010f001c330408388d6118c4bd867480cb011433086710226199c0418673000e19bc03286750002196c235810e810719c405c887d010601a433a40858ed221d433086670cd6021405c806510fa19bc0038672810b21d4335866106ba0ca43b486670802090c47287df0cde19a40038221050209e433980a7086a1a82023c0470ce1020e0878670808f0004023867480cf019c038c46108d619d4000865a80cf1f7c334866104420d943cd87690cd6199c200820f00e2225c140806680ff11ac0a2407d81421f8c4a1843880ef016c086407581c20432039c7b90ef2144a009c109007207cc0098073018901be1d6824f05f101b60d881bd0342131c0f3406b88be10e43f188de80a706944224019803205a2028c01902b9013e00c808a8037006433583690b6a090c330803b0035000e2f980030cb5011608e86ca80331c2c00c86fb008a1c3c13486e700ea013c02882dd00fe2044321853f0a8a1e14287806d0e26118c23086af113e1c1a028c04f00ea0d6437380190df60114387826504c601ac32182dd102214fc2a1852d0a1a03ec11b87df00761802027c3f300ea1b9c022870f00321bec1ff823f047a08ec0298051009e099c13182dd0a46083c2ec806f01b501d637380450e1e006437d83ff047e08f411d805300a2013c133826305ba20442a0875500ea0fbc1f9874f117e148c2ec838904120d0203ac41300321bec022870f010e1804042841680d7006437d810f10ea01f200cc70b00d601d400c807708261bfc300826704ca1c2c022808e80ef006430086e700ea1bfc035870b008a1c3c134826504c60d6403f8643007601dc11b803d01b6143438387010ae203ca00cc0750e16025c00c40758e160afc373826504c601d43c780cb05460d6416982091052204203ac70b057e01ac022870f0c0201d4321807f082d01d638582bf00d61b9c01d88c50dce1c2c022870f04ca098c11b808d033d01ae373870b047e08f411d805300a2013c02e860100de01d404182bf0282190c01d8681080e1c4c03588b90e0e1abc1b6817b0e2101d6206868080df102c34040458112190c04c806f00ea099438580ad0e0e029435784670fbe180437386970a1214343c28571008a099c13482630d860f4c38983890f6d029604c870b015a1c1c1348263000205ec38983d902be0292056c70b008a01d423286e704ca098c3cd819f0e021bec194820f08021df43504099808a) (ReplayFast.packedGroup 5 0x116c3d98017086e0d64169800d071214f40bd814d0ade0bfa002c00500ba0024100801108c600ac00187b7004a00d40cf80ed120e00cc174802d034a10cc04981f1012200ec0dd88168013004400c800f006e0174233801b033e00f417482ef0016081c0048584807b059c00cc01100060012008c00f06590006000826c801f017400a800f0b1100262098359002a217c02a80230b1214f42bf81a50b2a00ec004814509820062001c011000500de03e8002806b01ac0014017802e000a019c061000500a601480028063054c001402d82aa000a015c02b00050096012803111f90096016802512c200c4265402d80660ba4018802c806700c421c4025806223f421b896107220e1c30680250826245c0cf80eb045201e409a806302d607c2018c4670c1900b6306802591fa10e42fe8413004a00b401880db099604444b04031805a17f4209802500620d8c0374031806210e2016c439005a00c614b87e30be500b62ff85fd0826009400f85f50c2217dc0e5860b08260d6421b838904f201cc051836300f5009621b828307be0f7400f81f103f20b1c070895d00ed007e21c88fd05f10076427800280371f8c00140198286051c093817100f21afc0f84015823e000a008c2d303ba0044231801500ba047c090805510ba008401188150ae615a4013858907fa0e3420d82fd0856232c2c6885f034a0022008c011002b047c00c4011802a01740cf8011003a233c01c885f00aa047c2b4801b0b11007608f8021004e0bf2008c05d0306007c008811f09ba02fc00e4015805a217c00a805d033e007602a811f0ad216242c2801b90b615fa00ac1f303f200a4072801505f50066010802705ed00560a980cc8027102c02b40038ce2004c00d867300060194337801508c6196c023863710a219ac3e4885e802b19c400d86750cae19cc009801505a60b7433380551206196442d8668802b157400d867300060194429866b07fa19d420d866f071a10ac2c687650cae004c32e85b5023618dc06a80510cc1000e00e8637002a19bc3388013013e006400181450f9619843358657002600ec0d280b6803b19c400a875f0cdd006600a866f0ce200643af86368033199c3308019002a19bc3388145002619a42ca86568033067c33840158cc2007432d83cd003619cc0098671002a18dc00c866b071a001c333819f021e25ec33a80330072185432c81b30b1d0066338801510ea18da00ac031006a0054018801d0cb619c41b68013007609e400d86730cba199c012819f0a9615042a185450cd212242a7850d0a1e230c01b866b07fa0e34368821305fe05c40ba817d009e02ac05440158062)) (q (ReplayFast.packedGroup 3 0x15cc0028581000615d434c853c800700040058003001a00c4014810501a100360008201002a15942c280090b1206941038027000a16040fc81f10072010c08281bb04da0c6415782bd0afd002e0008015001216240108023040e009c2c282010aca217c0028467003a007c21b8709005a07e40f88039005e09b40b5816f00a601e2004c001002a214c2b980270b0a08042b2885f000a0024233801f086e042401681f88013160420081dd0b16108400380bb102a01fc3ef853d002615fa003c0070a7900060008853002a15ca000c001000a2242000c32d00aa000400a886910be108442c853c8003000400a858b10fa) (ReplayFast.packedGroup 1 0x985000a00040ee8853002a16042b9800b0b16000c00388148007005410085650b0a00242c481a510a6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1954953 : (runProg 6 (evenMask 217) (s1954953,get4 s1954953 0) p1954953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h44 h48 h60 h64 h74 h90 h92 h94 h100 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u89 := (R (R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94) u122 122)
  have u82 := (R (R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94) u122 122)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u81 := (R u89 (R u82 (R u65 Z845 65) 82) 89)
  have u18 := (R u82 Z864 82)
  have u25 := (R u89 Z1235 89)
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have good : Claims4 f s1954953 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u37 (R u1 Z1677 1) 37),(R u57 Z2954 57),Z3949⟩,⟨Z453,(R u57 Z2067 57),Z3331,(R Z4039 u91 91)⟩,⟨(R u48 Z777 48),Z2382,Z3635,Z4120⟩,⟨(R Z1205 u22 22),(R u37 Z2703 37),Z3839,(R Z1205 u22 22)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1773,(R u57 Z3112 57),(R Z3968 u100 100)⟩,⟨Z551,(R (R (R Z2166 u74 74) u105 105) u122 122),Z3413,(R Z4061 u93 93)⟩,⟨(R u90 (R u82 Z908 82) 90),(R u48 (R Z2457 u44 44) 48),Z3707,Z4138⟩,⟨Z1399,Z2795,Z3883,Z1399⟩⟩,⟨⟨Z247,(R u37 Z1883 37),Z3225,(R Z3987 u100 100)⟩,⟨Z609,Z2253,Z3508,(R Z4079 u100 100)⟩,⟨(R Z993 u18 18),(R (R Z2588 u113 113) u122 122),Z3759,Z4161⟩,⟨Z1559,Z2829,Z3910,Z1559⟩⟩,⟨⟨(R u71 Z330 71),(R u101 Z1939 101),Z3295,(R (R Z4005 u22 22) u100 100)⟩,⟨(R u71 Z739 71),(R u48 Z2343 48),Z3591,Z4099⟩,⟨(R u7 Z1148 7),Z2653,Z3792,(R u7 Z1148 7)⟩,⟨Z1618,Z2906,Z3931,Z1618⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1712,(R u57 Z3013 57),Z3955⟩,⟨Z496,Z2122,Z3339,(R Z4044 u91 91)⟩,⟨Z796,(R u48 Z2389 48),Z3652,Z4125⟩,⟨Z1222,Z2753,Z3866,Z1222⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1813 u100 100),Z3158,Z3972⟩,⟨(R Z568 u44 44),Z2170,Z3427,Z4065⟩,⟨Z919,(R u57 Z2490 57),Z3713,Z4143⟩,⟨(R Z1469 u25 25),Z2799,Z3895,(R Z1469 u25 25)⟩⟩,⟨⟨(R u7 Z303 7),(R u101 Z1892 101),(R Z3234 u64 64),Z3991⟩,⟨Z675,(R (R Z2275 u100 100) u112 112),Z3515,Z4085⟩,⟨(R Z1021 u92 92),Z2616,Z3763,(R Z4165 u60 60)⟩,⟨Z1564,Z2856,(R Z3915 u100 100),Z1564⟩⟩,⟨⟨(R u7 Z340 7),(R u37 (R u7 Z1974 7) 37),Z3305,(R Z4009 u22 22)⟩,⟨(R u71 Z749 71),Z2361,Z3599,(R Z4104 u100 100)⟩,⟨(R u71 Z1165 71),Z2660,Z3823,(R u71 Z1165 71)⟩,⟨(R Z1629 u64 64),(R u57 Z2915 57),Z3935,(R Z1629 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1727,(R (R Z3099 u122 122) u123 123),Z3959⟩,⟨Z503,Z2136,Z3359,(R Z4048 u91 91)⟩,⟨(R u1 Z823 1),Z2408,Z3658,Z4129⟩,⟨Z1232,Z2781,Z3875,Z1232⟩⟩,⟨⟨Z155,Z1831,(R Z3182 u64 64),(R Z3977 u60 60)⟩,⟨(R (R Z593 u74 74) u92 92),(R Z2195 u44 44),Z3436,Z4070⟩,⟨Z932,(R u57 Z2506 57),Z3719,Z4153⟩,⟨Z1504,Z2806,Z3899,Z1504⟩⟩,⟨⟨(R u7 Z315 7),(R u101 (R Z1904 u69 69) 101),(R (R Z3258 u123 123) u125 125),(R Z3996 u60 60)⟩,⟨(R (R Z704 u74 74) u94 94),(R (R Z2325 u105 105) u125 125),Z3550,Z4091⟩,⟨(R (R (R Z1075 u69 69) u81 81) u93 93),(R (R Z2642 u113 113) u123 123),Z3778,(R (R (R Z1075 u69 69) u81 81) u93 93)⟩,⟨Z1571,Z2875,Z3921,Z1571⟩⟩,⟨⟨Z360,Z2011,Z3319,(R (R Z4014 u22 22) u60 60)⟩,⟨(R u48 Z768 48),Z2373,Z3613,(R Z4109 u100 100)⟩,⟨Z1182,Z2674,Z3828,Z1182⟩,⟨(R (R Z1654 u92 92) u94 94),(R u57 Z2920 57),Z3940,(R (R Z1654 u92 92) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1758,(R (R Z3104 u92 92) u122 122),(R Z3964 u93 93)⟩,⟨Z519,(R Z2141 u44 44),Z3386,(R (R Z4053 u93 93) u100 100)⟩,⟨(R u90 (R u82 Z901 82) 90),(R Z2432 u112 112),Z3670,Z4134⟩,⟨(R Z1364 u25 25),Z2791,Z3879,(R Z1364 u25 25)⟩⟩,⟨⟨Z160,(R Z1844 u44 44),(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z3982 u91 91)⟩,⟨(R Z597 u92 92),(R (R Z2220 u105 105) u123 123),Z3449,Z4075⟩,⟨Z976,(R Z2565 u18 18),Z3753,Z4157⟩,⟨(R (R Z1526 u22 22) u26 26),Z2815,(R Z3905 u91 91),(R (R Z1526 u22 22) u26 26)⟩⟩,⟨⟨(R u71 Z320 71),(R u37 Z1913 37),(R (R Z3263 u123 123) u125 125),(R (R Z4001 u22 22) u93 93)⟩,⟨(R u7 Z723 7),Z2335,Z3577,Z4095⟩,⟨(R Z1126 u94 94),Z2647,Z3786,(R Z1126 u94 94)⟩,⟨(R (R Z1600 u91 91) u93 93),(R Z2884 u64 64),Z3927,(R (R Z1600 u91 91) u93 93)⟩⟩,⟨⟨(R u1 Z392 1),(R u48 Z2028 48),Z3324,(R Z4035 u91 91)⟩,⟨(R u48 Z773 48),(R Z2377 u112 112),Z3617,(R Z4113 u100 100)⟩,⟨Z1199,Z2684,Z3832,Z1199⟩,⟨(R (R Z1658 u92 92) u94 94),(R u57 Z2926 57),Z3945,(R (R Z1658 u92 92) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u37 (R u1 Z1678 1) 37),(R u57 Z3010 57),Z3951⟩,⟨Z455,(R u57 Z2074 57),Z3333,(R Z4040 u91 91)⟩,⟨(R u48 Z778 48),(R u48 Z2383 48),Z3644,Z4121⟩,⟨Z1210,(R u37 Z2716 37),Z3841,Z1210⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1787,(R u57 Z3116 57),Z3969⟩,⟨Z558,(R (R (R Z2167 u74 74) u105 105) u122 122),Z3417,(R (R Z4062 u60 60) u93 93)⟩,⟨(R u90 (R u82 Z910 82) 90),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3708,Z4139⟩,⟨Z1400,Z2796,Z3884,Z1400⟩⟩,⟨⟨Z284,(R u37 (R Z1888 u5 5) 37),Z3230,Z3988⟩,⟨(R Z621 u5 5),Z2259,Z3509,(R Z4080 u100 100)⟩,⟨(R Z994 u18 18),Z2594,Z3760,(R Z4162 u60 60)⟩,⟨Z1560,Z2837,Z3912,Z1560⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 (R u7 Z1962 7) 37),Z3297,(R Z4006 u22 22)⟩,⟨(R u71 Z740 71),(R u48 Z2344 48),Z3593,Z4100⟩,⟨(R u7 Z1149 7),Z2654,Z3794,(R u7 Z1149 7)⟩,⟨Z1623,Z2908,Z3932,Z1623⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1723,(R u57 Z3014 57),Z3956⟩,⟨Z497,Z2124,Z3341,(R Z4045 u91 91)⟩,⟨Z798,(R u48 Z2392 48),Z3653,(R Z4126 u60 60)⟩,⟨Z1225,Z2758,Z3868,Z1225⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1814 u100 100),(R Z3179 u64 64),Z3974⟩,⟨(R Z569 u44 44),(R Z2191 u44 44),Z3432,Z4066⟩,⟨Z922,(R u57 Z2493 57),Z3715,(R Z4144 u60 60)⟩,⟨(R Z1470 u25 25),Z2801,Z3896,(R Z1470 u25 25)⟩⟩,⟨⟨(R u7 Z304 7),(R u101 Z1898 101),(R Z3235 u64 64),Z3993⟩,⟨Z678,(R u37 Z2291 37),Z3524,Z4086⟩,⟨Z1036,Z2618,Z3764,(R Z4166 u60 60)⟩,⟨Z1566,Z2858,(R Z3916 u100 100),Z1566⟩⟩,⟨⟨(R u7 Z341 7),(R u101 (R u71 Z1997 71) 101),Z3308,(R Z4011 u22 22)⟩,⟨(R u71 Z751 71),Z2362,Z3601,(R Z4105 u100 100)⟩,⟨(R u71 Z1172 71),Z2663,Z3824,(R u71 Z1172 71)⟩,⟨(R Z1630 u64 64),(R u57 Z2916 57),Z3936,(R Z1630 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1728,(R (R (R Z3100 u92 92) u122 122) u123 123),Z3960⟩,⟨Z509,(R Z2138 u44 44),Z3382,(R Z4049 u91 91)⟩,⟨(R u1 Z827 1),Z2420,Z3663,Z4130⟩,⟨Z1358,Z2784,Z3876,Z1358⟩⟩,⟨⟨Z156,(R Z1839 u44 44),(R Z3184 u64 64),Z3978⟩,⟨(R Z594 u74 74),Z2201,Z3437,Z4071⟩,⟨Z935,Z2541,Z3722,Z4154⟩,⟨Z1510,Z2808,Z3900,Z1510⟩⟩,⟨⟨(R u7 Z316 7),(R u37 Z1906 37),(R (R Z3259 u123 123) u125 125),Z3997⟩,⟨(R u7 Z710 7),Z2329,Z3572,Z4092⟩,⟨(R u82 Z1114 82),(R (R Z2644 u113 113) u123 123),Z3780,(R u82 Z1114 82)⟩,⟨Z1572,(R Z2880 u64 64),Z3922,Z1572⟩⟩,⟨⟨(R u71 Z363 71),(R u48 Z2022 48),Z3321,(R Z4015 u22 22)⟩,⟨Z770,Z2374,Z3614,(R Z4110 u100 100)⟩,⟨Z1187,Z2675,Z3829,Z1187⟩,⟨(R (R Z1655 u92 92) u94 94),(R u57 Z2921 57),(R Z3941 u22 22),(R (R Z1655 u92 92) u94 94)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z1760 u100 100),(R u57 Z3106 57),Z3965⟩,⟨(R (R Z540 u73 73) u91 91),(R Z2143 u44 44),Z3388,(R Z4054 u93 93)⟩,⟨(R u90 (R u82 Z904 82) 90),(R u48 Z2437 48),Z3689,Z4135⟩,⟨(R Z1365 u25 25),Z2792,Z3880,(R Z1365 u25 25)⟩⟩,⟨⟨Z161,(R u37 Z1873 37),(R (R (R Z3209 u94 94) u122 122) u125 125),Z3984⟩,⟨(R (R Z598 u74 74) u92 92),(R Z2221 u123 123),Z3452,(R Z4076 u60 60)⟩,⟨Z977,(R Z2566 u18 18),Z3754,Z4158⟩,⟨Z1553,Z2817,(R Z3906 u91 91),Z1553⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1932 101),Z3291,(R Z4002 u22 22)⟩,⟨Z728,(R u48 Z2340 48),Z3578,Z4096⟩,⟨(R u7 Z1135 7),Z2648,Z3787,(R u7 Z1135 7)⟩,⟨(R (R Z1605 u91 91) u93 93),(R Z2885 u64 64),Z3928,(R (R Z1605 u91 91) u93 93)⟩⟩,⟨⟨(R u1 Z398 1),(R u48 Z2029 48),Z3325,(R Z4036 u91 91)⟩,⟨(R u48 Z774 48),(R Z2378 u112 112),Z3618,Z4114⟩,⟨Z1200,Z2688,Z3833,Z1200⟩,⟨Z1659,(R u57 (R Z2929 u25 25) 57),Z3946,Z1659⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u101 (R u65 Z1692 65) 101),(R u57 Z3011 57),Z3952⟩,⟨(R Z461 u26 26),(R u57 Z2076 57),Z3335,(R Z4041 u91 91)⟩,⟨Z787,(R u48 Z2385 48),Z3645,Z4122⟩,⟨Z1213,Z2722,Z3854,Z1213⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1788,(R u57 Z3117 57),Z3970⟩,⟨Z560,(R (R (R Z2168 u74 74) u105 105) u122 122),Z3424,(R Z4063 u93 93)⟩,⟨(R u82 (R Z913 u81 81) 82),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3710,Z4141⟩,⟨Z1402,Z2797,Z3885,Z1402⟩⟩,⟨⟨Z290,(R u101 Z1890 101),(R Z3232 u64 64),Z3989⟩,⟨(R (R (R Z651 u69 69) u73 73) u93 93),Z2265,Z3510,Z4083⟩,⟨Z995,Z2613,Z3761,Z4163⟩,⟨Z1562,Z2843,Z3913,Z1562⟩⟩,⟨⟨Z334,(R u37 (R u7 Z1971 7) 37),Z3301,(R Z4007 u22 22)⟩,⟨(R u71 Z745 71),(R u48 Z2345 48),Z3596,Z4102⟩,⟨(R u71 Z1161 71),Z2657,Z3803,(R u71 Z1161 71)⟩,⟨Z1627,Z2911,(R Z3933 u60 60),Z1627⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z1724,(R u57 Z3015 57),(R Z3957 u60 60)⟩,⟨Z499,Z2126,Z3351,(R Z4046 u91 91)⟩,⟨(R Z806 u112 112),Z2394,Z3654,(R Z4127 u60 60)⟩,⟨Z1226,Z2764,Z3873,Z1226⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1819,(R Z3180 u64 64),Z3975⟩,⟨(R Z571 u44 44),(R Z2193 u44 44),Z3433,(R Z4067 u100 100)⟩,⟨Z926,(R u57 Z2497 57),Z3716,Z4145⟩,⟨(R Z1473 u25 25),Z2802,Z3897,(R Z1473 u25 25)⟩⟩,⟨⟨(R u7 Z305 7),(R u101 Z1899 101),(R Z3236 u64 64),Z3994⟩,⟨(R (R Z699 u74 74) u94 94),(R u101 Z2304 101),Z3525,Z4087⟩,⟨Z1041,Z2626,Z3775,Z4167⟩,⟨Z1568,Z2859,Z3919,Z1568⟩⟩,⟨⟨(R u7 Z343 7),(R u101 (R u71 Z1999 71) 101),(R Z3314 u112 112),(R Z4012 u22 22)⟩,⟨Z758,Z2365,Z3602,(R Z4106 u100 100)⟩,⟨(R u71 Z1174 71),Z2666,Z3826,(R u71 Z1174 71)⟩,⟨(R Z1631 u64 64),(R u57 Z2917 57),Z3938,(R Z1631 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1732,(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z3961 u22 22)⟩,⟨Z512,(R Z2139 u44 44),Z3384,(R Z4050 u93 93)⟩,⟨(R u1 Z830 1),Z2427,Z3665,Z4131⟩,⟨(R Z1362 u25 25),Z2788,Z3877,(R Z1362 u25 25)⟩⟩,⟨⟨Z158,(R Z1842 u44 44),(R (R Z3205 u122 122) u125 125),Z3979⟩,⟨(R (R Z595 u74 74) u92 92),(R (R Z2217 u105 105) u123 123),Z3439,Z4073⟩,⟨(R (R Z964 u81 81) u91 91),Z2562,Z3724,(R Z4155 u60 60)⟩,⟨Z1516,Z2811,(R Z3901 u22 22),Z1516⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 Z1907 37),(R (R Z3260 u123 123) u125 125),Z3998⟩,⟨(R u7 Z720 7),(R u48 Z2330 48),Z3574,Z4093⟩,⟨(R u82 Z1115 82),(R Z2645 u123 123),Z3782,(R u82 Z1115 82)⟩,⟨Z1588,(R Z2881 u64 64),Z3923,Z1588⟩⟩,⟨⟨(R u71 Z368 71),(R u48 Z2025 48),Z3322,(R Z4016 u22 22)⟩,⟨(R u48 Z771 48),Z2375,Z3615,(R (R Z4111 u60 60) u100 100)⟩,⟨Z1189,Z2678,Z3830,Z1189⟩,⟨(R Z1656 u94 94),(R u57 Z2923 57),(R Z3943 u91 91),(R Z1656 u94 94)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z1761 u100 100),(R u57 Z3110 57),Z3966⟩,⟨(R (R Z545 u73 73) u91 91),Z2154,Z3390,(R Z4055 u93 93)⟩,⟨(R u90 (R u82 Z905 82) 90),(R u48 Z2439 48),Z3690,Z4136⟩,⟨Z1366,Z2793,Z3881,Z1366⟩⟩,⟨⟨Z164,(R u37 Z1879 37),(R (R Z3210 u94 94) u122 122),Z3985⟩,⟨Z599,(R (R Z2222 u105 105) u123 123),Z3463,Z4077⟩,⟨(R Z991 u18 18),(R Z2567 u18 18),Z3756,(R Z4159 u60 60)⟩,⟨Z1554,Z2821,(R Z3908 u93 93),Z1554⟩⟩,⟨⟨(R u71 Z327 71),(R u101 Z1936 101),Z3292,(R Z4003 u22 22)⟩,⟨(R u71 Z733 71),(R u48 Z2341 48),Z3579,(R Z4097 u60 60)⟩,⟨(R u7 Z1139 7),Z2650,Z3789,(R u7 Z1139 7)⟩,⟨Z1606,Z2886,Z3929,Z1606⟩⟩,⟨⟨Z441,(R u48 Z2031 48),Z3327,(R Z4037 u91 91)⟩,⟨Z775,(R Z2379 u112 112),Z3619,Z4115⟩,⟨Z1201,Z2691,Z3835,Z1201⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u57 Z2951 57),Z3947,(R u37 (R u1 Z1666 1) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 (R u65 Z1698 65) 101),(R u57 Z3012 57),Z3954⟩,⟨Z493,Z2117,Z3337,(R Z4042 u91 91)⟩,⟨Z795,(R u48 Z2388 48),Z3651,Z4124⟩,⟨Z1219,(R u101 Z2729 101),Z3861,Z1219⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1791,(R u57 Z3118 57),Z3971⟩,⟨Z563,(R (R Z2169 u74 74) u122 122),Z3425,(R Z4064 u93 93)⟩,⟨Z917,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3712,Z4142⟩,⟨Z1411,Z2798,Z3886,Z1411⟩⟩,⟨⟨Z293,(R u101 Z1891 101),(R Z3233 u64 64),Z3990⟩,⟨Z652,(R (R Z2271 u100 100) u112 112),Z3512,Z4084⟩,⟨(R Z996 u18 18),Z2615,Z3762,Z4164⟩,⟨Z1563,Z2855,Z3914,Z1563⟩⟩,⟨⟨(R u7 Z339 7),(R u37 (R u7 Z1973 7) 37),Z3303,(R Z4008 u22 22)⟩,⟨(R u71 Z748 71),Z2348,Z3598,(R Z4103 u100 100)⟩,⟨(R u71 Z1163 71),Z2659,Z3820,(R u71 Z1163 71)⟩,⟨(R Z1628 u64 64),(R u57 Z2914 57),(R Z3934 u60 60),(R Z1628 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z1726,Z3095,Z3958⟩,⟨Z500,Z2135,Z3353,(R (R Z4047 u60 60) u91 91)⟩,⟨(R Z809 u112 112),Z2401,Z3656,Z4128⟩,⟨Z1231,Z2770,Z3874,Z1231⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1825,(R Z3181 u64 64),Z3976⟩,⟨(R Z572 u44 44),(R Z2194 u44 44),Z3434,Z4068⟩,⟨Z928,(R u57 Z2503 57),Z3718,Z4146⟩,⟨Z1503,Z2805,Z3898,Z1503⟩⟩,⟨⟨(R u7 Z306 7),(R u101 Z1901 101),Z3237,Z3995⟩,⟨(R (R Z701 u74 74) u94 94),(R u101 Z2311 101),Z3545,Z4088⟩,⟨(R (R Z1046 u5 5) u22 22),(R (R Z2641 u113 113) u123 123),Z3776,(R (R Z1046 u5 5) u22 22)⟩,⟨Z1569,Z2869,Z3920,Z1569⟩⟩,⟨⟨(R u7 Z344 7),(R u101 (R u71 Z2000 71) 101),(R Z3315 u112 112),(R Z4013 u22 22)⟩,⟨(R u48 Z765 48),Z2372,Z3604,(R Z4108 u100 100)⟩,⟨(R u71 Z1175 71),(R Z2668 u60 60),Z3827,(R u71 Z1175 71)⟩,⟨(R Z1632 u64 64),(R u57 Z2919 57),Z3939,(R Z1632 u64 64)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z1735,(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z3963 u91 91)⟩,⟨Z515,(R Z2140 u44 44),Z3385,(R Z4052 u93 93)⟩,⟨(R (R Z833 u18 18) u25 25),(R Z2430 u112 112),Z3666,Z4132⟩,⟨(R Z1363 u25 25),Z2790,Z3878,(R Z1363 u25 25)⟩⟩,⟨⟨Z159,(R Z1843 u44 44),(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z3980 u22 22)⟩,⟨(R (R Z596 u74 74) u92 92),(R (R Z2219 u105 105) u123 123),Z3446,Z4074⟩,⟨Z970,(R Z2563 u18 18),Z3752,Z4156⟩,⟨(R (R Z1525 u22 22) u26 26),Z2813,(R Z3902 u22 22),(R (R Z1525 u22 22) u26 26)⟩⟩,⟨⟨(R u71 Z319 71),(R u37 Z1911 37),(R Z3262 u123 123),(R (R Z4000 u22 22) u91 91)⟩,⟨(R u7 Z722 7),(R u48 Z2332 48),Z3575,Z4094⟩,⟨(R u82 Z1121 82),(R (R Z2646 u113 113) u123 123),Z3784,(R u82 Z1121 82)⟩,⟨Z1589,Z2882,Z3924,Z1589⟩⟩,⟨⟨(R u1 Z389 1),(R u48 Z2026 48),Z3323,(R (R Z4034 u91 91) u93 93)⟩,⟨Z772,(R Z2376 u112 112),Z3616,(R Z4112 u100 100)⟩,⟨Z1191,Z2682,Z3831,Z1191⟩,⟨(R Z1657 u92 92),(R u57 Z2924 57),(R Z3944 u93 93),(R Z1657 u92 92)⟩⟩⟩,⟨⟨⟨Z88,Z1765,(R u57 Z3111 57),Z3967⟩,⟨Z546,(R (R Z2164 u105 105) u122 122),Z3393,(R Z4056 u93 93)⟩,⟨(R u90 (R u82 Z907 82) 90),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3696,(R Z4137 u60 60)⟩,⟨(R Z1367 u25 25),Z2794,Z3882,(R Z1367 u25 25)⟩⟩,⟨⟨(R Z190 u100 100),(R u37 Z1880 37),Z3211,Z3986⟩,⟨Z602,Z2252,Z3477,Z4078⟩,⟨(R Z992 u18 18),(R u82 Z2583 82),Z3758,Z4160⟩,⟨Z1557,Z2824,Z3909,Z1557⟩⟩,⟨⟨(R u71 Z328 71),(R u101 Z1937 101),Z3294,(R Z4004 u22 22)⟩,⟨(R u71 Z736 71),(R u48 Z2342 48),Z3589,(R Z4098 u60 60)⟩,⟨(R u7 Z1145 7),Z2651,Z3791,(R u7 Z1145 7)⟩,⟨Z1607,Z2898,Z3930,Z1607⟩⟩,⟨⟨Z444,Z2034,Z3328,(R (R Z4038 u91 91) u100 100)⟩,⟨(R u48 Z776 48),(R Z2381 u112 112),Z3620,Z4116⟩,⟨Z1202,(R Z2696 u100 100),Z3837,Z1202⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u57 Z2952 57),(R Z3948 u100 100),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1954953 ok1954953)
