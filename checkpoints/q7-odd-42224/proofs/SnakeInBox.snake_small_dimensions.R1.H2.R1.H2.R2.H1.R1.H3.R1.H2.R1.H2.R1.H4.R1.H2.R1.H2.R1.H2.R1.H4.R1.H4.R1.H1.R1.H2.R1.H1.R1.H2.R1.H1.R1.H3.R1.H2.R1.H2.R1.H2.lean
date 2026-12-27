import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3506547) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 162734700625956) (lf 102157552558725185994768402) (lf 62129722499121)) (node (node (lf 5436219409) (lf 125354795368476) (lf 5436219409) (lf 5436219409)) (lf 106114751783085) (lf 6241869909) (lf 17114816731)) (node (node (lf 120407194837147) (lf 15033983072) (lf 120407194837147) (lf 120407194837147)) (lf 9224227823600260169882) (lf 6778806307) (lf 3195163)) (node (lf 106113677893777) (lf 1477237858288402502) (lf 7181459499) (lf 3244363))) (node (node (node (lf 10000343173) (lf 3441023) (lf 10000343173) (lf 10000343173)) (lf 129205167022243) (lf 121510330785989) (lf 1085498367650955440)) (node (node (lf 12013756563) (lf 139649520484396) (lf 12013756563) (lf 12013756563)) (lf 3959840803) (lf 123709890863261) (lf 115457138711704186097745982)) (node (node (lf 51129505521685) (lf 15034081376) (lf 51129505521685) (lf 51129505521685)) (lf 8523341871) (lf 13134568226422340206660) (lf 3506473)) (node (lf 11476983971) (lf 6241755205) (lf 62129722662989) (lf 3424599))) (node (node (node (lf 1368199) (lf 1105987) (lf 1368199) (lf 1368199)) (lf 130303739076749) (lf 1777753) (lf 2023603)) (node (node (lf 99516339626131) (lf 12482797626) (lf 99516339626131) (lf 99516339626131)) (lf 12148056213) (lf 105785658223678075989245982) (lf 3195139)) (node (node (lf 990879889489084556) (lf 139652204838996) (lf 990879889489084556) (lf 990879889489084556)) (lf 565315) (lf 108203214755541699262988326) (lf 3359031)) (node (lf 55528357404677) (lf 1695823) (lf 1080994218402152620) (lf 3490145))) (node (node (node (lf 918828892453707908) (lf 16107044871) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 6241869851) (lf 16712130791)) (node (node (lf 712727) (lf 14228652116) (lf 712727) (lf 712727)) (lf 2031796) (lf 106390194929471083827036192) (lf 3162383)) (node (node (lf 14966595743) (lf 131956831289446) (lf 14966595743) (lf 14966595743)) (lf 97926681115943859833552900) (lf 7584161895) (lf 3277119)) (node (lf 385063) (lf 7583965201) (lf 140203907735727) (lf 3359083)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (lf 58827831877675) (lf 981901281160872082) (lf 111225344864161882050265136)) (node (node (lf 11879587985) (lf 139648446742556) (lf 11879587985) (lf 11879587985)) (lf 132504104607917) (lf 6510321741) (lf 1144052309766652090)) (node (node (lf 102815008776339) (lf 15436636262) (lf 102815008776339) (lf 102815008776339)) (lf 4094124077) (lf 15504023779) (lf 3391773)) (node (lf 1008894837821505680) (lf 12175328519692063703106) (lf 16846266603) (lf 3457357))) (node (node (node (lf 11074117765) (lf 3211649) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 119311307415701) (lf 974931)) (node (node (lf 1946329107) (lf 13087703092) (lf 1946329107) (lf 1946329107)) (lf 12550824099) (lf 995415378645057692) (lf 140204310388927)) (node (node (lf 85837127663781805736230924) (lf 16107044943) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115691405471) (lf 13134568226422339960868) (lf 3309867)) (node (lf 8338730055520019054755) (lf 100344827939109294114897932) (lf 7315693645) (lf 3359067))) (node (node (node (lf 24740957921293) (lf 1105999) (lf 24740957921293) (lf 24740957921293)) (lf 1062944631225090188) (lf 6510288983) (lf 1859795)) (node (node (lf 117108525670533) (lf 116560715481146) (lf 117108525670533) (lf 117108525670533)) (lf 3422871575) (lf 140202699612319) (lf 3285391)) (node (node (lf 2214846487) (lf 16107044950) (lf 2214846487) (lf 2214846487)) (lf 1614019) (lf 135805726941351) (lf 3506487)) (node (lf 125905692565667) (lf 909391) (lf 1957999) (lf 3375461))) (node (node (node (lf 1187975) (lf 17046683655) (lf 1187975) (lf 1187975)) (lf 16040452267) (lf 14832853203) (lf 136905708339416)) (node (node (lf 2214780949) (lf 15436611686) (lf 2214780949) (lf 2214780949)) (lf 94905178115550791936065562) (lf 123710025179345) (lf 3293455)) (node (node (lf 8191210140627843104918) (lf 139654083887216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 125908377182341) (lf 860261) (lf 3342661)) (node (lf 6912598055) (lf 123709085556881) (lf 9372026984762366017742) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (lf 96218878664867) (lf 12544200349672429731908) (lf 132507192107217)) (node (node (lf 1204243) (lf 11543273516) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 6241820701) (lf 1711438235333001276)) (node (node (lf 981871590655615122) (lf 2031811) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094074909) (lf 15504007331) (lf 3178785)) (node (lf 6644080675) (lf 1925325) (lf 9224444023324234498218) (lf 3375445))) (node (node (node (lf 13221798021) (lf 11543085063) (lf 13221798021) (lf 13221798021)) (lf 90673421238059478307651620) (lf 972894631594852500) (lf 1007667)) (node (node (lf 1946329093) (lf 12080300084) (lf 1946329093) (lf 1946329093)) (lf 11363464594523139899412) (lf 69825498701911) (lf 1148555359906676926)) (node (node (lf 86322065875085) (lf 17046683727) (lf 86322065875085) (lf 86322065875085)) (lf 140200551866543) (lf 1062977070778040516) (lf 3522861)) (node (lf 6778298403) (lf 14027432077) (lf 132507057873125) (lf 3244383))) (node (node (node (lf 9887797121271134789636) (lf 704519) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4228259887) (lf 729173) (lf 2023543)) (node (node (lf 954862087519248530) (lf 126456320278586) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396149972701069334) (lf 1843297) (lf 3449251)) (node (node (lf 6375596059) (lf 126458870415456) (lf 6375596059) (lf 6375596059)) (lf 1613893) (lf 9076843046387410583718) (lf 3440955)) (node (lf 125905692565637) (lf 1958095) (lf 69826572574767) (lf 3506533))) (node (node (node (lf 1433735) (lf 102265050841116) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 16846151899) (lf 1007707)) (node (node (lf 153937533730836) (lf 647235) (lf 153937533730836) (lf 153937533730836)) (lf 138001528610971) (lf 8302034753247350751392) (lf 3424531)) (node (lf 2214830097) (lf 6912925767) (lf 136905372803303) (lf 3342663)) (node (lf 126455515504774) (lf 1008921229322190992) (lf 1974385) (lf 3441009)))) (node (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (lf 129204227498147) (lf 12544200349672429617172) (lf 1085498367919587536)) (node (node (lf 1812127763) (lf 125355869110316) (lf 1812127763) (lf 1812127763)) (lf 3557187603) (lf 123709890977949) (lf 69826438225983)) (node (node (lf 15944730714125) (lf 14228774996) (lf 15944730714125) (lf 15944730714125)) (lf 4228341807) (lf 59930162520133) (lf 3375401)) (node (lf 11208532131) (lf 1925315) (lf 7315742821) (lf 3490133))) (node (node (node (lf 319495) (lf 12482723847) (lf 319495) (lf 319495)) (lf 97318390292621) (lf 103367511432038939215151174) (lf 13651140118577370775602)) (node (node (lf 5704425477) (lf 131953475846196) (lf 5704425477) (lf 5704425477)) (lf 11363464594523139899412) (lf 52232909938719) (lf 70927023743073)) (node (node (lf 121506572181645) (lf 125358553464916) (lf 121506572181645) (lf 121506572181645)) (lf 12953575601) (lf 1062977070777794724) (lf 3424565)) (node (lf 3557072901) (lf 15906611405) (lf 132507057823917) (lf 3375457))) (node (node (node (lf 95118293049477) (lf 15301640199) (lf 95118293049477) (lf 95118293049477)) (lf 4228243495) (lf 16644776148) (lf 7986798679)) (node (node (lf 188435) (lf 1572931) (lf 188435) (lf 188435)) (lf 1396180759831953430) (lf 70925010313249) (lf 3547567)) (node (node (lf 86441664369572614550798358) (lf 126459138850916) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 5704818693) (lf 62129454243941) (lf 3244349)) (node (lf 1026919682161262724) (lf 62128917192781) (lf 140203907735787) (lf 3424615))) (node (node (node (lf 927837191354318982) (lf 13892812828) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288702993) (lf 9224371956933029675162) (lf 8523833403)) (node (node (lf 32437539397651) (lf 14228676692) (lf 32437539397651) (lf 32437539397651)) (lf 1126004372998078634) (lf 1013430876934635680) (lf 3424537)) (node (lf 10625756950164884652048) (lf 12101532535098593296452) (lf 136355549880548) (lf 3457353)) (node (lf 162730942447652) (lf 6107603027) (lf 70926084202545) (lf 3539313))))) (node (node (node (node (node (lf 1106053) (lf 3539315) (lf 1106053) (lf 1106053)) (lf 1400875) (lf 14698586323) (lf 70926084153393)) (node (node (lf 10035389090458612408332) (lf 126454307012636) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 132503030849709) (lf 6241869853) (lf 17114816699)) (node (node (lf 102814874558611) (lf 15301640259) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504365) (lf 7181492323) (lf 3244315)) (node (lf 123705863938193) (lf 1477237858288402500) (lf 109412288176133265261609002) (lf 3260747))) (node (node (node (lf 11074084997) (lf 3473791) (lf 11074084997) (lf 11074084997)) (lf 1053937981860438178) (lf 121510330785941) (lf 1085497268139327664)) (node (node (lf 14161240211) (lf 102266661453876) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 121510330736797) (lf 115457138711701987074490430)) (node (node (lf 85837127663781805736280084) (lf 15302516836) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8523341855) (lf 13134568226422340206628) (lf 3522857)) (node (lf 12013854883) (lf 7315497029) (lf 62129722662957) (lf 3473751))) (node (node (node (lf 1630343) (lf 1597575) (lf 1630343) (lf 1630343)) (lf 792728653582860428) (lf 5973401685) (lf 2056419)) (node (node (lf 117108525670547) (lf 13087752250) (lf 117108525670547) (lf 117108525670547)) (lf 99517749035156) (lf 140202833862875) (lf 3227907)) (node (node (lf 990878240020267148) (lf 15033172054) (lf 990878240020267148) (lf 990878240020267148)) (lf 581699) (lf 108203214782563847118569510) (lf 3408183)) (node (lf 55528894275589) (lf 663631) (lf 1080994218401956012) (lf 3514795))) (node (node (node (lf 253969) (lf 16107233392) (lf 253969) (lf 253969)) (lf 16040468655) (lf 6376087579) (lf 17114783975)) (node (node (lf 2080563219) (lf 1572950) (lf 2080563219) (lf 2080563219)) (lf 1531963) (lf 106390194929469984315408416) (lf 3211535)) (node (node (lf 12819095707) (lf 16644882534) (lf 12819095707) (lf 12819095707)) (lf 125908377247941) (lf 860263) (lf 3350935)) (node (lf 6912598055) (lf 62128917192721) (lf 140203773485287) (lf 3539307)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 10994520702001000833058) (lf 1744981) (lf 111225898279995991998988336)) (node (node (lf 14027071633) (lf 98967589650476) (lf 14027071633) (lf 14027071633)) (lf 132503030833297) (lf 53332555702301) (lf 8658051133)) (node (node (lf 120407194820755) (lf 16107044931) (lf 120407194820755) (lf 120407194820755)) (lf 4094124061) (lf 15772459235) (lf 3522845)) (node (lf 1008911880453079184) (lf 1695949) (lf 15906726059) (lf 3178833))) (node (node (node (lf 13221601413) (lf 3309953) (lf 13221601413) (lf 13221601413)) (lf 26941055131685) (lf 121510330671253) (lf 974899)) (node (node (lf 3556941843) (lf 12080242740) (lf 3556941843) (lf 3556941843)) (lf 12550824083) (lf 1826911) (lf 1148555360443678942)) (node (node (lf 88521223397525) (lf 16107823216) (lf 88521223397525) (lf 88521223397525)) (lf 140200686117051) (lf 130307766132933) (lf 3326251)) (node (lf 1351717) (lf 14027432133) (lf 7315693613) (lf 3440987))) (node (node (node (lf 24740957888517) (lf 1695879) (lf 24740957888517) (lf 24740957888517)) (lf 1062946280693858444) (lf 729175) (lf 1859763)) (node (node (lf 117110136348821) (lf 12482953274) (lf 117110136348821) (lf 117110136348821)) (lf 4228177943) (lf 1008928926708908190) (lf 3293443)) (node (node (lf 4228128799) (lf 2031702) (lf 4228128799) (lf 4228128799)) (lf 1630403) (lf 9076870068535266394310) (lf 3522871)) (node (lf 125906229436579) (lf 1712335) (lf 69826572574827) (lf 3391845))) (node (node (node (lf 1302673) (lf 17046757502) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 16846135515) (lf 2056315)) (node (node (lf 1261056276323024916) (lf 16107700336) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 94905178124557991190806554) (lf 123710025113761) (lf 3326223)) (node (node (lf 1318945) (lf 17047683198) (lf 1318945) (lf 1318945)) (lf 954875284410613892) (lf 925801) (lf 3162439)) (node (lf 127005338427555) (lf 132505178579089) (lf 8855513644349823500462) (lf 3342703)))) (node (node (node (node (lf 1597603) (lf 3441021) (lf 1597603) (lf 1597603)) (lf 102816082665643) (lf 12544200349672429731860) (lf 132507192107185)) (node (node (lf 1543675923) (lf 116559775957036) (lf 1543675923) (lf 1543675923)) (lf 434227) (lf 6241755165) (lf 1711434935858593852)) (node (node (lf 981886983952621714) (lf 17046683715) (lf 981886983952621714) (lf 981886983952621714)) (lf 4094009373) (lf 15772442787) (lf 3293473)) (node (lf 6644097059) (lf 1794255) (lf 1941613) (lf 3391829))) (node (node (node (lf 7231862348606289805445) (lf 11543830572) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 90673421238057828838834188) (lf 990909030104334484) (lf 811091)) (node (node (lf 3557007381) (lf 123157382692916) (lf 3557007381) (lf 3557007381)) (lf 1387141674136125476) (lf 53332690001951) (lf 1148553160883421374)) (node (node (lf 121506572230805) (lf 17047347326) (lf 121506572230805) (lf 121506572230805)) (lf 140200551866527) (lf 1062977070778040484) (lf 3309873)) (node (lf 3557138469) (lf 14832738501) (lf 132507057873069) (lf 3277151))) (node (node (node (lf 86321394720901) (lf 1106006) (lf 86321394720901) (lf 86321394720901)) (lf 7449485359) (lf 794713) (lf 8523800679)) (node (node (lf 954862087049461892) (lf 131953878499386) (lf 954862087049461892) (lf 954862087049461892)) (lf 1396180759832051750) (lf 53332690051153) (lf 3482023)) (node (node (lf 4228112407) (lf 131956428636256) (lf 4228112407) (lf 4228112407)) (lf 5704884293) (lf 9076870068535266164902) (lf 3473723)) (node (lf 125906229436549) (lf 1712209) (lf 110620845065368920025317422) (lf 3539301))) (node (node (node (lf 1433759) (lf 12886179868) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 14967070875) (lf 1007675)) (node (node (lf 1269787) (lf 1695811) (lf 1269787) (lf 1269787)) (lf 102816351084699) (lf 1013431976714764448) (lf 3490067)) (node (lf 6509830173) (lf 98531217821735768159698950) (lf 136905372803301) (lf 3375433)) (node (lf 3288653861) (lf 1080978823360118928) (lf 70926084202605) (lf 3457393)))) (node (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (lf 129205167038635) (lf 121510599237843) (lf 1085498367919587504)) (node (node (lf 5570224147) (lf 126455380754476) (lf 5570224147) (lf 5570224147)) (lf 483379) (lf 121510733455517) (lf 115457138711704186634747998)) (node (node (lf 51129237069845) (lf 704591) (lf 51129237069845) (lf 51129237069845)) (lf 4228341791) (lf 55531981545509) (lf 3408169)) (node (lf 11476967587) (lf 1925339) (lf 59930565189677) (lf 3539285))) (node (node (node (lf 581639) (lf 12483354682) (lf 581639) (lf 581639)) (lf 130304007577771) (lf 103367511432038939215151126) (lf 2056439)) (node (node (lf 5704687637) (lf 16644472884) (lf 5704687637) (lf 5704687637)) (lf 1387141674136010772) (lf 69825364418591) (lf 8657969249)) (node (node (lf 720662262378037388) (lf 126458065109076) (lf 720662262378037388) (lf 720662262378037388)) (lf 12953575585) (lf 1892455) (lf 3473717)) (node (lf 6778429477) (lf 14832738445) (lf 132507057627309) (lf 3408225))) (node (node (node (lf 112711552966797) (lf 15301927012) (lf 112711552966797) (lf 112711552966797)) (lf 7449468967) (lf 16644833497) (lf 974951)) (node (node (lf 5838659603) (lf 1597632) (lf 5838659603) (lf 5838659603)) (lf 11437512784544167936022) (lf 106390194929471084095537232) (lf 3383707)) (node (node (lf 10805829787) (lf 131956697071716) (lf 10805829787) (lf 10805829787)) (lf 6778560517) (lf 7047274597) (lf 3277117)) (node (lf 1368103) (lf 53331750395921) (lf 132507192090799) (lf 3457383))) (node (node (node (lf 1187857) (lf 116558702215196) (lf 1187857) (lf 1187857)) (lf 7583703085) (lf 1810525) (lf 8255266875)) (node (node (lf 50031738724379) (lf 704579) (lf 50031738724379) (lf 50031738724379)) (lf 1126004372998078618) (lf 1859683) (lf 3473689)) (node (lf 106113677910173) (lf 1477229061658427460) (lf 1925227) (lf 3490121)) (node (lf 1333122667527847972) (lf 5704933395) (lf 62129856716849) (lf 3359091))))) (node (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (lf 32438747504683) (lf 14295916691) (lf 111225898279995991999184976)) (node (node (lf 10805715085) (lf 131951865233436) (lf 10805715085) (lf 10805715085)) (lf 132504104607919) (lf 6510321749) (lf 16846250171)) (node (node (lf 120407060603027) (lf 15302418532) (lf 120407060603027) (lf 120407060603027)) (lf 4094124085) (lf 6913024035) (lf 3326235)) (node (lf 123708011454621) (lf 647245) (lf 16040960235) (lf 3293515))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (lf 1053944579064430763) (lf 117112149942421) (lf 1007735)) (node (node (lf 7748434236364146507923) (lf 12886376500) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170915) (lf 1008927827197329612) (lf 115457101795695841518534718)) (node (node (lf 85837127663781805736280076) (lf 15435874383) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 11732696719070832476190) (lf 13134550210374361710628) (lf 3195179)) (node (lf 15235080355) (lf 7315628109) (lf 7584194637) (lf 3490135))) (node (node (node (lf 9195012228) (lf 647175) (lf 9195012228) (lf 9195012228)) (lf 1062946280693907620) (lf 5973401685) (lf 2056403)) (node (node (lf 117110136283283) (lf 12482895930) (lf 117110136283283) (lf 117110136283283)) (lf 4228276263) (lf 123710025195679) (lf 3252619)) (node (node (lf 990879889489035404) (lf 15301640278) (lf 990879889489035404) (lf 990879889489035404)) (lf 680003) (lf 128108608643239) (lf 3424567)) (node (lf 88255274414894044026257412) (lf 647239) (lf 1067481769849749676) (lf 3539297))) (node (node (node (lf 385055) (lf 2031623) (lf 385055) (lf 385055)) (lf 11745452199) (lf 104576584825608357357961242) (lf 16712130777)) (node (node (lf 5838659603) (lf 15033958496) (lf 5838659603) (lf 5838659603)) (lf 94905178124558541550665770) (lf 123710025212121) (lf 3244303)) (node (node (lf 14966579355) (lf 139653412798566) (lf 14966579355) (lf 14966579355)) (lf 117111747289221) (lf 7584161893) (lf 3547567)) (node (lf 843815) (lf 101553901350691461298487312) (lf 140203773485231) (lf 3211631)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (lf 10994736874783114616866) (lf 51132995625029) (lf 111225898279995991730552880)) (node (node (lf 14027202705) (lf 102266124582956) (lf 14027202705) (lf 14027202705)) (lf 132504104607889) (lf 6510321693) (lf 1711438235333132380)) (node (node (lf 120409073901723) (lf 16107724912) (lf 120409073901723) (lf 120409073901723)) (lf 33538661785629) (lf 15369789603) (lf 3359007)) (node (lf 1335331) (lf 1679555) (lf 16040943787) (lf 3227987))) (node (node (node (lf 11074183301) (lf 10469212167) (lf 11074183301) (lf 11074183301)) (lf 33538393350181) (lf 990910679573217476) (lf 1007715)) (node (node (lf 5704425491) (lf 13893009460) (lf 5704425491) (lf 5704425491)) (lf 1482805) (lf 53332690034775) (lf 1148555360443678910)) (node (node (lf 88521223397517) (lf 2031695) (lf 88521223397517) (lf 88521223397517)) (lf 140200686117039) (lf 128108474179749) (lf 3375405)) (node (lf 3020202019) (lf 14832771277) (lf 59930162339885) (lf 3277149))) (node (node (node (lf 42334217805837) (lf 14227767303) (lf 42334217805837) (lf 42334217805837)) (lf 1433647) (lf 6510288981) (lf 1728691)) (node (node (lf 117110136283269) (lf 123157785346106) (lf 117110136283269) (lf 117110136283269)) (lf 7986470951) (lf 1144037465621381278) (lf 3326211)) (node (node (lf 6375612447) (lf 17046683734) (lf 6375612447) (lf 6375612447)) (lf 1728707) (lf 9076870068535266394278) (lf 3359035)) (node (lf 99517413499013) (lf 1695943) (lf 62129856929839) (lf 3424613))) (node (node (node (lf 1433745) (lf 94568469331996) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 14832853147) (lf 1040507)) (node (node (lf 153937533648916) (lf 2031808) (lf 153937533648916) (lf 153937533648916)) (lf 105015911211163) (lf 123709622460577) (lf 3490065)) (node (lf 2214846493) (lf 1026932878448541828) (lf 132506789404901) (lf 3211591)) (node (lf 95668720124038) (lf 132506252353681) (lf 9372026984762365821102) (lf 3375473)))) (node (node (node (node (lf 873787397950718084) (lf 3473789) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204361732267) (lf 12544182333624451366932) (lf 132507057856721)) (node (node (lf 1812111379) (lf 11543429164) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 105180088500219139439820828) (lf 1711438234393477180)) (node (node (lf 1286173) (lf 17047249022) (lf 1286173) (lf 1286173)) (lf 11658617006051033448476) (lf 8634112179769926238370) (lf 3359011)) (node (lf 6644129827) (lf 1925327) (lf 62129722712165) (lf 3424597))) (node (node (node (lf 1105927) (lf 12080021511) (lf 1105927) (lf 1105927)) (lf 90673421238059478307602444) (lf 990910679573102740) (lf 811059)) (node (node (lf 5704491029) (lf 125356405981236) (lf 5704491029) (lf 5704491029)) (lf 1387141674136125460) (lf 69825498701855) (lf 8658083953)) (node (node (lf 121506572230797) (lf 14227783764) (lf 121506572230797) (lf 121506572230797)) (lf 1144019871287591070) (lf 1044961022799544484) (lf 3375413)) (node (lf 3020201989) (lf 15906480325) (lf 130307900350637) (lf 3318163))) (node (node (node (lf 95117487743109) (lf 15033171975) (lf 95117487743109) (lf 95117487743109)) (lf 3154468903) (lf 136904298930389) (lf 8523800663)) (node (node (lf 954862087519248516) (lf 16644522042) (lf 954862087519248516) (lf 954862087519248516)) (lf 1396180759832051734) (lf 53332690051105) (lf 3514795)) (node (node (lf 6375596055) (lf 16644833376) (lf 6375596055) (lf 6375596055)) (lf 6778626117) (lf 9076870067985174806694) (lf 3522875)) (node (lf 810742502000967812) (lf 6510223437) (lf 110621361578709332567638062) (lf 3359079))) (node (node (node (lf 1695903) (lf 10469531676) (lf 1695903) (lf 1695903)) (lf 3288719405) (lf 14698569883) (lf 8523833451)) (node (node (lf 17044376608787) (lf 1695939) (lf 17044376608787) (lf 17044376608787)) (lf 138001260044443) (lf 1013431976714698912) (lf 3375385)) (node (lf 53328528777233) (lf 113263053914246) (lf 131957033582820) (lf 3408201)) (node (lf 7046750245) (lf 1728595) (lf 62129856946257) (lf 3482023)))) (node (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (lf 102816082649251) (lf 119311307530437) (lf 8892402629997261095088)) (node (node (lf 82814444134824463330082835) (lf 131952938975276) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 417827) (lf 123709890928845) (lf 115457138711704186634747966)) (node (node (lf 18143888187405) (lf 1695830) (lf 18143888187405) (lf 18143888187405)) (lf 8523341883) (lf 59930430971973) (lf 3424553)) (node (lf 12013838499) (lf 1053962173398220994) (lf 7315742765) (lf 3359063))) (node (node (node (lf 1122439) (lf 1572871) (lf 1122439) (lf 1122439)) (lf 130303739125925) (lf 103367511405016791359471638) (lf 2023651)) (node (node (lf 46732801187861) (lf 139650057355316) (lf 46732801187861) (lf 46732801187861)) (lf 12148170917) (lf 105784551419033653416149022) (lf 1729453183866896480)) (node (node (lf 8117288054694580748428) (lf 131955623329876) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953460897) (lf 108203214782563847118798918) (lf 3506485)) (node (lf 6778298373) (lf 15906480269) (lf 130307497500845) (lf 3440993))) (node (node (node (lf 918820095555379332) (lf 15435874311) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449600047) (lf 1794139) (lf 974935)) (node (node (lf 253975) (lf 1572943) (lf 253975) (lf 253975)) (lf 16711688373) (lf 106390194929471084095537184) (lf 3244301)) (node (node (lf 10805829783) (lf 16644866148) (lf 10805829783) (lf 10805829783)) (lf 55531042086981) (lf 7047274597) (lf 3326269)) (node (lf 319523) (lf 7584096337) (lf 140203907735783) (lf 3506535))) (node (node (node (lf 3288604689) (lf 10469687324) (lf 3288604689) (lf 3288604689)) (lf 7583703057) (lf 53332555817045) (lf 8255135803)) (node (node (lf 10404368998033204142098) (lf 1597526) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1126004372998013082) (lf 6913040483) (lf 3490073)) (node (lf 123705863954589) (lf 1477237857751449668) (lf 7315742763) (lf 3539273)) (node (lf 162734700544036) (lf 6107619411) (lf 70926084186217) (lf 3391859))))) (node (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (lf 32438613270563) (lf 14698569875) (lf 111225898279995991999184944)) (node (node (lf 14026940557) (lf 16644276252) (lf 14026940557) (lf 14026940557)) (lf 106114751766673) (lf 53332555767837) (lf 16846119099)) (node (node (lf 120409073885339) (lf 15435874371) (lf 120409073885339) (lf 120409073885339)) (lf 33539064438813) (lf 106993846205060452603936802) (lf 3375389)) (node (lf 123708011454609) (lf 876635) (lf 15906726115) (lf 3342667))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (lf 1053944579064422562) (lf 121510599237829) (lf 974947)) (node (node (lf 1220629) (lf 12080144436) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 1008927827197264028) (lf 140204578824415)) (node (node (lf 85837127663780156267462668) (lf 15436734566) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 106115691405487) (lf 13134568224772871192612) (lf 3244331)) (node (lf 15235113123) (lf 7315496973) (lf 7584194605) (lf 3539287))) (node (node (node (lf 1155085) (lf 1695751) (lf 1155085) (lf 1155085)) (lf 1062946280693907596) (lf 6510288983) (lf 2056371)) (node (node (lf 99516339626117) (lf 13893058618) (lf 99516339626117) (lf 99516339626117)) (lf 4228276247) (lf 140202833862815) (lf 3260675)) (node (node (lf 1302559) (lf 15435874390) (lf 1302559) (lf 1302559)) (lf 811075) (lf 135805324288167) (lf 3473719)) (node (lf 99517413499043) (lf 778319) (lf 1080994217999302828) (lf 3228003))) (node (node (node (lf 9961593105864873607174) (lf 2031751) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 14967087323) (lf 16712016089)) (node (node (lf 10134634630) (lf 15302393956) (lf 10134634630) (lf 10134634630)) (lf 94905178124558541550665754) (lf 123710025212113) (lf 3260687)) (node (node (lf 14966841503) (lf 16644964464) (lf 14966841503) (lf 14966841503)) (lf 125907840311429) (lf 7584161893) (lf 3227973)) (node (lf 6912532515) (lf 132506252353741) (lf 140203773452463) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (lf 10994736881380318601250) (lf 46734814781461) (lf 111225898279994892218925104)) (node (node (lf 7674638256168252833928) (lf 12886310956) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1080969475564880016) (lf 6241820749) (lf 1711438235333132348)) (node (node (lf 120409073868947) (lf 2031683) (lf 120409073868947) (lf 120409073868947)) (lf 4094074925) (lf 15772475619) (lf 3522847)) (node (lf 2617548835) (lf 1794253) (lf 15772442795) (lf 3277139))) (node (node (node (lf 13221666949) (lf 10470088732) (lf 13221666949) (lf 13221666949)) (lf 90671650296583557193433100) (lf 990910679573217428) (lf 1007699)) (node (node (lf 46732801122323) (lf 116560312827956) (lf 46732801122323) (lf 46732801122323)) (lf 33538661720085) (lf 69825498701915) (lf 1148555360443547838)) (node (node (lf 121506840682651) (lf 2031823) (lf 121506840682651) (lf 121506840682651)) (lf 140200686117023) (lf 130307497435301) (lf 3457325)) (node (lf 3557072931) (lf 15906513101) (lf 7315497005) (lf 3211615))) (node (node (node (lf 9887797121270329483268) (lf 14228185172) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719399) (lf 6510288981) (lf 1126035161941164210)) (node (node (lf 810733704834072708) (lf 125356808634426) (lf 810733704834072708) (lf 810733704834072708)) (lf 7986274327) (lf 1144036915530023070) (lf 3350935)) (node (node (lf 2080595991) (lf 125359358771296) (lf 2080595991) (lf 2080595991)) (lf 1859779) (lf 8781695141208057757862) (lf 3391803)) (node (lf 125906229502117) (lf 1827023) (lf 69826572574823) (lf 3457381))) (node (node (node (lf 1302663) (lf 98966515908636) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 14967070931) (lf 1007723)) (node (node (lf 153937533730838) (lf 17047224446) (lf 153937533730838) (lf 153937533730838)) (lf 138001528610987) (lf 1013431976714764496) (lf 3391763)) (node (lf 6509830175) (lf 1630279) (lf 136904835916005) (lf 3227975)) (node (lf 126455045701766) (lf 1080987069898670284) (lf 9372022478413690945710) (lf 3408241)))) (node (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (lf 102815948431523) (lf 12544200348022960848916) (lf 132507057660081)) (node (node (lf 5570207763) (lf 123156845821996) (lf 5570207763) (lf 5570207763)) (lf 3557187619) (lf 123709890978005) (lf 2089087)) (node (node (lf 18143888236565) (lf 14227767375) (lf 18143888236565) (lf 18143888236565)) (lf 1564735) (lf 1876069) (lf 3178789)) (node (lf 87650737709102135901454371) (lf 1794243) (lf 7584194667) (lf 3473749))) (node (node (node (lf 188423) (lf 12080701492) (lf 188423) (lf 188423)) (lf 97318390292645) (lf 52232641470535) (lf 679987)) (node (node (lf 3556941829) (lf 126455917625396) (lf 3556941829) (lf 3556941829)) (lf 1387137825643986964) (lf 69825364451415) (lf 8658083937)) (node (node (lf 88521223348365) (lf 123159530176596) (lf 88521223348365) (lf 88521223348365)) (lf 1144019321196232862) (lf 1062975421309026468) (lf 3391797)) (node (lf 6778363941) (lf 13758931085) (lf 132507057823949) (lf 3342687))) (node (node (node (lf 95118293082253) (lf 15033491552) (lf 95118293082253) (lf 95118293082253)) (lf 7449468971) (lf 15034163412) (lf 1040503)) (node (node (lf 1237015) (lf 139650460008506) (lf 1237015) (lf 1237015)) (lf 1396180759026647062) (lf 70925010313305) (lf 3522821)) (node (node (lf 6375858207) (lf 139653010145376) (lf 6375858207) (lf 6375858207)) (lf 6778691653) (lf 1908841) (lf 3195197)) (node (lf 1026915284114751620) (lf 7583965261) (lf 132507192090855) (lf 3408231))) (node (node (node (lf 1695919) (lf 13087506460) (lf 1695919) (lf 1695919)) (lf 7583703087) (lf 16846119067) (lf 8523833435)) (node (node (lf 32437673631771) (lf 14227767363) (lf 32437673631771) (lf 32437673631771)) (lf 855786745484361882) (lf 1013431976446263456) (lf 3408153)) (node (lf 6509830161) (lf 5436399685) (lf 136355080093924) (lf 3424585)) (node (lf 7046832167) (lf 5839167571) (lf 62129856946225) (lf 3506545)))) (node (node (node (node (lf 9592613182896179609605) (lf 3408255) (lf 9592613182896179609605) (lf 9592613182896179609605)) (lf 129205167055019) (lf 119311307530389) (lf 1085498367919390896)) (node (node (lf 10403094675) (lf 16644407340) (lf 10403094675) (lf 10403094675)) (lf 417811) (lf 123709890928797) (lf 115457138711704186634616894)) (node (node (lf 33537319477269) (lf 15033172047) (lf 33537319477269) (lf 33537319477269)) (lf 69823216705583) (lf 59930162274341) (lf 3457321)) (node (lf 15235063971) (lf 1679437) (lf 7584194661) (lf 3408215))) (node (node (node (lf 1237127) (lf 1572999) (lf 1237127) (lf 1237127)) (lf 130303739125901) (lf 103367511432038939215052822) (lf 2023635)) (node (node (lf 46732801122309) (lf 12886425658) (lf 46732801122309) (lf 46732801122309)) (lf 12148170901) (lf 105785658228184424664121374) (lf 3162371)) (node (node (lf 990879889489084564) (lf 16644735060) (lf 990879889489084564) (lf 990879889489084564)) (lf 106115624206496) (lf 108203214782563847118798886) (lf 3522869)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 1080994218402152652) (lf 3473761))) (node (node (node (lf 918828891648401540) (lf 15436144742) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702695) (lf 6376104027) (lf 17114800375)) (node (node (lf 5838725143) (lf 1695936) (lf 5838725143) (lf 5838725143)) (lf 1573044) (lf 106390194929471084095471648) (lf 3326221)) (node (node (lf 12819112095) (lf 139653278580836) (lf 12819112095) (lf 12819112095)) (lf 55531042021381) (lf 7584161895) (lf 3211583)) (node (lf 6912532515) (lf 6510223377) (lf 132507192058031) (lf 3539303))) (node (node (node (lf 5436088337) (lf 123155772080156) (lf 5436088337) (lf 5436088337)) (lf 11216124826914795126800) (lf 6510321755) (lf 17114816747)) (node (node (lf 102815008792731) (lf 15033172035) (lf 102815008792731) (lf 102815008792731)) (lf 1126002723126591642) (lf 7181475939) (lf 3522841)) (node (lf 123708011454623) (lf 1477237858288320580) (lf 7449960491) (lf 3195211)) (node (lf 162734700625958) (lf 5839151123) (lf 70926084186161) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b82587c3cf079613da586c66d0d21292613b827d0ec30c943b080668dcf1f9c37342fd8bba292456842f785fa191c17b4b0b83762262584c29314bd28562368b070276016450a4b0788d611b417d4b05919a235c25888ca960716ec30f4b018cda1a7a57fc32b067d12a608a84a895fb17642d9861e95f7287403c8281067d2be615b8af78e3e07ea57ac633081e1492579c3f708251ce63368738939327244064af1862e172434e4aef87a20f3c49386b1062e297a576cab10da20aca575c293134d1ace05382b48d631acc31d86b095d30fdc21e4ae787361292572c3dd0c1d2b8e284854a95c31ce415a4adf8a122b4251fc83b00f11ce639c8a3f0d212b76284850b0bdd2b6e2c6822295b3085c0d444ad87fa12b421c4ad78cda1adc34f46bf90121afc0004767900a1d9a56ac0e101d92b4e06c80ec95a3198c2ee854a93eb198c288864e8f4313744fa87a0959f19744a64acd952e1d040774acb856a2b264da8412958f19cc562c48d0d211e1e3c3838895870a8c1614ac18376159c1004abf89fa157452b8a7b0a452af6078873705692aee14982d6957318fc2164ab7860a282a55ac4310c9a0b0a559c7bd09c52ac631886350d262abe3e78522955b140c282897a955712142094aa98c5e104a553c29314a11b0e03386e50dc2201440486c30e2200040548178954b037406c898a954706ec550c293056d266e182899a94f30d5c53c4a9f856e27f631b84128e3f27f438f4a9d8d2628cc2094a9b8d1e2a664e7860e952f038432e82d4952b0dc42a04a93850e0a0403c4a0582e6138a3e7ca050f9d29fe2298a7e94e3114c53846ff8b3e1a3a37cc8070df11b6636c86fe8dc71b8c0334a9192e61dd2158c29503760ac4547c73701e12a361d5862292eb059408946db8db6197407089749517016c12446d38da61c7a544c2dd12d51c76403871c950f073c1614a85876e14da541c56d0a652a0605a8a7094ff0f7427147818f020e224dcc71f0fea1bea3c9c9b90f2529f62948a7b8f961c6a53cc4fd0a41135626a80ea94ef0d5c2b2852894eb1494319841494e7113c53949f386ae27ca539c357083129c60b980f094df11440784a6d80b60512535c0bb08291eb61b185368f071eb4364c3890d921e0a534c05b0495299e0f0831905a51bf63e186fc8da31ce439d86d10da6204c3e78a658d2618b42914a6386060a544d34a618ad60f741c04a5f8cb607941694a1f8ce61ad418e8657143e1a3a52ec1bb0a51296e01b803905ad2966291862d0d1d295e2ae81e503f529560f2856303f9294e05d82ba8f3b20743ce4a51861e0aca527c09f08da04423b0c6e70fce1d82526c5d70a1e152a4dbc9b70e99292e4c7880c9493190c3564a47851a0a1403c42638112098c03c4a4589fa148a521c66d0d1d29063cc868e947f201c4094a3d8b0a17b4137826905f11a8e1fb843a8d431a8c31286a0947719e41724a398c5618c434f4a37930a0aca51ac8bb03762572519c8130f2b201c3ca4a318cae0c7416a4a2f8c621a42516c5cf0c0928ae286853294531dfc1c44a2786620ccc03c4a25863a23ba511c6db0e9a0b9a509c21705fd28061938a00845f12c434f415f85f60bfc0af8a12841f08bc11a857d041d2886324842e943f1a7c40d880c943b0cb4197807894371aec24284e2943326d420a4a17842e091250ac2ab05520052509c26700f128462848530941f071c161470990221c22506c66d0b561a3a505c6730d21282631e8532940f18ec17d4a058fea2052501c9850a492806194807893ff09840af807893fb1b4c39d470b8db21c2a397c7f50e5d27ee3f787cb90221f2a4fcc32b05f527de201842e93eb1b443de49f387ee10524f8c31109221a4a380c80b0e0127ae06289ea8e4b202c39249ef85460bfa47cc8f9002927b6427891900f127ae20280a48f9b201c3e648c3918620ec00a49e98cc215bc33449e785ae27964c7871893c7143429a49e18a26193a4efc1650221277618e869e8e831d0440e86f493b7019c1c486e310161dfa4ecc39b094d275e324841d0a69275624f842e93a715cc33447c18f861f024e8c4dd101f203c40887ba939f265c3f749cd90361fb23ecc8070fb1272e1b484328e971b643a5481b903a206a4e4c4b10db61e7421d49c7896213724e2c8210e8b201c3a249c39042201c3d049c18806193a4dfc1e50a7d26f62dc828b0496021c311473f8db21cfa4ddc0ed0e6f1cdc4dcc8110ded26de40e880c936b1b5439e47fb8ff618e24d9c0cb058526c632d853f0c6a0b5a4d7c47b0d1926b602b824a8dd71dc4367c0670d9e1baa4d5c05700f126a624684dc934f06cc15949a5861e06fc15949a382fe061c03c499f8ae6267a4d0c5b9039e14ca4cfc5b90a6526760dd82b28f3325e440946d58daa1e624cdc2950569266612582470336089a4cbc811101d2656203864e9327196c27e81b703ca148c29f89918f921f5640e87d4931f20743a041d7800a003c0eb498d8252048c02580f901ee262e00080670d82202c371404f8252048c02780f90dba262600086c58d8a1b0a4c3c523130b1cec4c1c7f50f9d260614982b492ff20443c9497d814e0b0a4bdc00107121b0c402878092f31b4439c49778ce61a3a4bac74105a925ce408873692e30bb4123496f830605f403c496d830a0cfa1ccc3990029) (q (ReplayFast.packedGroup 6 0x152c2a8826d0a292ea634d89c3087108be32a822e974f194c2e7869c974b03842228ba38e921bf407644d581c20fdc22787350e7a1e7437e86d509a92e863bb87f0973f02ec15b873b0da6295405d82b70e7a1cec37e877b0da6113c5c9856b14de07f4530816f03c21baa26ac7e109aa104a5cec56906ae29d25cdc5730c352e660708b5e972f1cec3698b8696cb00245b24b95895e12d44ed4b9382ee03c25c8c44515a92e3e1038505032d2e362e48992971709e40248234971306cc5c3c56b04012e1613e820097070fec2094b818026004400487b496ff004c00880090f852df6391877c96f7195c0f085d105a62de64e2869c96ef031c06087c696eb02ec15a43d987b2276a59fc569167d2dce2bf800180021ca41064b71835625f2559c173090e113c5598a8096df0c7432b829b0bde2d841694b6d802600443c74b6b88a629823fac0130fe92d860f08b6096d31ecc25e4b678cbe1aba5b2c01300221f1a5b1c20513152d860ee8aa496bf03b43a085ee96bb0d6420c4b5b85ba21ca5acc2dd11452ace1ee86f915652d5e13d860e96ab183c5a9c71d0fe12d4647582dd11712d3e0ee81ad03f92d3616e88e48dd70f143758342969715bc2848b498a6a14cc5a1c3b506d52c9e33085710cd12c5602483df01052b760db82009453195c1694a078cc6178c2a549f980ae090a48ac645085d24462f1850f0b2124361b480310b7e092a484c2170fca004a482c2ab164e0042480c29310060ad447ec9730e8523e6343847891eb142c32748db85560aa41cb4297852e0a644c448a990ee2ca412383b7086521de1dc83b50865215e34387fd05f5213e34182f890971a0c4fc484385020a1c408482f8c82281a40ec4af09621e1c36486ed0d9a14043fd4811940201e407f82f68fff11b434387ff10170aa417f48098c8a10c2403c64d086520160dd888090070a4c16a480185260b4a3ffc687072e1ff415582fe8a9f153c31e85528ffb043c1cb47f580221eaa3f9c64d05521f9e1a484328fc7091c12185b30b72004c00481d88fc3197456e401590c600523edc8570fb51f1e43387c68f8720fc3e147b5906e1ed23d5c84f11f11ea642987aa8f4b217c3d4478f905e1e923c6c85b0f1d1d8e435878c873b212c1ce434b80860d2a0f7c3cd03dd0dce425876286870f141a18372873b210c1ce401380260e72004c00907390046008839c802b243400a47db920200523e3c91100291f0e46d80148f6b22a400a47ab91fa00523d4c90900291e9643b80148f1f241400a478d922a00523b1c8f500290e5e1cb801486970d2c00a434d869a00521c6c38d00290d261a48014869f0d3c00a46cd8ec61b323aec7630eb91cae3b1872a8e0b1d8c38246df8ec61b7a1c4c7b50711019e3da806680031ed400047138f6a1c4a363c7e70d8d141e402850688032014200476f900a1dba3b5c80b14511b0640586c08eaf202c3ab476590121daa0acc76502b1007e3b2801e8e471d9439147318eca1cc2386c8070e190276403809c8eef201c3bb46f390221bca36bc8110dad1d3e408874e8dcb1f0c37240838f86020a3c4c7c30f491dee3e1877a87531fd41d447858fea1fca3bcc7f50fb51c563fa87788b0720742c146ef903a1bba0cbc81d032d1ba640e86e88c73200431c470f900618e2386c7ff0c711bce3fe86388b071f842c146f18fc6160a283c7c70a0d11963d584648ddf1ea423244018f1a1002376c78f08010ea63c483a887131e141c441978e2a065a0acc70f02b11ba63868158813b1bc404e46e58de6027236bc6ef0139020e376808280cf1ba403346cb8dca019a00fc6d7003d000636580008d8f1b1c00046cd8d9a00024c6c307131928561cb8a14946328c458a4aa5806e2a923bfc3c90efd2ab61a38aac950311345404a3d87a228f24c9c55d13252b762228b4294630a2457f4a0f854a283a2f7c29b146110061a284008a0f0d1c28345d5879217522e9c3c90ba513061e384c0897b0f1c25e44bf878e12fa1b0c34106c10dce01d837287cb0f0c1f245ed87a22b72131c3d104c50dae1a4836a87e70f2c1f943f187960fc21f7c3cb07dd07c602081f08bd70f442f541ed808207b2204c34d08110db61a4836c8bd30f442f4451587a217b2267c34f0a2913361e784ce89970f3c2654375879e13320f7c34b06e9039e1e885ee808b01040f7403f807e039a01ec03d00892b6e1348ada949f04cc5274b478b9e2d1627e853e96870fdc070843a8dcf1b9c0334ae189222b825a0c0e111951b063608000967f0d5c1bf4b3d83ca07f259dc6050c1e172c13e89da9673086412247558eca1d523a6c81d0e9927fe04489fe966f204c3494b358c6a148a599c3af011d1fee40e87fa85070a2c14180789663076c16b4b2f842e0be23f2c68505f11c0e10c81a88d8b03f400086c50e051dfe1c485d30efe202c3f24b2d85da090a595c46b08ce1aba4fec9fd05692ca61dc83bb048d28fe4638a3e964f1a1410d82f8964b0eb41dc861e964706ec4ad4b218b7214e258ec6850b0a162c58e86ac962b2c5457f4b1f8346193a438c311060a21c258ec64105f12c6e19586b0963312ec25b89da962f2bd42084b158d060cac1428a4701fe0bdc17d864105522b6c35647118bba186a370c0670dc220243884b1380da01ac19b4b118bc61ab2570c311017a) (ReplayFast.packedGroup 6 0x7fc4f282d899c702b405c86c09743183c5d0838299c302a44c44cdf96060b5a5bcc6570aa2152c0ed85c916f2200266ec47f19b719c43484cd98d221a3c1d2847f0f01335e34689970f3d335613d8a98852f1b8c36586c1052e02ac15a4b358b3e06ec560871b12e61f2c59a82b2948b167c0dd8a4495332a6434a4cd38a423346316868c959302ec564881910261cfc3ca89fc959302ec517869116ea18bc5644ccf8d6a290a666c567037607ea665c351086533262cb866f0d1d331e2e885cb13b533161fb80bb155527464e8869081ab0f742af80d4935305cc4d44cc3883230ee61d8382998325cc1594cbf8abe0dc41c04cbd8d1a203c26d4b478ab22d1a65dc2930cb6079452a8ba3037206bc5524cb9958207fc46781e50ade234265bc8bf0d2e1f4c36c873f0f92263c33088390cd20b7422088a3154602ec14988c908aa233446580e1152e03bc0b78a4893c715cc4f14cb591ae17740ed854f0ae22352659c3dd09c132863a487450f1220846504cb1975e326e64d8530995f0e3c1b646778cea19dc4ed437989622e54375835506f132b6319853c995719dc34d43d987c60f62654c0e108922a5c31b843a994f18cc2934a538176294a652c0b314e1328e0dd8bbc994310ec317822e993f0dbc21f4c9d8c6e18a438b4c9b80620daa3b4c6cd0ed132661ee856b0c19325e149899c945b14f43ee87d90f12208421c862f18a9035635c8a2c81a3034400280d4992b0a4c5d180ed03b61bdc2a889730a122a8c4674ba397460b5a649c97f0f3d135605d84d5154532463c4873c991f09ec5c34a198ad20d5c50c4c8d8e462e1a50cc45101762862645c56103ca173c16b8c750a7d32260b980ea990f27145d34c858ad226e610089b901dd320e5e68c5499031c543df4399839207441cc4c7f8a12154263ec64d085d31ee227829301762aac4da82b498f3070c15b4b2f85522cba620c2ab02060bea5e4ca9718821f8250cc1bb179218d43198a19056d2f260dd8bc898ef079452f854318eb1de43a34c73885a10bc017836c901320241d9891498e318c434e4c298b3630a2637c3fd07fe25ea636c43d087e0ffc4c484b898d708840d444b98f0212e43654c6981be036c4c54c35836e09ec2d18abe96070a7414f86c085170a2c1f58b028f43113c3d087e097830f74228859f186a0d5c316852117820e0a4e6c69b139a18122f2c5e50d592fe632d81e50a7e17245fc82d298cf148c632c1bb16b1318e52189cf0c0d318637c87bc98bf269c0d98c5d8e76316e3698a5498b30a2419f4c57989a16ac4c188150d1d315632a84b10d35314e34789cf0c0930b62cf81bb0d1e1e641594bdd889a121434888130f9a1e5440683570ad229cc6228c2d082216a42cc86370c520fec57a878717ba06f43664c51860a2fec627c799156d31362d58bb8989719842a8854b189309b40f64c47882a1e4e3c980ec988b0d5c2b48c438a4218cc208409985ce026417282e70afa03f43828786985b0fe42408c2d0d212a6e2d3827b153531063c48748987f03041614c3d889e1214617868c98771c543cb4c39854e0a943e34af3888a2bca50dc44f07c605dc50d4c35889e167c2b38357186930de18e829b1762271454b4c35890a0f7434683830eee204a619c44f15552eb614d831d14be27145d6431b86360c643654c31854e193a617c8130f2a1062616c8130f2a1042615c509134126b614389ac985313fc5dc4c27829203b2612c51b0ff5308e27f852094cf0a6c5334bd9853603745ec46bf8c6615020e2c6bf0389173613b85cc9843176433f86aa983f1e04280898897b71dac5fb8bdb13b529d63e5897f06be06f453a473385361cca60ec31d0d391cce18e82ea84ff1ccc13f4c1b87f2104260cc8691226276a60bc16f01ba03ba3c1c5cb0d3912563c18494982b0b2c1734c13829e0b9a608c87f0182031c3ed4c0f891e30362d2868c98170d141a0841098130f0c1e4860497eb14045fa471785a62d8416a41c58e2e07125f2c50d0a6d19f60de82008cf718bc33d867d17ca1e1a603c201031e07fa2e6c5cd0c0d2f6618d82d48b4316545ec85a10ed5301605684148feb24643fa4c0384f20802600c17101e12ffe49580130012004400a4bfd84e60cfa5fdc29516e92fe618b86ac97ef0c8c19086e297eb06c42914bf3838e29a40094bf1808a09c25f7c34d069e193a5f6c27704b209740fd851f0c0d2fae13b860d0c1e096c28f81fa97d30e8c20c4be78ed62f9620983a10829020e0bb808297c7052c0a6869e8dc31b840bc4be187920f1c34d4bdf868a0d1c3fd408384fa0f8c0414bdd8362140457a87fa97b7174434e4bd98b2a14a41ae876a97af17242a64b9d83762e725eac5cf0ca61a6a5e9c09f01a516562ca84ff0a4511f61fc847d08252f462e585950c0d2f3e039806b051d2f364e686068feb00243fa4bcb862e17243564bc98a4a1f4c3e8873f0daa0adc31b8a6a96ff237c5bf4bc78aaa249a5cec4511739294e529873714dd2db60048b6c961706cc5854bc5806e03b25e1c71f04012ef627e855d0a452a0605a8487177a2a025e0c7cb0ee92efe3e98524977b1bdc4bf8a729777260c2914b81915a2e025dcc1b70a452ede21d879d0de927ee4fd8606976b1f043fb4bb384f6223a5d8c679045d2ebe284856f0a652eb633c8ba69757))) (q (q (ReplayFast.packedGroup 6 0xb6c4e2822e9a0b1a343298d049a0f0f441e786aa9a0b173c40687d51a090b6e14d831d05b5341627e85590a7d34066808937089224d2680c44f088a250a67fc0b701e133ee28785d70aa933de2488af299b7255c35a8952999723bc35c88ea96db001400781d8958b19b4562487990f22db25d4c62f0d3528b61b88655088e12c4516862d0c662ea265cc45301e132de133826b03512a161de8a84992b0c1c1734c6d8b662ce2633caa90d1931960dd829901560ada615c66f0b321a3a60fc4150c6614825f5c3dd09b52ede27f8c1e96b3173c29f4adf8cc62b7a582c48319b52b7e2f3832d0d59280e217842d014e0d4450182ba959b094c127853e937715b4615478b830226ea3b2c7650f1526ee0bd8078877704fc09d83bb00bd26e61db836a91ab15b456f46bf80c6235221cc6bf0871262e23d8692918b05ac07848c18cde167434748398f9e290a361c44501c20a4c05d89bb16e9173605b80ab0d8101960b784b3176e03ba031c8bf19f6234467b88cb0cba038403185570ae215bc46988cf0896167c2e687a70fa6019416e88a30376148c319843b029a055c566437781c21c64390898f0dfa3252032ccfb11a2018c2b888d300ca1ad445f8557119633dc41c88c50d861bd437d898f0da60dda361ccfb11a2018c2b788cf0aae15c4469859f0b9a1f4c5fa87f90f4e019435a88d7117e262c465844b01c2197467b88391182231407680ef18ce18cc21d84ab13721d1c3698b0504fa09dc3614b0599f62344031857111a6155c5ac88be9373038432e8a9705ae0c5c52481e10d621d842e4807f0c11173667d88d100c615c446980650d6a232c225855719ee22fc41c88c50e961c8c65a8377952e29245ac40659316232c67d88d100c6112c2b888d301c2197467b88391182231458283e100ca1b643a58cb51371019667d88d100c615c44698b0507c20f5c4c5856f119e167c465844b0aae038432e8839118223143d387d30ff220644138bf500ca31941ad837717d610f42e68c6e98cb167c32e8521184618b4319868d0876117c3b58bdb0f5e12fa032c7d3117e33ec46880630ae2234c2b788cf0b3e155c0328beb18ca14a25f5ccfb11a2018c2b788cf0aae15c4469859f0fa62fd440c87a7160a0f841eb83d313162334465844b01c2197441c88c1118a0d6c1bb8357087e31b446484ab0cde11544d784ee960b22fc4c58cfb11a2018c2b888d30ade233c2cf85571196112c070865d19ee23044628beb04fa2c1465a877d0f4e1f4c40c838306ae0d5416e88a30376148c2ca862d0c6630b4346843b0622117c24a4cb581c21b643a58c9581de052c54b4beb917e33ec46880630ae2234c2b788cf0b3e155c30787f90e462d6665c8b58960b22fc4c58cfb11a2018c2b888d30ade233c2cf85571196112c070865d19ee20e446088c5160a1b4c38a89830f0a0e0c5fa835b17d61b8c36082dd114602ac5f6c9bb15452c163a386fb13730b5c07680ef03c20774361c6c301621b824c5ccfb11a2018c2b888d30ade233c2cf88cb0896155c070865d19ee20e446088c50d760f743af883b02de262c3a38815152e0b5c0f086e30ec219b425889cd0d1a172c23f84890ed5262e462883919ee232c031855719f623442b888d30ade233c2cf86bb107605bc070844b07ba1d7c45f88c10da61c544c1878507062fd4307835b17d61b8c36083ff13161bd407680ab16b1262e070865d131e1e7454b843b0962292241dc0e108960f743af80ef0dea1bec37c898f0da61c543c287bd152e0e0c3028cb317da1a6425987608ebf05dc13e80ef0c1e0c963c286fa80c722fc5ac88cb01c2197467d88d10cc220ec41c88c1118a33fc4648d01119a11240f78c95016e02ac1928b0509660bf4469856b00c61d0c3a3874912e61b4c37e80ef02ee154c0fe81ff035e0abc13b82968aa707840ee898a80c7232c070865d19ee2a5c03182d6864b232c32e80e119f62344330883b19fe23240f788bf1a0223342248c95015602dc0538cf710722304462832505ae1d0c3a387490e8a25cc38a86fd0f121f0441080ef087605ac0bb83f50c5e154c4698cf511ae1adc1178bf7062e1b0462c81af14a222322a9c6bb07ba15ac26d838308f6332a192c8cb0cba038467d88d10cc220ec67f88c903de34044668449192a02dc67b8839118223140ed81dd0aa213ec28488cf037615a40318a970e861d243e587890a4a148c21d83550b3231ba031ccff119233ec4688661119620ec0f781db0aa214244678569037620e432e80e11a0223342248c950156230405b81dd0d821d7c2a985c909f60784462806317ee1d8446b8cb502de234c4dc859f196e148a031c44900c605dc19280ef0cda1adc6788c549a0731840774d0188aa19a267fc8cb01c2197467d88d10cc220ec22280bb03de32524eac49f13aa061421684f901920eac1b64cfd851216e429885330c4607441d5836a97831aec5e04cf799ee22fa67dc1e50ac631d44654cf9861e317a67bc29316b131d632d80e108960dc467b843d0c6e18cc16b8c750a8133de32d87a70f461d2c3bc82d70c6a150267ac65f0ae20bf2679c44f090a1372675c1e519d62e9a678c6d9104d0bf62ee82fd15a2154c2888cef84d607b2676c599036225ea675c9c505b133a632d80e106e22ba2673c0e101dd2f365e6869c99cb) (ReplayFast.packedGroup 6 0x237446c88e3114a23bc6658d3d07ba15ac32a84b1145a2eac2b7829301c2239c2cf8ac106f21d7c1bb8d3e9b6f085c00683351b6e09cc4ff88431b7e058c1418dbd049206ac0e488e511d6239c2cf8565170e0f746978b549b8325a4117c66d045d36f60068007142636c42c98db7066a27fc6df81630506085c4218273062e0aa46d988e511c623ac35d8dbd0be236aa6dfc217001a001c50981411016128c0094db18b6a36c26dec3dd0c1e1fb44c788a51b770a4c54b4db9947a07bc2aa4335842e00340038a130552016c02b80131402289c289880b0d0a058c19a8cb704de09042c84d3d91ca23ac69e88ee9b6f001c01e82a91b66085c0068a1305be0cec5008057048e1f8c04783af07dd36d631f8665033d1f8e12385bb0fc536ce0e389b29b6316f400949ab84c226aa6d7cdaf12b215844ad4daf8aba159c4b04dad8d6e336a5b8c29316e2297a53ec2170552003465b82431357210c19a4133885a04cc218419f842e00340038a13055229f40cf81c90a1a32dc6d68363002616d4405824902c626aa6d6c50d039210b429b84a30b6a004a0cfca7d042e00340038a131a46067c21684a30266202c009419f842e0aa4006800706da0ed41d983b71516091c0cf89ff04c2210c0a082f102c6193c32f833494fb085c00680071426242417b84a300b603fc2168351076a0d8c5458247035609cc1418a9314f936ae2b5856912b536a62cf852894fb23ac47385690b3e29f45c34da7833206840f589f910213696312868e8b9b361c07685cd0dc5368e09f8143010a017a514c31d14512b9e1c88ae6945f25cc4cb8a2f056927661c889d89b4302cc53887370575284e083868711b6284a57dc14100ae2bea53ac0b914e9367e0568b829b3b09f413b8b948beb17d42e884e309b605dc5ca484f8656213a6cdc32705ed27ee2e789fa9b330eac21a45398ae614e431183ab07e1365e333842c9b2b0da44034d938d0634526c8c621075e186a6c7c1070281363624284189b17072c1614d898bb21ac212ec69f04ba1a6a6c3c17701dd1fa603387e89b0b1a146c1c327043e0be26c0c3510705288e0798a229aff190c3574c438b560d5c6214d7d8c9616426bdc97f132e319a6bcc97f153d35de1d9836a90171a144054d758b6214ca6b9c213048535c63438d6f820e0bea3f2c58b0fc935b60c08053028935ae2d484890d2935a60dc81af1311359e331854f0a96190c2888adf03d9359656e85a314f729ec53b4d25885e34946914add8ad22b726b1c1bb0526196c0f282d718b7316c3a34b718e961f4a20ac79b0fa610545b8852497af076c5eb4d37820e050a684c21b0b66175c2c848f9820e23e2682cd4f0cd120765ef881c97b7195c5ed4cb18cc232c259ac567166924361b2890c978315945e04c6b8d6a3412087c00b021d2f862898c6a8b8f0f341e8854e8b8317041c885c6907715a441d481d878e20725edcbe117b52cee6048b3a8ebf0f8c3af4b9f85262e7a62fc29318bd2436015890c998f0d0469b45598d721562656c3c9198d0f661e183d88aa700e42a94c9d868a3272654c65d1951322e32b8c8a98d300dc6344c778cb631da25cc3c709712c661e38b1898c71ad46314b95878e2e52637c6591959306633c8d08948b158452242fd8cc60bf258ac34518dd24c64988c1882eb05d458a49098552242241cc6b510712b1e1858ac699d3110c6744cc5889e33125c7c2a1171d1fce15587f2967316d459c410f8d0e043a53cc55b14f10b6e32b82da950714245414c6b855231aa61fc2a7187d1bae01d86ea922319fc4884a078a1e281a5b2c92f16c92ce60e48b389ac3051409f805902061d8a6a4c933001235226afc2dd1179357654b8d5b8e961c3a6acc71f0565355e31e8b489aab086c17f4d538d761a52644c0e1089232226a8c7cf0d25352e0f28d4a83870d6c0e185249a9f197c33089651a9b07944a68d4b8ac631d26a4c933002600443b14d47945a22c26a2c3ab07e5345e22a8942877f149c29484fb0aae153202ac055000a00c40118237047a0bec04783bf025e044242bc32705fe066c111410f821e0aac00780050736215c68b82fe9a87157c1b88cac8c1701fc03e860a995b1e743ea8cad0879160e2c187c89a8303243e343798aca0f7422986b90cda167c3468cbd1026205440b84b50eee1e143e0860509c6172c2e8817706f134fe35c866d0b3e122423f8cc7139934f651688e8996314242a58bab0722161465841ef808607ba61dcc3b082126be4cb89ae945b157c2e786b9145934ee4cb86949a73040c0a14a958ab613f454a4d3786aa0d6c4bd4d35805e0daa699c66d0d6e1a6a698c61b0c420ebc04583f08a7b264429e4d2f8d762392696c3f7092202d454e4d2b8812193a694c45307ba1aec68f4c438d26204c3ca87cd1885349e18781bf05713496251849b0011348e218842f07660db2690c00b000600343e14d1f82e61234271880f0d29347632484329907292c34649cf939e1a322acc5590b9e320a68dc3b50c452ec618e8bb09073167c41c8d129a3310bc21680c50691345e13382229a2b0cb42f086ac9a27167c6874d118cae2fdc37184b50d3d343e27e85590a45343635d866d0962343462a85fb0bee32f2686c81f104a265c3e0868d0c02136a682c59f0cda3412685c653168d342632a80e1063a)) (q (ReplayFast.packedGroup 6 0x85c19a800d1086090c0e38199003a2ca40cf8007001e09c43c58d3c84c323a40f8cd4b11c5007600680071426085c19a8ccb00262424405831701fe007412482470356071c1398843050607c41bb896112b62c8c45c41f1803a085c00680071426004c40580ff122100761548217001a001c50980130a2600740e381a912120cd465b880b01fe1a140cf8a7d03e20aa4007840913e9007619a8217001a001c50980130b6628f453b8ccb04c2007253bc00d000e284c10b8335199636bc2b380e311cd09860d582431086239c0dd88a4803b28f400680071426242418b8217066a332c00e88a5073e0dda00eca3d001a001c5098593066a085c4848317033e332c1548843109e038c500801d116a25644af8b090cda1ad4643401d830201ec00e8d0f0a520d5c49d401d8f92206c00e88b714ee22f200ec7d30e7e1f2453d896504c219b400e4a7b931e2c2253bc66d0d6a2e9a51ec00d000e284c00985b30b260cd410b8909062e332c4ad88eb1086038c1218daf12c206ac0e384fd11722dc4291483b92b206ec45b46e58daa1c8216cc567037a0d7c6d442d185b218ac16845a1848606a412f828e8b0711441ab81ff0e3625fc3e58c1e873f038c00680071426085c19a8ccb073e06ec473440d8e7625e44c1881314b10efe19a82171b8609221cfc0e3001a001c5098217066a332c473839f04e60efc121439f801a001c5098217066a332c07188e7073e23ac2cf819f11c2144415483bf0352076c53d8ccc877f038c6e3439f855a0cd410b800d000e284c41d87e30d0a004c2dd8dbd0491038e1df8db50552085c19a800d000e284c665819f1086090c0e387e30b063734268839f0356091c2c9884f147a22ec0c68aa1052625744b5893f121e219449687350e7a1cec4bc85670d6a195c40d86d31306204c60785951b521a34206835f08f612040a085a10f0e03cc3d786cd0dca03940718bdb097a09f458082cb199928f61df8db50552085c19a800d000e284c665819f1086090c0e387e30b0637341cf81ab048e164c4278511001e19844b68a0101a6051409d847b05e236ac01e808f0c9e0f4c1fa8a3d154222d4457845106ae30ea51ec73b12f2260c409868d0d6a257c53b8940877f36d42c1839f001a001c509821710860cd412181c70fc6067c66581ab1b4e091c154884f12b622e455187350e76263c4c1896712da280403d831711720a4c4b48657127a242c49485930552001c007866101a604ec38b82f106be28f41df4db58552085c19a800d000e284c665819f1086090c0e387e31b9a0e7c42780a7028a2ca44848a0100f6373c6da893d017622e26e7c939017622d26dac317014e051423d82430356091c2c9801d115e22f435a868d10261f3453b401d803a1ad405d8940803b0a4c2b380a7028a11ec12181ab048e164c3468db510261d0c3f787cd181236a46db8341003a189c38b4dcd909e18b4336896912be22f44a085671b6e1f4c39f80bb1545160e1cf800d033e001c0078217066a210c12181c71426160c69ec0d30289245e1f7808e8b072ca4252439f801a001c509821710860cd412181c70fc6332c0cf8da70552213c171818d02d606143c5824d064e09c459789090b9219ac1cf8dad1b96160c393c94f1a7a22ca2c1c2430356091c2c982290b0622d45e088ae8b072a7c4a08939153e245c42688f70ace373423f8dcf016e02ac36689890f0e1c9c2ca84ff0416160a6e7c3dd19720c943024dcd922e213447b853b06f12a7e05d8485089e1a3440c88130e7e1e5454f4dcb92b6372649e8a19117136b66d68dc912d11cde39b80ea9b931aec66d4dc7833e071c4528dc5943223826e1c217066a36f412349ab8caa22c2488c217066a091c00680071426004c4848911135536fe35a88ee9b7b085c0068843038e0b7a6dcc6350c4e0b4a69eca19126d2c8e52b89e51611067e10b83351a7a091c2c9800d000e284c1548db30fc62c8c0cf8ccb062e2574487892d10ca22ec4b3856711da213c500896b00f6060433686b50cae0a4c5bd8db50e86207c40088030d3e1a740aa85cb0dce1b3c3d98db90d1a2064409873f0f9a2a8c52e801d0126154a6dcc155125a243c22f87870912038425e4db592e6265c551868d014e11ec0a24b23801a085c0cf8b23033e2cbc00680071426085c32282f7121236d44544335801a001c509805b066a24226dbc2470486164c0d585229b6b04ac476821705ee03fc0068a93067d34f60068217033e2c8e42188ec8aeb2c8c45c44f192ba167c4b3437791d222944738b71148909864ac8aa3116d067e00680071426085c154837708aa067c32282f9066a332c6d9883b0c92127c6da84f104c215d2665c1c91b620922278c32b05bd0986154821705f20bfc0b1800d099a332c4ff826109e2023403c4ccb842e0aa41238243033236e22bac4550aea19a241dc2a9042e0be417f8163066a00340038a1310750dde1548db3042e00340038a131b6e242417b805b01fe0ddc41dc2830fc50dde0068007142636dc4848b2f0c860aa46d98db5042e0bdc32280ff033e36f422086830d0a0b8c1bb47ad839216f43d6437783de20f447288eb11ba236447188a511de332c69e83dd0caa12c45168bab0aae15bc14988e706ee167c1bc827d107605bc69f4dbd952622a4095833e86ef07bc41e88e511d6) (ReplayFast.packedGroup 6 0x1cec2ff8bba9997195c682856f01c618943158c2d190d32de23d84349943112c4a34c878cba2512637c65d128d307e32e894897e7115432e8942978f0aac3ed4ba789c6117c26040758ad625a200ec0750039202e03a880a968f01d46924b2980ea36c23f1c0750fc52c3e03a8cca8f1701d43c54acf80ea2fca004c0750011004603a8010920b01d44824a9380ea2a4a421c0751085204603a8810802701d400949ff80ea27fa513c075144d287603a8a1c946301d4518428380ea0a0a523c075148d268e03a89a282bf01d40af4a0180ea280203cc07500f125be03a896e930f261c15943cf879e0d0a4b6c65b11d1237e32e88e281c7038c187865d11290e3618788a081c7038c18286be85df04ec0a2846d0225038e03a82ad05be195c4b686830d0a1a1c43583111a92196c444896501c6016c46f833b06720bbc5008afb0719237e03a86830cae197432d89650d0e1a146a4805b01c621ac4348645055a237c17a810310861f8c121824716521d8a46fc07510d60bdc109878b067e316409d823b046e25a40538baf11be257a4b6c075055a0b7c32b8acf12da0cac19d833910d60c44500865b1112015c4b280e3071a2bec176814102760ee401689ac871b0e3401e8103011e0eb40a0496d959e2d1c1888ba7055a0b7c5978c41161e01d402d86510d5e1ab41c8896d04261e2c5188aff0bd62a4c11d823701fe2ebc09d80a70cba252446f894492db01d41c782f7108603fc4b684ca968f01d456782ad05be195c43583110cb61974444896500b62d1c109878b067e3164549823b046e25a407f8baf0276257c05388de968f01d45978c410ec6016c4358869071e0ab417c88430486091c3f1864d165325b40d5802d12d2255c5cf887712812bee02d8243165200b40a24acf855a0b7c32b8afb06562b3a57dc651165e2bbc3578b4708e62cac26482f705f6084c1558311174e2bec587c003161d2bee03a878b15f52e9e32e887c968f01d432886ad165e24141888ba7168e000c1ce865b0bc61e925d3c8790cb6178c4414b4780ea24145978b0f0012016410d8b1d1086091a587c65d0f512bbe32b8ace95230c3c4474a7b81920d9421a4a37862221ca509ca19110124ce03a8b07002200241ce8bee925f0d4421a492b819e348a493c42d005e10ba491c077186511c6238864e91e71cf405988f28e731ce415949218a1e1a14684491d860a30b248cc62b0a6214cc1a881ab07062a4415948f38dfa29c246fc6270c5606ec2b3859f130e0ada463c93514322512456c9b5056d1a46348895a90af00ac542836a908f159c2914691943224f22e6c62b1ab208022e3c35714d511862588ca087a3157c1b8844b01c231ba1e7c6cd0ee10f362428ac88797063c16b407580ea24ba1e0c5a509261a521dfc55305ad0e8e2d3868e873f215c17d439583ca2d1a1c5cc8716110dce6b4878080eb237c03a83be82370d5c2cf841100ef28cc34640758716046c03a80771242115448e89191a9628644938a13124501de19183210cae0a4c220892b0be223cc42383cd07820f4448e80e10962352c49386611426248c6d581bb06e6076c0ee85550b9a13ec37a86f70f3a1f2c21d85950a46070c29283a3162901d603a8661146d01d608d838b063a1afc32b8293072a0c5c46f891d01c2352c4938a130b8e248c2ab81bb0896286448c807706e629ec03a80051a460e4e0538bec86e70b5c4f281fc80ef0f3403b83d10c960aa40f6855480eb248c493892b11e6211c1e0839300ea193c288837305f604444ea80c9124210bc23d8378872b0e2c18b811b079a01dc1e886490c9a18fc322831d0d7e24746a589270aaa0be40d0c1a103d90e2e1c58921123a046c49588f3078211242b58a2d124e284c4918293152e03843a187470e9225cc36986fd1546319451e8c171b0e02dc2a9438b923a0a4c54b80e10e921bf422580ef01da05ac05d8b0f08aa246208dc3cf07a224cc6a786b11a0e0c5c53d829302361d0c169865d1239046e49589331a9e341c23086bb1242237c1cf88c7060a0a4c53d866b079e0f44358831707260e541e5838b12e61d3c4cb8c9713020b9c4918a13124e2bbc3a386d30d221a4c23d811b11591a4649585610bfe07fa230c8df12660e7c4638d4f1a0e0c14149866b079e0f443588317125623cc42383c1185a248c5098aef0e8625cc3a7899713020acc173868f0d22332400d8095035e1694230897a942715bc5094a37946e249a5b8c1b305752c8e0e78ac2963710cc2968ae380620db253ec1e505a129ee31d8643079a0f440ed81e5178d28a614d8a2894ef35a466c492b925624ba4fdc9fb1945171e1e6807707a2171a495c92b079a01dc1e88a37124e15c42e3c6610a96171c28881ec947b06ec0fe4a379a962472509c3cd07a2198457149fb836e1f4c3918a54915b21e40c284f4877f0b74456439f879e0f4458d4377853e036416b43358e9e1d0a0cfc1bb146e328a00ec377073e038c452801d06ee27ec1df85bb042e0cd40cf85930552038c28881c7048606a4561827303b6029c47088eb0ace160a4fdc37701c600340038a13042e0cd466588e693eb36fc475491193f6343a484c0bb1271202e14185bb048d0dde00e8391033e00340038217066a0aa400782611086213c1238243165216ec0e385e906ee28040c08d3c86ef)))) (q (q (q (ReplayFast.packedGroup 6 0x395e2d7859d0f0d39562db85309ca319842b785090a96312462585330a6a275c1548e509ca7250c6a589509ca316143278e4f8d0e1c4a5ebc65717ad37be0718dee9c87390c2174e4d81920512725c4051a45392606180c90fb5391e0a28265086939164938d189c8710b449380c30691390606680c5002938fe22a8b269bd3114c225894298e303844c78c711bd20b426bac50b1ae938f601883489c77191434286870e2610b271ccc9711fa2c226adc4fd1ab6297a0aec15d1c6f128c24d81c08a831d3c173403b807600e42a04e118b5214824fcc10305da034c01689f885d703cc175458f82061e92267c58f034e133a638c657131e206c6388a969c0b08440d44409814610225f7c00900262fba6e3c2c31b8e2d226fbc81b131e17440f08df69473206c4c78151029e28e416a45f5821e37ca2f9c5f30be901561c78054803f02c400f465984f61962609c6b71825019622480648d3f195c34f4b458cb62d126f5ce111c0917d62e585f480ab01ac02a4d5d8d6a37aa675c65d1ab9007e1ad801e87b30f241ec45838ad2160a488c65319d519662ae89108873196421c4c138622304a032c0df00c92dee1908b7a9bbf194c6ef469f863a1a7a5dbc347176d350e32c8d429ac300746b0490181c624026eac0031ba92d162ae8b44958b1adc5624a958cba2a525f9c49d17e537b60dd8abe872b194c1ca422f8d6e08ba3d6c50d0f59200e07188029003038c4004b118cc62c4266cc66319b136ce1528db284cb0edc6f641a184ca068214cc299056938d61498b7493e7110c4f94e33820e04f2718cb19087538be6a588b09c5b07345614e2b86820d1c2904bbf82062efc09f4e298d0e31026ffc799057514fe319853e977f126425081c19bfe1a14008401f8096070400f8bbe9c4f07340e387c69c4b18f42c84e238396074c00a4911836e168c4884bd7931e206c5148bd70d3928ae0e58a2a82bb040c0ae8d39014a016c32284071bfd38862cc85229c3f0a6c35f4e1d80560daa5bbcb77110d386e44f8e1b110d270e4e18a389bab07446ea4e1b803a2dda4dac357136a1a32175c20305d5386658187169c2f09a40734e158d0e041c46d82fa86e7113c05d847d1b3e0dca709c71b170d381e15682de9bf70ecc0a14def81c2381a6bcc3f907f603f2535c50b0a650e964b98d78815f0a640574345868a0d0453588f687430e841d28528994f191434386851bdd31e64d28799141926d640987cd0f2a329c20840bf817e0d7c63c89b5083102be0578dfa98f302fc63c4e1187920f1c3504e0f8b3e159c34687cf14b938363cc89808873111c2b183710871382e258844717d538263368bde9c070be470182fe87b30f642e9877f0fd60f6c3674ddf8b9e377a703c4611005381665686770d392e0e0578b829c07058c088469f8cf228a44e2869e932b0aac4ca4e0183de2d2a6ffc2ab020635540084dfd87b218326fdc3fb15952d160f28b449bf30794514424f849e094c6fbcc7105a5285e0e38a169bcf06f46f34df5858637ce0e581d30f8d37c60e682c2952b079454a4def8e2610ca6f6c02b06d92d2e330856f169537ae3368c0f195931262a8854b033231225a5c5091896154400381991695375e03e8dd69bd317240ed854e9bcf0d7c2924dd39ba60b0a6f2cd23006210c26f1c77506fd37860df82ba9bbf1f5440d853f0c5a2f524c3c6310c5a261a6eec2030351102623a84089bb713f42ae8c4c9bb312c421d4dd7810213823f3c34d0fcd37562dc8283049527f64b9897f13f90bbe17781630275374e0e581d30f852c5e2dc894e95d300dc01d8ae910a129ce3e5897f162e29ca5f5c6b917d5374612e877f0d3532c62b78cb0982719b424689d091f3100c47c4099982602626e7c49b09462e026e6c0c5019a2fba4d5c0e3135622f26e3c02f0a69370e33f868100252c4633f8b10955f2abc3474dbd8d0631026dac3691b63074429b4da7913e16ec2d98b649b4b16dc2d88b649b3316f42da8b649ab315cc6824d4180120044009878c942b285447c4d3d89361c4a692c56f18fd023630c808d0c35343e34087129a13195c4774d078186350266cc5e30a1e1552465c305119523d633f88f4999b05cc4394ccb930a149a65bc10714a5321e3408c6f8e2614d20c5c4a3093600420aec13f02860574042818a97e7366427c4bbb830a13e253dca19127d29de004801100261ea2529c0110012004c3ed492380120752415ccc914ed1c4e1b48363073a004400983488c57004400980090f49038e071865d129518962518a7a881b103415946038dd60dfa2e6c4850d76248a167ca19113105e60a980ee8293029c1a88cb681c718940718a19190d038e5dd85cd0cce110407186570c5218ac284862501762dd4565873d0e7625e437e86d50da6204c53583510a6214d42c981ab090a12446d28a5301da052416781f903fa01f430181790d7a1c4c41546258c4a197449a4919833207b2328ca19129d171e22885c68c4b2bbc07186270c56173433381ef17761894643856903760acc39d86d3130607f429181db0a9e17742cf8c1e8c4b2eec0f7866708821894328850911aa152c2e48c1f17e61aec1ee856b18a6164c48c45cd8b9a2eee32d8c6e8b9b195c6828571183e332c32b8d051776155c07185cc977715bc64345cd8c4e18ac0dd82b30b9a) (ReplayFast.packedGroup 6 0x239a00fc8eb13c6381c4528a8f04c2238447188df03de28dc2258d4b01c223bc47486610ae238fc47284b1082a22fc0ae8eb5003d057671f88e502ba21cc0b980ef0df21ef46ab401f91d6352c4748a4d082a22fc15188e7107e237446c888f003e21cc4d98c4903ae1adc32186490a2238f44e18433062e24ca00fc4b101c2112c2b48173190a03bc13c86f50df6263c3ce86d3195210ec0fe83230c660ffc00f8552882b1adc61b426184c2381c45288eb03de2a3c473835708a215a44f1883d11ba236433085710b0223bc57788e307ee03845f780b9015a2f2445f8eb505460b0c62484fb0a4a10543e486d90e461e7407781fd04021a8c0a6807d0aa52f2633680e107ee0a6c18e85ef19d62f243a184ff0a0212dc4bf897b091e1042547c8eb151e07c44748e0108aa23940f78a371ca223bc35b8ebe98f31adc63c4dc5816632226abc6b7135128de47181ef1a9628da69bc50913d2107432741938d6e064a1dfc29b17b20efa5fccbf911dd2d7605c8b5c999b158c0ff4ca38e1e1d2c16b4a918aba07946ed87d30e4607f2547cdc511d514f607184fd0aba14f46514a3799ea23a24f1ca8f11ca3b044738d57152223bc22989e313d209824f1ce9711ce28dc47584291d76238c4f188a509621f0c6098e9895233a5c4758a37014e34dc2148ebb13c637c445287c31522030c6668e9c9aaf23ac5478ec111ce381c4528573146e0b046ab84570cd13b0654788e5014e381c45288e303de237c5f788e1019621cc64486f5103628dc06287c3151e23944758d4b11d219842b882fd0a2223bc2a584b11d7317246994eb795461cec36981bb14a92a3e4718eb711c22a3c47380a717dd3ade47584551b8b3ae44714a8f91d6238c54788e108aa3ae2547c8e3081607bc5a58eb6946f23ac016802f146e239c2b985350a12098251bca37114a033447080a717de238a51bca8f146e03246e24a8f91d62a3c4728027005a029c50c88e11c7e23a42ad81bb05761cec36989830402328c6ed82730b26092c4474bef88a20d5c1fb80e1188d2a3e017802d014e2fbc47080cd019222944398a3702e63a7447381bb08a62a3a74ec8eb0ae614d46f8863d111e19a422081b3151d2fbe74e80c710e62fbc4714b3792f218bc59b4e9d9c0e22926f8c57316412fbe5f78e9c82bb0a8c6d98df102ba1f0a3d0c50d133d064e24286570cda12c41fb89c301c21e843f08323064205dc3d3879f0dc61d2c4bf8c330172064a609c17318253afe45f8ebd986e238a727c6851c9d3aee74b80cd018a10a44f187c28eaf1d5c18a4eb9964e3ade6a588e89d6b06ac5614cef99b233bc5884eb384fa09dc4ed4eb18b4e0c4c34a466f8cde16643464eaf8d060be42f586ac9d5b352c49a4eab896210fa57bc1b30526079457b8a509d5327a422a8e009d4f032c0a24ddd85361d543a582d305ca076c6ee4ea5803a016c02b805914021f9c3f989059ae224124dac5ab13693a8e14a81bf06060aca750ca010fc90bbe002832b143a014c1774e9f8436210c1234d9b8f16084c6cd43cd889e0f325c4c88f17662e2274ec0b51911088611082f8863f0c7c17282570d393a6e5a285f714ad3a6606188729d2f0b0416f4e959a9e198447488e301c21a82749c635108d2b862cf840c931b05cc24683070b5619cc34988190e161cc45c5898d040a09d411849b18d0a380a350c7d5131e173c2b081e5136119de1498ae084a31a6c35082510ced3a462b48c4c82bb030c0ae4e8f818a2b0a52cc5ab14b13a3647381b7111d3a2e3318c489a1f074c74548f5886623d4687864e9d17072c1a648c19856230444c49e193c22e3a744c7cf0a513a1e2028403022505560aa88028fd300b4014813a82f306ec100414b829605e22eac3d707c237aa1e4c3c90fd21752499c4a3126534de34b8d58827b04f44ba84f282bb0aac0ae490d893634da019c0590066243410d82429a7b10c469e842e94d716d45354e858ce61afa741c59f12713a062cf8d289cab1c4c72a4e7f956e1e663cc899a99c302c46704e7d8772170a643c643190d39ee24d8bfe94a7128c24d8a529cf31154216422b84560b9239bc737130139de06380c10ec539d64cc805700f139ce5948536810b050c042813e9ce333442914e6f8d1a18b44234d2b8dee03ba67bc46f0999078e60381ff03c631a25f7c6f712fe2f9e05a8cf6825304a41d3869295d31324357458183de33d20cac65d0ce611141fb80e105360b545e48ceb0e861d241e383470e9e25fc3c482e505ce2ba40ca44bf96ca16cc44f419588c605442c08195097e1ebc6718be68bd7163413485ea971f0e745c741a5834a003c695441387f2104a5c7c01117dd06b60d681df171d39b60b2847309952b462b88ad08327338c58181930de51cde07087369b33366444f49df88e6277a6f8c0c71be139ae06381d30585064e313819305ad39a615082071475397e3428e5e99db07a45db852519da14826aac6851aa938761db8e1c9937326c2994c1b803a1e920f4c4811835079e16982d503d2079c55245278c6a149a4e3c449138d270e07084490962270a733c89b003a07043d24e658c9214447224dff958a02cc6ff4e638cda1bfa730c0a71301270e2308a97138632a272fc58b05fd397643e8d4b1105396e0598a8f951e0aea4d9c2a31365396606680c50f8d)) (q (ReplayFast.packedGroup 6 0xf3a12cc6d515510346022847b1d9e22dc0688883016605cc51786f71971034622980451d9e22dc474821f12c215ac23d83dd158e226c06889468443011423d821f12c23b3c45b817314fe318465240d1843e25841ee8ecf116e0f3449d804508f6038c492890710ba0a4c07080d1101a206440b898f0e7e1b643e08dbb05ae0acc6c38a7f09b6055c12c83ca81a311ec76788b7156e1a544688593134d011606888d11d9e22dc10f8961008a251c5968925120e217411087430dee176a110c6730d7625cc4cb8299105614e2068c8e91d9e22dc0228947165a034444180b3101d03463f9821f12c21aec76788b7008a0f3449d80d1056a226c2d3858f0bd2088462083b71da91fce10f89610d763b3c45b8947165a0c5c1958def12c9088615485e91ae20edc74e82210c55163e10f896101a21aec0228ecf116e0f3449d82b51136169c4a38b2d120e217c42e8143028a040c0c0878b140217a462087f30f4a0874427858e9883169c76788b706d225640df8565081917a610f89610d763b3c45b8045079a24ec0688947165a241c42e8807086618fc757858f92ca310452142b590be007466a858f1a7205ec3c587a51526084c12181d1056a2562022c21f12c21aec596896301a23b3c45b885f11d20c44182830f1106234444d801d19aa34e475d814502b605ac0c0878b152628041098dd50486164c71e804504e216142f48697109e1a0c75f8807095624ec67980bb090a35ec3dd4cd5803a217c76b4ccf995a3152620c66d0d76203440d8c55102e1f042588e0b1966122423f817702de32b238fc78112f635a4603871f0a710ad64b0859f0569282e2428a0a965b11244a342b58a2e3b3c45b8daf10761032069ccad04a2181a068c2b5127623a476780d1043e258445b885f0d760f34182830f11a2226c0988ebb00ae016402d8a011882034a098c0d1198a027c07f813101a62a4c0168b2d067d33160958d9a98373b3c45b893b17e3113c6ab8cc4958f0c3c3ccc5a719a90f3e0d783cf16d50ad62298bf111a21e6410f89610d760ad23cccecf060a22da15acbf111a2029c10f89611d9e22dc15a89590ce61e6437f480f9d9e22dc39bc1730e6d0ad610f896107ba2fc446880a7101e220c06480c30f4a3b3c45b82950ce60ad439e89790ef6204c34783a30b26226c0e4856b1b022f92407c21f12c205cc2468ac7101e29fa5f8cecf116e2fc444d830f043e25842d386bb014e260460d896312f223a444188130192030c667868f0f4a25946a78e3f05523aba60dc30d1c1a35425f8cbf11106029c0b98ecf116e0c444a384491d9e1cdc45b4bf18192030c60d49a7803a217c71b84a309361e9431580591d3d163e00e813f1c9a163a29cc295060a0aca10fc21f11a23b3c45b83050a7206ec14a8ed10565176e07089a6843f3b3c45b8539037623a42b4821f0bb60cfc62c8273113605e438d8973154d176e474831710be385410f8a3112ca3b3c45b8453128e1adc6f7421f90be23a470a8ecf116e14e40dd816b067a0cec3c5817b08a6087c4a380e101de1bdc4b98aa71136366c1098107025a202c315421f8d0a360c2ed821f05522fc263cc30f18f1385670a88829bff0c446ff4e1582e63b3c45b853903760c4470a4a279c6e04fa29cc9590a7223a476788b710be0c4418783051106226c468801d144e3b4c76bc05700b2016c5008ed58f4a310674e8c409da7217c47485b905123a7c1238e171736258a6eac78b1b36084c0968246944f226c00e828915fe0cac6de8a2702f637543d2453992b223a426889630a723b4639a873d131e1bf476788b7124a241c22989a701c2251a4d3cc170526038c6c380ed05ae02dc05585528a733b3c45b857305260acc0d589a7113616e414489bd0a71396e14a82e89c2b114c72d4a279136217c02c805700b6399c5138e149d9f3b3c47449eb854e27aa767c2dd12c53b3632282f89bef19c423f868c96af169c5ab49dd864237da3f5c67913b9174e2e987eb095e12d41ec877f0912138c0bb86ce87470c241d14ecb82ca132a6ecc0e11bb13b2613b81fe9d8f05c407740eb81ba05b40754c438886310a6bfc63d1afd3b163a18a969d871ae44e14e3f8ce619b4468832b12c926360db898c884b100c2128e3e9d83113462149b785ce26dc3474bbf861e0c4418288e91136220c4688185093e007472687a501862efa726c0591c993afe6a786ae9d77366c0a04e9d8d0e1a143154e998b6216dc0044e7396522f9271fc649080a39cc1a64a59932e1f2c0db8a588797038c149898115de03a41e54e078b3e15942904a658f96265c532408182ee138c0408200853302ac14c4df1803e23b24bac47312e9355e07080bb0f25354624686bb1d610c7e18f8dda96c719e41738a3b01ee03e45b14ceb9612292e5258ab6994715c42ee8d6688cb1c342324b739d220c7e2d58d5083871f2c37981c3063d10e63a387490ef21e2421c431f87fe0ff458a8cc71c21063e18f801b063a17bc5148a3b0d3a024c0c78b72833b2db40ce8e3c983b0a4c15945e58cfe17925f7c30b10dd2f261ce8013001200441a4834d08592bbe00d82af052d2abe61b88be881b10344c38635155d2a3e13e81fe946f19e460e49e38b7a16d45bf493389fa079465148df81920da421a458189221a3440b80b504c31b5420c415d9782) (ReplayFast.packedGroup 6 0x1c613d8af680d30034005800310ce34841c9807100de01a43c6836d05ba1ed450c89ed0f5203842258bed014e02cc21a849f0f1d14ee16e87b4808b216c41d8044843f14ec10f4a118a76385a267c53b099d17ae29d85ea940f33bc02249fd9d1601124f4cea90089275669b8044937714ec75749a7994601124b7c53b1ca525b629d8e5c92cb2b4402249639ca201124b0cbd700892566732804492a32934022494798e2011249dcc49008924ae7008044924b32c4022492196960112483cb11008923a666c804491bf14ec4b648d59ace0112468c9210089230e67d8044916f2b7c022489b93760112441cb7900890bf617e804490d72eac02248639422011242fca830089217667a804490a72354022483f98960112388c711008920de5d780449067281c022482b964e01123f9c9e9008907ae0f580448bbf177c02245e78bce01122f1c5e30089175e2eb80448a231444022456f8ade01122a3c5470089198e33180448cc3198402245778a7615da2aac5550089153e2a780448a9b153402245518aa201122a5c54b008917762ee80448a93152402245458a8a0112287c50f00891426284804481cf14ec073456d8ada01122b8c57100890e4e1c988670fe611543d5c853079f003400580030f5620fc43382dd106e20ac1e747f3801a000c00587c310ba0e4e006800300161f6c3f988630d760f74433806900e201bc41989ed07260ee41da885301c2114c2c9804300821e9442d85c10aca352c42f866111361bec3c286050b92153c2aa86491b2d1e963d2883b90ce010c02086611a491fce433806900e201bc1c988530cba0034001800b0fb60e4402180410b761fcc111885f0cc233d42b8886b0aa21adc4e18c370c86192c18b82f9147d20ce1c98867107e20cc43185b7107520ce006800300161f6c4198bc110b520ce006800300161f6c1ee840b0726219c02185bd10661aec5a5875904f62d5c02287f903ca1c8c666482b90ce010c6a58b4b10bd0e4e006800300160e4c3e1480f83762b821c9c88310b6219c006800300160e4c40787aa8727214c415838f10ce01bc22a84cb0cce0e4a44dc391001a000c00580ef01da05ac0b980a70f1e17a453643939a96217c070888310b620ac22088670726197c1c8838f00e201bc034804300820034001800b0aa20b746bf883703b20cac19c833b17da089c0898245014e02cc1dd878e9107219c4298d4b10be38042b78363142120ae433888313d220aa441c00d0006002c1c9885d0fb6114c43382dd106e1a5c1c7807100de01a442d81d9143227b442984cb01c22fb405380b310121e3c75f832b06720cec0898a690775217643382dd106e01c40378069001a000c00588531a96112c070885f13d2216c50c89ed17da029c0598bf3030a1e3a1c9c39310c60e44433807100de01a402180410006002c28a88830fe6217c33085550ade192442d889b10a6112c42e82dd106e28644f689d51255226e333886690bb003442e886b0cae210442480350006002c3ed86b907ba214c07084b113860c8c2cf83790ebe34fa441c39300e20e4428a80430082153c415485d808601042ab85610a9e217a1c9c3930eb3155c43380430082158c2b4885f10b6198463f43939056219c034807100de1d644f6883f0722010c02086610ae2154459386430c92192c284844105ba216c429883701c2217431183ad07560e4c219485d90ce0b7441b8071001a000c005827305120ce40bc883304460be438d88c312e63a8a3acc83f10ce010c020875910be19842b885510a1220ee42d880f85ba286441b47598eb220fc1c880710a76039c41d8837017607944338eb7101e2e6c42d483b90ce0b7441f482b8fe60112407c29304e60a2441981b315f11fce6a588528eb3214c3ac87a59a9601123acc867008633d231fc2a3109518ae09080ee87630ec41f9452b931214aa2f4c49b09460e722c7c17709c514ae3ac8314879f286442d43a39a96252215ac09f12e909b634186ad0d5e09b456d82f905ee0aac4ef426d801e0aa44ef82fa808b01144b142218ce60e8a10fc26f01cd04f6188849113f9011602289511d9e22dc42f813d177e0c44182830f11d224ec44188d11136061466a8131094212643158e9f0b6a28644ac4131828a04c475d413d827a3b3c45b89810e7a1bf44a38ca115a904f676788b7017624ec053804512a202cc441849f08aa10bc20284030c7e19345108915086a217c334821f035606cc41d889b13a614ac1b188df0e261e9473382190e061644136896f09f204f402b83f2843f23a476788b7017624ec053804512a202cc441849f08aa10bc1fa894701c6061427984ab0526038465082b3192210ea022c21f12c21aec02240d18c96236c0178db0808b258c068804508f6087c4b08ecf116e241c42e822111060ad4251849b11d218ac182830f11a2226c4d386851cce164c2c285b5002e25646d7858f0d1a203440c8813102a263c39f87cd0f0a31945fa86c1079e176e1f1827d0c1d0f3e76788b70526038c492890710ba1c5c5fb8317079d163e3368e3f079f25946a786ac8797205c3e88e6e856b011423d821f12c23b3c45b8925120e217449d844f0176306c5cf81af03720ad440b83cb0f361e5c36c871501da03641e743cb88fa10645c18c6706a6165c4bd42b58372113c3bd86d51706))) (q (q (ReplayFast.packedGroup 6 0x1cec0bb87d50da632ec5668ccc845b07943918bfd199904c618285c111a5033e0fe822d03fd014e09888d311d6014c0678b5112cd033e11e825b12d217044b380cf047e199433381ef0746144443540cf855a003c2c980a7019e260400e89791cfa170c40983af076a290c3ac8dad083e2eea11fc23f08062ffc1dc83b5086908fe43b842f17fe170c10b87fe847b096c0998015080a0e4c39b8bff0b861a1c17f82fb047608f411f83170bd20cec74788b9064a00f424b89168e6f10141dc83b510ee10b405380c3018a110444288b90622259c22a89490e6e254a3fec00f042e007470145c186220c3c442801d11390c9650083248af712c4609453b845217021c9c0150ffa027c1c943d985ba259a12dc133139601ec3f283171cbe162c2c4839b12d2164c49488611216259c16e88b907b20054701818d003a22742e0830f04b636b462f89e887b3040c192c9011109096e149866d0cae290c4068819131e206c39f880310021a74159898101ba096c577413385520aac00a40538b260c94029858902660bfc17b864d054622e429d831711d6259c1ec895308aa10c419c8369006200ac12185c087b325a432b86b713862522099c8eb064a014c2c98a2f11720a4c099835106d200c4015895b0b82090c3da88850aea0c446d5822f8566261429441338b2628bc45c853b12d219b42bd80051362272423d849f12a636b4346880d102e1e7440d87c1045e193409989690cae19b4220804510c2242c4a480e11b8212c47558c55064210ec26d837107fa0f62117c7e5062e08bc4a449c9900e35b44e549b1873626c432688070862276422a89668a770e6c0028969019200bc44289b106221934730897910261d644b34053864a23ac02982f70a76009c0168a21071e04344e485c294430c94475805305ee28fc51788b90a76032400289df17fe0ebc0648885062228842c98a3112cd28fe1dc8a3e8a770bdc510853b0c9a201c43b8a3f88da2ffa29dc2f90c8a14ea029ca2f11720c5c2f48901110a03240298d6d121a0ee45ff4a2f800e00141518e410586388c0e685c092030c44059890101c225224e4c81104850c962c588eb064a27241dc8e7a939303244b486570b1628842c98d6d100e10d42f48d7108822ffc1de81450f16061410989531b5a22742e08e6b086622e41fa830f1292290c07089c894430da41da85be864b22142c58007000a164c4758967064a0da4510889d1cfa170c1118313071e0ebc0398267022213345178a319462033445c4a31929225a4730873d12f21bf44098dc50eb2254c20f84ee945f329c40382fa94430da411e83a305e51d663368a430d2636b423d8e78864b259c2c589690b26256c2e085bf04260ee41d782dd11720c4464b89791026290c6d684550eb213e2098c32511a5000e001813081a3000c0684a1d8006331250ac0031ba9109600184249403000c75d49ff80063a7a4f6c0031a1d272e0018ea09347000c6cd497180063a920cec003033925660018e3c85df000c17748db800639d2433c0031c852176001895890b7000c72247e780061f9a424c0031429210e0018dcc9017000c4054841800634623c5c0030f150e6600183988ffb000c3fe483b8006236a408c00315250d260018348869f000c1a7439780060e5a1a6c00306991ffe00187fe8f6b000c42147ab800620423d4c00313fd1e960018a1c8f1f000c518428380060a0a131c00304c51d7e0018a468eb3000c4d1415f8006057a2f4c003140101e600180788a7721dc5ff85bf160e272a223c8770b7d00ce00180c906d200c401285c1152600ca1cec25f03d90e4e43b8bfe864b23ac1ce896706562c7434186971a9e3afc3568393064a192c32682a905560054493845503de39b417b85eb079f199c41f432586562c7434b8d4f0d061ab475f884b109e26ec2398bff076a111c1928eca873b23ac19586830d2e259c6a786ad073a0ed41e7884f1376111c2de82dd1b95111e2e08adb03360bca1e7c8eb12ce24f415188b9079e2274187869711d61a0c19589671d7e12ac71a87350f3a1f844a443cf873a16f41518dca873b0cac58e86830d2e353c3568ebf0b7e2ffc261847305ee17ac22b87f287270ee45958bfe864b08ec109800313462bfa17ac30716c50bce284856f0a6901be1868b7080d33a0c49e405580060eb41dc805901fe04bc5498afb049625c410982f505e6015403c4045896a2f8c26e404381660c444c040418bc20cb43584035892202f4188800b05721cf44bc86d5102600365548692801718c431b8a9c8007002c0068003006a00543d583cf0f52219c03487db072601bc0218041008a1a5c25886b706ea1f0c6a58c370cc2230c35f82dd073a1ed4609878f0bd223e2022c00b001a000c01a80150f52219c02187631a96217201ac7ab079e000c006800b0eb21ea443380690fb60e4c021804107ba1aec3e180350ec6353c3d28d4b01c21e341b688e90b3e0e74022832b0d7e0a6c339891d0a750116201868116561ab421985c9014e181419280ec806b0034005800300d21f6c35d83dd079e1d643d4865d1082212401a866d145a12c4022859f197a27340708ec308fe12242e585d10ebe0c8c4ed43cf801a000c00580690fb6111c3d4406990ce0034001800b00d211541e787a880d30034005800310ce01a44f48d4b0f51) (ReplayFast.packedGroup 6 0x392405782611252261401985c103b21f6c09e8325144d00ce4948e4d02f61e2c50a80330426201c7668432810b225c4948035003a392434180851c9a05ec3c58a150066084c40382f884c3225c00d8305119a0c4443f801d11ca00d45298e3704361f6c3da8059048e09844ab832b1639098644b801b060a2334188887f003a00d471b87db11ca005c23d80af129e159c2cf891f11fe2154336868d101a2064409898f0e7e1c8c3e68bf503c70a4c0dd80e318ca2e1c360827d17ee1c5a057c035112e078c5298e37043616d41cc87b50489006e01a801b119a02bc11d894f12aa1fcc0f789628477167c2b381bb0819078e01a8897003a39244b88ca7028a02140e88324815f25542b088e5112e006c46685f1015e255c6a78683065626ec3568ebf0522170415585eb101e0bdc4a789df03a2016428e40af83ca1584071866d0b9e078c4a7823b0a861f7c3eb87dd0e46265c3bd8789199202bc347423b86e2250a0f1c1bb1071006e3398295185a253c00d87350e7a1cec4bc879d0ef61b4c4098cc90d1e2554057c0af0ad61694071891f11fe215413081b9035e250c2258371162a08ec21e860107c2078a130c0af0ad62cf211dc44b197d02be2b585930a1220dc330856f0356218c1a88b8703fa18040ed837d06de154200dc9550a7206ac01a8673052a30b44a7896f0ad614240d7899b0036029c0718897123e23fc330856f106e0bcc535859306a21c4c3688403101a204c4c78777016621fc69e80af0882250c0f783830aa20f840ed8c6905ad02be4c78a66806b239451788b3126e250c1fb803510fe0c441498d01144100d605788cd006a255c341889706562cbc49b8dbd0fb6016413083250a3a084c11d89ad00f203fc31f884b027622cc325802f0a6e194211dc0af119a225c01a89570d060cac5978dbd0fb60164130851d064a08ec57f451d8f6a090a192c17b0f1620446b94261815e233401a89570d06225c1958b2f1b7a1f6c0e681d10e4d08de44b802d031e016450a81450fd2015428e418f846e1ed209ec89700b614fa01ac955169a22cc49b803512a6239435a866d0cee21fc05788cd112e063c13989290f6a08ec23d8237027a1cec4bc86d310261a342cf894f106e0794666413d831e225c49b803512a6239435a8955169a22cc336867710fe02bc46687b5046e204407f823b067209cc09e80bb064a253c41b856103ca07fc38c86a11bbe035c2558168831f04f44aa8b4d116624dc01a895311ca02ec35a866d0cee21fc14980e3015e233444b891f11fe0cfc18b85e9130a01ec23d818f154206ac0dc89ad0e2e164c641418f862e25545a688b30e6a263c4d8413d912e02bc466803512a61ad44aa8b4d116619b449b867710fe0074472833d0f16268c1098103025a1f6c12181d10ca102be49b8a2f11660c145fd8735131e038c01a8953031e2f64533873d0dfa02ec339891f11fe2154057848114de1b8403e856b17f61cd44c780e317b21cec369873d0dfa1d3405d8295170e06e422880ed180e07fc06c86c5182902be49b8a2f11660c145fd897910261cf436a80bb006a254c09e8673123e23fc42a80af0d25063e49b8a2f11660c145fd897910261cf436a80bb006a254c09e8673123e23fc42a849113e202be2d285970bfe17f42288b5d082602bc38f413d926e28bc459803512a60c14071891f11fe21546288bfb0176123c24087350e7a1cec4bc898f0dfa1b4c4098cc90f022f647598451170e03b406c8d68806b24dc44b88e5006a25545a6857104c222ca01ac897006a24dc472828910fe25545a688b3017604f448288cd031e2bfc19f8317130a2c245738743043e25cc30d8325162d24165a688b305260794071899b0e6a263c16b80e1128514fe44b801d00b2015c3ed85e91209147644b813b13fe32da01aca31126e255409e8451006904f62b98650806b147401a8937017a04f43eb8311112e239414480e313b216e430d829303ca172429f8a208a3b24dc4aa88e5112e15c4130ca470ca100d649b80bd09220c4447288970aae158c523894f03760aec01a873d0a3a0982523c50919f90ae655882b8947f1e5c31689831c0d105e1ab84170c66381a0b8c68102e1289e0818a26831f225c50a89a30b7616cc65b415f852a0c1433980e3156e39fc39c880d131e1d3440d818e810b225c00e85c10fb6040c71b808502be04fa44bc897146322cc517cb4d12a927064cb897f06261244006426d9b26270413649e984be24624e0c78b0f1d225e44b89c113d22552510c0bd09222b2a4f4c9e90ae60a4c18780e303662bac39a873b131e1b4c52a86610a12250c0f789f981c22cc42a849e98526253c4d2873b0da6260c6ed86610ae215a474881ef09f628f40ed855093b3194449b49c1912e254c14981b314a21cec3698c8e936336ec4a1498590fe17a402b801d030205145008c111c9227e2494c7b5102208e407f8a008da30c144bb42b98da20ae203bc49100ee2f9a48bc6610a2227043fe4901880a27b44eb48038bba1aaa3ffc4cf05f105c63d28ae900f103c607880ed02e22a923acc01d1c911cde2f482fa8ccb0c346f045f994ae17e45a245c185522f1a20fc0e10bdd0e4e0d9827b172e01ba192c8e505ba2a8c45940db81b603b212dca7f19022daa11fc311158908f62b181e50526038c4c08abd0e6a)) (q (ReplayFast.packedGroup 6 0x160e0b186e280cf058c033451382c62d82286c1630f01133e0b186ca88ef058c5b7447182c629221dec16315590a3e0b18aa484c709ec709425f8e2a1d4a10cc441098905f65148b4105ad05a600989228007000c62c808980ae17a201fc88f02c6030406387c3003a22fc0e3818d11b220f4053828f007e19cc33b88eb0112113c24286bb0b9a35ec61e868d0c520fec3a186f706a2204c5ec8a67172639cc3e686e311ce0b6436040898182031c3e181c7003a0a3c044840b007e19dc47582a502d211c413184cf02fa086412f824482fb00740098acf00b605f2131c01d04c6004c1de83af028225d427342638432144c2c481a50351060e14d84fd11be17fc38786f3063a1d2c3eb8bf882fb2f3c089814082d3029c09c83c516fe08642898b0f048606a4473827303b6160a044c03f0182031c3e181c702d219dc475808913c605720b4c1370182031c3e1801d117e0a940e3817d030601e4108824305061ea413181690c7a190c28886ad11d623bc4fa8bac807f238c1c7828f0182031c3e1801d117e0a940e380a707ee00fc286868f0b7219cc47585cd093205a4238847508de050402b83f309cd11c62388dbf0cbe23b2238c8bf11da353c5d6866082d304dc0be818300f208442d0403f91da030406387c3003a22fc473867307ee0e6c1c782a5038e029c00f803f0be20a6c07085bf0c021a2c3308511011211d40a0805708ee11bc0b4807903d63812237c46f08e111de45f829b062e2e9454b447588ea11dc3274089826e092c0448248851f102c147468f8f86102c1b58be48d17029c09c849908d611a41248c33034e23b43c8864f1d2a007a33bc5f11be10a3e1478df0899f143428884cf0a262a2c009428f8b26030406387c3038e17c42cf88e717ca35dc0e38be50cee143400e82a5038e1a2c5e7825f02260a3a345cb39159d0a3e0098a85151602240a0425f8e06086412f824900ae0a3a33bc38f06d502265e78089042201e20b1c8dd02c622ac16e892c8ca3131c2628161030e18fe03c875f0bbe18822e9c6b70ba5034e60480d283cf196c0f346018cb624ca2ffc65b1ab50f2e2cf83ca8bfb19cc4db45f98ce624722e0c3111441150e32b89dc8a7f195c76144f9871e395227bc65d138513d632b8a3888c31954230426d865609b2279c56b151d13be2298d8689db195c51b44eb8cae1faa274c6b51cc5134624d88f8831313440c444a789a2129a252c4d10949116e268845a88af134422b43f189a20fc21f7c4d107dd132e26884ca86eb13441ba401b89ee006a273c4f500351396279801a898f13bc00d44c589f2006a0c3c187003505f60be801a82ff05fc00d44998932006a24bc4970035130e274801a894313b400d43e987d2006a1f6c3ed0035127e275801a893b139c00d4455898e006a21fc4c5003510f6261801a87cf0f9c00d43c7893a006a1e2c4a100350f0e24f801a8307060c00d438589ca006a1bdc455003506160c2801a84c31e3c0c2878b00821a0c68a8641030239b439b416392360a4c4788385108a0f1c1e283c301c6112c070843f0f4e1e8c36c874b0e2a03b416b837b070202ec05580b703ba15a43b48360827b0c3c5204085863a258201ac61f07562c6a00dc13d129e25bc00d8953112e25545a68571116620ac220894301c22fb416f80b3051221fc01a878b0bbe34c201ac03512de006c4a989550ae2198441581ef12a22d34459894301c204f44a7844117da02cc43f8a53112e0b7c144808518b2051409f898504ca058c7438432810b04f44a780a712aa2d3445981bb010a0aec39e86fd04c10e6618e8ddc84c3029c4b7801b12a620ac2208ad5128506760f7893a827b07bc44b801b12a625bc2dc885f039214242b6883f12a9021601a889706220c1443f87591199006e4b78085003625542f88cdb006a04f44a787f308520bcc0f78236827b25542b58b4d11660214053891f11fe167c0dd8aa30e761b4c4c18a3d170e29745fa81e104fa0d6c5528de917d9021600d8955169a22cc0ce894f0376021452287c90fa61f5439185f8810b006c69785f119b600d44aa8de912862d34459819d129e06ec2b3859f07321ad448f885501c22fb4059887f087a29741a88261027a23341958085120e294a21ec2930f921f4c4c7873f0e4632d46dd853914922e1a0cec19d003617c466d803512aa1ad46a7896f0a1215bc17987f3084e107447a81ef107e068c2a8419d803617c466d8955033a253c0f7896f046f14242b789fc833b006c4aa8b4d0a2e2db42b3859f035622cc2f88cdb1a5e08dc1a88959033a29740cd87d3109e1cfc29c88cc846f006c4aa8b4d116606ac2cf85670732098411b43998d16261a130c59f003625545a688b31a5e17c466d80350d6a353c40c88130e7e1f3429c8d13108e233431a868306560adc357890701660984529887e846f167c28b81ab003625545a688b30d6a353c2f88cdb1a5e00d444b813d119a1a0c1958b2f0d5e1ab40ec826108f61a4c188887f14a6161411b4261900e39b4425413d8ace167c4aa8b4d1166038c01a891f11fe215418285390d261cd439e873b08f61e7437e86d3130610cc21a8a5d17ea0fd468b844106b62e1c13b827d18d203bc21d80ed029a02cc370401b803628c2057c0cd1c59006e47285f1006a225c156801b06220c1443f88cd003a) (ReplayFast.packedGroup 6 0x4fa43fc63f09cd212608682f6901735a426743ff910a227449488d281cb0ffc072843a8f6b03fc3af446988d213723d9c1db0596327c2a747638a1214ca2b0c637058e10ea234c07f09b50e363648b68864b1b243d942598b5623fa116c6bb15c907060db8a90831f0c14188838d11ae008c444415b837202dc55040f183ba03c428980a901de05b42a9412781623002084c2ab0e6e042403c40bf8cde2fd4346862d0a42379c1ae87808067049c09280b102da154c0fe4023817e034400e803307220e6c0e087630436016428e89ff0b66008c3da815b12820f0c0c787ab07de023a0c7c327067d056e00e803307220e6c0e087630436016428e81cd117a27fc2da81399432257a068c12f134502fe00e803307220e6c0e087630436016428e81cd117a27fc2d989690b6a257c4ac802d139235844a0818500ab1aec12c403380aa24a40198a1d017e352434381071402015c02c883b0e6d02fe00e805b0282040c07f8763005a2bec010824b04260ebc044c08f00f100ce02a801d1ac2268c0c2815b0f1604b4081810704260c9c19287631a92202c0e681d112d222f44af80330d7609644a0405580aa268c06883b91a9211a423380bf1092022409d40bf81a20ee46a484990b2601544d1891d128211ec00e82e3014e39dc09c88bd12d6113c05f85b912d21aec6bd88ad0e861bdc38d87bb0356286c28e82130a2a22f435d88ad1a9e113c14980e3122621a40dc80ed0dce068406e851308e2333447c40bf8526038c489895f10fe02fc62c83170bd206ec03d83a50e861b9a068c055134624744a0801d031e26b42f4891b05ee0a2411c89690276029c73b896b117a08b46a486871ade126406886bb04b2257a116c9ad0bd2246c144896904e611ec1e286bb089e09644af822d106e35ec2b087ef15c9063e02a89a3003a06ac0c783170bd2015c09d80a71cee22f45508735131e36ec4a64055820e01546a4418f831e285419f4055803a040c02a8762845b00742c98273031e0a1c49487b510220a242f4821b047205ec07f8969027625ac0538e770b3e16942cb88bd12be20dc2b0829303ca2be4116868701a235ba116c91d128220dc23d891310d235241e28373045a1e6a48ec4a30936352248dc01d14d2092c122805904361d8c7148d48915b113c24280bb153e18c44568aa884b3113c24280bb0376167c1e58259153d0f3618783cc920b06f40fe48ff837e103247cc56f0a121532478c0dd11de357c472c0e31575237e0dd8d5e91bb0f0c444485590aa24f2466c5cf17aa1814263c4ab07a6131a464c5e905f122ce1f686208fb710f43ed471182f60ca419f45c58e2217746c886210b8a0fb43d2890691570c244bb489781f203ec3c048578a12215c29b487f871e0e6c2df4855927e0104470483990722382427c57313792116141861e82ff05fc0c3807890730b7449f480f83ca29546668b4f036a09d413c828e8d4f01b41f840419d5a01022f2c30d1b4101062b886610bca01044a086a70cd11fd60c2833e8d4f15c43308293109a23dc22081ef124224d449c80e1037615a45f680ab016e19b430c81db03ba154436084fb03861d0c37b871b152e03bc0bc807d0dc5070e07187cb1c42070a30cc29301c6279c51e45bb8d6e203a29ecc5b16110b4e0f2829b14aa279416940418a7a197c02084570cd114f67568570808320e4340867f0fea0f9c2dd86190a7a224c14480410c3e061c3538667003518662dd88390d0219fc3fa83e70c323ab42ee45bb90721a0433f87f50d06232432185930b7616dc449893906120b740f7829b115e067c4b248399a2a20e4422843d0b76224c29e8854908b345441c8845109d20e641c84550ebe01e449a83ed0c3e352c2ee48559a2a164c422884f08aa1d7c03c83ed0c4217242ee85d90fea16dc4c98938909f2d9c61086ab0f4a1fd430881870772139a422c43d10733ab43ed453d8ae624e42b885ab0a7a179616e88ae8a7b06dc5de87d30e7e14f453188c88a7b1a0c19586ad0b9224d41b8853c842b061424c84e680831e94020807908aa20e410a85e50b7520e63d2804100f211546c483e70fea17963408b67127d08563d2804100f2115414488390c46006c333893e80830a242f08041087a16ec30f83e70fea19fc2f282151c4916ee2dd85b30fe920e6144817f00f21784020843d093e2bf430f85bb0fe9203e188848d0e71200e0cd8958863f19cc18f463f830e05fc31f47eb9aea31ba091c0f90152048a1c9c0b307251fa65c38b7d16d50296234846d0a6a072c1cb82a701491f7e0c3828d067d1f6e33188028faf13e400881050936368a3b3c7670a191ea61bd866883c71ae464c416382c6078a078c16301e108f60b1823c8ba7058c2e9419382c6064a3d1c1631d65070e0b181c2877f058c1df478f82c62632128c16304a10bd60b182f48f13058c676478782c6395a3c0c16312f5079e0b181e68ed7058c70c437382c60dca3b4c163176d1d860b18cc686f3058c1bc475982c634fa3a9c1631a21154e0b185528e4f058c64e429782c60a5a04cc16301311c7e0b18b148e2f058c3b0470382c62f7233dc1630cf50c6e0b1831a8dc3058c37046e782c61c5a371c16317ed1b3e0b189da892b058c24a438982c60e22364c1630d911b2e0b1876a8d1f058c3c3468b82c61b3a2d0c1630dcd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c42fd87dd15291dae18b832b05aa0a6c45145fb91620dc423288b90ef62daa2e8c46511720f7422085d10fe217ec3bb8cbf116117462e888b508ca22e42b5859f045917ee22085d10ff21b6423288b90ad60f743f8877707060d4445a8357115e2dac1b787f70f821c8c35d888f10de22c4220865f0cce07fc41980e103b6373c0768551014e34722e8c465117215ac1ee84410ba21fc43bb8b6b07060dbc1a885fb046f08dc17945fb88ca22e42e887f10eee2dac2eac3711161174623288b9116207bc35d8c990b92352c284856f111512de6a588f288cb10dc33381ef1162352c17e44379c5e20aa144c28904450a7e45a85650cae229c41a83950b3e10dc2e885cb08ca0a7c2fd8b011162112c25d84b706fa17541c18ba10ee609f44c7876b0b0517ee2cf8565104e207c411874b0f961e1470385290c6a36e40de86e703e6226214fc8b5114e20d41ab88af11620d541a8859f0aca195c07085fb097612dc58c87a307c2183c67287f90e96077454b829f0ec117ee3368657160233c43054465886e174445a859f072a19b42b28657114e0c8c34c837d08ca1bd437b86fb0f3a1f2c4cb86d317ea1a341c0847b12ca0d441ab88af085a22c41fa85fa92cb22d434c86571c0e22c431985fb889610ea1bec565037a0d6c6d487d30fa21c8c3bd867d170a17ec1be838308961baa232c699116a167c336865708ca0d441ab88af1162182e22580e101da029c218843507ea11ec66b843a88cb1a6419183170b96174445a859f0cda159432b88a5114e20d4458844b01c203bc076816b17fa2e841e983e107ae131437186cf0dc225bc23d8b0307fa045c2808464886f22d42cf866d0aca195c453883512ca1be438e87450eee1f3416288b087030b2c5478905051d0b162b28bf50cae112c07080ed01de0b1454b8bcd05a218d40f98522858b112c2b2865706420c8c4b783e1151e09f43058381139a0e0c1628b870fda10dc612496f8dc2338426749658cda204c3f888210d1a181434d847b098d046e22183f706ae104451f811a85070a0c3f1496196061b8a450c6450cd61a0c33f842d114611ec6e78bef0d2502fe242897f0f96265c6cf8df7017d113635b866d089a12140db89b48ecf0d2429a4665816619921b0c3410ece0d82271c8a109c5250e2578caa9143117c27043998cf20e6244fcb55170d22760df8528810b19e4042489987c2183a44ac6ab0d5a0cbc26548938aa60b5a448c16f06460562447c48d140912d623981650995056606e84f5096a056243bc43310ee2b8c161488d8a1214d429b856d0b85222e331854a90db177c138486b82a611c21fdc63307f638443c4452b853a14aa418c6e30dcd12f634d869d064612f2401c48f17d11fa63af833e8f570fb42734559885e245421a840510060be2256cb6b0efa1cfc0ad87230ad61fa455081fd04fa0e96055855286b314242a5886b1276161441b42cf83ca29144c88d0a84470b3c111835911162fc444a435986b2223a111c893111e088c445835985ba227a111c89501c2088c44c889f06b222740f78895059e352c47987f31142258c35b8c371119088e0f782cf112a112444f8359113a22442b48d4b0cc223cc2b8895111421adc2bd888f10da18645f68c3709ee076c05b80ab0d7e0c8c2a785510aa6177c288807b04461eaa1b9c66d1a1a15621acc88f113e0b742b582cf07ba114c445894304fa258425688930176121466182cf0d76222c447894304fa25842568893090a02ec13b827301c6114c448883106b20d4c4b2897f074a35ec2cb837292cb0b3c44888310e861bdc537816b02de0cfc2c183170ed52586445856b059e0f7422988911062226458585f70dee1c6c3ba81fd07060d6c60b89578aa602ac2898bec8bef167c2b586bb12e61f2c4cb8c6517ea29742ca8df70ec112b644f82cf08a61aec25685f70e861d1c4cb87150da2298435f836f112a0dc4499c9630fe517de49985f692ab079447245f7913e038c330856f0a1207bc44a829313f112b64a1889f0b2616942cb85f712aa1dcc25686610ade14240ce8836895b250c07182cf112220c444a879d08a60dc46a184ad01be1e8a4a1c56b059e227c4a1822d0b26167c44c89550efa1c8c5c381ff0356079441b4955913e15ac16783dd08a629841c18351112a0dc44a9c56f10c5250e2b582cf07ba114c44f87f90fe21c8c3bb8179170e07fc1c1889903560d440f282f291e715c40f782fc880302cc4798aa2859f227c44782dd111610041bd8895112623341674401913e223c16e84011286233444a494f951e1b824a1c88b0be2226450c8893112a03842258bed014e02cc43681850786131421a8d45010e051249bc3ab098924ce6a588948803225444f8401113223366a587d98fe60dec4954401913e223c20082dd1115100644e889f080228646a588930cc21ea2200c89f1a9615c21cac1e50b3e159c33686b5072a31ac3ea87d908f61fb441088cc85eb112c076409b8136038420040498096012414d82f4925b17b464d457b889215ea494c4450b5634b2491c4ab0035247e2878590923b07bc2aa491b8b92153247fc6350c5a0b9a46bc3ed011d234e07c86d685eb39a417a434d880a0d323dac7b5027d22b61e1818511a61d7c07f88ac91a70f0c0c28711067e17a41f684e7099a041c456c2e10196) (ReplayFast.packedGroup 6 0x1d66476855712ce36943ac8b6507ce18fc43183b30ed7116426247598a120e4464d46f98aae07940ed86a38ad6259c335cda510c61c4c2eb862f83de153a2f9c1d3187107260e48222882b07942ab866303b610542b0c50903de15421d2c0ed1b0e02dc1d245258ad62212282c68306562d9a240c013001200441a544698ad6259a22bcc4f0a7110562b481e512ba105421bc56b003d10566d583fd83de269a1f7c9a104450dce33185dd0aa214244ad42d38a220d3a147c56701c223ec5478905051e0b1e0d881fc853f07942b38905151e167c5fa828f04ee333201dc59f0ace13f432d81e50faa342c01d898f053e253447880e105ae29f414d8471157e237c477429f8faa2d142e481e51a16353c4c7865b053e0b5c53e829b062e1afc34186ac853f263c070829f062e297c14d86bf0656238a14fc1e50faa342c6a7898f0a2e0b1c52f829105361afc341829e858f038406e87d5058e0b4c01082dd11c50b4e2cf81e51a16196c2b384fd007637b40cf830508e10a7e3ff864e84bb02ec5c180d90f25096e2cf83728457034c45d4215891230320efc29b063a28ea072c25d08d2160a06fc50503be2d62069c8b101a622e4717882b004222f445280e50816115c06f88b501c211041ab83f7188e02d44378185015a02e432b8569114e20d410a874312fe0fba072c021117a229406988b91c5e15c432b882b0882198406f88b5106a22bc1bd81ef12a222c425880e10456039407680ef014e05ac0b9886f1b9e1adc27b8c37062e1afc3da833e81cb06dc2b486f50dee1bec3ce87cb0da6039421d8b4f0c660ff461487610a4908ae06988b9004222f47178571105622c4070837b0962195c220822b01de1bd44c7879d103632a42b082d71d721eca115c22301a622e4717882b11620dec01088bd114a05ac62c83170d6e13da06fc0df1161033e0f285630cae19e414d831d1bf20b4c3a1874703561d3c3698b21199a088c067822a81bf008445e825b01be352c0f7845712c61054451425b81a610dc45c40df919a22c2069c62f1c5e1f6401088bd114a18bc2b588a7106a22d433686b50b3e0a7c220837b116226ac457811b00ee0d5c2ea847b091e1204437879f0eea1fbc40f818507060f4c1f084e709561a8c06f80d283c7121422986b916d6096c3ba877702de265c3de87f1181e1a345f585970be612bc3d181e28c5f22c40708021117a1ae41ee84530be2195c4538835116207bc6a3853f09620c8c1ac856b116a19ac37a86fb0df21e7440d87150f7a10ec1c18cb30c5e0ff41aa8177199d19ae01088bd0ad60f74453883509de1d641bc43598cc215bc1ac45fb890a1a322e8c65706461b8c2a98cde8b7f0b444b082d6842b22c42288021117a195c1fb85d10bf610ec67484ab004222f4452840b03de24841fb8451116a0d5c62380b510de061405680b90ad2198432b88a7106a16fc1f788b90f2e15c438a895107060f4c2738215078a2e022fdc021117a22942e884510cae229c41a87a70f3e1b644bf8be710de061446680ed116a02e4056856907dd174601088bd114e20d40c944658ad211441ab897f0f9629d423245418ad211441ab8c3b07061dd44bf87cb14ea0fea26dc77512fe1f2c53a83fb180a1e22232c3fb08210c9624288150f7e303c34684db0b2e0c9426040219162008445284651172197c34b844b0ba222bc682855701c219746a587f3116a167c3fb85410786061426284e507a610f42fd89970cd6222c3b587410fb919ae33f88a107562e022a0cd4b0cba0384225886f0cd603b407780a7022e047c2a0890711161a044048b808a830c5c195876b11461d0c14d86730a81222e45b89070d5e222c22a843d00f20fa45c0466b8b3e352c32e80e108961bd437b86fb131e1e743e589970e2a1dac335838306a22284357888b0956127421d83f5085919ae437859f114e20d41e983e107ae222c33586831142228c1a88bef17b2299c611869309061b3a445c907116e1abc0bf843d098a0f1c5c047f787ba1aec3fb886f104705cc681888e8fef0f7445a859f0bf6265c3fb87dd0936373c33f85e311291fde35d83dd0dea1bec4c787150f0a0e0c30283510b9222843b586ac8fbb03b407780a702d6391a2fdc7430dee1dd43b580ed0706241c05383511b9e10d22e8c021114a119445c8d4b0fe622d42258835178217543a185be80430084458837b115e110423288b9106a233445a85d50e8617422eac35707ee25fc3e589f3082207a470380b9015a123c3b445d19162352c452802111620dec45781ef0882119445c8921116a16fe1ab85650cba03841fb88a7106a311c05c80ad016a21bc0c283ef0f221e6c3cb879d0db21c544c1843b01de0e0c703814d07c218d444943ef86ae0fdc208847b091e1e243e487d10f3a1dec21d838309560bbe1e984e6804338bc3ee88a50baa21bc2e8827308ca22e42df88b504f6088c71785e70bc61e2c19f8aff0f4a0cbc46d80570b7a0fbc047803d00420bba2eac465117216fc45a86bb0ad60f742208173111e12343de825b0eee0dbc1c183510baa08da2dfc5d104e6229423288b907ba110428b85650bf609ec11187f70b92179c2f18bc1115e16fc43786bb0b3e223c5da86048b7f373c3c5833f1c9a2bfc3d2832f007a236c02b8b330b7d1fde2fd87dd914a07bc33388d48bf7)) (q (ReplayFast.packedGroup 6 0x222141c283044521b6114888c8047008c1114845908a088a427cdb50445212642782228b8b08a42e240038006088a136c22904d902be05782229077245c11147fd8ffa088a0b4c22902d110962128222906b2854111482591a2088a408c89b0445203e1148e7c9013280411147a18f42088a0ebc22903ad1ffe11488c08fef08a45c443bb84520eea3fac2291d191f8e6aa82228fbb389c11147d9933e088a00ec01d04451f5e59182228f7f2a1c11147b59652088a3d6cdb304451e4e3f182228f1736dc1114787965e088a1cfc229073d1e0e3d68222821f08a4087477f98da088a3acccfd04451d5662c82228e5b26b4111472b84522eca382c81104451a9645482228d4708a456d469d941e088a02bc057044508461088222847308e411142818502088a030c22900c1086e10d82228b8708a42e142418482088a2dac5b50445016602c8222842f085c111405f8452017a112c229044919d64cc8222849309241114247848e088a02dc05b044516f62de8222848b0914111424b8496088a2d9c5b30445071e0e38222839b073411141d183a2088a143c2870445184e4b3860f85ba007a13cc48514e5052e0f28a55101e33345a781b514fa09e413a89890296133a306c3170fe916ee6c385530ba20b422dcc0ad15a516be39a898f11c9167650b82228ac330bc34942138426088a0aac15702a9090e121822289bf0f8c306807d09bd153633a8782831f063c47741318262005228ece4d019636cc61f87e68a0f038443e44e190220cfa20ac839115d09fe5d384e080cf019c13f4407854a362a1d2c29b0ff50a2e1458222866b164c2d38537039f073c11143018b72088a138c6611295028e051809f0865094e1898a58846b183c129860483eb0ca442440d1803a03440c0878b134628741098103025a14744ac880708661914464419b8b2e1e8c6fe4047808e066c0fa820f85ba034a0fac20f0336011c0fa81e5125609c411a8aa084e3242405d8567008108d639e86fd03ca011c107892b0ad224e45c889448083010449e420f833607940238661082a155c0ed82dd01a61ea410785690ac2257a107c04703ca19842ab81db03de153c2a885c90a1219a4220823504e212c407086570d6e34cc27b88270646083a138c569120508d62b48944841f1b641d241d59bfe02620cdc437008d057e0f78358808f011c0a7c56912b9049e3e382d315b1043600e8d071c9a289c3e340998a72057c23f8098812319b414d831d061217bc19a82e68097175c5b240498cda16ac349404788d21a8c0f28509082a07dc0fa855703ba07840ed8039029e0124023822313420b82023c6bf0d0e25ac33688ed0aae08a402580910112011c23d849908da221c189869310321cfc3988aa7046222ec10189ee808f24fc284810d008e22ec1518dc6808f0a4c528804712f2061440989f1110d04360488229021a17d445d81d5008e066c31f817f0c22185c1938270808f0a4c528830f0e7625e43978813046a27c40238126821b00146f9802d005222ec1498a5112f2204c4f88887030a38ca044c509092e100c04483690a6a00b42194089892e0e3c0f788ad0a9e01842ef86130c2205fc273843f007a0222048c2290d0e024445d829314a20c3c39d89790e5e204c1188693040611ec4318763006220ec0a883ed0bd20c040f7810d0a9e177c03c41518c7e188c273843f0ebd049e6c78886809708a435f896b0cda117428b8657121e155c2c987870b3a16bc395850d0a0e024445d829314a20c3c39a873b0ff61cbc107838f0a1223b464d894b115a1c7c0258886812317d43b14049882a25ac024898f02ea17ba024c41512d60c7414d814f0cda1a8c1c781e50a1207dc0fa855700721bd439687350a7222ec4d08223061205d42f787430e8a1d3c41082e701e6024402482350b2628ac3b18df3080e326c24b885a80930c74476890f009215340c28886812310544b5866d05360c740f285090aae2684111830905ce03cc51d8209029e17c4351845d11da195c0fb81f503ba078401c8091046a1534250863e81231104336890f0aae164c3c385af0ec61c143bf8df30d4a02440a880fd0d9a049c345454d863a243c0238049110e12640a0417581c2252a0a7c5f1082a25ac33686a308ba0e6c1c781e50a1223b448781f703ea155c0f081db00721adc2a689a1044616ec35f8309029e221c0ba869d0e5a203411882350d2a080c023847b090a24fc753833b067a21b43c5469d90362ec44a54175910e14242ab89a10b2628ac431876316ee00c46f987d706d5053e18e829b0d6e19b432b848d0eb21e1c2ce85af0efe1a7441388250e961d540ba85ef192a053c345475986120c7434a880d10321d343988049046916ee11185090546043c6f987630a6a0b0c2c98351014e30f449f80cb110e29c4189848d1a761bda2a6c50911da243c2ab81db11760a4c2dd88870eb2126c2a68a510a722a8411186bf014e25c4486454d88ba195c39a881b0132153435f409992f2204c39a874d131e0a4c35b866d063a0c1455b86d10bde122404c454d89a2041c2558ad71a660c5c2e4882f0a991d6645d82930d6e0e3c2848557127e121439c830f044616e464d46f9986e1afa351c55703ca076c351841512d61be449f890f0072064e0c9894a8df3079437c856b0eb104f62d3813d14a1) (ReplayFast.packedGroup 6 0x22c1f6809504b6138216ac26104460ff412d830085a309b4130822307fa15cc34b8d59055a197c310861b0b620c040d982d109860b4c04a86ac85a7190c3408dc3001200440b4876685a31ac418b853c84db197c144826d07fa1afc18182730366158c5e18c1c84c307bc4d38eb71ac606ec52a80e101661c6c4b6897304c2232c64b402185ba0082162cbf11289096e1498cf8846f26240b784ce844712dc4a2409585260c5c19587a50d7e01ec1fe8673060a38e458481e50e8625cc3a78aeb1302307417282e7012a06ac11189451206216421c8d6906e2158c2598c7704ae133a111c8490f4907360dd8da083171aec0c58613117237c40208bf11291062e35d86b712d2353c6f8818b03de0e8c60f8b510cce23540e68517046e14241b984270852107441f81a311e907364a480e103de11244858dab12b618645f6819b03b602cc0318551110a0cac282864b109635c407f84ca833706ec5f68539016e02ac39a873d131e1bf46c383be83171aec35b8d4f1be225a416e8d0516a2252407082930aae307c224890b074607bc2b7895b0aea18645f681db014e02dc05580b311d222145a3864d07ea1914201840500ca2e3c2a986251b0e04c466086f6812f025c376414d8cda253207ccbdf0f22302a01fcd4b128900ce16e803301f220e40a6803f003e1aec4398173090e0576053811c829b0b74019801f01f223840a681cf02b90536019801f01f223840ae803301f2238456186bf003e15ac1ee844f107a236424286bb0ce605341a88c3b070618a41fc83f70ee61dd43bb8715131e265c3de87f117b2299c607868d14360c946ae819a829b07c417940f98066053423d80f9014e032c16e801f10e605cc35d811c81f30b74111869d029a11ec019801f0d7603e412d87bf058600ec47381ab039a10c41e587c308821f041ee888f031621ca12dc2230d3a192c326843103de238c6a583ce81f303e40f788e31a96281a111c69d029a11ec019835105ba007c2f8822305860a9c3e1836911ce36ac22983dd07061dd43e589970d76167c6694223884e10840e78de4829b0b740a681f306a200cc00f88e30d76112407083dd0ad6208c43983830efa1b64077816b044605140e7826483e7201c01d8432829b00cc05380cb05ba007c43986bb02e6123408eca7f18c232e207cc2dd023a03e40e381cd039e00cc477801f1b7e0b0447387c311c6053423d848d086621cc1328d39155d0536224883d11b2007c12d8378823b00cc08e89b315860b7443980a711de007c6df848d11c604860b989c718c2322208ec2dd0d7e00cc477801f1b7e3af207cc1cd038e0d32078c645015e1ff41a6403b8d3a0bbc1614033829a20e416e88e305ba03c401d837b0fe617d443988d90d2e34142ab80e1089603e437a87070e3220340778ec701da048408f8117023a029c05482d1006503e6078803b03de0b7422580e10cba007c1bd87f311ce167c2fa8873107a236434b8d050aae197c4c7874d0f3a0b143e987f906fa029c16082bf019a031407682d30f861bdc37d86d305aa06f41ca86bf053619cc18582d703b607cc0d4855504061724174860901f20f841df43958d0620ea16ac59f17ea19746d488470b2a08041ad83550c6a18cc13b827d05aa10ec25c81571312234c238437d90321f4c473801f0d3a0b446d48351156a10c4177c1cd06990b4600f88e70b3e06ac75a82c30d7e31f4339830b13150b1646c86d90e161c8c0778ec701da048408f8117023a029c05880a900663ad41df86be80770b7401d88e703072334471403b85ba007c07881830f9200ec471418389fa0b7400f859f01e21a5c1bd8d050aae197c689852103560d4455a82bf019a03143e18183085a125c1e38dc313c1060e1fa864508061ff435f8673030500ee07081e50cbe263c3ea803b05a22d143228bca829b0b740f8814c853f0a7c16b414d85ba007c2f8883d11b2102c4958dab11ce053447141e986ae114438d872112fe1f2c2328a750dfa07a45fa8c23091e16e43c0414d86ae11441fb80e10baa311c3cf86f70e361dd405a80ad01721f840778383029a0f8437085531d91046e35a8bac81e30b7407881f10cc103c616e883d003e03c4470811b058a110447180e1119a15ac47385d506ae1e7c37b87750fc203bc1c184ab02d60bba162c2dd01e219a42ab811b11c220f400f845111c6233447385d506ae1e7c3ba87e1098e0e0a08dc2dd01e2238423d88ef003e1ad4471811b119a239a078c2dd0bea21cc1bd801f11de1bfc4738689101a263c07886bf0536289454b88e281e30b74477801f0bea21cc1bd86b50dfe239c34488130f9a1ddc40c87230db220342a1898f072a19a42ab8d09054602bc078835106da09946d483b5078e06ac75a8249076e085c42140f1803e167c33686b506f620f446c88e3058a112c30580e109761a64763837d01e20b4237fc6690aae0b743f981e518ea238a344c66d0d6a0dec28b859f072a1bfc346830b08f61afc42e83b7054602bc327883b069917d61bd85f50786032c3d6864d080a10d44ac82c28beb0f0c065837b085d0ede322842f085a249c1608caf076e0e441b643b78c8a10b442d8bc90d120ed41db8217049114761da83b90859088e28e822289c3138411140d181a2088a093c127044504360868222845308a42fa40898452))) (q (q (ReplayFast.packedGroup 6 0x1b4c4c18a3d1582297413e835b043e1b9c1e38497062e241c43c41c38526325c52888710d06141445b845502fe1c1457f419b82c6220443982dd02e32864069416392da05240f789210ade142432f81ef107e24ec419855105e6321c0d189d4829325b443982dd01a6052443d88890006221443a882d143222042b7835906de19b40f182d48293222443982dd01a6000c2928171110220141498003110a21d4416866d0d6a167c0cd837b02921d0c38d8b8703fa09f40ee81c308f6087c52e87d30e7e056c0b1421f90ea0d441ad84350a2621f4053844b17d9070e2cf86b50cda383c346835b10321cfc0b1414992e61f2c4cb82b714ba0524346419b85261ad43368b7b0b3e0f7422985f706f21bdc3f7847f0912305c59d41718006057a0b4c1bb0bed05363ab86e281fb1a9c30e40f9836e16ac1898a6481b702a406d40cf80fe0f9204ac0cd109e192c3df4021854e03143df401d814e02cc46e8434800717c400f809500420b7406980e3019e000c4348913129a257c22480e1031e325c2b487350e7a18640cd898f0dfa07846dd8c171b0e1c5a001c0950d6e03f404a86b7003a03e4144802105ba034c00180cf022a214447d89450376026403180d10e221d541ba85e909a2015c141821b05da29dc251880881fb007407c8095000613dc61b831700c603443aa40f98be2025416e80d3019e0a4c07181b30cda1adc63c830f14a2240c4a287390e6a25e407084b1091211fc4c7881b102625543ff8dd0819f07bc2b982dd01a60a4c01080cf1a9e25340708d4b0a1220fc2a8816903b606cc2d78a50819f000c0f7801d0ae60b7406980e3012a008407e814d0d6e05c406781c314aa1c6438d881b12e62a9c07c41c383660c0412e40cf800603f416e80d30ae607bc010814d012a1adc0b8856303ca114c14980e30d7e05f4067831d0d3e1d1c1a88ceb09a61c541c141718cc2142449982d3110503f600181ef012a1adc61b80631a9624ca07cc30104b500760018095004200740f780f9111225b443e87f312c61adc37c40f985ba034c04a802101f203f44a68ca50dee265c11f40f9803a07bc2b982dd01a60254284883f04da05a200ec0f9003903f60708dc50e82255207cc2dd01a6025401080f912be15ec4a240f985ba034c2008094804702cc0708bec803b0b74069809500420a4c444882d1102201443e850712da07bc2b886610ad218640ed81dd0a9e15442e484fb0962038c33681c3103e34ca001c2dd01a617c402081710006284c01081710006222407e85f1012a0b7406980410ae60bbc14483010eb2186c321864b0a12142c10f8a1105f1000e07e85f1012a0b7406980410176113c07c825d15421cf436a8345003a15cc001844f01763634619830f06a218cc11e8862803b0b7406985f10082025422780bb004203f407c825d15421cf436a83450dfa2e4c39a898f0526038c00e802305de16ac4af42ef8d6e0f3200ec289003a1c4441a84e1062e17a4373872d002e076212ec1ab03661cb414485e9106a0cfa07cc593004717c40208095089e0b7406980bb01fa008414980e3090a0bbc01180030cda1adc50c8a9f01f235ec12e8859035e06e43a186f70d822e4c41842ef861e2bac59b8aca84b70a2441a861b15e21d52001c28901fa0b740108573060220d4311861b0eaa000c19383ad125903f635f85f1012a0b74069804102e20a4c07180bb089e096c71a87350e7a263c3a686fd0daa296c5338bd9172611f41a285830d161c0433d82ef063a17bc17380d901f90bbe04a844f017638d439e86d508fa038c39a898f17b225e4409874d0042121463d800d1af2200c72d857d1261096e12b86be82e30b740698293012a0b7406985f1008205cc22780b306222af209cc28d03022c4c19f409584b605c4144803301a604e42b9830102d20b5431183ed06061ea4177863d0c8218ec12b8311012a018c4b681030e6d0c0e12d8171027215cc16a82890602186c31180210eb218f428585ed13a6087c03984a109c10bbe12d803301a604e42b982d506021ea450481ab0526317415942d3863a1afa09cc02104b600cc06981710be20b4c02080e30176231c09c83f7088a07bc1498d4b01c22e8c2b8866101da076c36c855109f619b438742d3864a0b4c2b4803e85a705c4192825b051200cc069803f03760c0c16983c305dd0c0e188896d0c1a14f2169c25b0066034c0dd832509fa0dec0b8802114060b4c177c96d01663ada169c18509ca1d540b38cf684b7096c18180d3061e0bbc2f88325003e010416983718d862512192c37b10550c0e2f8860e84b717c412d860f01a50bbe2f88573003e0b5416e825b01a50b5633087a912550b4e2d58357017606fc16985c70c6e18cc6658d2685a706fc2d5879b0f2e1cfc4c185271a4d0b46189892884db06cc2f2426199261f8212bc305061200cc0694223863a19e42ff41718be2007a010c5f10042007a0b4c1c90f4102562b983010fb22564298408b84ae0f22010c02104c209b41118573011616dc6c886230bc20fac1d587a500f214c46bf8161067d022e13082230ae60ab416885d90116190c3408dc305a600240088349060214c2045c2d10bb209841118573055a197c0458b8f00120044009864b069214c429a81690601022e2f0826d04c2088c1fe85730cbe05c403582d50c46) (ReplayFast.packedGroup 6 0x68c0d241c9839208f206fc65301bd085635d8214883b196c4df43ff85120ffa12cc30f04b1104619184f488031a1c4ca42318d0a08c21fec2a90ff90fee2288b5c87eb00cc70d43cf869a21020a8c50b02a10f0e0018da681e30a8c07843bb800636921d8c0330fb90e6633088f88317000c0c54041808223821cac08707610e46284891c85fb086c17b4129892604a2085c86500062182030c43d003900ae4878003121500961a8839100c2001c0668025006200ac1b4814f05fa042c31f862109ce023c2ef85d700f210fc5b242fd92ba11ec1e1849700ca2d942eb861b0b26369c0db85c5062614a400e87cf0091042e1e9885b0882252c0f780e105fa00741c18773131e17bc56186be80c30e4461c836d02163964214842b1456072c6d283950ca21844030410b87220db461c82c31be61424297861b0c460e642ef83ed092e27dc03c84c3021607bc1e7439187ce346a044c4690112158c0f7885286b30e4427c42a1806e00e447242318436247a103c03903f907de1c8839b0949065e0db8501040e0a845fa819703ee08c2184c4850ce60c2428b814f1d8100ee326803a860710bc63e803a845300744b383951b4d07e64b3806b003a0fb41ac8844830b154c0fd41458c8e0b0a000c29b11fe0ba418c80008273051403240c78cba0a6c3864089829e022406380030ac607bc49240c788d223b42b180890aae011c063801d02720c4c49f84910cda14240c285931b4a1a4c4068819131e1cfc5148aeb0d7e08ac15182291b8d0616063818504e624fc248885f10c606ac1a88451016a07e43728418830b14244318a8d1935031e06381398a121d62063c065003a19b4284893f07ca08ac1fa86bf063a0a6c51483090e861d3c4cb82e701e60c0c0c281390776031c0608df316910eee09f83bb078a126474c8c9a86071adc18143f58a120a8c6e38e6b1be608a406081031b4a218c64d89b91bf50f9615682e0879b043c35f42db8d2620344c78df882431994115410d992e23f451440d1891a1adc258844901c2048427b89a9016202a419187b90f8a263c36c85ba8133019435b8865121e08ac51a8099021a034435f413d8cda04f20afc56b11d50226044856308d2057c0a741518b6a213a09ec1b3027904366ff80650d6e21944878099021a1afa044c3b7029e155c00185630112218c1b487630a1217c46f881cb1be60d3472c82db0732125c2178151098607bc1f683cd0bbe01e408583cf88f218ec49d43cd8c3627a42a7439990c61d8c00187130cd6175c4f4861a85b700740a786b70006158c2ab80890ec614241f782db04521afc023819d183209c216dc0030ec6218c1b187130cd603f62eb89e901fa24620e9c1a10b21029618486be80c3142400181ef1296152c2a7863b03b60182044c14f0006369420183010ac614242f88df1003a155c1cc86410c7609c402383cd035614bc04481d3039608a472c86bf086610c418e8497014a110435b80d708c20b6a044c08904550f361808061045606cc044caa70e6a263c07088e480c3142429a83690006369400e83cd007a112c03086bf12fa2e62030c5090a6a0da418085b7000626cc0448061034207d4464875f030e235a1e6c6b709621a7c35f89b300ca0b0c24680a702410e660a785630be237c42ab81ef0a1224ec284854b0c22177c2e4855100063694180801d080607b432b81a30c9e11bc343846b0d7e0c241cc882709da1adc43f414f9b56000c0a7428389360192106c30f15d503ee17282e7041a03ec14143c9855a0ede00182e086e70c141b98538875b0b4c3f443958d021f6a1c4c5df0c350df600186230c3e15dc2ef4375919e107c4a243738e6a1d340ef436789fe166c29143598c4615dc2ee43458c9614c41b38c9a864f1cac4754325845a23aa065c0cb00c90c0e1848a0a85eb1f6c00e428387121ca2136c3571c1d01d6032834d10cd007600e896b000601d20c7c5a50912354a00ec01d12d6063c141895e831f25ac001896904da22f40c7818b04750bbe36d880c803b0bbc4a08d4d04da22f40c7896b06f6000c4b489130fe6257c0dd8c97166a1cf439d827d0dfa1b4c4c18a3d1b520d441ad801d0a260bd44a642ef84da22f40c78e350e76260c39e86d50e6a02ec20582ef173a257a177c98f12d609b445e892b12aa03844a642d587860192116c27b0b4e08b215cc311092202f415c42798f9625fc2428279082206f41fd42d3830a0192141c003129a07bc6a5835884db2a24477422d8ad608b212ec30b12ed0196032888684b7076c48d425182fe1d5211ecbe5042e0aa472788c9050e091210fc40513d903c620180f083c71a2c3db41c3932e1f2c62685ab19a1066e18a875d0d1d052e2dc814a82c71ad432c41498b9e1ad433680e30526079435089551916244438c87ed101a1d14281832309e6326410a88211b3a0942032cb5b12da066c43d8003110a058c4408567029221d441680d305be20140e180650a0e1862032c1e318ca056c22981dd0d9a1dc403286fb182e12b42a9834301c213ba032c1e302b631940ee86cd0ee2114c1ee80e30ace1b4c38a8983158229841c1859504fa0d0c1aa85530e3e01920f1c45307ba159c39e873b0dfa1dec3698c17070628f4560835b04fa255a0e1c8050526038c00188851102159c43a837b0b3e070c39a873b131e)) (q (ReplayFast.packedGroup 6 0xc4c5b940498012164c23d800308a20124180806d121e21941dd8499062602d400687430dee1c6c0a5406d8ac60022024c4510012164c23d800312ba29e41ab87d10daa106405a849903820f0a004c04900da0022008c003121e21944ae846506ae378a004c0e7077210f413781fb001211ac17a4009801212040098011069e1552137c43d03f6060a0e1c3d302fb000c1d44073887a1282024c26f0b1616cc2c485b100e6190421e8003086e0b5418986bf08f6000c0be8047145225743a18997009105f614d831d000625744a581c31d8901ce0f7826f0b16161c2d985890b62000c4a888c30aae18540fd807303da0a9421b841f05aa000c4a586bf05b6038408b809080e7076c16a847b000601cc3278291054605f43a180f912b901ce24b80730966106c00d816b05b7000c4a5895d01c2112c0e18d2a84df0ee424b838881cf0ee40018585094a16141dc800316ca19dc073806d0885039e33b849908da119c308859308f6039c220801b067605fc23082690cda0bdc35f830b05b5039e24c88390cee02d423684670c2216142c9847b0876039c137826905ee1afc1858df9001a1d0a21dc00308c205fc21d400d92fe265c006448b8006126c196849d02fe122a252c49716c91276197832d00f10ed621c84311a8101b641c806d054612741cd8d850fca272c0bf832907da12cc252801a80db01b42c9833780061afc18583b480db0ee4001849900da12fa177c003088a252a036c3b908f6000c24c8b650b62257435f894b014a012418e829b05dd01ae036806b066e1f7a252c00308b112761dc82a300062d94233846b08da125c58387370676122e1f6843b88b2006a21bc3b911920bfc03583ed030e11b42598a4f00360b0c22c82d5022200442d881d70b650a3631d86410a8e15240d088c9051a22ca20fc6bf1296112c5cc43b5929619b420f43a9921e21942a0895c83f710f422181fb076a2c943108423094200741968467093a24640f683a90949108e21e8643087210c4240854a876b110c21e839d0a22129a0fdc443087a076c00185570ada0ed459282890ebe0cbc250842f014a09cc23d895d0b5606dc532871b03f50ed600183b5081310e42188b64876b15142b68557088610f40d084a1003a0cac1968467123207b400985910b660ea40528839000611ec4ae86bf129619cc62143a9854a0c9c21182c28713000c5b24285850a0e22193c511163d0b7e2d6848b009a0d541d4423980ae0502117c057027107c60a0823905ed003e00788ec833306ec117415f83762bb2007c00f05bd00be10b83fd020e0bfa00fc0ff05ed003e0f8800302be00cc0018327003e169c007802f11c2066435d87f311ce1fd456e871b0e421f2c37e852906a2070c21a88e3014e0c962258ad4838711ec07c82d4833300cc0018327003e169c007802f11c206643f988e683332b740db871b0f96070c129852908f6032c497400f801e239c01788e106f6007c0018199045600cc1928327036e32343fc4199805e238400f800f11ce167c21b81f106f60f740c581ef107a06ec2fb871b0fde07f430281db0b92199c2a7400f83320ed400787c2876b07c401788e106d20ed474b82f2833300bc47081ef03e215bc33085090aa2152c1bd818b11c6068c0cc896305e614cc4eb88bf06c616143278c3708722dfa1dac1f1005e23841bd801f00060da417983b503a222941928b530fed003e0f8856f03de1424007883e876b00cc33081ef000615bc284890112a6152c2198585101d0b3640d879d0d72038c07084b108920b3421d85c917510b363ce898f01c212c429f82cd11c900be01782de873311446138a6e868b040c3f142bd8c9e102417d41838a1e121c48e402f857a0b04019801f00060c9c25c82bd0306102c2b7876305e600bc5a142bd830600cc2058003057a0b0c15382a5064e1f0c25d856f068a0bcc490815f06a20ed4228836f06fe1df439181ff03b60e642c285c2897700cc0018327003e12e647387f51ac90af615e84b90066000c19381ab003e374c6b288e68973060c019840b1256075a0c1c183003e157c0198003064e07940ff871d0fe20c920c1c183003e00cc47385a314f21f4c39186d90f92263c2af88d9107a052a253c1ef0a95062623084a0822b04540c4413b822a129a02ec11500b9044608a811080cb04ec0324141828201920a1c14300c904fe09f8064878b0f140324499893201920bdc17b00c9015e02b806480b3016403240c981920192095c12b00c904de09b80648303060403240c381860192060c0c100c9016e02d80648947128c0324107820e0192097c12f00c904d609a80648203040403240ff81fe0192096c12d00c9041608280648207040c03243378d2e0cda073c69701cd12de34b851489671a5c266401d8d560072256c6af00391286356801c89371ac400e445588aa0072243c5e3003911f6264801c86630cc400e433386660072197c32f00390cb6196801c88d3179c00e432b86560072230c5e10039110e2ee801c887f1aa400e443d8cc6007221cc681003910c633f801c885f1a0c00e414b88a2052a072c04501c905be22185d482b305bc0ac44278cae12f2166c2cd0f65088e14d8222864331f42ac424f8642093a0bec65702f904f635a813c8047112c0114421855220ea20fc4451a5908f614a85f8834b) (ReplayFast.packedGroup 6 0x14ec00c829305a60b541bd84e500c211546a787a90aae131418785ab0332067c1a88435085a07bc06486490c8a0d340e9801307d2127403c84690941060e0cd800f05a6060c41c82dd036507c6217832b05460eb417d41b3803216ac0db8865121e003c0a781e9040209cc19f831706561afc0528195832a252a0c1c19b003208ac14981b3127e0c3c2d58019029e060a0d9c22b00060a4c0cd8019037e269439d86d3191e1a420cdc19b001e0b4c21d82e1001e0b4c21d82d506f6062427284c508aa1c1417884b88337003c0cd8033107205bc35f829b0ce6003c1698019129603841fb86010036259c114828903f212e20b7c32b086d006e2b3894b088a219422c835702de1e7c3ba87e1070612ac00d419b876e08ac348822b001e0b4c0c486bf060a0064463819b062e0cfc1398b34833736ec3a18973192d062621784bf05c1060e1ab819882d70ccc0fd807882cb121c00e412f8896321200dc3d30035014602880788143265c0508694825710f40c140a1932e1f2c669868d0cde0d7433886730335020e2178331031101766c8830080330ea445a801900861cf437e80b3064a251201fcd4f085e12ec25e84be80630c4424884511591006600c895d075222d4106873b0da606cc0018c8f12b5007e02d824680330174473801f030205ec03c870502d600640f8803f075217a410982f7025e04b4095824306420b842208031075222d4001866712b625142588a2d19660b343dc401f803e01764678019007e00c461b8944803f257404188e7067e01743828217003d020e001895b003200fc18b853f128901462178787042607ec17b82ab025e04b4095880712b2090a00cc03f003200c60c5895c8033257400c816b075222d401888cf007e01444cd873d0dfa32e2028c8e70032060424e817b0e0a0ea445a8031119e00fc0a7800312b607c46a78079049a240c42c80a700a211ec4a280830286016c1da84a11a9611a2041cd4f1d0e12d4256849b076a09a43524051816e02ac18280e3156e115c4068819102e06bc6b4898f0e7e1b745ec829707c609f40418a99074e014200cc95d075222d401888cf060a239c01f80e312062164001818b1a9e256c050833f04e61c140a7814702ca029c73f899b091211fc39a873d0e7625e44c786d31026299c66486cf0d1e020c36f8201003201420b2c8e7067e1c1401888cf03e20ea445a8423076a1284256847d02ca35044a2813f090e038423d8a4b12a90286473803f03160ea445a8031119e0c143398295062e0cbc24e80570142029c73f899b08f61cd451182388143233c0f883a9116a108c09c806508f60a0c743811319d6028420f403183e2239c217832b0f0e01740c0817b0e0a01e410981fb05ee0aac097812d02561e344038031048501760f888e7067e017414184a30e0a3504133c0ff05f907c601f893907520b1445a405d80ba030c064878c82cf03fc0f8405d827e04e4081841a807f257401f88e7119e000c4ad82d300ba0dec16a84e50956059c19f870508aa1ad427589c506e9059e467805d06f60b4c16a84e5095613141d488b5060a000c4ad81670e0a0bc424e8079143e099c2c98395048d0bc616a823907d23a1c639405d92720ea445a830506e100fe4ae88e705e2000c4ad82d3097e1ad402e82d506f6131433683a9116a00fc1ca831702720e2c06180c908421e32178c2d30d0e1a146a0805b078a050417880ff09c101761d488b511ce0b4c149800312b612fc3368b7b075222d447389091272240c42c803f062e17a403d805d07321b84537405d8526038c37a86f7131e25cc0ad86e6807f0b4c25f8003067e1e1c3828281073a017407f864b05ee086c0f7803f096e19042aa44bf9a9e0cac256833f05531154382402f855200ba25ec46902fd12ee19584a08973127419f44a5865612b21d4c3a912b907fe2a9824f03fd05365c98aab08ee0534393424f849e019a24fc6cf0f0203646c3448b867e127c30f43ad81fe0eb2235c42f09360be425685eb087910fe15181fa8877032c16a80bd817a07ca21bc2a303f60ccc382807903020cfa215c4b50935108e251805b0271107e21e83b51a82143c327441b80b21e3220ac73701fe01e21eac18100f10ea616e88e687130f7444f434f85a60304273897502810cce217833300b907ee217833103f5017607f82fa8053091c122802900b90c0621e8443093a108c13742c78b42361c06c86c703ba0b1a16fc3d505bd0bd64b3856512b90b6e6158d6b0d961b3c3d78dd719ce13020e9c43d090e10c40e98554852310c4389426f888612820fdc21305f1039e323864510ed02f6132813880df040c09f4005800a392a036c42b1a69002600188ed00de08ac05e800300da0eec4ae83b916ca0f0c23d800909fa039c35f80a50ce62dca073c2a306561f92037c00300da0eec4ae83c30b2611ec03740bd800601b41dd895d0786164c23d88ed009208ac037c30f037e15a4576406d800602f4476806f00922574036822a817b000c4a5846b08ce039c24d80bd0039039e0018497127e0fdc24c80e704560a4c17785c0817b125c233843f091619da037c00308f60c041dd8467092e126449f806f0456039c024848a80df02f4037873d0daa2bcc4a5406d8006125c53d404980120ab423d8049082a125c16a80030cda0eec4ae83c309fa)))) (q (q (q (ReplayFast.packedGroup 6 0xf0c0d3843900ba10f4221846f0039017652f81190e8500d6000803509460fc2002c051001e0134065816f00660004197849d0676065c02b80650506044c22d8004806b003c02680510512032c0cb833f02f6060403c846103e600ec0fd805d028a039c01a419f853613f40f285210f921f4c4c787fb0db21c8c5ec82d706ee241416380e10dd9065e24e833b045d055e24e832d0676015c33a81f7027104ce14482c10496015c09b84b8825b114c000411986ae09e2050c7cb1c560282028c22b00a20c4400081cd003103ee09682f680a30064026800f000204cc02a85670b3e1aec11e81570d7e10bc0b5811902f6060419e807900a201cc42680fa82d71fb43f7898f054205a2099c04d001e000400c81970d7e0b840018133067a01446e441338656000c19f82870e0a05ac07f81331292016426a8065019201020cbc10b005600640dd80e300020c1429c87350e7a1cec4bc898f0dfa1f04369881305c2062c66e8c2b1ad61b2c5ec8a670b0605dc0a7845305b605e20abc3170656127419d86bf0526015c18286d10bfa2064079873f0d660192092c28317fd048e4cb87cb1ce103ee0dd81e51bda03ec400886b11c904261438705050203fc084820100c90146195817b0302014208cc32b067e09cc143860702d6172432081ac81f713f43a187470f961b4c3bc8e9b108d020e6cf84df046e1372026c04d00021aec00c827b0ace168c0db8388809b067c30980190b56042c01581b7010610f40078001088606b435f80a50ce6053c07d848d02e61a4c558880d1032204c3a6870b0e621f340918b8b032e2ee43c78633016204644c48205099e03dc173812502ae0134377876881f7003c041843d088606b435f800300320004119893f029e02942d5829b01f606dc21e871d0f9a07f45dc81db09f6247207dc19f0196003c3398083087a110c0d680190b561d44409869308f603ec137849b0c8a051421981d704ca25d40a140fb862e0cec07d82e6846710f422181ad06121afa0d6c42f09750176221817b03021d7c02e419f801e006400080830456067c00c814f052d067e21e81ad0d7e10bc195826f033e259a0d6c8650b563a8c4bc881311560c3c339869309ae1364244847f0e76260c39e86fd19723a4467f80ab0ed1020e00c8295010630d43094083852a003c00080190b56376c3e487d30e46020c11986bf085e0cac15182fb171a10aa041c98f0aba06dc2f8810b0056196c0f28abf18060ddc482827301061afc0d6898903cd04ee1cd813a83cf0a6c18d81e6843b0b740074083865610bc041833f0c8220bc0c082f90856105410e86a2852b006414a822a852f062c12c42958b5627ea134c18b0da1020e217832b01060cfc256816107a908ce183848d063d0466119811905d108a621e85110c9d080602c87c683f710f413741f98c9224720e9c35108f6201a039c46900e5070611c8bd3027106f60d281ec833314746394183856a04e2088c0b5092211441ab856081f703cc09f404785a60cfa01fc43d0862121c2504001830600fc0008313003221944878175008e13f432d8c351bb607942ae87c90fa6263c39182d7120a18c45818c5710521af207cc42f054612b432782fb08aa0184202811081530c5c1958e1f152d011e007894b087a0c4c00c85ab036e053c0f7800b03fa2b740ed827b12ce110c2aa84fb0c863a4425d8e850331002e38d872101f21bf40594001807e002c0c18019008e08ac000859f0151000600080a9813a003c4b38289088608a40fc849d0916126a000c001013b352c4a54001801e252c32e80e1087a17c40e986bf0ce60c2c14d8019121e15e40cc8001035606f40f7809d0d2602cc37a898f05ae076c2a8864b0a223964161409d90321b64406898f01c21974192844b1d8e02a41df40018ace2fd414d8865121e36a4423859506a20d541ad8633112e000423d848303e61d84053894b01b21b5c37b83248003225c31986270ce60c2c14d869314ca203440987430e361d3453381fd01f6000416580a9013906663e987cd0db2204c349815f929602ce0708325089618aa023c3e5007f002c0c1800f05ba08ac05983110032353c3d4855703760aec39d8983007e16ac1c98046807f006400782dd045600fc00180231291011e01581bb062210340af85230d7a120c24984ff0d9620a2005c183001e00640cc893f0382080418985ab036e24fc05a849103f61afc19582a304d2252c17782d117ce038432e800d001618b43cb874313060b5c023852284d3259c2358567095629944a5879f0fc108060c18199127e0704248800f0032074c35f81fb0b26167c278800f051205f40fc83d3093a0df40bf833e83f719cc185893f09221a4c40987950f9a24fc0f8c4511889074e19582a3087e05fc128833f055211aa0e0c019143208aa0ccc00f05ba0664115818303820e4c02041c1800600640d9c1b30d2106660cc8182836706ec2b3859f0571066e21784a4833308ac001800f00321a4401fc311192e1cd44c782a10e76260c0dd80e30ace167c6898aed1c5616541d0803f09061afc5ec87a31669060e007801905a6066c0c182d50332032c09f813905ba09940e08433087a19140d981f104de0cbc74341b38af207bc1328433100e192449d82c2833308ac0cc82e0833f0c3c13d8b348333003c0c1819b0006) (ReplayFast.packedGroup 6 0x2c342a9880d131e16fa028cd4b00021ad400c859f0cda002c37a86f70df61b642a189470f96265c3c2832317ea1a3404985830926120c39286cb195a082c27f86f08047023c085802305a6002c16a80190376038c156814f000219b414980510d7e0c1429c831d06e6043439a873b04aa263c3a686d317b20b9c0bc806701e601ec03e8141027e016c05383b707e608641584051811e008c169800b05aa0ab400c82e100a2000c1bd80a70192030c03f8eb7002a1914210408f811e0c1435f8023055a002c02880a70151014616982d500a20dec17040a98032000416786b50cda0a4c5bd859f05aa06ec071814f08162a8c39a873d0e7625e44c7881b1c121bf43698983102616546d48bf50d1a0d441d0849508be2c0434d83810b92239407681db08822ae40fc842c80470064188808f055a008c17080031291023e00c80010d6a08ea01ec00b03e6099401d8289054602bc43b803d06da091c1d5821302fe094404785e881430fb42bb8622813b1a141fe408d80160c0c06683cf038e03c410b808c812709f444c408d801610b40cc8265049101fe216893718e5017600582d30875014648a802f027210d409f805902060d22005c00b00021ad400c856700a2003c12c820e80a3000400580190b4617c417a86b502c606dc13d8865071215e45c387190e361c740f7894b0a86094c3f880e1128e04bc5ab832300fe1b82026c20f001d002e005861300a1002e001814f0056042c026894b003216ac000866d062606dc049844b0caa002c070808d15ba300c02e863309fe09d4718409389260d547448692811b0c4c7488b730fa61b64059405d8f4e1e7c36c80b314c901360288003012624fc02e867700020b4c16a80cb027204fc4a5826501e6038440384330122191420186bf009a17a4194808c8127000433680190b56024c18981108127006402e8677081611440498357021600ac00185ab05a606dc0a7852903d22b745a787c90fa61f4460182750f3a1b643bd8383167e0f4c04e87e108b2248a04ec3430dd61db467183988127042c01585ab0ab629e43e487d3131e1b64391814a811b12cc3d540838cf20e9202ec0511be20f6402e8083091a0064000866d062606dc35b8a0d10261f3440c86d9102a20340b985ab0216195c0a78ab106ce14a42298a7105be0d6c07789d101262072041c48d0032000418986b7141a204c3e687950b5607c202ec0010d6e19b400c85ab0006014402e808314861a34052847b000624fc06582a30586000435b808d09ee0c5c22d8320811b000c4a540838032000440688130f3a1f340a78c4d0c6601cc4a586571bb101ce224894a80bb0004226801880a3000433680190b5608ac028830d037e042c01581210e6a1cec4bc898f0da61cbc4c1881317161a4c2418493029e2fd4614889d15ba1d8413a86cf02da0c8c0aa80dd01ea1ba2028c019045606fc071802b1be216ac0288293041a1cd439d898f0da6260c0a78c0314ba0d6c56e86e704e60c5c02340518032000435b856904b1013619f82fb01fe1d7a002c0cb09460d940f94001800201340b9848d000a1aec00c805100ba01cc35f8ac303560f2c3e08a7e80e70c2c740405d82e6123435d815c809b0014026805100662194487800f000200640b786bf00ba020c49f80cb0076022c01f8073067e108c3828b65020210e4141847d08f101ce00c8001009a01440078005006605bc35f890f10ca0174041808b02f6060403c846900e6126c21c84ca811700cc49f80cb053619cc2b386bb0b3e2194487865b009e0c64045868d1bee11ec0f9830306a211040cf408b83ca196c40688191026263c39187cd053d020e14d86730ace1aec2cf82ad090a113c2fd80a110261d0c3dd87ef0f2a1f3450d8d9f05b22fd44c481e7063610f439386e70b9a189c05388470356051425084ad0b9212ac303827701050176019816f0d7e0a6c33985670d76167c48782ad062e0cbc24e8339067601ec02b804f087a017449f80cb0076065c211806505062d9408984310a1e30c202ec29b0ce6159c35d859f090a17ec050880d10261d0c3a687cd05b21c9c37385cd0c4e029c3c582eb00c9013e01984fd14be1d0c3e589970a4217ec3468351127e11ec06581f2800b003c02680510066000400c89670512053c002805d127e013c19f808b088607ec01f849b087205841e18b65022a0fac422408b809a0144019809c809f05cc246803312ce0a24432831706560cbc24e832d0d7e01ec1858673009e00ec0458443011a164c349880d131e02a44a5408d851602344228087049619d409d8b1a81170a6c52f87430e8e1d3c3bc82e505ce2d142bf80f70115013e03d803310ca243c0538e59031a0a940e3877f009e110c1458b650872100c114404f853619cc18581e514be1d0c3a38709132e1b4c0948905009d01760028001006b2a0400c4005801e0144026803312ce0a2402e893f0196001419f817b030201e423081330c3e186c2bb803480bb0134028803312ce04b4007814f0512000400c848500ba0cfc0bd818100f2118407381330386187a099c49b078610e423384730942050c32082410585039e01982c116ee04dc108824280bb102c0b78289093a0cec02b805d02ae065c032846d0785017624e8057062e05bc35f829b051200cc432890f057e0b045bb81330486)) (q (ReplayFast.packedGroup 6 0x30dc4a540358002195c00580cb0066219400886b7003217c42cf8567006a05ec0c08079049a00e435f831d007607cc039835106f20f741c18ba108fe12243b9877d04fa206c0ac8dea807721940088001003211ec1bc403982f6060403c800b019600ec15180411b0a111a01ac00b019600cc4328011000200641bc847b0179007e06584230d3a00cc05782a300961f1c141834516c9005600880010d6e0114005801903760f9400180350526042c0ea86bf00a6010401c80c9018604c400a87390842085c23d86870d0a0ffc00f8bfe807300e4011404182f6060438285e900f2084c07d82468047000c00580230846049201cc003001608c42e48949006f004400086b70cda006422484f701c23154413873f0db21d2c0ad8c651b0e174201ac01100021adc00c859f0ace05ac2ed81bb0cda0a4c5bd803508fe12240208055006e00e430c4055803231940ad801100021adc336829316f6038c0b487430e361b9c2e882cb051d010600880010d6e19b439a8041131e0a82011c00b027e04e4081805904ca1f9c0118432806b00642b3859f0376004400086b7006a048c38d8206808b004c008800b00020064426893f10aa195c33686b70066034c2cf81bb0ace0a4c0b58b7b0bb600d423f8489008205a40ad8c650e36207c02e81dd14790106008800100321cd439d881b13061d4c2ca86ca806b004400086b70cda0a4c5bd80190ace06ec2cf865700f61a3409180ab016e204c3a1871b0f9a1b9c2e88bf50701006e5b283c304360274122879300b20762009c00b0032004c01981708027004401a8011000219b400c86b70026243c432870280272194487801b0be20f240a780010cae004422784850d6e002c00c8013008204642a083df0e861bdc38d80568037000432b8011089e219448784850d6e19b400c896709e201542b380bf0bf61d0c37b87bb103e2034409801b008a286c2a187cd017202b42678bf51311015e60b85b9049e19f40ff40418022113c000800b0032209c40f86d90e9625fc53a814c8027004c00086570022113c35b866d0032002c05c80ad00821ee43e287bb0f82263c40d86d90e46224413c81ff0a32147c2078d870c720b240fe4041815a02e400980010cae004422784850d6e19b400c800b0082209c40f88210e961c8c13c85190a3e103c040870d08ee14aa020c0ad0172000432b8011089e121435b866d0032011402b850103620a7402086f30f962bd202bc0ad017200642d485990022113c24280010d6e19b46718781095e0392020c71b0e86000432b80110016020412781848027000432b8011089e121435b866d0032002c05f85fb0e861bdc38d87bb103e204c02287951b3e006c05c801303fe0f6c2c7401b8022000435b866d0bf6204c3ca844f0016006461e835f0299004e00c801100021adc33685fb10261f345fa844f090a1e546cf80bf103e195c3dd8045101a1c6c3a1800b01721e240ff86c7081e02043ad851b01060c52008c013002224fc02080010d6a000c034866d001600cc06980e3001e23dc42680190376159c11e823b0d7e0c44016847b052601ec3468123015602dc40987430fde1f345fa86c1012620c2008c0130036003c0058011006601f4016847b01a6000c348800b0066034c00c80010cda1ad4136402d85a6016c19c85e900ae08e40e0813905da00b4121405b85a6016c023407d80160004009801b0066034c00180190d7e0a4c12b899d12f2204c274869080f7000433680190d6a167c346881910261cfc3e68e93056d016e0b387048037003c00882d30016006c17082a307ea012c1e2849916ca1a1410d809d068a1f8c08483b1026a090a025c139027e016c02c8103020e2d9404e87c680371afc00d804b0012004c007801105a611443b583d300f5006e000801912ce006c35a823d0455012e007801105a6002c144845100f60f4c30f862300fa15dc1e28499009501f6009876a80f700641ab814f10ca243c0be8383091e136a00dc6130032004c007801105a6006a008c013001600640088003006606cc069401185c2004403d807d0012004c05a8865121e124400c817d08a20f4c232876b0dee2312008c07b00fa003c0058289016a21944878491003205f4228814f00220f4c1ab84650c460df420c87430dee15dc1288797180203ac192831713061bac29081e11b7101f605a8001092219b400c86130d6a1a3440987950f9a105a03dc0b50922003c00584f1051200642cf85a90b26219448784510a8211941e986f70eea188c5378325167e15dc06787650685019e6008bc50a8603ac367405d800200643c086c10a9a2f4413e86e28027004c00740518622325a011c64508060ff2009c0010cda002c011822b0066017400980498d7e0c2c01ec94b00530c7414d844b01c22e6454b87430e921d3c37e82e7022e03ba009c00b004608ac019805d0026259c1448001007a125c1e3804916ca086c41280a1005100f60058023045602bc15180f1006601740098967051200f40628e590582252c2ce8d4b0786049c343828d064d004e00086b50032167c005803300261afc14d831d04ba20344c78a971295004e005803305c603c405780511a46023472c8497078e027400940518002195c2f885790d6a2194487814f088207bc4a580e100a203b407780b301b63b1c058811f02da) (ReplayFast.packedGroup 6 0x8e2b586b508a202d4248866d0cae1a3403b85811af620341a986f70fde207c2a1802300cd00ae151800100d2016c0088045021e00f2013c68707360e3c151800100160b4c24c8021020e050409f839f004e0dac03e4029818201ba012c00100d2006c02489591c3a0f140818140804719b41c385970b96153404984270646078a005c8ed000224fc24282e10046002c00989670d76009433986bf0033000421e8069085e0a8c19582bc80170ab4000893f090a243c432806900ba113c4b386bb156615ac1ee80210d7e19cc01488191026205440b86d90e461ddc3ca87850f82305c2dc8b6b07060fec50d83510aa601fc0fe8235001600640c883f7018d00a633983dd0ad61aec2278083090a000403485fb181e164c2cb807f00e60d44125838318761c143b987770c520fe40a3898f0f7a1b2c5338a1b0b05009611685a7139d008e000893f121e21940c9402187ea00d200bc05f00f204040a04005800201a400a839b071e38741b5824b0492001c140822680030014330805100d2000433481ef1276152c41f8551002e00a401c8585034600dc21c822880030014028866100d2000401080230b0a129a011c0510cc2000c03485c3004606740274021809a0012000c00500a219843d4818b00d20134012802b004200040258687009e120449d4021843a013406986bf0b26014433080550f510006000866100a201a4210883f0696100424040018042000402740558cc201440348269010a2032026c0510cc201a40ce8054800b243c1f2804d000900060e8800081171efc000408987760002041c1cf000102066cc800080ff0cd4000400b8016071203ec86d000101ee466800080e7215c00040698a12000202ec8110001016e2b6800080ab20dc000405392560002028c56f0001013e17980008097393c000404999360002022cdc70001010671d8000807b37cc000403b9456000201cc9d7000100de3898000806b1f5c0004033950a0002015c5b5000100a629a8000804b16f4000402386c60002010c3690001006e2988000802f14cc00040158a6e0002008c3ef00010016476822b000a005c000801312ce10f4284801502ea004435f894b03de0a6c225865d003600840538e591746072c15281db02560e440d4846904490086000843d0a1200846f985f312761014327852d08120f1c21940218002006c21e8509028a0b0c61c83691b2a2ad429b838502ca203a00dc001039e006c72c80cd084a0a9411487830811005600a83130041005635d848d02e6047405380148043169c6944017800a005c01080a7004600944a586b5064a1bdc4cb802a804b000472c81cb0a12259c2b687eb10be14d424b84030852009430b86508047000472c82a503960314066866d1022012400082170392049c3da81eb092e1a1c0fa817f05fe1c142398243072a139a010c0010cda101c00d83130046008435a827b00522e1c0d582c3054600f435f40298e361c844cb86fd02be3ac2010c02112cd008e0008497080610cc4a5836900520f343e34021800215b433583bb050a07b200dc001080e00843df87c7012a365424b8d98802f219401140158002114c2038509102200843eb89670f8e1afc1ee836906160cd468f4005800214240658005002a10f4009801b12ce029400b82d505a604e409f839509ce115403089751d0e0a9c05182910c9d005e000827b0b4e022435d838908a60f740d587991742074c161401580020014065801505aa0b4c09f894b01e6038404886bf0546040c6fa40158002002c32b866d000a022420586b7002e169c13d8015014a1afc18e8bcd0b960e241ee8453036a1e645d0847f09120d8200ac001000a09ec065808905460b0c0d58388800b0004065840700421efc3e381511b2a001400a401780021adc0658407011214244b3856d102200cc05286bf186e09c404286f50e321ee42298c17169e005c3a8874f0e8a207c514825b09d9005e000831d0536259c40886b70cda21940ef82e70412081400b8745104213b42e984ea802f0004079856d10ca28a42f781db01ae036433589eb08ba0e5c00b86c4806700042b6850906b2204415182c31be6043c3358b65077603f2015c5a70626290a00dc001054610bc161821f0c9d00661a186eb0ede05dc3d8827e80270004284856d087a110c2534011865603e2005c5170003006c005822b003200040098011047e206439f80508017002c019886500020044009802381a2252a00fc6cf093e07745474013801e004c00dc90f0056002c01980d3052600640718001068e0d0470487c91c0d00561418b648027011400580130022000400c866d0d6e00542ae801b045600cc0f2802312ce007c35f831d053630dc111869f009e12bc2cc85a90d92143404b809b08a62d7a00fc055003d008e0058013002200642f8808b0d7e00e400f401b803206ec156801100021adc00582cf0216075435f801b0046029c75b40238016004400086b7003206ec0ea82cf0006014c02080231292002c10d86850022000435b84f7006e0c5c2e48d7d05f1006e0058011000202644b384a305060a2400d40158022000435b8045001600541158033006a259c02580550075015e1b7873304be0dfa02ac18102f601e4065833b0d3a00cc057804104261f1c1e1810505ed012e00580330022000400f803b8d7e))) (q (q (ReplayFast.packedGroup 5 0x1f5440d80df12861e02006c0710001002e00086b50b9e010c00583d10e69002e000866d00860c4439a8979131e206c4098bd502aa2c1466483c10719002608d8000800b12d42f582f6800300140008052800f0a4c09e400591da002c00282e10026259c000893f00d2002405a80110032114400b800709520ee41d9807f002a06ac041827b1382384a003c001127e11440058005003202d4248801312ce01a400384e7081210bc1d783ab0d7e01fc00a830b001a06ac1318082803312ac4a5826117cd005e0c3817f093a11a424d40118012002c002843d000224fc21c8061095a0c5c19586bf06160652004c00b000a0b8421e800100d20044004800b000a006416980130002005c22c84c5072a060c0a0401780d2002c002843d00220b4c00984e7000e0e54204814102720ebc1d5809f007a0052008c2d30872018424c84ad09ce1274043814102720afc23a4009878a10245b2812b007e0cb40de4007800a002c21e801d095a139c243849d07d22d92002c2e1000224fc47680690042001400d86b50012020c0408007002a12441a8802480131ad435f831d053602942d38009143e118c2fe400785c223b400582d3000a006c2b585f1000224fc22880210d7e19b40348083010201cc00a824b04920d4414382030342351400383c500da2d9401580650b1a190407980570aa9001e169834f0021001601082e1000224fc476890f10ca002c22e80070012005c00285930045005e000893f00421174003800908a21afc17088ed00160b4c24c8011014e2e644a54011811604e402c8c38801315ac35a86bf063a0a6c336890f10ca02942d3827b04422a6c2fe8c63101a0f5c1f084110b96206c5ed400581060012003c38f000224fc010806912ce016c0248593066e002c4b382e100d20e3c000805b0092002400888ed00420b4c3b5806b0c2e184419f862f071e09ac0f68007002d0086170866d000224fc476890f10ca002c034802708a2008424880b500361ad4012835100fe008c3468a33082500962b580b508a210643c8879b0f2e150c36c871507322e4460086028037002c000806912ce016c044804900360a141f383b302fe1daa010c02711da0b84151866d0002002c03482d3004200944b386b500520b0c0228b77006e00e45b2880f075e00cc01a403980021a145f08547034900de16982a3000201a4039801500560eac1e28035828203fc25984e68053008413d85a7035600f45c38029135e1c6a015c00100d20b0c69a8014804b0a8c000806900b60224022803b0049009e47682e1000224fc4878865001601a41c7845d004e00ac4b380230b4e01fc0418d351585) (ReplayFast.packedGroup 4 0xb84009855f01a6062c002806304ae00046a588fb10a20022002c00105c2001c6a780030009002600081e501c6002439a873b12f2263c369881317b2333466e818f19921e8a004c00103ca0a4c0ad82b3053200246b4880d1032263c3918a8f03cd001619581ad000a066a004c2b3053233740c78cc9035e1e02003c00900260b8400380d28013004c35a82e101a6005c0048011006223dc00540098002004c35a866d05c2034c008801700f600241c58063062e00b402383c509321c141338a76802f0b84001801106f6005400980d300f623ec005401585a60b5427284c5072a04e40a080c3019225d403a8041005d004e00082e100060e8a008c00105c2000c1d186b901a60a4c3368a2d0abe23ec428845300260e2c5bd81490646036400a80110dea1c645c9880b14a9004600081e50b9e0a4c3ea80110a06107200ac0010cda08542d288150f0a0352008c0010d72377c07180111b3a06e457c401380020b840698a2d002621442af866d0d72173c07180b701560abc52a87190e361f5440d8997083a250c10a83bc802700042298a2d10a223ec2af83dd05c2034c33686b90b9e0a4c62985970b4a07941c58b7b02920c8c0098981157a1cd40bb8b951bbd004e06c86b901c602dc07480110dea1c643dc84e3003d004600086b90b9e)) (q (ReplayFast.packedGroup 2 0x10c0f287350e76263c3698b0912aa0ddc52a8ccd151e054c6b4831b08e100161708013000a0004069855f00190016000800905c2001c00282d301a6062414980630026157c12b800101c601ec0f2893510a2114405d8b7517462af439a873b01ba263c3698a67129d002600282e100060dec00a40058002) (ReplayFast.packedGroup 1 0xf000207942b18c7500060b744a5400380020b840698005000e000c1d1855f1a96000407188fb10a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  intro h12 h20 h27 h32 h36 h58 h60 h62 h92 h94 h100 h107 h122 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u84 := (R u20 Z970 20)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3840,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R u20 (R Z996 u4 4) 20) u28 28),Z2086,Z2875⟩,⟨⟨(R u7 Z344 7),Z3974,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1210,(R u62 Z2335 62),(R u121 Z3143 121)⟩,⟨⟨Z629,Z4090,Z629,Z629⟩,Z1499,(R u57 Z2497 57),Z3443⟩,⟨Z798,(R u36 (R Z1843 u4 4) 36),(R u37 Z2719 37),Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1067,Z2148,(R Z2910 u128 128)⟩,⟨⟨(R u65 Z430 65),Z4016,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u57 Z1253 57),Z2370,Z3235⟩,⟨⟨Z665,Z4119,Z665,Z665⟩,(R u27 Z1571 27),(R Z2562 u58 58),Z3514⟩,⟨(R u65 Z849 65),(R u37 Z1910 37),Z2765,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3913,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1121,Z2223,(R u121 Z2938 121)⟩,⟨⟨Z472,Z4051,Z472,Z472⟩,(R u92 Z1328 92),Z2408,Z3319⟩,⟨⟨(R Z702 u94 94),Z4139,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u37 (R u1 Z1666 1) 37),Z2618,Z3572⟩,⟨Z883,Z1958,(R Z2801 u126 126),Z3762⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3931,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1163 71),(R u37 Z2285 37),(R u121 Z3027 121)⟩,⟨⟨(R u27 (R u12 Z503 12) 27),(R Z4070 u32 32),(R u27 (R u12 Z503 12) 27),(R u27 (R u12 Z503 12) 27)⟩,(R u92 (R (R (R Z1444 u76 76) u84 84) u91 91) 92),Z2460,Z3382⟩,⟨⟨(R u71 Z740 71),Z4158,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1737,(R u20 Z2654 20),Z3610⟩,⟨(R u27 (R u20 Z922 20) 27),(R u36 Z2030 36),Z2841,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1032,(R Z2112 u107 107),Z2882⟩,⟨⟨(R u71 Z368 71),Z3979,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1223,(R u62 Z2343 62),(R Z3155 u126 126)⟩,⟨⟨Z637,Z4094,Z637,Z637⟩,(R u62 Z1509 62),(R u121 Z2516 121),Z3452⟩,⟨(R Z806 u76 76),(R u37 (R Z1888 u5 5) 37),(R u101 Z2734 101),Z3675⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3888,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,Z2158,(R u57 Z2921 57)⟩,⟨⟨(R u12 Z441 12),Z4021,(R u12 Z441 12),(R u12 Z441 12)⟩,(R u121 Z1279 121),(R Z2380 u126 126),Z3255⟩,⟨⟨Z678,Z4124,Z678,Z678⟩,Z1582,(R Z2567 u58 58),Z3524⟩,⟨Z859,Z1931,(R u62 Z2770 62),Z3733⟩⟩,⟨⟨⟨Z261,Z3919,Z261,Z261⟩,(R Z1127 u94 94),(R u12 Z2230 12),(R u121 Z2942 121)⟩,⟨⟨Z484,Z4056,Z484,Z484⟩,(R u27 Z1355 27),Z2424,Z3324⟩,⟨⟨(R u7 Z710 7),(R Z4143 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u101 (R u65 Z1692 65) 101),Z2638,Z3578⟩,⟨Z897,(R u37 (R u7 Z1974 7) 37),Z2806,Z3775⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3937,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1171 71),(R u101 Z2307 101),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u12 Z547 12),(R Z4074 u32 32),(R u12 Z547 12),(R u12 Z547 12)⟩,Z1472,Z2466,Z3388⟩,⟨⟨Z754,Z4164,Z754,Z754⟩,Z1758,(R u36 (R u20 Z2663 20) 36),Z3641⟩,⟨(R u27 Z935 27),Z2052,Z2853,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1050,(R Z2138 u58 58),Z2888⟩,⟨⟨Z387,Z4003,Z387,Z387⟩,Z1235,(R u62 Z2348 62),(R u62 (R Z3181 u58 58) 62)⟩,⟨⟨(R Z647 u69 69),(R Z4098 u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u62 Z1519 62),(R u121 Z2529 121),Z3469⟩,⟨(R u1 Z821 1),(R u101 Z1892 101),Z2748,Z3707⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3901,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1098,(R Z2167 u122 122),(R u57 Z2925 57)⟩,⟨⟨(R u12 Z451 12),(R Z4026 u107 107),(R u12 Z451 12),(R u12 Z451 12)⟩,(R Z1309 u28 28),Z2388,(R Z3261 u128 128)⟩,⟨⟨Z683,Z4130,Z683,Z683⟩,Z1594,(R Z2588 u122 122),Z3534⟩,⟨(R u20 Z868 20),(R u101 Z1935 101),Z2780,Z3753⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z3923 u107 107),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u7 Z1137 7),(R u36 (R u12 Z2238 12) 36),Z2999⟩,⟨⟨(R Z489 u76 76),Z4060,(R Z489 u76 76),(R Z489 u76 76)⟩,(R (R u27 Z1362 27) u28 28),Z2435,Z3333⟩,⟨⟨(R u7 Z720 7),Z4148,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1712,Z2644,Z3593⟩,⟨Z909,(R u101 (R u71 Z2000 71) 101),Z2815,Z3782⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3964,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1177,(R u101 Z2316 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),Z4081,(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,Z1489,Z2483,Z3405⟩,⟨(R u12 Z769 12),(R u36 Z1773 36),Z2678,Z3651⟩,⟨(R (R Z968 u84 84) u91 91),(R Z2059 u100 100),Z2859,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1056,(R Z2143 u58 58),(R Z2906 u128 128)⟩,⟨⟨(R u1 Z398 1),Z4011,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1245 57),Z2359,Z3231⟩,⟨⟨Z657,Z4115,Z657,Z657⟩,(R u27 Z1564 27),Z2547,Z3508⟩,⟨(R u65 Z840 65),(R u101 Z1899 101),(R u62 Z2758 62),Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3907,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1105,Z2191,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u12 Z455 12),Z4030,(R u12 Z455 12),(R u12 Z455 12)⟩,(R Z1313 u58 58),Z2395,Z3272⟩,⟨⟨Z696,Z4134,Z696,Z696⟩,(R u92 Z1637 92),(R Z2593 u122 122),Z3566⟩,⟨(R u20 Z878 20),(R u101 Z1939 101),Z2792,Z3758⟩⟩,⟨⟨⟨Z290,Z3927,Z290,Z290⟩,(R u7 Z1146 7),(R (R (R Z2273 u76 76) u100 100) u107 107),(R u57 Z3013 57)⟩,⟨⟨(R u27 (R u12 Z496 12) 27),(R Z4065 u32 32),(R u27 (R u12 Z496 12) 27),(R u27 (R u12 Z496 12) 27)⟩,(R (R u27 Z1366 27) u28 28),Z2451,Z3339⟩,⟨⟨Z728,Z4153,Z728,Z728⟩,(R u36 Z1727 36),Z2648,Z3601⟩,⟨(R Z914 u84 84),Z2025,Z2834,Z3787⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3970,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u20 Z1194 20),Z2325,(R u57 Z3118 57)⟩,⟨⟨Z605,Z4086,Z605,Z605⟩,(R Z1495 u94 94),(R Z2487 u128 128),Z3434⟩,⟨(R Z782 u32 32),(R u36 Z1839 36),(R (R Z2699 u84 84) u100 100),Z3656⟩,⟨(R (R u20 (R Z991 u4 4) 20) u28 28),(R u57 Z2070 57),Z2868,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3841,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1023,(R u121 Z2096 121),Z2877⟩,⟨⟨(R Z360 u4 4),Z3975,(R Z360 u4 4),(R Z360 u4 4)⟩,Z1212,(R u62 Z2339 62),(R u121 Z3144 121)⟩,⟨⟨Z631,Z4091,Z631,Z631⟩,Z1505,(R u57 Z2499 57),Z3445⟩,⟨Z799,(R u36 (R Z1844 u4 4) 36),Z2722,Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1072 u69 69),Z2150,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z431 65),Z4018,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1268 121),Z2373,Z3236⟩,⟨⟨Z675,Z4121,Z675,Z675⟩,(R u27 Z1572 27),(R Z2563 u58 58),Z3515⟩,⟨(R u65 Z851 65),(R u37 Z1911 37),Z2766,Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3914,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1123 u94 94),(R u36 Z2225 36),(R u121 Z2939 121)⟩,⟨⟨Z473,Z4052,Z473,Z473⟩,(R (R Z1339 u94 94) u122 122),Z2411,Z3321⟩,⟨⟨(R Z703 u94 94),(R Z4140 u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u37 (R u1 Z1672 1) 37),Z2619,Z3574⟩,⟨Z884,(R u37 (R u7 Z1962 7) 37),(R Z2803 u126 126),Z3763⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3932,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1165 71),(R u37 Z2291 37),(R u121 Z3036 121)⟩,⟨⟨(R u27 Z505 27),(R (R Z4071 u32 32) u107 107),(R u27 Z505 27),(R u27 Z505 27)⟩,Z1447,Z2461,Z3384⟩,⟨⟨(R u71 Z745 71),(R Z4159 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1755,(R u36 (R u20 Z2657 20) 36),Z3613⟩,⟨(R u20 Z924 20),Z2031,Z2843,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1044 u5 5),Z2117,Z2883⟩,⟨⟨(R u71 Z369 71),Z3999,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1224,Z2344,(R u62 Z3162 62)⟩,⟨⟨Z638,Z4095,Z638,Z638⟩,(R u62 Z1510 62),(R u121 Z2519 121),Z3458⟩,⟨(R Z809 u76 76),(R u101 Z1889 101),(R u101 Z2736 101),Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3891,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1077,Z2161,(R u57 Z2922 57)⟩,⟨⟨(R u12 Z443 12),Z4023,(R u12 Z443 12),(R u12 Z443 12)⟩,(R u121 Z1280 121),Z2382,(R Z3258 u128 128)⟩,⟨⟨Z679,Z4125,Z679,Z679⟩,Z1583,Z2579,Z3525⟩,⟨Z864,(R u101 Z1932 101),(R u62 Z2771 62),Z3737⟩⟩,⟨⟨⟨Z264,Z3920,Z264,Z264⟩,(R Z1128 u94 94),(R u36 (R u12 Z2232 12) 36),(R u121 Z2943 121)⟩,⟨⟨Z485,(R Z4057 u107 107),Z485,Z485⟩,(R u27 Z1358 27),(R Z2430 u107 107),Z3325⟩,⟨⟨(R u7 Z713 7),(R (R Z4144 u60 60) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u101 (R u65 Z1698 65) 101),Z2641,Z3579⟩,⟨Z899,(R u101 (R u71 Z1988 71) 101),Z2808,Z3776⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3938,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1172 71),(R u101 Z2310 101),Z3105⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4075 u32 32),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,Z1473,Z2470,Z3390⟩,⟨⟨Z758,(R Z4166 u60 60),Z758,Z758⟩,(R Z1760 u100 100),(R u36 (R u20 Z2666 20) 36),Z3642⟩,⟨Z956,Z2053,Z2855,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3876,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1051,(R Z2140 u58 58),Z2889⟩,⟨⟨(R u1 Z389 1),Z4008,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 (R u27 Z1239 27) 57),(R u62 Z2349 62),(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨(R Z651 u69 69),Z4101,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u62 Z1520 62),(R u121 Z2532 121),Z3473⟩,⟨(R u1 Z827 1),(R u101 Z1895 101),Z2753,Z3708⟩⟩,⟨⟨⟨Z87,Z3902,Z87,Z87⟩,Z1101,(R Z2168 u122 122),(R u57 Z2926 57)⟩,⟨⟨(R u12 Z452 12),Z4027,(R u12 Z452 12),(R u12 Z452 12)⟩,(R (R Z1310 u28 28) u58 58),Z2389,(R Z3262 u128 128)⟩,⟨⟨Z685,Z4131,Z685,Z685⟩,Z1595,(R Z2589 u122 122),Z3550⟩,⟨(R u20 Z875 20),(R u101 Z1936 101),Z2783,Z3754⟩⟩,⟨⟨⟨Z284,(R Z3924 u107 107),Z284,Z284⟩,(R u7 Z1139 7),(R u36 (R u12 Z2241 12) 36),(R u57 Z3010 57)⟩,⟨⟨(R Z490 u76 76),Z4061,(R Z490 u76 76),(R Z490 u76 76)⟩,(R (R u27 Z1363 27) u28 28),Z2437,Z3335⟩,⟨⟨(R u7 Z722 7),Z4149,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u36 Z1723 36),Z2645,Z3594⟩,⟨Z910,Z2011,Z2829,Z3783⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z3965 u32 32),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,(R u101 Z2317 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z599,Z4082,Z599,Z599⟩,Z1490,(R Z2484 u128 128),Z3408⟩,⟨(R u12 Z771 12),Z1791,Z2684,Z3652⟩,⟨(R u20 Z971 20),(R Z2060 u100 100),Z2861,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1058,Z2144,(R Z2907 u128 128)⟩,⟨⟨(R u1 Z402 1),Z4012,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 (R u27 Z1248 27) 57),Z2362,Z3232⟩,⟨⟨Z659,(R Z4116 u107 107),Z659,Z659⟩,(R u27 Z1565 27),Z2551,Z3509⟩,⟨(R u65 Z843 65),(R u101 Z1901 101),Z2760,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3908,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1106,Z2193,(R u121 Z2935 121)⟩,⟨⟨(R u12 Z456 12),(R Z4031 u60 60),(R u12 Z456 12),(R u12 Z456 12)⟩,(R (R Z1314 u28 28) u58 58),Z2401,(R u62 Z3278 62)⟩,⟨⟨(R Z699 u94 94),Z4135,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u92 Z1638 92),Z2594,Z3568⟩,⟨(R u20 Z879 20),(R u101 Z1940 101),Z2795,Z3759⟩⟩,⟨⟨⟨Z293,Z3928,Z293,Z293⟩,(R u7 Z1148 7),(R (R (R Z2274 u76 76) u100 100) u107 107),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u12 Z497 12),(R Z4066 u32 32),(R u12 Z497 12),(R u12 Z497 12)⟩,(R u27 Z1367 27),Z2456,Z3341⟩,⟨⟨(R u71 Z733 71),Z4154,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u36 Z1728 36),(R u36 Z2650 36),Z3602⟩,⟨Z917,Z2026,Z2836,Z3789⟩⟩,⟨⟨⟨Z334,Z3971,Z334,Z334⟩,(R u20 Z1195 20),Z2329,(R u57 Z3123 57)⟩,⟨⟨Z609,(R Z4087 u107 107),Z609,Z609⟩,(R Z1496 u94 94),Z2488,Z3436⟩,⟨Z787,(R u36 (R Z1840 u4 4) 36),Z2700,Z3658⟩,⟨(R (R u20 Z992 20) u28 28),(R u57 Z2074 57),Z2869,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1025,(R u121 Z2100 121),Z2880⟩,⟨⟨(R u71 Z362 71),Z3976,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1217,(R u62 Z2341 62),(R u121 Z3149 121)⟩,⟨⟨Z632,Z4092,Z632,Z632⟩,(R u62 Z1507 62),(R u57 Z2503 57),Z3449⟩,⟨Z800,(R u37 Z1873 37),(R u101 Z2729 101),Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1073 u69 69),Z2152,(R u57 Z2919 57)⟩,⟨⟨Z436,(R Z4019 u32 32),Z436,Z436⟩,(R u121 Z1270 121),(R Z2376 u126 126),Z3237⟩,⟨⟨Z676,Z4122,Z676,Z676⟩,(R Z1577 u32 32),(R Z2565 u58 58),Z3519⟩,⟨(R u65 Z853 65),(R u37 Z1913 37),(R u62 Z2767 62),Z3722⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3917,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,(R Z1124 u94 94),(R u12 Z2227 12),(R u121 Z2940 121)⟩,⟨⟨Z476,Z4054,Z476,Z476⟩,(R u27 Z1352 27),Z2412,Z3322⟩,⟨⟨(R Z704 u94 94),(R Z4141 u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u37 (R u1 Z1677 1) 37),Z2624,Z3575⟩,⟨Z889,(R u37 (R u7 Z1971 7) 37),(R Z2804 u126 126),Z3764⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z3933 u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1167 71),Z2299,(R u92 Z3088 92)⟩,⟨⟨(R u27 Z509 27),(R Z4072 u32 32),(R u27 Z509 27),(R u27 Z509 27)⟩,Z1469,Z2462,Z3385⟩,⟨⟨(R u71 Z746 71),Z4161,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1756,(R u36 Z2659 36),Z3620⟩,⟨(R u27 (R u20 Z926 20) 27),Z2035,Z2847,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1046 u5 5),Z2122,Z2884⟩,⟨⟨(R u71 Z370 71),Z4001,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1228,(R u62 Z2345 62),(R u62 (R Z3179 u58 58) 62)⟩,⟨⟨Z641,Z4096,Z641,Z641⟩,Z1517,(R u121 Z2523 121),Z3460⟩,⟨Z811,(R u101 Z1890 101),(R u101 Z2742 101),Z3701⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3897,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1087,(R Z2164 u122 122),(R u57 Z2923 57)⟩,⟨⟨(R u12 Z444 12),Z4024,(R u12 Z444 12),(R u12 Z444 12)⟩,Z1288,Z2383,(R Z3259 u128 128)⟩,⟨⟨Z680,(R Z4126 u60 60),Z680,Z680⟩,Z1588,Z2583,Z3527⟩,⟨(R u20 Z865 20),(R u101 Z1933 101),Z2772,Z3746⟩⟩,⟨⟨⟨Z267,Z3921,Z267,Z267⟩,Z1129,(R u36 Z2234 36),(R u121 Z2944 121)⟩,⟨⟨Z486,Z4058,Z486,Z486⟩,(R u27 Z1359 27),(R Z2433 u107 107),Z3327⟩,⟨⟨(R u7 Z714 7),(R Z4146 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u101 (R u65 Z1703 65) 101),Z2642,Z3589⟩,⟨Z907,(R u101 (R u71 Z1997 71) 101),Z2810,Z3778⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3961,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),(R u101 Z2311 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R (R u12 (R Z570 u4 4) 12) u28 28),(R (R Z4076 u32 32) u60 60),(R (R u12 (R Z570 u4 4) 12) u28 28),(R (R u12 (R Z570 u4 4) 12) u28 28)⟩,Z1487,Z2479,Z3397⟩,⟨(R u12 Z759 12),(R Z1761 u100 100),Z2674,Z3644⟩,⟨(R (R Z964 u84 84) u91 91),Z2057,Z2856,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3877,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1053,(R Z2141 u58 58),Z2897⟩,⟨⟨(R u1 Z392 1),(R Z4009 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1242 57),Z2351,(R u62 (R Z3184 u58 58) 62)⟩,⟨⟨Z652,Z4102,Z652,Z652⟩,(R Z1521 u32 32),Z2537,Z3477⟩,⟨(R u1 Z830 1),(R u101 Z1896 101),Z2754,Z3710⟩⟩,⟨⟨⟨Z88,Z3903,Z88,Z88⟩,Z1102,(R Z2169 u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u12 Z453 12),Z4028,(R u12 Z453 12),(R u12 Z453 12)⟩,(R (R Z1311 u28 28) u58 58),Z2392,(R u62 Z3266 62)⟩,⟨⟨Z687,(R Z4132 u107 107),Z687,Z687⟩,(R Z1604 u91 91),(R Z2591 u122 122),Z3563⟩,⟨(R u20 Z876 20),(R u101 Z1937 101),Z2786,Z3756⟩⟩,⟨⟨⟨Z285,Z3925,Z285,Z285⟩,(R u7 Z1141 7),Z2261,(R u57 Z3011 57)⟩,⟨⟨(R Z492 u76 76),(R Z4062 u60 60),(R Z492 u76 76),(R Z492 u76 76)⟩,(R (R u27 Z1364 27) u28 28),Z2439,Z3337⟩,⟨⟨(R u7 Z723 7),(R Z4150 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u36 Z1724 36),Z2646,Z3596⟩,⟨(R Z911 u84 84),(R u36 Z2022 36),Z2830,Z3784⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3966,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u20 Z1183 20),(R u101 Z2320 101),(R u57 Z3116 57)⟩,⟨⟨Z600,Z4084,Z600,Z600⟩,Z1493,(R Z2485 u128 128),Z3432⟩,⟨Z773,(R (R Z1813 u100 100) u107 107),(R (R Z2696 u84 84) u100 100),Z3653⟩,⟨(R u20 Z974 20),Z2064,Z2862,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1060,Z2145,Z2908⟩,⟨⟨Z410,Z4013,Z410,Z410⟩,(R u57 (R u27 Z1250 27) 57),Z2366,Z3233⟩,⟨⟨Z663,(R Z4117 u107 107),Z663,Z663⟩,(R u27 Z1566 27),Z2553,Z3510⟩,⟨(R u65 Z845 65),(R u101 (R Z1904 u69 69) 101),(R u62 Z2762 62),Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3909 u32 32),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1109,Z2194,(R u121 Z2936 121)⟩,⟨⟨Z459,Z4033,Z459,Z459⟩,(R u92 Z1316 92),Z2404,(R (R Z3289 u32 32) u60 60)⟩,⟨⟨Z700,Z4136,Z700,Z700⟩,(R u92 Z1649 92),Z2615,Z3569⟩,⟨(R u20 Z880 20),(R u101 Z1941 101),Z2798,Z3760⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3929,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1149 7),Z2276,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u27 (R u12 Z499 12) 27),(R Z4068 u32 32),(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,(R u92 Z1433 92),Z2458,Z3375⟩,⟨⟨(R u71 Z736 71),(R Z4155 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1729,(R u20 Z2651 20),Z3604⟩,⟨(R u27 (R u20 Z919 20) 27),(R u36 Z2028 36),Z2837,Z3791⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z3972 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u20 Z1201 20),Z2330,(R u57 Z3124 57)⟩,⟨⟨(R Z621 u5 5),(R Z4088 u107 107),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1497 u94 94),(R u57 Z2490 57),Z3437⟩,⟨Z788,(R u36 (R Z1841 u4 4) 36),(R u37 Z2710 37),Z3660⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R u57 Z2076 57),Z2870,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1028,(R u121 Z2109 121),Z2881⟩,⟨⟨(R u71 Z364 71),(R Z3977 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1222,Z2342,(R u121 Z3150 121)⟩,⟨⟨Z635,Z4093,Z635,Z635⟩,Z1508,Z2511,Z3451⟩,⟨Z804,(R u37 Z1885 37),(R u101 Z2732 101),Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1075 u69 69),Z2154,(R u57 Z2920 57)⟩,⟨⟨Z440,Z4020,Z440,Z440⟩,(R u121 Z1271 121),(R Z2379 u126 126),Z3251⟩,⟨⟨Z677,Z4123,Z677,Z677⟩,Z1581,(R Z2566 u58 58),Z3521⟩,⟨(R u65 Z856 65),(R u37 Z1915 37),(R u62 Z2768 62),Z3724⟩⟩,⟨⟨⟨Z247,Z3918,Z247,Z247⟩,(R Z1126 u94 94),(R u36 Z2228 36),(R u121 Z2941 121)⟩,⟨⟨Z483,Z4055,Z483,Z483⟩,(R u27 Z1353 27),Z2418,Z3323⟩,⟨⟨Z705,(R Z4142 u107 107),Z705,Z705⟩,(R u37 (R u1 Z1678 1) 37),Z2629,Z3577⟩,⟨Z895,(R u37 (R u7 Z1973 7) 37),(R Z2805 u126 126),Z3769⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3934 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1169 71),(R u101 Z2304 101),(R u92 Z3098 92)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4073 u32 32),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,Z1470,Z2463,Z3386⟩,⟨⟨(R u71 Z751 71),(R Z4162 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1757,(R u20 Z2660 20),Z3635⟩,⟨(R u27 Z932 27),Z2051,Z2850,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1049 u5 5),Z2126,Z2885⟩,⟨⟨Z386,(R Z4002 u32 32),Z386,Z386⟩,(R Z1233 u84 84),(R u62 Z2346 62),(R u62 (R Z3180 u58 58) 62)⟩,⟨⟨Z644,(R Z4097 u60 60),Z644,Z644⟩,(R u62 Z1518 62),(R u121 Z2525 121),Z3467⟩,⟨(R u1 Z814 1),(R u101 Z1891 101),(R u101 Z2745 101),Z3703⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3898,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1097,(R Z2166 u122 122),(R u57 Z2924 57)⟩,⟨⟨Z450,Z4025,Z450,Z450⟩,Z1305,Z2385,(R Z3260 u128 128)⟩,⟨⟨Z682,(R Z4127 u60 60),Z682,Z682⟩,Z1589,Z2586,Z3531⟩,⟨(R u20 Z866 20),(R u101 Z1934 101),(R u62 Z2773 62),Z3752⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3922,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1135 7),(R u12 Z2236 12),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z487 u76 76),Z4059,(R Z487 u76 76),(R Z487 u76 76)⟩,(R u27 Z1361 27),(R Z2434 u107 107),Z3328⟩,⟨⟨(R u7 Z716 7),Z4147,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u101 (R u65 Z1704 65) 101),Z2643,Z3591⟩,⟨Z908,(R u101 (R u71 Z1999 71) 101),Z2811,Z3780⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3962,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1175 71),(R u101 Z2313 101),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R (R u12 (R Z571 u4 4) 12) u28 28),(R Z4078 u32 32),(R (R u12 (R Z571 u4 4) 12) u28 28),(R (R u12 (R Z571 u4 4) 12) u28 28)⟩,Z1488,(R Z2482 u128 128),Z3403⟩,⟨(R u12 Z765 12),Z1765,Z2675,Z3645⟩,⟨(R (R Z967 u84 84) u91 91),(R Z2058 u100 100),Z2858,Z3827⟩⟩⟩,⟨⟨⟨⟨Z35,Z3878,Z35,Z35⟩,Z1054,(R Z2142 u58 58),Z2901⟩,⟨⟨(R u1 Z396 1),Z4010,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u57 Z1244 57),Z2356,Z3211⟩,⟨⟨Z653,Z4114,Z653,Z653⟩,Z1553,Z2541,Z3488⟩,⟨Z833,(R u101 Z1898 101),(R u62 Z2755 62),Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3904,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1103,Z2181,(R u57 Z2928 57)⟩,⟨⟨(R u12 Z454 12),Z4029,(R u12 Z454 12),(R u12 Z454 12)⟩,(R (R Z1312 u28 28) u58 58),Z2394,(R u62 Z3267 62)⟩,⟨⟨Z689,Z4133,Z689,Z689⟩,(R Z1605 u91 91),(R Z2592 u122 122),Z3564⟩,⟨(R u20 Z877 20),(R u101 Z1938 101),Z2791,Z3757⟩⟩,⟨⟨⟨Z287,Z3926,Z287,Z287⟩,(R u7 Z1145 7),(R (R (R Z2271 u76 76) u100 100) u107 107),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z493,Z4064,Z493,Z493⟩,(R (R u27 Z1365 27) u28 28),Z2447,Z3338⟩,⟨⟨(R u7 Z725 7),Z4152,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u36 Z1726 36),Z2647,Z3599⟩,⟨(R Z913 u84 84),(R u36 Z2023 36),Z2833,Z3786⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3967,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u20 Z1189 20),(R u101 Z2322 101),(R u57 Z3117 57)⟩,⟨⟨Z602,Z4085,Z602,Z602⟩,(R Z1494 u94 94),(R Z2486 u128 128),Z3433⟩,⟨(R u12 Z776 12),(R u36 Z1819 36),(R (R Z2697 u84 84) u100 100),Z3654⟩,⟨(R u20 Z977 20),(R u57 Z2067 57),Z2863,Z3831⟩⟩⟩,⟨⟨⟨⟨(R Z61 u4 4),Z3882,(R Z61 u4 4),(R Z61 u4 4)⟩,Z1064,Z2147,(R Z2909 u128 128)⟩,⟨⟨(R u65 Z418 65),(R Z4014 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2368,Z3234⟩,⟨⟨Z664,Z4118,Z664,Z664⟩,Z1568,Z2560,Z3512⟩,⟨(R u65 Z847 65),Z1905,(R u62 Z2764 62),Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3910 u32 32),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1112,Z2195,(R u121 Z2937 121)⟩,⟨⟨Z460,(R Z4050 u32 32),Z460,Z460⟩,(R u92 Z1317 92),Z2406,Z3317⟩,⟨⟨(R Z701 u94 94),(R Z4137 u60 60),(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R Z1656 u94 94) u128 128),Z2616,Z3570⟩,⟨Z882,Z1957,(R Z2800 u126 126),Z3761⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3930,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1161 71),(R u37 Z2278 37),(R u121 Z3026 121)⟩,⟨⟨(R u12 Z500 12),(R Z4069 u32 32),(R u12 Z500 12),(R u12 Z500 12)⟩,(R u92 (R (R (R Z1441 u76 76) u84 84) u91 91) 92),Z2459,Z3380⟩,⟨⟨(R u71 Z739 71),Z4157,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1732,(R u36 Z2653 36),Z3608⟩,⟨(R u20 Z921 20),(R u36 Z2029 36),Z2839,Z3792⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3973,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1206 u32 32),(R u62 Z2332 62),(R u121 Z3142 121)⟩,⟨⟨Z628,Z4089,Z628,Z628⟩,(R Z1498 u94 94),(R u57 Z2493 57),Z3439⟩,⟨Z794,(R u36 (R Z1842 u4 4) 36),(R u37 Z2716 37),Z3663⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R u57 Z2080 57),Z2874,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
