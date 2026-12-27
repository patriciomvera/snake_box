import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s1724043 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16913031292) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831877675) (lf 15101206733) (lf 140204511576254)) (node (lf 1433759) (lf 11879686289) (lf 68725718605909) (lf 3522869)) (node (lf 1253401) (lf 4094009373) (lf 15772442787) (lf 3309935)) (node (lf 35736342732825) (lf 1630403) (lf 16040960177) (lf 10469629980))) (node (node (node (lf 78582687194285503361908741) (lf 138552693194836) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 59926672416811) (lf 1531274456545771588) (lf 3416479)) (node (lf 14027071633) (lf 169328817618980) (lf 139103322218701) (lf 3408193)) (node (lf 10404369013426501148690) (lf 35738356244535) (lf 131407143526567) (lf 3539327)) (node (lf 8265006124671624741008) (lf 1035941177349128326) (lf 13651140118577370775602) (lf 117659287601196))) (node (node (lf 1122439) (lf 8707655931444491223180) (lf 12618104419007622332438) (lf 3211543)) (node (lf 46730922074131) (lf 855784546461073558) (lf 105785658228184424664121374) (lf 3178833)) (node (lf 121506840682651) (lf 106115691405487) (lf 9224444023324234498218) (lf 14227767303)) (node (lf 3020202019) (lf 1794255) (lf 8389615675) (lf 139650191573046))) (node (node (lf 9887797112474236461060) (lf 11745452199) (lf 6376104027) (lf 3293473)) (node (lf 954846693886673028) (lf 138001260044443) (lf 53332555735073) (lf 3244383)) (node (lf 6375596055) (lf 1581121) (lf 16980484301) (lf 10201096216)) (node (lf 56628540137507) (lf 15906611405) (lf 14020088513050138345532) (lf 116561118134336)))) (node (node (node (node (lf 1597573) (lf 14228774996) (lf 1597573) (lf 1597573)) (lf 129204361732267) (lf 1008921229322190992) (lf 8523620417)) (node (lf 1140957193) (lf 450611) (lf 53332555767837) (lf 3506487)) (node (lf 1261025489527685140) (lf 106115557187757) (lf 15168209060) (lf 3473779)) (node (lf 53330676293657) (lf 5704884293) (lf 130857723101360) (lf 123155772080156))) (node (node (node (lf 10000375941) (lf 138552827412566) (lf 10000375941) (lf 10000375941)) (lf 90673421238059478307651596) (lf 1531274456545656852) (lf 3514795)) (node (lf 1543675923) (lf 169328817504276) (lf 121510330736797) (lf 3178821)) (node (lf 102814874558611) (lf 35738356211743) (lf 130857387475110) (lf 10469212167)) (node (lf 6644129827) (lf 7047012361) (lf 1859795) (lf 139649520484396))) (node (node (lf 1677795333) (lf 1433647) (lf 14430134423) (lf 3408153)) (node (lf 1677893637) (lf 12886392984) (lf 140202833862871) (lf 3424597)) (node (lf 121506572181645) (lf 140200686117039) (lf 1941739) (lf 15033171975)) (node (lf 3020201989) (lf 1053962173398220994) (lf 17114833147) (lf 12482895930))) (node (node (lf 112710479126669) (lf 16040452263) (lf 14967087323) (lf 3457321)) (node (lf 30238247673875) (lf 9224227824150619963546) (lf 15101321425) (lf 3408225)) (node (lf 14966595743) (lf 4362477601) (lf 1957999) (lf 116558433779736)) (node (lf 819750800901554310) (lf 663631) (lf 139105000063164) (lf 138551351017536)))) (node (node (node (node (lf 1597587) (lf 15436734566) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 5704933395) (lf 3187075)) (node (lf 3288473609) (lf 3959873587) (lf 105181121531399715726917660) (lf 3522875)) (node (lf 1253527) (lf 139100906021037) (lf 57731273252903) (lf 3187075)) (node (lf 123705863954589) (lf 14295867589) (lf 974947) (lf 100067101294636))) (node (node (node (lf 13221666949) (lf 139653010145376) (lf 13221666949) (lf 13221666949)) (lf 97318390292621) (lf 14832804037) (lf 3162383)) (node (lf 10403094675) (lf 11437512784544503578662) (lf 8265136760400524181660) (lf 3457353)) (node (lf 981871590655615122) (lf 69823216705591) (lf 7315742763) (lf 12214919222)) (node (lf 15235063971) (lf 1477237857080344584) (lf 8523800663) (lf 13087719478))) (node (node (lf 1677860873) (lf 3154468903) (lf 999917328870719638) (lf 3522841)) (node (lf 5704425477) (lf 94905178115550791936065562) (lf 140202699579551) (lf 3359063)) (node (lf 8117414157133615939724) (lf 140200551866551) (lf 15906726061) (lf 16912539772)) (node (lf 11611185285) (lf 7315497029) (lf 17114816747) (lf 123157785346106))) (node (node (lf 918828891648401540) (lf 4362477615) (lf 14967070931) (lf 3391789)) (node (lf 47832447000599) (lf 4362575931) (lf 1859683) (lf 3408231)) (node (lf 12819095703) (lf 12953575585) (lf 17114718439) (lf 138548666662936)) (node (lf 1333091880531165192) (lf 1712335) (lf 2089087) (lf 14228676692)))) (node (node (node (node (lf 2483101701) (lf 17047347326) (lf 2483101701) (lf 2483101701)) (lf 1053944578930204834) (lf 14698602707) (lf 3285391)) (node (lf 10805715085) (lf 12282388627) (lf 121510733455517) (lf 3277119)) (node (lf 1269787) (lf 139101174472861) (lf 108203214782563847118798886) (lf 3416479)) (node (lf 106113677893777) (lf 954875284410613892) (lf 1007667) (lf 13087637548))) (node (node (lf 73735) (lf 97318390243469) (lf 990909030104334484) (lf 3293455)) (node (lf 14161240211) (lf 12282388647) (lf 53332690034775) (lf 3195211)) (node (lf 85837127663781805736280084) (lf 69823216672799) (lf 15906726059) (lf 12886007872)) (node (lf 12013887651) (lf 12175328519692063703106) (lf 7986667575) (lf 117659958689846))) (node (node (lf 1155085) (lf 11879702699) (lf 1843413) (lf 3326235)) (node (lf 117108257235077) (lf 105015911276715) (lf 6510338141) (lf 3539287)) (node (lf 2214846487) (lf 140200551833759) (lf 1941677) (lf 94568200896536)) (node (lf 6912532515) (lf 14027432077) (lf 16846119099) (lf 12885450816))) (node (node (lf 1433745) (lf 11879702701) (lf 16846119067) (lf 3391797)) (node (lf 84023517546408279781031942) (lf 68723570860077) (lf 1925347) (lf 3359083)) (node (lf 1318945) (lf 581699) (lf 140203773485231) (lf 102265050841116)) (node (lf 1333122667527831560) (lf 1712209) (lf 140204578824383) (lf 15033983072))))) (node (node (node (node (node (lf 1106053) (lf 17046683715) (lf 1106053) (lf 1106053)) (lf 58827831894059) (lf 123709085556881) (lf 140203706269886)) (node (lf 1695919) (lf 12953460881) (lf 51133398294557) (lf 3359031)) (node (lf 18143619768341) (lf 8389107757) (lf 15235326117) (lf 3482023)) (node (lf 53328528777241) (lf 1728707) (lf 16040730801) (lf 13892812828))) (node (node (node (lf 10000343173) (lf 139652204838996) (lf 10000343173) (lf 10000343173)) (lf 59926403964965) (lf 1531274456545771540) (lf 3449251)) (node (lf 14027202705) (lf 169328817618964) (lf 123709890863261) (lf 3440961)) (node (lf 87421711769747) (lf 35738356244527) (lf 130857387704518) (lf 3309953)) (node (lf 2617548835) (lf 7047012421) (lf 2056419) (lf 123156845821996))) (node (node (lf 1237127) (lf 8707709976289488486540) (lf 12618104422856248573974) (lf 3227927)) (node (lf 5704425491) (lf 1581239) (lf 105785658223678075989245982) (lf 3244369)) (node (lf 86322065875085) (lf 106115691405471) (lf 1941613) (lf 14228185172)) (node (lf 303139) (lf 1794243) (lf 8523833403) (lf 105565599039546))) (node (node (lf 86321394720901) (lf 12819226795) (lf 6241869851) (lf 3227943)) (node (lf 954848893111279748) (lf 7010609527555859234970) (lf 6510321697) (lf 3277151)) (node (lf 6375858207) (lf 4362592317) (lf 16980484269) (lf 13087473688)) (node (lf 56628540203047) (lf 14832738445) (lf 139105067180221) (lf 117660629778496)))) (node (node (node (node (lf 1204359) (lf 14362001487) (lf 1204359) (lf 1204359)) (lf 102815948431523) (lf 1728595) (lf 8389402689)) (node (lf 2214731789) (lf 483379) (lf 68725987057741) (lf 3522871)) (node (lf 1261021641035644936) (lf 106115557187741) (lf 129757540286628) (lf 3539315)) (node (lf 53330676293649) (lf 5704818693) (lf 15973613744) (lf 126454307012636))) (node (node (node (lf 11074117765) (lf 139652339056726) (lf 11074117765) (lf 11074117765)) (lf 90673421238059478307602444) (lf 14832804051) (lf 3547567)) (node (lf 1812127763) (lf 1499191) (lf 139103053717661) (lf 3342661)) (node (lf 120409073885339) (lf 69823350956087) (lf 1071983720075411622) (lf 10470088732)) (node (lf 11208532131) (lf 7046995977) (lf 1859763) (lf 102266795671606))) (node (node (lf 1677795333) (lf 3288719399) (lf 14967038151) (lf 3424537)) (node (lf 46730922074117) (lf 1531963) (lf 140202833862815) (lf 3473749)) (node (lf 6936696433977169445004) (lf 140200686117023) (lf 16980484331) (lf 15033491552)) (node (lf 303109) (lf 1679437) (lf 16980599019) (lf 13893058618))) (node (node (lf 95118293049477) (lf 16040583343) (lf 14832853203) (lf 3506473)) (node (lf 47830433718291) (lf 9224218816401005428890) (lf 15101305041) (lf 3490145)) (node (lf 10671579287) (lf 11806208975238779502624) (lf 13503584176538449985582) (lf 117657945423896)) (node (lf 1035923583015338118) (lf 647239) (lf 139104999932092) (lf 139650862661696)))) (node (node (node (node (lf 1597603) (lf 16912449615) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 6107619411) (lf 3195139)) (node (lf 5435957257) (lf 3691405331) (lf 139103322218715) (lf 3309885)) (node (lf 10268876937) (lf 139100906021021) (lf 56631493189671) (lf 3219847)) (node (lf 88521223381137) (lf 117111747289221) (lf 974931) (lf 102266124582956))) (node (node (node (lf 13221798021) (lf 138553901154406) (lf 13221798021) (lf 13221798021)) (lf 103915460059301) (lf 14832803989) (lf 3211535)) (node (lf 12013707411) (lf 11437512784544503578646) (lf 9298167940976811344028) (lf 3490121)) (node (lf 981886983952621714) (lf 69823216705583) (lf 7449960491) (lf 12482723847)) (node (lf 11476983971) (lf 1477237857751449608) (lf 8523800631) (lf 12214460470))) (node (node (lf 139273) (lf 4228243499) (lf 1761493) (lf 3195163)) (node (lf 86321931657363) (lf 105016045559979) (lf 8265145767599913156766) (lf 3408215)) (node (lf 8117414155484147122316) (lf 140200551866543) (lf 139104127639725) (lf 17046683655)) (node (lf 94569074278532) (lf 14027432133) (lf 17114816731) (lf 126456320278586))) (node (node (lf 9961593105864873607174) (lf 4362477613) (lf 16846151899) (lf 3440941)) (node (lf 47832446984211) (lf 4094124077) (lf 7181492323) (lf 3457383)) (node (lf 14966579351) (lf 12953559217) (lf 16040911023) (lf 139648178307096)) (node (lf 1333122667527847972) (lf 1695943) (lf 8523735103) (lf 14362001475)))) (node (node (node (node (lf 4630585349) (lf 117661971955796) (lf 4630585349) (lf 4630585349)) (lf 1053944579064422562) (lf 14698569875) (lf 3293443)) (node (lf 14026940557) (lf 12550824099) (lf 139103053766813) (lf 3309887)) (node (lf 32437673631771) (lf 139100905906333) (lf 108203214755541699262988326) (lf 3441021)) (node (lf 123705863938193) (lf 1630279) (lf 811091) (lf 11543371820))) (node (node (lf 188423) (lf 130303739076749) (lf 1761367) (lf 3326223)) (node (lf 7748434236364146507923) (lf 12819292327) (lf 69825498701911) (lf 3244363)) (node (lf 85837127663781805736230924) (lf 96114251527134608588390430) (lf 16040943787) (lf 1597575)) (node (lf 15235113123) (lf 1679555) (lf 2056315) (lf 123157516910646))) (node (node (lf 24740957921293) (lf 11879702695) (lf 1745049) (lf 3490077)) (node (lf 117108525670533) (lf 105015911211163) (lf 53332690051105) (lf 3277149)) (node (lf 4228128799) (lf 7084410014100092207262) (lf 16980484301) (lf 100065759117336)) (node (lf 3691372583) (lf 14832738501) (lf 2072701) (lf 13087801408))) (node (node (lf 1695889) (lf 12953460911) (lf 9224371956933029675162) (lf 3424565)) (node (lf 100615985488019) (lf 4362575917) (lf 1859747) (lf 3506539)) (node (lf 35736342749209) (lf 680003) (lf 140203773452463) (lf 105563585773596)) (node (lf 1400875) (lf 6510223437) (lf 140203773386943) (lf 15435874371))))) (node (node (node (node (node (lf 1204357) (lf 17047249022) (lf 1204357) (lf 1204357)) (lf 10994520702001000833058) (lf 14027432081) (lf 8523849825)) (node (lf 927837191354318982) (lf 864788446912544912) (lf 53332555767885) (lf 3408183)) (node (lf 18143619768329) (lf 8389107741) (lf 15839543492) (lf 3359091)) (node (lf 35736342700049) (lf 1859779) (lf 15973843152) (lf 116558702215196))) (node (node (node (lf 11074084997) (lf 123159664394326) (lf 11074084997) (lf 11074084997)) (lf 33538393350181) (lf 1531270608053633044) (lf 3457285)) (node (lf 7674638256168252833928) (lf 169328146415636) (lf 139103322218653) (lf 3522881)) (node (lf 102815008792731) (lf 69823350956091) (lf 130857387704486) (lf 10200743943)) (node (lf 3422855203) (lf 4765294601) (lf 2056403) (lf 126455380754476))) (node (node (lf 1368199) (lf 8707709974640019669132) (lf 14967038163) (lf 3277079)) (node (lf 1946361877) (lf 1499289) (lf 140202833862875) (lf 3375445)) (node (lf 121506572230805) (lf 140200686117051) (lf 68726792478765) (lf 14362001415)) (node (lf 3020202019) (lf 1925315) (lf 8255266875) (lf 12482797626))) (node (node (lf 95117487743109) (lf 16040452267) (lf 6376087579) (lf 3375401)) (node (lf 1237015) (lf 9224227824150620029098) (lf 12986944728738600452128) (lf 3318163)) (node (lf 10805829787) (lf 4362592305) (lf 15906480301) (lf 10201194520)) (node (lf 88859811120685952352403462) (lf 15906480269) (lf 139104127525053) (lf 123158187999296)))) (node (node (node (node (lf 1335431) (lf 15033172047) (lf 1335431) (lf 1335431)) (lf 129204227498147) (lf 5839167571) (lf 211114689036352)) (node (lf 5435957261) (lf 417827) (lf 68725718556749) (lf 3359035)) (node (lf 1261025489527685128) (lf 139101174472891) (lf 15839297700) (lf 3252619)) (node (lf 87046201075363972919820304) (lf 46734412128261) (lf 15839396016) (lf 138548935098396))) (node (node (node (lf 13221601413) (lf 126458870415456) (lf 13221601413) (lf 13221601413)) (lf 97318390292645) (lf 14295916741) (lf 3383707)) (node (lf 82814444134824463330082835) (lf 34638307581975) (lf 139103053652125) (lf 3375433)) (node (lf 102815008776339) (lf 34638576148527) (lf 860263) (lf 11543830572)) (node (lf 11476967587) (lf 1477237857751449668) (lf 137454121795762) (lf 105565330604086))) (node (node (lf 73733) (lf 4228259887) (lf 14967038103) (lf 3473689)) (node (lf 5704458261) (lf 94905178124558541550665770) (lf 140202699612375) (lf 3490133)) (node (lf 8117288054694580748428) (lf 105015911309487) (lf 15906726061) (lf 15436144742)) (node (lf 3020201989) (lf 5436448837) (lf 16980599003) (lf 116560715481146))) (node (node (lf 112710479093893) (lf 1450033) (lf 16846135515) (lf 3522857)) (node (lf 30238650343447) (lf 9224227823600260169882) (lf 15101206689) (lf 3514795)) (node (lf 12819095707) (lf 12953575613) (lf 16040943847) (lf 123155503644696)) (node (lf 2617548809) (lf 778319) (lf 1139548160517701820) (lf 647235)))) (node (node (node (node (lf 873787397950718084) (lf 16913129596) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053937981860438178) (lf 14698586323) (lf 3227907)) (node (lf 3288604689) (lf 12550856883) (lf 123709890977949) (lf 3211583)) (node (lf 1253525) (lf 106115557073053) (lf 65427854647335) (lf 3375485)) (node (lf 106113677893785) (lf 13758931077) (lf 974899) (lf 105564659515436))) (node (node (node (lf 7231862348606289805445) (lf 139653412798566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 130303739125925) (lf 14295802005) (lf 3244303)) (node (lf 14161191059) (lf 11437512780695877238806) (lf 9298167940976408625308) (lf 3539273)) (node (lf 1286173) (lf 69823216705567) (lf 109412288176133265261609002) (lf 12483354682)) (node (lf 12013854883) (lf 1477237857751433224) (lf 7986798679) (lf 13893025846))) (node (node (lf 204809) (lf 7449468971) (lf 1843415) (lf 3244315)) (node (lf 117108525670547) (lf 138001528627387) (lf 9371950412022486253726) (lf 3473751)) (node (lf 8117414157133615890572) (lf 140200551866527) (lf 2072813) (lf 17046757502)) (node (lf 1368103) (lf 14832771277) (lf 17114816699) (lf 138550948364346))) (node (node (lf 1187975) (lf 3288702993) (lf 14967070875) (lf 3457325)) (node (lf 47832447049751) (lf 4094124061) (lf 6913024035) (lf 3506535)) (node (lf 14966841503) (lf 869299194305052832) (lf 17114718383) (lf 94568469331996)) (node (lf 1333122666856742920) (lf 1827023) (lf 115457101795695841518534718) (lf 14362894422)))) (node (node (node (node (lf 4630683653) (lf 123159530176596) (lf 4630683653) (lf 4630683653)) (lf 1417261) (lf 8043744303020015894674) (lf 3326211)) (node (lf 11879456905) (lf 12550824083) (lf 139103322218709) (lf 3350935)) (node (lf 32437539397651) (lf 864795044787617948) (lf 108203214782563847118569510) (lf 3359103)) (node (lf 123708011454621) (lf 6912925767) (lf 811059) (lf 13892943916))) (node (node (lf 319495) (lf 6936768500368374268044) (lf 12618104422856248672326) (lf 3358995)) (node (lf 1220629) (lf 12819292311) (lf 53332690001951) (lf 3260747)) (node (lf 88521223397525) (lf 96114251522628260181950494) (lf 15772442795) (lf 647175)) (node (lf 8338730055520019054755) (lf 1794253) (lf 8523849851) (lf 126456051843126))) (node (node (lf 24740957888517) (lf 12819243183) (lf 1843353) (lf 3522845)) (node (lf 702645114753925252) (lf 138001528610987) (lf 53332689952801) (lf 3342685)) (node (lf 2080595991) (lf 9371810785588483047582) (lf 16980484269) (lf 102264782405656)) (node (lf 6912598055) (lf 15906480325) (lf 8389615709) (lf 12885549120))) (node (node (lf 1302663) (lf 106114751766673) (lf 1810525) (lf 3473717)) (node (lf 6715326495144419672198) (lf 4362575901) (lf 15772475619) (lf 3244399)) (node (lf 53328528793625) (lf 811075) (lf 9372022478413690945710) (lf 10469531676)) (node (lf 32438747504683) (lf 6510223377) (lf 140204511707358) (lf 15436636262))))) (node (node (node (node (node (lf 1335429) (lf 14227767375) (lf 1335429) (lf 1335429)) (lf 102816082665643) (lf 15101206673) (lf 8523849793)) (node (lf 1187857) (lf 1466419) (lf 68725987057749) (lf 3473719)) (node (lf 18143619751945) (lf 95509714830349899919622172) (lf 15839543460) (lf 3391859)) (node (lf 53328528744465) (lf 1613893) (lf 15973843120) (lf 117658213859356))) (node (node (node (lf 13221568645) (lf 126458199326806) (lf 13221568645) (lf 13221568645)) (lf 90673421238059478307651620) (lf 12544200348022960848916) (lf 3482023)) (node (lf 1204243) (lf 1387141673934684180) (lf 139103053717709) (lf 3547567)) (node (lf 120407194837147) (lf 35738356211759) (lf 127008761233574) (lf 10201653272)) (node (lf 6644097059) (lf 5436399625) (lf 2056371) (lf 138550008840236))) (node (node (lf 1630343) (lf 8707709976289488437388) (lf 14430134471) (lf 3375385)) (node (lf 46731190542357) (lf 1581209) (lf 123710025195679) (lf 3391829)) (node (lf 121506840682645) (lf 140200686117047) (lf 68726792233005) (lf 14362402902)) (node (lf 368677) (lf 1925339) (lf 8255135803) (lf 13087752250))) (node (node (lf 95118293082253) (lf 12819226791) (lf 6107586587) (lf 3408169)) (node (lf 17044108140563) (lf 9224227824150620029082) (lf 15101321437) (lf 3342687)) (node (lf 10805829783) (lf 4362592289) (lf 139104127393965) (lf 13892780056)) (node (lf 127005875298467) (lf 8707854109071898083468) (lf 139105000063196) (lf 126456722931776)))) (node (node (node (node (lf 1335443) (lf 15435874383) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 6107603027) (lf 3162371)) (node (lf 2214731785) (lf 417811) (lf 68725718556701) (lf 3391803)) (node (lf 1261025489527668744) (lf 103916399599773) (lf 1892455) (lf 3449251)) (node (lf 106113677910173) (lf 11953868503918561476612) (lf 1007735) (lf 139648446742556))) (node (node (node (lf 11074183301) (lf 138553498501216) (lf 11074183301) (lf 11074183301)) (lf 103915728511147) (lf 14295916693) (lf 3178765)) (node (lf 10134659219) (lf 65424633159703) (lf 9298167940976811344076) (lf 3408201)) (node (lf 120409073868947) (lf 34638576148511) (lf 7449976939) (lf 12214255623)) (node (lf 12013838499) (lf 1477224662940811272) (lf 8523800679) (lf 12214362166))) (node (node (lf 1677860873) (lf 7449485359) (lf 122609976631495) (lf 3490073)) (node (lf 5704491029) (lf 94905178124558541550665754) (lf 140202699612319) (lf 3539285)) (node (lf 8117414157133615939732) (lf 105015911309471) (lf 16980484331) (lf 16912449543)) (node (lf 11611185315) (lf 6241755205) (lf 16980598971) (lf 117660227125306))) (node (node (lf 112711552966797) (lf 3288719405) (lf 14832853147) (lf 3244331)) (node (lf 47830836387863) (lf 1548349) (lf 1013431976714698912) (lf 3359079)) (node (lf 14966579355) (lf 12953575601) (lf 17114718443) (lf 126454038577176)) (node (lf 3288653833) (lf 909391) (lf 139104060407996) (lf 14227767363)))) (node (node (node (node (lf 872488965) (lf 17046683727) (lf 872488965) (lf 872488965)) (lf 1053944579064430763) (lf 14295916691) (lf 3252619)) (node (lf 5436088337) (lf 12282388643) (lf 139103053766869) (lf 3244351)) (node (lf 1319065) (lf 139101174472877) (lf 108203214782563847118798918) (lf 3391869)) (node (lf 123705863938201) (lf 14295801989) (lf 1007699) (lf 11543273516))) (node (node (node (lf 1105927) (lf 139654889193596) (lf 1105927) (lf 1105927)) (lf 103915728511141) (lf 121510330671253) (lf 3260687)) (node (lf 10403111059) (lf 12819292339) (lf 1826911) (lf 3162443)) (node (lf 85835946946058649289785356) (lf 69823216672815) (lf 16040960235) (lf 12885426183)) (node (lf 15235080355) (lf 647245) (lf 7986798647) (lf 116560447045686))) (node (node (lf 83572078723204) (lf 7449468967) (lf 1761433) (lf 3277083)) (node (lf 86321931657349) (lf 138001394393243) (lf 1843297) (lf 3490135)) (node (lf 1302559) (lf 140200551833775) (lf 1941709) (lf 85772107743256)) (node (lf 3691307043) (lf 15906513101) (lf 16846250171) (lf 139650460008506))) (node (node (lf 1302673) (lf 106114751783085) (lf 14698569883) (lf 3375413)) (node (lf 84023517438318590189256710) (lf 8389107771) (lf 1892579) (lf 3539303)) (node (lf 8191210140627843104918) (lf 565315) (lf 140203773485287) (lf 100066027552796)) (node (lf 1333122667527847944) (lf 1958095) (lf 140204578824415) (lf 15033172035)))) (node (node (node (node (lf 4630814725) (lf 126458065109076) (lf 4630814725) (lf 4630814725)) (lf 26941055131685) (lf 1744981) (lf 3350935)) (node (lf 11879587985) (lf 837769598262853778) (lf 123709890928797) (lf 3375425)) (node (lf 10404368998033204142098) (lf 1564735) (lf 108203214782563297027211302) (lf 3383707)) (node (lf 123708011454609) (lf 963883583311200390) (lf 679987) (lf 116559775957036))) (node (node (lf 581639) (lf 8707709976289488486564) (lf 12618104422856248672278) (lf 3490067)) (node (lf 1677893651) (lf 12282290327) (lf 105784551419033653416149022) (lf 3342667)) (node (lf 88521223397517) (lf 106115691405495) (lf 16846250155) (lf 1695879)) (node (lf 1351717) (lf 1925325) (lf 8389615723) (lf 138550679928886))) (node (node (lf 42334217805837) (lf 16040468655) (lf 123159665344664) (lf 3178785)) (node (lf 954848893111279762) (lf 102816351084699) (lf 6510321745) (lf 3211615)) (node (lf 4228112407) (lf 9371806279240076607646) (lf 15906480301) (lf 105563317338136)) (node (lf 6912663591) (lf 13758931085) (lf 8389501021) (lf 13893107776))) (node (node (lf 1433735) (lf 12953460909) (lf 53332555817045) (lf 3506485)) (node (lf 7895918115861830975622) (lf 8389140541) (lf 15504007331) (lf 3285391)) (node (lf 18143888220177) (lf 1614019) (lf 16040960209) (lf 13087506460)) (node (lf 32438613270563) (lf 12396644407632502292496) (lf 140204511707326) (lf 16912449603))))))
set_option maxRecDepth 524288 in
private def p1724043 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19dc346c71f0d1925de38d85e08e0b1c7c3824975850209e4042497383aa0ad24b8c20b05c925be2eb82e48cab047c30ac0010c2a19524b6c2db047911b623684690c01219e43382a287c70f841f1824292d7010c02282c092d30a54187896492cf0a544b2c5d7041e0b924b1c56f0bfd25861ea83e10b11027604e803492bf0e1c435495d8bae14dc2ff49598506101c2c4494d861625644a6495b860a0bdc3bc49598baa0d14185827b11a6049417182e7053624bc2ff48d78ae2161a32fc0730c621c4432f435f80f201dc1af46ff8aee17fa31bc6ff0c6d0ba62b888d712550b8e17485a705c5255e14488f092ab11b423782e692a7019c0a54951863e0dd24a7c309129b0d141ba494b9156021413b837492930a944a3c66903e5251633482a49287150c2864941881a108a49fc30b0eed24f602280470a5124ee144886486af0d5c1ac8084927310342204937878e12ba25ac4f70a4512ce25a83bd096524d62ca8593124524ce27b892a926313dc27c857c925f14ec10a44b985160bdc1534413882612e421e492d80ce064c0aa460f8e22183c00046c78e320e1c3638420925715c4291492989fe16b2493c6d10d59249641585b90f81248e15188690845248617f87ea8d7f031448e43b98d7e0ee248fc0cd123919e606684870cf121ae2ac850c8cf3043c4358678923b043c43682a292370a2c17882a292330a2415a491787fa0eca48ac4f309ea2112489c487084524462cb842292130a24473490781da03a442848ff85120a92459c2f710b1225636383b10e321aba33cc6790d8e21e615288678b3e108a334c8950cd11b262f086c908451c3e07885b90565194613e82770109192e387864a8c5718ac32846338c6601ca41cc86d021d1b362e481171046201440c88b30b46158443c46bd816204ca313c6270cd1096612c82168d77031c485462d8d760ee2314c86b0d8d045e2e48805103222cc2ad811689b7136c08446218312042208bc5c90b96173c3eb8805103222cc35e8116832b0c642f7411790ce17242e787d70516201440c88b30b960a8433b862d0d1a24243c788390c4202f40668773032a1fac2e48805103222cc2d1850507be045c2e488050b96206441c85cf0fae16ec0a68119059e0b1419087c08c4317244838831100a172c40c89090f1e20e42e787d70516219c15085ef06321fac33f86290d9a19e4310864911fe1094206882b08ae243e3b9890d83122412483c5c90b9e1f5c1458867120e0a82485c183120924262e485cf0fae0a2c43382a1019e19fc31486cd0b46241c41884890a0a0e1c21449078cfe18a436688ff08aa1094206882a90cf168c433490580aa043a481c3170bdd24060df82a491ff168c47ec3870a0923ee0668424832b0c640ca85ef07ca055235ec819100a0bbc17a82f30f1e1ea441c85670bdd18661dc86190d7923e6037824691ef076c19682b08c9f1bb432748498b4613e442485e691e70bcc47948f58622083c12248f385162192478c5b703be0ac2477c03b007a0ad2476c1df0a5a07d2458c8b10bd20f6c45948eb8996234a474c0cd05511b4638f86d091cf0c0c15048e588de04c234cc073067a18dc37f869891c7105421c48e18ade237e2a5858491bb15b427e852291b7152446cc4f90a09235e2d185fe91ab172444f48d3850609ec04246b7813e097c04246118c221adc1dc48d185160bc415046138e26184a458c5ef0bd6152c2ad88b0919f103421f48cd819a0a8c2cf84249197170c16646c98e361c3c36448c98b660cc415948c7918a0214092834f05cd231610388c4884f103c24084268d731ae41dc48c5869a0b9232dc6290cb5230e3d582f30f2123061a98355010922fe2648600917b18b434682ce9177082c17548b98b9e175441b48978682225a45bc3130bd522d62e485ea9167172c458c5cd079122be25583190bd522b617d82f10f2522ae1a4834b010922a64348424914f0bec17f87a6914b13dc28248a38ac6141a450c3dd07b6179a44fc5710bfd22762e485e6913717541764899868e17fa44bc34301092256313867c8cbb18ac32e46758e0619d2449c40d084919ee32086538e26194a338c7190ce119ce33d870f0ce522462b185e8911f210435047f18fe20052446c74310120212445c41701751f1e3e38735002922262e485fc910f214c332488589f61422441c16f02611a0e341871f0c8d220603983b90c661c4c35c487f8b5210b4284487d895617aa375c6ed0dd51a2e315868a8e3b1c7c38e487b82d602dc07e48798722141243bc4150b5921d60ef851890e71564140824701361632340c62b0d0121c62bf84ee90df042c436c67910d71c64324486990b619fa382c7050b41219e0df85068c77019c123461f80e6187c31d4865838e0a82431c5430bc121861c3842490bf1564283485d8c461c6a42dc6290d99216614582a290af091c12181ad04351c5e38c871690ab101c27746ef8e3e1bba429c71f0d05214600080730c261c4c31946178002185630b8614909f1064228484d85120a8a352c62b0d49212e38c86c69093124c25083c8908f01dc03c835a908b00041dc86150e1a1aea421c49d0bcd188e311867a90831c6433c483f861e0b6c121483d8336064404243c5878a005241dc5b901e2110241cc49b095a0f2225ec0f5097a0ca421f859f0565) (ReplayFast.packedGroup 6 0xad40fb81c904ea23d231dc5050a0e00cc1cc83bf080218ea517c5270a4609a40f44a2d8c52042a515c57107ba28a62258602944f0b341678531023e19641dc4a25818e0604482498f8b6e10341ce80f1131e0ad2511c6d70d110f7627b85270a4615ec0f480070356270c1ee850894431e8c18a8788912b0de41bd8377112a23ea197c63f0d950cb6197832d0c35287e43587928c7716342c2827b074109f613e863a943b10442124a1b862a1e1250cc257049e07ca4a8c26d12a123de14888f6902b0a440768814942f166c28d4a158ade17442fe4a1389f2142a508c29111e1283e2078420941b1d4c4018880941705f4076810c94130dec1bb8420940f23bc3974a0593ae279c4404a03883216b2500c2b113260aca4ffc1850c3526762cb85c50b8e0f3c1dc41a383f2068c0fb4815865e0aca404c8150026002400887068e33202438c47678b9a172c3b38009133927f62aa85e693f7172c2e687de93f3156c3ef49f7880213ba0bfc04f02fe043a4fac26d06e927ce14589aa93e30c7c2ff49ef85de0c5c47481c70f2527b60278185021d26763b385cb0b9a267230cc3cf0c3127ae1c183850b591a4e000869293d30f4421443cf88460f3c21246198c321b6c24844bf88c212fa4f3c37b06ee10924f2c17b02c20422230c40f08c2108a4f1c0cd1235184e20684110c2603e232fc65f031926ee358851688ff103c23f842293670c643c2471980121c62318c3df029918464dd86a081cf26ec333405f838e23a433e86750cfe26cc115822700be0174073411d8456089c03082010c2218ba073c0cd051607fc0fe82010c5a0ee430b861f082204740738630935b1e5416187908fbf1f7c4d649e191d2277e4368904932f00244cb49dd8c4e07e24edc4010b19276633f885b11f5275e01d803902152756474866903f1274e358867c93a3039408549cf815e010a4e6c18903021e224e5c7b50026002400886fa93931034310843f138f1b4432349c5818e122421149c389ee141a4e0c47f090a0ee2320c0550215136e078840d0cee19fc368864f10b6190426d8422937f15642c349bd836216b24ddc84111e52666004899893730c5c4dbc55d0bdd26d60278187021d02b620880e9015926ce13a805b045526c63ce855b134300244d049af8822108a4d6c0130022002437c499b8f96266a4d5c0cd054526a64958571134f168c2fe49a58c7e19324cdc99b134717ac2f785cb0b9a159c00449a18022004c34e499f866216cc148857d13260ac24cec01300221c0a4cdc5eb0bde172c2e685671333004c00887c6932f004c00886e48e33004c38c499383b6264a4cac70f0c820c7c25b8600930f0cb44c3499383ae23d24c8c38b0851263e34486d7088107060eb81c103e9263627b898b8a12141c1eec3dd073126262d982b0930f0a440ed81fd0562163c1664985861e019c11e49838fee20343a4885092cb101c2c6494d861e18ea498c61f0dcd24562bb84fd0a81241e105896f0025231e14e896500211cfe144873f0546226e4208684900b176423d480189f216b23fec29506a2226a3fcc29d05360f0a3fac28d051e185a3f8c3df08711f6e1f083dd08711ec62ec871f05cd1e66092834f05c51dfe14a83510baa0b9213bc30904ee09f43b1c897010a0494171472b88de1764395874385360baa39fc28905651cee14482b08e5717641e1871f053a0baa38fc12f07851c6600887088e270dfc21c47118ab2090a386c7df041e00243ef820b041e004437c470b861e231a320c5b90c8100563a580148e0f1d4438347038e4e1c0a37dc7310df51be639c86f88e131d0c3f846f38e8e1bca376c74d0dd91b9639586e48d731d5435c469d8e5a1a721e4c73f07910e060238380873f0fcc1cf405787e6015a1e4c73b0791004e00983c8801300241e4401180220f2200ac7f900291c1e40080148e071d8c00a46fb8f62005237cc7db00291bce3fa80148ddb1ff400a46e58efe005235cc80500291a763cc801487870f0c00a4381870200521c1c38300290eee1dd801486ff0dfc00a4385870a005230ec69d0c39196634e865880e71b9403940018dca0002330c6e50cc1198e38686628c871c3432146a78e261ae2312c7110c4919b6353866c8c731c6431c468f8e321a3a318c6ed0c611b5e37686d68d671bb435940218e060082358c7030de518fe38186b08c6b1c7c31a40ad8e3e02b22d0c7090b4118f638585a08c731c1c2d045358df614d231ac6f90a6902b631e80ac8c6318fc05640738c7201ca312c63100e5186e31a80728043189401040018c36000230ec61d00012326464894c91eb00ec48348c7852a231a25ec5b909790df61be891491630dfc4584849870a2122464c27f129d23162a988f48d6f0a54462457d852223220f2c03d03c915ae1f7856a89870fb426144bf87da12fa260c3ed09810e3e1bb838e87ff0fa41ff40f9807603e226ac3f7126110261fb86b687330dfc1cc40ff87e21022021c04301fd03f602180fc83d701140f541e9808a07a220ec38308390fd61fa84d489a70fd4269439f87020e7a1d0c3f70af9015e1c083a08083010402b492f84ca24ba43dc04310f5190620680f1087d18de31b807281ef03dc309c0010c2619024c0c28f051a072c30b497f81e21f3a4bec1df03e925ee26381768d231a9c3484979859e)) (q (ReplayFast.packedGroup 6 0x13dc3e287930606291c4d586050b2e188c3eb871b10c628a23e2c27f0ab21414283858d03a20f4c1cc46938e661eac14487330f56287c0ef852d147a1f3c22a87d108a61f344c787c301c61f543e287c9019a1a4c4d582a505de0c0c4ad81bf0f2609fc2ac887311f203fc2c64a878e660a243d54a3d8b6e03c41ce8a630882167c2cd82b5147a146a531c5b70db21b5434586b1056a167428d498f943e1ccc3d580e30faa1cd4303860b0fae1f4453187cd08aa1f3c1cf85b915161f4c0ef852d073a2a1c4c786d50b3a1ac428d483b881a20ea545c57105d224ac29484ff1513099c0f44a878b6e03c41ce8938943f1d7407187d5058e1f0c22e8a1e950b03140c0883990720aa2399c7330f9a0b0c3e18a6381c61f5422c8a1f8c161f424d4c6050fad1cce39982c50eb91cce39980e30faa0bfc16187c28e67038c3ea873505861f0c30586070fa21f5c39984550fa60e7c49947cb88aa1f42399c7cb019a038c3ea87330f8a1f2416187c30c16181c3e884550f9e10344a08893073a0f3c24085dd070e0e2c4d486770552298c0df8a1e935316d420686d1127210f407780eb09820df437087f50e091f2e36786810d8a1b4406680e30faa1cd416187c30c16181c15489ab0fa21f5c2ca859d0b3e0a3422a87cf073e1f2c25b843d073a24cc3e947cb88aa1f3c37787cb0e6a2a141ab8a8713521f4a543c08708aa1f3c37786d10e661f143e4839d12720e7429681cb0a2e146c12b8a38950b180c2b485710fa62a0e1ce852d0a2d2606154898105452a0602a82890b6e077c4768a730396070c47a452f8a5e15aa533c29703ce0b0252fc4fb0a12141c2b08398949713dc1df854f138618be52f850480c31894317806093b3103421e48ad887a166c28b44dd89fa16b2071ca670d9a1f5c07184dd0f8627643e888ad0eba062452584530f9a033448289e10c9206fc4668a7f870e29ee2aa850c949722b44ec845f14f615bc52589fc94fb1bbc28b4a7b93b217fc2fe817509a6125c4fe49e1819a278253cc50507a629de2c6858504be0e8253ac0c5121529be2c6858504be1352533c4dd0f86276430487d0915b1cd445687d308ae0b141cf855509ee270c4cdc527035628ba456c8ad08b61f32456c41f0aaa0b143d587cb14aa13743e1852d133613c42ce85050a0e22b401986770732214c45088f106561b3252fc0330731266e26e87c3058a1eac2db81df051222b433b88530dde23c428c831f065615a43eb86cd0bfd22b61778a6305461e4c067831b0ef1136e14480cd09b626aa071c4dd0f860bbc17e88ad0ef2038c2a9899a94a312dc2fe46ab8c3a1aaa4cdc7cb1336159c5284a5b855221b448540e38f9617bc2f4849b095a297a06fc0df000a038a4ccc5cb0bd11a4e14481df0b6e015453986770cfe19f4429864f0c4e23c44da88ed03ee070c0e5824d11e913764ec87d10f960b0c3d5828909ba1f4c163875d0d261f3c22987cd019a299c152867f0c9e295435d83190ef11a4e26e87d3058e1d7416187ab0f961cd421d85b901e21a4c3e6839f00aa29a405e8a6f018a1de418c8a5b0bd616942e685cb0fb62662534c28914e627be0ea8a4e8d270a244ec87d1019a136c53382a489bb0b0c3d5828914d227643e882c70eba077c02a84dd0f9e1a4c22987cc8d270b1c3ae805505861eac0ef89d90fa216dc1448a6906c2176c39987c5019a29cc07489ef0c9e1aec087877902f20c6434986770cfa214c31388f112a207da349c0cd13560a940e383078386072c349830693df1f2c33f89ef14a929ce15a8683021513762db839d01e20ad434386890c7e193c36b83b3021a13742214a71891229b2537c45b09561d74062877894db10342118a6b94d610f2534ca690a5a1f4a535c84b0da529a63e582c70eba29ac0628a6894d7299c16187ab05120b1c3ae89d90fa21f2c152867f0c9e242c534c77906322952533c1bf038e270c2b1879294a3126c4cc49d994a211643e689d906321de406782c705861d743d589ef0cfe193c22a87cf01e219024ecc55513b12996066873e94c7071c43288e90eba0a2416287aa8c530604211862902112986382867693b311643e68a5105de1f2c42485070a0a11540df83870f9e103453082c50eba27644744a6188ba0b2252fc5cb133129762e685ea94b717a42f785cb149510fe21f89c70211292e3e58497149529662e485ac94af060c0844a37873a28da52ac5550bd222c42d1850494a71b5c37a4a518f96294c2e685cb14a2266425085ee94a717ac2f4849314a31f2c2a785611331293e27b8526949b1b344fe4a4b894e2662524c7ab0b821efa523c289019a244c520c8690545247e0c4891e91530bdc3e1426984ce09a42ff401b84c2290200cc0c90032043c324884110960a9400f88fa8033006400d88a8948b290c3838971853625c2521c29d02520b9a520c1b304292336420884b119922a645482a4947f077c478851d147b1ac43434a3b852e0a641bf4a3981de03ac4284a378b6e14b451b859d0b3623c4511843c946f16dc0ef851b0dee1bd434586d711e2167c21e45798af217fa493c927076528d6296839d0b6a0ec41d9838707f214142c284f10ad2145a519c865038e19f431388ec946309fc515c31506e928a61618a2b06de235a0e4c9330ae228a20e0c0550a5a16dc0ef88ed0382) (q (ReplayFast.packedGroup 6 0x85c29f88790f76250c0a487b7028e0b1c3ad863b06ea0c7c00e87150f560bdc1e88a8c8e2b1cc43da889700ce052c41f846f07c2272a00ec7910606007231dc27f0c760c0c3c843d1863e05244a18147058e1d6c06685db0e621ed446488ab0f562924033828b1166052c33b81191179007606685db08fa04d439887b50f661cbc3d7879110de2b2447487c10cee19fc464868d0c9e216c3d58a49128210a4211828b09720b343dc83d1081e10442a281ff08aa0ee451387bb02fa007231dc0cd08fa1cc43da88d304fe0dbc4378ac911d21f0433f846d10b6272c4a083db07c21ee426885050af7168c300453f8292250c1df85db078e12bc39887b50af613e422a853f073e15b4291453f8a9218ea10bc943093e2b343dd82170c0a1cc43da87c1115610de2e88962842f250c566849f0f76126403b86050f8217442b785fd08a6134a0a4c9430e621ed43e7818f11a606740a487ba842303fc2c441498c0a1f041a48575152611b42e889611395051e39887b5028e052439582111192085c29c853f086e17a43df4437828e052410887b50e6223244618ace84231c543df87c115921efc39581490f220c0c21b87ab04222b144cc4acf886e1eaa564c6050f7621e624a84a3139509664258878842f085c12c826306e9250e38a87be886f21bc05e847d0972150c21b89430a1a141401781b103a5250e01883db073110de21b88d915991cae39589430f6e036c06a8437159a1bec28085490a151d0e2eb8742928705243c880bd08fa1c543df830310de0aa433f862310b61c6c21184290b2e0e1c4a185e0933313e42a485068e2b126c25687151332272a395c0bd029200bc3958ac915892b36254849913952b260d8800f005e0b1c07084370a092b1601781d28e5706fc3c8847d0e62150c1f087150f7e0c0c25c87ab0e5621762a489ca8e2b0f8456244b98b8212e20a4c149017a11f413f8ac90f562b342a1855d0f7e292438a823d037e0bdc25cc4b910ba178238ac55d0f7e150c0a381fb08fa0a2c17b85e10e2a28c4346831f05992b36564827f028e05241218247035a28c4131821b0a762aba564cac904fe051c0a487310f6a2324566824304161bec05a829d040e28c416e8aaf09aa16b2566c7c10aba0f842a687bf13961254565c6050f752b2613f8149005e15641234ac78bb225be09582e6841314e44b7413382661efc17b87aa82670bbc56381330aba230a099c2ef158e001439887b50bde2ab424d89cb118609fc0358243048e082401787cf029628c40b68132958f173c2f485cf0ab6152c4e5849b0bd52b1624d854b1395191631b864501f12b0e0e581c30c2d226629485230b4613fc44c813b03d12b062ab854910112afe09484a300de0542544c571131a072427b80071512149255ec31f064218042ea80e295770c3c1734ab98aea161a55bc55f0a9a202255ac12b02a52ace107854d0ada1502558c489019e1034491480582562012542c5a90a0929e636684970bcd18a606386289467155c53c461386f6184a056c0c1015904be005812e80bf0c0402f42358b7208d2349c289146500f601e8692947300ec51c4a3f8b6e28fa52fc00714bd291617e8a84941b0c3c52246138076184a483c81714191d8e185876285270a6c48340ad852602b2097c5d9025d2abe13f89be91530bfc454427d862a09f254cc55d1361298e2aa88a4922b174448a49a18f3a26824acc5d712b1015e023805690330c3c0aa814f00d604a435c40a9903200240544a57836607aa314c48f0c5119a633482a0934b26940864a17818a1e3a428c20f05d51ec62a985e88c3b03c452b4235856a298c34384410d62285a098c1df026108ce029804d10a104c62968a3c8153206400980110d710096032800500660094119822d046a0b9c05283e7028204c200ec055120a043400e80a90c3904be097829d001e00141e387b115320baa430c4f10b362184284439f808e0e7a556c319155712b42f74aa989aa1412553c30f0252054a1fec3fd07692a962c3858b07ae028407f4aa38baa0d442ff4a518ad22942550c777062a1e42495c92b0ae20e7c22585fc953f182c3b64a9d82ea134a529c43d14a6145a54dca17088105ae17b82f30f4d02de05b816a9533098c10a4a978c0a1faa54ac60510452a4e1a48a918aea17fa547c6050ee12a3630287c0910318dc32b8881023e171416748b18aaa22c42f485a30a1505ae0b58042950f0324025810e840718b4101861a94d313142e98600811b02341154a29891e250250fc0cf018a1da2501c30505fa1fa24cbc8410e2e0a842cc85e08f071e0c4cb49a994aa27f44c7c2ef08fa248a4bcc28b0b8225e447349598b9e1764404426784c6099c0de48eb8ba6280a30ac0130c2921be0e387908c2b004400483c9053e27aa2bdc5490ade2564455837511d6180a232c4650c2a048209dc57b069217fa09bc1370276118c090424f849e092c28c4863895a156c2f647cf8332063c04247cb8ae217f40ba85fe8f93285c21e4735824e11ea399c0f10512033443789aa8d27076c0eb885081c71ccc3e486930fa610ec39a87cb0f9a0e7c22c87d101c61f5454589a88f971ccc3d58a1f0f9203c42dc843b0d261f4c39a80cd073e015453447c98f9e1f2c3e78453143e263c3e187cf150e1a4c3e987330f56038c3ea87cd090e) (ReplayFast.packedGroup 6 0x22ee2ed82ef0b5e0bec17880e3117222ec3d485eb07be17a41a8877f08da14e44d048bb80f616bc2ed82f101c622e417e82ef0d6e24d41a8834f0eaa1e3c04280671176208c2f580cd0b5e1e3c2c9859508fa22f424d80c101521b3c4628681120122ee3c784ab117524d617880e3052a176c45c82ef12d625c42ed82ef05f60bf417880e311720b9445d8955117a245c49785ff0f51245e03d8967118e00244f548bd87ca12b43c748bb8bb622e42f54621819a188243cc595019a22f4408c593018116be2d788110b6216cc45d845310f122ee2d888ba918713f42eb8ab29177114c3f1486f883220122d7c07b102216c42d785930b2a21bc3f387e30fc211543f288bb0fd2298c52a838705de23ec43489aa917703342c98595090e244c49a86cf06061a043ca82a50ab206fc4e1486f8b6616c443782c3117522f643482a491771efc3dc8455159521be43c88a305860bbc18b831910de1ddc22a81ad0f7522de16187bc914701ec52a487985861ee233dc0ab023e19ec07c48118c0e2042436c1810d7d204630485b10f6a18242d885af1022209c22a882c9023298c30485930b2a0e1c408845508a6207406688fb0d9e1a0427b89ab054a0bec0df88a30f45204603d85b10b26165441284591036033447d86cf0d0226ac15282ef037e22c23dac82f0f3b115441446698b2a19a40fc47638aaa15643d340498b2a0124064810f10da0a923a1c8210f1a12a424c88088e5712ac24b84a70f051c5618685e887ef03c453243f3873a10f21f8c5d506b501ee03d83f107ee16121e8c1c705510f0614883d080f70f041f883f70aaa156456083f30f3a204403d87b503be071c18182890b160a8413680838cfa189c29681f280f7020c03d82c30e290fce1f983f709691c561f883f7050a162a113c273038e089a387c5cf116d1c0618984268c770a24150459188aa0e7a122c15f021105b613b816c841725d40b6c55f0485055e006830f000e055c105816d0489160e13b87108b030c3c006820b04ee05b4388454190da0422280c609105d0a4e2ce8591056105b6006800702ae0c3c037816d0525109e2e7887c86bb18144144245839e09142a8842684cf1eb411dc2890e1d05b6105800d000e055c187829b00de019c0098897118214043a185d702da1c2c1ae826704d608ec2a0453f8ace154c00944278aca004a20ac457073d0f962e483df8bd20f842f543d980a6245a1e8c33113110cee2f585e704f7158c18e4217877e24da0d6c0c514b5055e187812b0bb21fe445d4149862a0544033894a818303342114059818226ba014c34105c5007600e8029033a1cc43da87cf031e234c3dd87b500b229542c387bf0aea2a32093c50d0b1a0f4c07f40598f7601643df86050f8215d455241138c0a1efa034c58b07ae161a015c5d5152500a60158a31005200ac13f801d0e621ed444b806702a220fc095855f0a9a272a014c01d005609fc39887b5005205540a7806706ea05b4042826b155d00a63da802b003a26e43df87ab14920a2c17b80bd116601a4033873104fe0dd445587c100de00a430287bb08b20e64557855904d62aa2034c6770d1a054408c82cf00c70c7c518402b803a1cc43da879100560a0c031814f023201a43e088c906ea1eac18f81130f7e0be40e389788227007436685ea80d300ac00e806302aa01a40a782830be2044c3df821706ea272c095835e822717c4015801d00c6053c03b8acb10aa11d4038c45507e9018e03887bf024e1f0401580630226101c565412f839a1fd2089c283014a044c011804080c7049c01580710f7e0074031828306ea0d7c3e080770c0a1eec42a82c708b21154070812f07e9049e03887bf0f220c0c05e802b0506007439887b511920dd43d58a49063e0a2c45986770c461a3438d82cf02320544034809b0292272c09385430b19049e09385e0829315242b78588824f174c09385fb0b15049e23d84ef082a1eec24387b680e300742f78059842e156c52e89ca8057007401587bf0aaa17ba015c0590f561e4417c87b50e62049c45587c10b860dbc18f802b017a007414588b30cee1a34167811902a200a4038813387ca0f642c6412780560dd4099800f000e049c22c8148824f1e4401580590f560dd4099801d0f6a1cc44698007035a1efc52484fb10de049c0a8807107be0f942824149858e0382093c7bb017a0be4154867f10b619dc346828b0f6a1cc446981190286049c0b7897905a208040fe8a8d0f6a1cc4469815706c21ecc3d785f10c06052419d85810b06272c34a83cb07ce1a9c1c38391084e1eda0d6c5ef042e156c4e58071024e0542099c7b50e62234c015801d02661bec0e980b102a201c41ef83e50a1904ce0178031005214340a885490aae049c4e540598056007439887b5112e01641ba406d890e10a202cc8d304f604943b18151005201c41df83df07ca085427d81ad0a1500ae00e815500560f641f2806d07be053c02c81230df613ec28240598e621ed4469808506ea09ac2c4402b803a053c08c81550f221cc43da8071005601644698375063e225c3d5813307a21efc437897887a31ed44584059803a0554016802b029e0164092812702da04cc4e587ab0f220dd4136886f0516219433e86750456150c50942178a9617ba0a4c56f0c05051e0c3804f021901ce0398700803b)))) (q (q (ReplayFast.packedGroup 6 0x40416488ab873e0ba243cc361009216bc08082c910f217245268555094e125c454c4310a1a14140d885ab09f2227e00883c9001227aa44bc82d0b6a2092408c5b7102121f63de85b9104d21e62298829073e16d441982e985d215c415d85288f9f1f3c41448498f4216d43d248118b6a1ee23e7c5b510650cee2e4831b10f9055e14e8014809301942d7859502ae1ea40248831038e21943e7867d0676189c3e082c30fd609cc22a8591105616d402a883513de07c23e7c5af0d9a012441881570f5201942ca88650cfe216c22c8823102211f44fe40498b5e012441b833b0f820b0c08ec60b0fd501262d786cd02ae1ea440b880300ca164c2ca81c710ca19fc33e864f10b619d43e78823019a248c1e7847f138a26d423e878f0bd6179c18c83130a861fac07182730312012408e47cf80ca16bc0ab87a90b5e1f3c3f582c30f8216e441ec45310551f3e2ca85af10ca19fc3278101149a12ac50b890e82af16bc0ab82c30f820cec18b88c4867716bc2dc882b08aa16bc41b85b9105601942c98831148e114c41141578b5e1fac19d883d0b5e1b340ab8836867716bc3f5833b106e1f3c41ec83d106a16d4421c455105520f603285af0b26165422c8823135619fc42d84f711f6156447e47cf8b5e055e305883080f701ec0ab420b80f6082a29fc07b0a7d1dfe03d88b08c2b01ec30a471180f626a2385c07b0f9d002603d8008802301ec00846bd80f6268a35bc07b118d194603d865084ef01ec13b401380f6004a1abc07b06ad160e03d88c08b0301ec455453d80f623221f3c07b12e90f8e03d88d2877701ec424438180f61c2a1b8c07b112d021603d8084868701ec41e433b8b5e1fac032859511220c4418d878f018a0a8c33f864f10b60d0c41885af0ac60cec421847d1022208a1a1c0c50b5e0404487423d80aa2472106c5c90baa02720b6c83305fe1f9a0a4c2ef112104ee24d8553015101962d7810107020194164813b029205b417b830301c61e442ea83450b6e17fc2b887a482db16bc0a487bf0f4e16dc179883301c617541a2889e82931ea418188368277040403282c907020bbc0b680e305ee0bd435b878d0276168c22987c4827701ec3df85b71066040416485af106e1adc3a8813b0f9e0d0c1b7834b1156019c10683bd077e215c1f081550d7a0522106c06702760dc403d84ff039e08f40dc820d11d6004a1b8c06703d21c4410d853d0aee14921a1c5af106e1adc43c85ff0c0213341f3416d80f6040403282c905de16bc0b685d51172175c2ec8755060a02a43c7858100de0d0c1b8836f05ba225c1ca83ba868701ec2ea85af0bb2175c054806f0eaa0d0c1708582868701ec3aa877f05c505b603d810100ca0b241c082ef0b5e0d0c0b6834506e20dbc41b8755060a225c3c780670b020eec1ca82db02a2052c1f0802f04f90eee1dd8041025202941ea815082db0d0c080806505920e0417783e30bfe21e4182816d0eee16dc2b8878a82db040416485ff12e2290c0b680030e6216dc2b886ec82db01ec0b682070f9e23220b6c07b00de05b243cc07b0c0216543df87510d6e16dc45f84d1106620bc328813b06ea02143e780990f1a0314485864910820a940df8565048d0f8e03d82ef0686040403282c9070216bc41b8755060a1e3c1f1877f840e1f3c51843e380f601bc3aa816c872b01bc11e83e3005e05521a1c07b02020194164838105de16bc1ca834506860d041b8836f106e1d543e08305010a16dc2dc878f00ce20d4415877f015204ac20c815108fa12644118879037e13dc4c282d90b591dfe10784038aa2090a1cac2ef12e20e54300840308ea133423684cf05c60b9c103829d0d6e0c143bf814900061cc42dc86f2829301ec3e781488eff1ddc2dc87868d6f1efc2dc8828880701ec2ff82ef12e2231c1f383050d6e100c0018731079216dc2bb86ec8d6f1ddc3c185b70aee1e2a201c07b118e18044b88403001201ac107895d04ee090a201c07b0df616dc2dc86ed0de604ec26887cf0ca2253a1f3c7bf101216dc2bb8832872b01ec17789710b5e20dc3aa87c1060a16dc3c7883514861ae40358395015204ac17182e7040e16ac3e7814b005e00c4284439589fa2aca032c381058602740328145914e1fa41818794813b038c45482f10fd1019603d8381058614e42d7842705de0a542ea83510efe055c4b582e714861c2c095812513d6019448b8395028a0f6c1f083d5004a02744a6439580f60bbc1c082c30a72055c2d78295084e0d444b585d505ce04ac48b8a4313d61c2c03281250d6e164c2ca860112020e543f487e1019a157c20182a50cfe216c48983e70fc9100e03d81bf12ea25321cac2ff156e0e521f3c83d0806055401883e69203114c22c84d2872b07441ca850c8a73280c3c682ff0ef5109e4908836870301ec17785af0a721b342f583df0bd224041c080e305e60bd43ba849b0a9e18521c0c90105de16bc080853905921b342f483df0bd6109c1a2807b12ba11b40098380884f16bc36682ef0bd611f43d481c706021e3c21388791045240617785af118b1b344484381802200241e4838500f611b44e580090b6e1bb41c08a2e917701ec4aa801100120f244f545398b5e0b0c45d82ef0fd617241f285eb0bd223143ef85530a721e543bf82f301c52316236849b06a222f63bd82f501c5) (ReplayFast.packedGroup 6 0x17a424d85ae935f030c4d749b7863626da52ec4f70ec6141c28281d1039e0dfa52dc5eb07be17a424d854b0e31295e1cf8006942f0a7409488510021243e20889228e8b077c1e0432b88b60caa2f9c497121d0cae2f982c5142e1eec3f28789065610543dd881d05fa033c3a2884c942f17cc16286090ef6115c20a87e30976285a511c38709e2141250bc7e1142e0e7452b463b819e21322f9c45b058a17cc3dd87e506561054303882f14261e8c17d81c70c761d1633b885312ae001c41645f3858a115c20a86090f5a1f843f18a2314ae077c1ce852d0e8a1b5435885f30a39288e3f087ad1446295e00387e694470e744ab8a230e89001e27b8a2f0a4e001c0d5898c94ab158c2c942af85620acc079803c806b01ac0aa814b006a11bc1574a498d5e0ec2261c923081e130a0fdc009073106f60fd81bc88ef11dc20e4a2785f60f4242cc7c3117a216250bc0cf14e1035e06b80d300291c4e1c1871294270c6c448855d0b9617342f784ad10d9280e2ac83e7048d164e2e7859290cf2104425886684c3098452b49f9895a02a2113c2fb044d254e005812912a602124f7c489019e25023a2c4bb13b100fe01d803f12721d124f3c3db1353298c2aa83990066270a4d1c607105d263e30287e893130c3c071497990d20aa227fc2fd0551079e27f81e690fb21f43004975894e227e0048013113d259e2e885d3002522ae26886028dff174437f487d89a2021228ac5d514850abe1ed84ae80930abc024851508ae21f2024c0490a2a0b0c455466987f20ed228ac967009213dc16182c70cd2114c28a49678092259a2d8c8370b6220a24b3c2c7058625524b1c5d3099a17f2455c75b0b6e1dba44fc0110e0519a63ad85b90ed5164e18885e8855f227c15785928b2b1e8c2a9886c8b27164c22b82c88b2720441cf8a8a8a5717242ff40a38b0a028c2c341e783ce149a157c2af08aa01244558974855f227c02482af12ce258c4bc82c50be2012429584530ed22934334847d143e1d5c24d84ad0aaa01242c9859511460c6c3ac88650cfe216c21083870a0a143427c84fb109d25e60248975858a1dac2da876e855f01241578967858a1d7a157c89f055e258e16280490ee2012454f42af89ee172415748ab9156227a492c60b0ee1227e44f892492c31fac2d987ac924b01244aa8457124a16cc2d887b892ab1dcc2d9875a913f227c02482c50ee616c422a876a9297182c41b413b85fa0bec2f583df0bd21e3c09d87a8913f012416287730ebe18243b6452b85de0bf417d82f10eae1d643ae807b0b9e0a542f583df0bd2126c2a9889e89fb15dc27e852a917b22f417e82f10ef1250e41082f70f9924f63f082ff10411f1e17887c6926f126c25689ca926b0b3c495c15d0cf524862a7850a90031744400491783061dea487c4a710d923f6095886c91a70d4414a82c09193107c3958742918f053c0a981670132068245cc2f50f191c8e250872290f3002400880130de521b6008800900260052427c00903a521261cb839107920044009837e8f9f004400980090dd91ed625387238ac22272388c4fb0b5915961c885650a1919a62c985950b921554526898f0bd119861fc83b28c1b175414a85ac8b5f152c4fc458f86ae18042ff84d10aea0212157c571127a24aa0d8c5eb0aa6126c38c410d82be04320c6c4cd109d01963058820809304040d882c906c221e402480650b2616540c688c911720334491845508fa0abc47e848707bb20b42db87ba855f172433484cd11a5063608081b105920d8443c804900ca16bc2c9859509ee163c06689ab124619fc33e864f10b6189c47d83870a1206fc3888487091e0f742c887bb00aa27840858159055e07c404a818d0c1a1984391471189ee164c2c7859500ca26ac33f885b11f60e1c28481bf019a248c23e810103620b2443c804907ba0e7c225843b0cd21ed427189e08cd317242f5836d0c01163e27b810103620b2443c80490f6e16e440d85158ae207245448525069208ae0d581e88363243c161887900ca16bc2c9859503621f8445c80cd1356248c22a867f08fa1f9442d8a4d12261fa20d8c04900ca164c2ca886d019a26ac49186770cfe19f4346864f10b6189c33a89d713da279c47d83cf070e1c44243848f09021f3c22a8055120a0e2c085817b0b1e08ac13682731092156443581d10a0a16344b281b10b460fe427485150c021bb400583568b1f06fc0e3886b109108ae07280550b1e165433481f10a5a0754407882701d608ac28285ab05820c7c1a880e311020944166422b8a86156442482270456094403047cf905a14b402a89210f46156443581bf0cd2145413683f90b191c462ca806510da26ac33f864f0b260334491847d009216bc3e7843b121a1c443da47cf949a1f3a436c8790092019440f891708aa207402a852d10da248430588c68a2b14b42ca82a10cfe19f43598627076614540fa4921838e09cc3344917903e16d440d47118b921c42487c4f700920ba42b8839f0a4a0aec0e449018ae2149247ec8330b6e1efa469c89d0bd6153c2b0830d0c2923263db85b7103d231e410879f0f0a1724462c31b112121b62ca886c90f321e40248453117223061cf8932917322c443ec2c31023204443e48b18fc616d43f348978fca0b0c3dd487988b2114c43c80491162182c44b48b186c2)) (q (ReplayFast.packedGroup 6 0x1e8c45f87a08c8b191447449b78b9a004245ec4a5136d21462eb8850847308e413c88bc93b7276c317c62f0a0d29861458a6111652b262e6849313f907360e682a8838b185c3fa81c511cd283e2408a0e89ff033c27f4a398016000c38149ff85620acc0f181e111e923663d2807b02461bb243dc0511471140628084530a020d8422a804910f51406280839f0be20d8402489ff10f62b1430488d8958b298c46e8431109217344fe48d98aaa2b142f385f308622362562c5a30b961734487886c93ff17c422c89fe9583071c41c487b8be202aa360c7870eee04c43c54625818a20e2303c9ff0155151e448877488f7114443d847a8773151c2a283b88b63189436083fe8a03181c28086070b62116441045b18be20d3422a85b0957f155c2824ab3909221de2ec887690ff13dc291899b145e141c284887f05362aca55bc8250f7604c44164ab38a6e16b4557c5d910912aae02480aa954f182c3dd4aa581b60552538c55f0b19290606a80db002900ce019837e80a70134029498588ba11de024811c8837106c254849902450b6e09482db01c200bc4c240b9817211da4f5c009002627aa1c6c38d08511f2606782fd109900e618983110ee900961de8024802f00e400b402580ee009236ec2fb0db902262da87c8802f022400b4953861e254a40cc07b10311cfe024873e90df0c3c43744bd851e12f226cc00309b11c063808a4087ef16e41fb44b985ee12e2532c04914c9186e187861a81f70a6407d432b86360caa1f9c5b507e5048e18781228e77012439d45f3893a17ca38ac5cf0e2929762ae8ab69493155456040c381860a3c1514a3382320b9a50bc361013901862cb8060940725643c34619851226aa1a6c619069a17c420f89ff9146155422a83bb073e141c282803307320efc2008a330b1a295c11b81e703a5277622a8a5692b31294387434d8c32181c3ce843b12b21dc420f834d0f7e295c0988832869b015430c879d08760e7c0668751069a13dc29185270ae615b40ea82b9057625bc522878d13ba23441a188e901c60bbc17d88a70cb22afc52e49dd8cfe19f442d8627112607c41c382730ec622924b7c1bf038e217c3d3434d8ea218642f88361106625bc17782fb114e14e404e8763129a01ec0e8834d0e0d25be30c879d073a14b402a896f037e071c3d3886b070e263e4668a4892df015447489e10cfa0da44ee49658cee19fc37786b31469256622e8618921f0efc51946b781c606fc4a6434d8d6e0d341a783e712ca021235bc29512d22b1c53b84010d6d231e0bd89fe917b0d0c0a8486f8252186c0a746bb8bb2290a33dc05503ed19664ac896f1011191600f87f48c83166c28c461b892a128c091ca170bae004207dc0fb024602ea233c4a10bcd0fce20683f28243119c20881208c3317c420f83610155106e09488c7154e02ec03785a50836285a016c5590a1a23e4123802d0731138e01d864489b30744501426584ca215a19ac939138e042a030c6191221005e00b8060866709941d04325893621ba055c3250fca02ac4c742af8bb204ac3fc82e68157047419287e50fc21d7c06682af015505762e5815c81570c94055811d0fca1f843af80cd0e6e1f7432c877b09b21f0c145833106660cd4152867f0c9e216c4da861b0c8616bc32084e312091906066890f128203e43204659819a122412c85338c92242a26cc5cf064a0c4c538870e8157047419287e50ebe1f8406680ab055f16bc26c847d09121dec38787c313e619fc32782ae89b316bc06688670c920abe0e3879511460c6c485877a82bb12b424d87de81570c943f0811d0ebe1f9406687d90fba16bc47486770cfe1a3438e864f10b611fc157847d09c6122426c81090ef61c3c3e185c30516232c16785f50a6605740558658855f04743af85af0fca23a433f885b019a10a44a0838b0846165c2cf847f0c9e19dc34688530fb21f744da86bb13c201543bd817d02162804157867b059e1f0a2d7c2ef154a173c2e685cb117a16bc55587de954b0bbc2f588910bd21e5455285ae9347194c3194325864a18244d1494d8ab2141c2d183810502253252dc5a307010c961928609103929062e7831314b50c9608e86090eda228c1928a13062227343e8876d143b278c33f864f13cf033448243258eda0bbc3d18325139a223e0e389e090c727f44f38a628dbb09cc0e3836b111e0aa2192c2ef0eda033409a83130fa2278c2e18325051619dc33f86230d1a193c42d86a311960b3c0fe85db0e92203413989ed06d605ec30f86370dba195c2488463084512462078411023d118e1e78463092104be4d5812f11d117b6256849b113d0dde43185eb0bd2126c1bb437b89f2141a1bbc54b113d0cae25685670bd90966420825883170a3c487413b86f60ddc3f788fb0ec10476195813b106e0474418413b88b60cac16288310276062a25ec0c3148228720c5c7eb0f820a24411845710562ac43c7818b06421f5c157c3131145062e3e08289104620ac558878f022e205c401818b118a1ea20c5c40d051209cc55486770c46214c36886a3097a0dac271818b12460344157413b8656208c08b87eb05de04ea029c0530079248627c89208cb3047c32c89c0921f030c4874a1d81862872554c2fb10c91f26296839d0f912a9624d83010ef52a7e0e886f8951b0c4c2e785eb14e3) (q (ReplayFast.packedGroup 6 0xc4c23e87d7019a02de145892281270604063813880bf021c2808001106e155402f81890a020c7c0438001106e045c56a80b7019a0aac2f485e708fa219c3248621021e091404987d7062628943c74093831603e432186e110ce1ba4191828b0986024a02fc501010e20ac22a8830809f033428080871006205c3a981c700be089c4748a4504a619fc027864f084902de17782fb05e217ac1ef85e90f521f5c4b88553052a22ea043c31f0a02107c0808049019a021c08b8601096e048421d840d016e062409b8043036d04de0908501063e021c08b8601096e012406680b7139203c40c4840d0a560c941778137074a038a192c5eb08da257a09bc1210a020c7c04381170c0212dc02480cd016e2724078852b026e14dc097877715620a1c4b585e5149904de28081170c0212dc02480cd0312179c23e886714da1924374810f074e1392097c9370e1d02de1b3812e808718042958295026e25ac05b817306221ff4021800f125d04be20f81210a020c7c04381170c0212dc20680cd009210ec21f80e5025e04dc0dbc0e305e20e9209bc6010a560a54469896b036e0c44134892f0a422b62097c121019a10340248501063e021c08b8601096e10fc07887bb14d204bc39189ca825f12dc29586ff0a6e1ef428f85e680b7033419e86990d2e1a5402d812f0ca619fc32d813682430d9c09083248127062c27283e90126138a1e5c21d13ce0c72192ca1d01c5048609080870a02045c066831f083e0a544b582ef06260f2c19288250f0e122443386490c42039446a8268864b0c7c0438121064a140408b860109a2133414a896b06220c4c177852b019a23542ba856f0792156c2f3847d10ce192431080e511a614ec0f587fd001e2392192c501063e021c08b8121064a0a544b5831105de223c565412186c6021c280831f022e033409080e30642278c3dc867f117e193c48689ea8243021c280831f022e180429580cd064a04843dc88bf099a1eec4af83130eee1224194c8670a650c960c0818906522734412832506260f942f4895d10d90ca645f8a0282430ca419380870a02045c18f83cb02410ea64508561114904860668289123a012430c867710a623bc33f86eb10b6196c165831f0c0212dc295856f0752202c412851906261e1c24489c50d3613943ea81208a330f942f5846d10f10ea618f852b0ade235430c867f0c9e033408482ad01d20a2448e80490cee214c47786eb10b6196c37782cb096e15a426686730626146423f83a90912271434d84e502420fa43eac09313450ea602487830f020ea43c54519819a0a2448e882d00a21462339c5550bd10f2e29588bf0ade2752043c0010796021c33943cb86c60d9c1e580cd050e277c4d543cb86c60c7c00080cd083e0f2c3df87d5081a0d9c21d80490c0217fc25b8571087e039413447d580020f2c3df831f10521f540c486010bfe15c42ba844d058227840f584fb12dd2026173812505ca081c0428ac714ba0f9c202802511f10f2e30c867f0c9e0c7c00089950faa188415680e90512247c0c4882910b619dc37788130e9e0334024847f157a17fc26685690ade15c4404883307532a1c1e5837d0751265630c86770da2214c144899493d71f4419087ba93cf156c256889c8a3f11f428f42698c0209a4160496b8bfe17ac23683df0bd214dc1e4c3c912d5257e1ef895e84d309a40f581b7801e06dc2d6847108392756534872310f1271e207842292d700444f5495f8bd214dc4e547d5905222fc4174325899a0c9234dc489027119ce2e485d50fa90006280800106c2176c2138367003f033448289e10c9206fc0e388cd12be1ea2000c0010ce6175430580cd0fa2007c48d467380020c7c33980490c161a6c4f186770da218042ff84b70ae227641ce882c8d37000430587d115aa03340248673081a10ec18f86010bfe12dc2b88367087e039446982610ffa11d60b7847509a519ce17f80010c160c7c56a88250e96163c2ff856f0c021334436824915960d9c4474425848a1a62124c405050229c2113c1c7044e19cc474400180021754071808793c6007e33f864f06ce279a000cad5063e0d9c17f80cd0092107c45f86010bfe12dc4ea840d087e039400082490646038c469857104c207ac3fe81b715ad000618f8ad505fe275430084b7009203341b3840d087e03ac080841f003e057c0b188bf055614040438acf0db21b4c340884b11d226ac4f180010849021e18f8ad505fe275430084b7009203341b3840d087e03940af81630996140404383a593c60a2c33b867f123a1b4442d89d9074a1092043c2ab063e038c34c829511a6021c4b5826901090de61f68ace803f01241bc8a6b02750006146833d003e000434d4163887600fc4e389d682bf058c0af4ad98ffa2b5e05c860c848b056c12249d5917e17fc2b78a6910f210042b888270c02132c26b80550a5a155c2c6826d13aa06fc0e38507159616ac4b583e68a3f0e7453645198c3219fc32786770dde0a240668049123a042415680e90752166c27a801913050ea628f83a90a31057e0ad815f087d1506066861901e2150256ac36102020b22569c6d50c7e1ac42ab8a3495a30d0c2518854959f0fac4ec880a80e3100403884ee910711d44414acd925e17fa29dc53b0035233e0728601096e233a1c6c0cb071902b608c80ac9597) (ReplayFast.packedGroup 6 0xa2430c83f70cee1e1c429873b03aa00b402887890f16012c48f415f8a02006408b800106c2069c0f284ad0936057c0f0856f142a2a742ff415f86c2140408b81a7093612b40ff86150ade152c50a85ff09a2057a0ffc3130ce5079600c81e38a0229320f0c9cb07ee21e20d3c4a5113a25644f3854b034e18540c884c514d20d6c2ba888883930a2414587aa834f129444e895913ce152c30a84c510e222220afc84706b60974108410f8832133423d41058afe0d0c277402d8f0e132450a872315921e0a00cc0190f1a00b4417810f0f7e062406680010dba1e9c3a8805513c2041448f410f905e01243ff88130002136c14486191052247c33b88530e760754028804b106500b60168ad4810f19dc33f86d10d66216c043402d819a01243a780010f3a11542c882e9106600b4139815f0db900b602a87510f4e1d8c4b288e913c61ada00cc019005a182c3c4841f021e068e080845f026f072415d8050821f182c416860b0e922034066804905560154296813702f606141b481a90c92199c08781a7021607dc0fc81a30a260d440e580e30c2606de2e08a608353210446688e9070e06fc0e3886b0f45069e3248667021607dc0fc80e503aa06fc0e382c10f4616ac42f413780aa1d2c06680010dba278448e87a3020b06fc145894d01c503062678600805b00b400c405f873a10340bc86d30d5e0fcc22084b7020a1984277402d8556107c2c8845505d20124016805f0d3e1a8436888411356278c14380e30baa0d44467826880bf164422a82e900920334155802d02c6103402f813706d2057c3c580c1108223344748387034b06fc0e3886b0f4903062c882e908aa0124066816306d2057c407818502f605e402a840d0556000436986490cce042c07280eb034a03041a880e313c60a2c2e08a610cee19fc491868d10b6120424682cd11f606a4101838b0c2d03062c882e9101e015402480cd02c6103422a8a69034e19dc33f885b11f603041e7838b0902177c2ee81b7096e10f41d181a303ee07e4422825704a206fc4308634836f005c50a87ce834f107c4d589e3050e038c2ea8268834b0da40668049118e198c4c08ac30cfe1a040f8885b03ca030414681a70bba18f20afc18500aa14b41ce812107d2249c1bc413780aa0334024800106d6278448286dd123a09c40d281cb0c8e192432785990b3a0a2c14786170da2212c43380e30cde0de41e784810bbe17541a882050c5a17fc2b48534805b033441387870a5a015409c86a10c9200b44f6817b06d204da09cc841119a23a41c381bf038e21ac3d04137901603343248667021607e40fb81bf038e07743d084e310d60e1c25e402d80aa0334000841f06d6278448e86dd04da06fc14587a1131200b2090c39d0a5a015426b850102f6043c425810303ba07dc332866b0da21acc04341038b6a0e74206805b0c3e1ab437386d107e61104260810308c1043e29686670d5e07dc0ee805a80bf1fec29680551129016e1d883b3071216c200cc01900760004553861907ee19dc02d88530e760754028c5710a52149422589a680771644545401980020064553860b07ba20b43fb880d0e9203341448a650c3203b407486770cfe214c359885b00961cec48e81e103c606144c1838b00bd0066000850109ae1154408805102f6061401d87af0e5e1ecc3bb87bd0f720334206839d003219dc33f86d110b60fcc49c8893079e118426080eb07160df437086df0fea1a9c2df870480331cc447489ab13c606fc14380e30baa006425b84c513b21b4c4668387133214342ab83c88077135c066828914ca18641fb803b020a19dc33f880b0fe6209c42986b310b627fc39d838b03c6017e214848d0b620ed428883ae80a3115440884d70002140409087af0e5e1ddc3de87b9019a01441b5869f0d421a8c36888411096233432583f31356118432289e50dc21302028c0cd0f661cbc26b850100be19dc33f80510da2193c4f283f280bf1cc44d589e3050e038c00c805500bd01461ce840d019a19dc33f86d10dde193c42d83f312722a1c0878893079e1184075805107560df4260824f126100662ea80188243033414486190a8219dc33f880b0fe6209c429864f150e043c02889fe81f30fdc3de404b80a2012c4ff408782f210342da839d07e611041d984b702060fe44a0847d09dd017e2c88a8b0f7a0e7421d8811096e13144ec86d515a618fc35889cb0a9228d200cc5fd0c0215d42c183430031016e3058824809f26941d840198032125442a40198bfa15bc1e48017894627da000c363002e04d42808001010e20dc1b0801901f2013c165827a809f03e4280808700be005c063840d0092057c00c8543000220dc3eb83110f520d9402f81810a8214040438803102e1d4c113804f04a6120c0c5805a81f3021c2808017018e017c2068001106e045c18f85eb08fa030449186cf050e0a2c32e87d71466024a00cc017018e140402f840d0002021c41b81170bce11f406089230d9e0a2c34087d711d2164c0e387a8802f021c280878f01f2150c02f840d000220dc4018817063e0124066815f02420c4c18d87d70f520c8c4f1828b0cfe19f4327885b0cea0f3c1b38365123a00640848017045207fc43d4121822e17ac1ef847d0936248c0548287051608243eb40f980be10342808001010e20dc08b85e90bce))))) (q (q (q (ReplayFast.packedGroup 6 0x4c422e875e8167107c02f80bd0e720b1407080df001e02c406c80b3131a13dc0e9855913b618bc2518092816702c405782c50ebe107c22a87e3017a1ce43f3808705de16bc0a2809d0ab2186c059894d0412024c53b89db080e296a06cc4550fc60124206841f038e1e5445e87e9037e1ce44c584f1129a06dc3e140878a5a0154154808713c1017e05e802f006203643f2825313321434284886b08aa155c27b87950fc600243f388b108ba11643af87e10a5a015406f8145038e20e424a82a91082017a129c031005e29ea06cc02f0062036453d87e881b712dc4ec40d9806200bc05e85db04a61f8406d80d90ef614e43af818303fb21ac3ca81c703f9095e311859712ed094e26b841f04a202f41298795090e00c401781c71332143428485430aae168c2d481150972002406f82c90f8604ac0bb4253806200bc435425195561faa122c4fb10bd08e639c87df0e1a175c2a6824305020e020e2c1c505d5061614a818509ee237455942378bae2aba114c9610239089e098881a843f17541a8860d0c0217fc27d84b70aea110c0f580e511a508660e3828903be251c4734213858611644ee41bd85221a4434582b1059a07540de4211892e25d20ddc20f04ee090a014c30f0e16081c0144177852a1ff41a8860d05ce06ec187817684131ff413088d2840b0a541644203863e0d444ab87ac83ff012436685c9015507f602a883883df1bdc35a8555146a2b143f341af8d020aa40d7845313fa02dc1cf85a313f62b14487415d8f860574479879482bb158c3e180cd13e6216417788c502ba17ba0f2c41f0092181c3f541e38a02208c0008772835f033406287e109561dea0d4c2d304c6084a0bdc45b03520bbc0bd87e9035e078c2e585cd1092298a0f1c1af0b4617242e585cd121e1f7a0d7c5550866179a0d4c8a303521fa422d817b8ebe05ec22c87e482f702f40df82a90cfe193c017890b0ef6035437c84fb035e18143f58435085e14142ab817a83c317bc2f585cd0a7d07162d184f90432085413182e68363114c1cf40b3816202cc42841a9805e14e40a280d5039e1be20d3c5cf0bd5061627b88a50a92155c43b87de83030c84508417b92ce26f20adc5d109b904360ad810c80e70fbc039856a82ef175456687fc82c70c6c19581b10bd1057e2168a8482931b6437b88ac82730c3c14e841a8243126455a41098aa20dea081c46d156903e64248abe81df1ed42e485f10aaa02dc53c88a881d72074063c453104901863fa8060816f17244fe40998c161efa030c2a3017e071200cc21f05990006280801900020bec3d48361084e045c0a4405b899e1cd201dc1530132053a00fc54b153100662808019022e000417782fd05f6151c00082ef07ca140408b800105de17ac24d82fb0bd215742a589a0803300041778a17114e0bf42ea80190ea21e3456a829506a225a450688090cb1006617f8000802f02842c640018a02006400b883103120004066860b0dba20dc3d485550b2601543eb828b123d005e00c850100761154415841f06c2164400f817903021e3c02d883509ee237429185270ae60ae415d82bf00c216b405b8077018e215400b84950151031e23983f4816f164427b85230ae623743aa8085016e005c0bb8479015102de2c884f70a4615cc3aa808511ba131c273816f0152155c4e189db050a024e11b823880c31d5403080850126215400b846b0151024e23883f480c302e40bb897b09ce02a420e8557016a18c4282405b830a05ec02a84d70a02205c3a9852d073a0484138805b065e040a01dc501003200043e08619051219dc31188530d461cec01d88310312247c0f7836a8077006428080010f820fdc421402d810a160c5484019805a006401d8489018e0ca201dca2503521922016c02d0076012e2c882e88077012c20f80610aaa1c8c01d4061803206040008a2500aa191c324864d0c961bbc425863f0d460dac139805110661d8c51a4051818e28a2025c01908aa289409c8648805b14040168117083e01442aa803b877618ba016c019000200ec22a802d0f7e0fdc3ce402d9022031c0c08001091e012c2068163005a03e44a086290f5e1b3c07780eb016e248c1ce862b0cba0a345368a8708ca024a025c8110f72202c3f98827051224744338685009501462ad8466805b1034078862880330064016806100a21e244e680010556033428081170dba1dd4448855d0072179c3bc847d13c60a2c43389230cee19242cb840f081a1a3449a86208123126c2ca40518032140408b802d02be01842ed80e302122314080841f13c619fc42d813b0cee1b440248379007e188c351864f0d1a0a2c066800100a20624310891f08fe0dac04881a7081a03ac07783cf04e222020d3c6dd0f410146080841f13c619fc42d813b0c9e19dc34680cd00021e8c4f686dd02f60142084c9e30cfe216c32786770d1a0a2c15580cd0bb6000420f81010876078c4eb813b08fa248c488840f059e24ac3108109101a284c3d1817b030a01420afc31306a20a544b54061805a03342808019022e107c080806102be11f422a87870086103405b877882bf140408b841f06c204042f5889d08aa09ec021c351008501461458051059a0b3c0fe86370cae1b6c24884631245018600c84a503c501462e285c700c100b602480190002057c3be87810eee) (ReplayFast.packedGroup 6 0x222055c3171121027e2b48a7c812b072415040718ba215e202fc73905fe1d42025c95b117100ee0e381f2805b0e7411a401b807601c401687e700361f8422d845908a61d7c16487e50fc60e7c09082e9152e1fa200dc02d0fce13dc00d87c3051601c401d87370fba027c15082c50cfe19f4420875f0c9e216c3138103019a1f942c884550096149c3f181e500aa27840ea894111261fa4085815903e2123c1c38095114a197c2ac826f0f29006e038803b00361dec02f87e9013e0b143af80c5055219fc327885b12161f9422a87e308b201443f04071841200b427b87e680bf173c4fe85cf005a1f9c531843110c5006e00d8a8d0fd1006e39c809f052a006c01687e7014e02ac1cf88dd0fbe176427b81850b5a148c128862f08d611c42b981048037027c01687e7014e02ac1cf84b5005a1f9c2b9809f014e02ac39c80710fd60ef402f801b010a0fd456881ee8157114c22a825080371ce405580a7077e0a541a7812505da03ec00d82150582079c224839e815709241c040a78ae22a8a04fc2c9028a2612038c5d5014e0b1439c805f0baa02ac05985a5077a00b43f3814f05aa0b5c07d809f00e203640a640fb8156020403b828501f604cc0a640fb81f602ac0c8816704a2299c21c83930df1053e162873900be175405580b30b4e0efc0a9834f024a1e640a7801b02ce0b020a9c0ab0b4a0ef402f809f00e2055406cc7f104a1027e01687e70b4a017c39c80d9013e10140cd858d0fb6094206cc5a3010a06842b985910a4502ce187806f02a500ee02f873905de16bc06c80b30a7205ec01687e71186080c01d87df00de09241c085d50156054e0a982e1024a082a055c4a30952094201dc0490e721764095838102ee00ec3f58499092a02aa101c7390b4a0e0412487df025611ac01d417b859205ec1148145882a00b40a241ef8c0a1f920d7c0c50c39068e225839e828b2a2c3f3410389ae00b43f38103028a00b43f386d302061eb420f857115160e6c41d87e3089617f401687e70ae2168c2e885d312021f7c034825b04562a22081c4d7083e068c128409d81962642049c84b081e283c5118638810f14b433d402d8e72021c0df81c70f2a08242d185ab01260bbc2d7809d0a7221cc0168381014f26141644093810e08242d181bf038e1e5443583870ab21ce404987e308aa114c22b87e104a21d7c164852d0b1e015446682810d5e19a42c64093810e06fc0e3879510d60e1c049820909e21564024852d073a029c3f0845b0aca1d7c02a83b10d5a1bbc28b85690b0e161414080fe814f0e742968087037e071c3ca886b070e024c3f2843b041216ac2d184f10092017c39c87370fba1f6420f84bd08be094456182c50f5a077c144851b15621bdc37a877b0d161acc462815d11e20f6419687c28127117422c875f0fc214b41ce8055131d021e29680930206029c22e84590ebe1f840668086814f14b404981030e6e1f9405389850be205bc16287ac82df0e74296804903be0a2411a82a101ea19dc33f867d0dde1acc313851b0a3a0f6450c813989e601ca053c7e50a5a024c081843b0ebe117c287852d0126040c09887ad083e01541ce804900ae017c39b87d902421fa409c87c3014e06bc33b862312ca05bc368871b0a8610ac2f0821f0b7a1faa0d7c055073a14b415082a90b3a167c146828f01921fd430786fd0d5206bc1d983b107f60e3a0d7c0490d5a1abc36886ef132e10f428d85170976077429740a780aa04e43e1841f073a14b402487370fb211f4245816f05420aa42cf828d051e032430786a9071e0ec435688530da210f425b84bb014e1faa0b7c39d0a5a19fc4b286b30a92155c1d887df070e238a09cc39d0a5a0a2c2e082a10cfe188c4b286b30e36150c1d984df0bc1048602a81af03dd040e3ee87e308aa114c22b87e50fc209443af80cd13c223a42f8805502fa061c33f867d0592193c42d86270556042c0fc81f50496138c2088059122611f452687e88127017c39c82ef0b5e027429c80d90fd2024c3f1845508a6115c3f287e104a21d7c0668487041a081412c802d0d0a0b2412480670406040c11c40938b5e027406c853900f6017c39c812108ba1d7c09887ad0ab225340e886f910de04a430d84ed01261632090c5af013a036429c807b05de017c090845b130a08340b785ab053a2a7c42f4121887601ec3af845f026204e43d686f900d6048411c84a9049205540a98125034108260df81c710be1e520fec39d0a5a077c1448049054219dc33e88530dde189c47882b50a3623b419c833701e613d4119419785ce08bc176417b80be1ce417785af013a14e406c807b032e21bc37c806b02aa052c2518495024a1f7c38683e708050576187815c82df11dc02f873905de027429c80d902bb00b40c9892d0492019c257812b029500b62c1802d0c0205bc17340b38b5e0272053c5d50c020c7c1a8826680bf02cc3f280a702f6017c05e845b086a1d7c442886b0df2036406a891703f9029e08a82c901661f943f0805f017a1f7415582c5009209443af845f01c204dc02a843b014e02bc05887e7041214b40ae86770cfe19f4377864f10b6189c48289b5021605f427181dd03ea07dc0df8861049d05763e1815d11661fa20a2c477059103662d78144816702cc22c87e0816711543f1841f0b2202cc3d680070fce)) (q (ReplayFast.packedGroup 6 0x1782005c5990b3e1b22001c00d0016000c01b80450e0e0694006800b0006140437c8047058e1c0a023c00d0016000c0228707006e114c3798147008e04c415c40458016003400181e5002a1814005800d000600dc22986f3028e0aac02386b904c604c422d8702806f01d403f807d111a002c001800d05c61c0c0a38289058e01240f2811d0df2140400a82ab024e011c01b80450732115c379826303be0e7401680f503ce174c09c884110962aa44f7869d0dca21ac46281bf00be05ba09cc14703be01140248501001a000c00581e5002a00dc34286f10d5e255c28d851d07b20c9c09c42e3828e0aac0238007001a000c005805500ea01fc03e888d019a000437c814705c61c1c45182ef062e1a4c34e42e3801a000c005807500fe01f444681e5002a051c24382e5037e071c171869c85cb23b412c866685c7000c093839910d5079600681e48207143c08140d58a1e0cca053c0a701a9084e10980d481f703ec06a415b82b6035216bc3a901a904de09b80d485ab143c55b42d38a1e1b02168c87f01a90ae656280d4855f237406a42a993360352151ca5701a9001e00380d4851f26a406a428d8dfe0352142c4fd01a90a0646080d484f70ba406a4279931a0352138c8a501a909ae52580d484d3298c06a42678f960352131ca8b01a9098649980d484a728bc06a425191ae0352125c9c301a908e648a80d4846724a406a422f8aee0352114c56d01a907ae28781ea843f149406a42158a4e0352104c52301a908162b880d4840713dc06a41ef8a1e0e8202bc50f00ad079622e8a3908b211543a381470556011c09880070e99049e2ab8126839b0d142ea8600828b0d140a24127824e011602380450a5a0792093c07f00fa01d409381cd111a07bc3aa85010e720b1c0a380d503be003451c8a3d08a61d1a0f7c047008a293a0e6c047008a07340f2ca4f0e99073609387550a021ce41df807f0a1e0e840e680cd058e1c9a0e6c14703be07bc2c3412783ca0b1c0068003001607340f28147008e0aac54580d503be01d451c81310e8e114c3848289019a07bc09381bf128a06520f7c147051209b413f872d038e25220f2c00d0016000c37c8047028e0aac54580d5039a0ef403f807d00ea07940f3c147001a002c00186f9055601fc03e84570e8e134c144839d157a28fc2b485fd07e2180a0f2ca39026200043a384531119073622a8747028e003422e8a39039a04c406a41cd828e0aac0238a8a83430a2417e80cf1245066e24089c6832b01544be4147801a002c00181470e121cc400682c5147200040d04147833600340ca80030016051c37c8609034b03bc35c41958e6206540d0c2c30e71065603a807f00fa00340ca8a39000222343a8860b033711643a54195858a1cc20b6c60b0029051e1618730828b17542ff40d581aa051c22e882c828717542ff8601028624bc17282e3053a220a0a1c00f0536220c173412184f22ae2081c26b0741037e182848f10cd03560818833028e20b43a6812105de035418282f7060605b43c587d30f4a067406f80b1094612543e78551037502c60aa80b102650486090876f0286207c0a3882d00aa115416188270e661ef2090c76f028e04844164143828e116441641038ede051c416810302431f9c00081208207051c41681030243116440f4103916e051c416876f00aa040c22a882682071dbc06681030e66250423e8144811f023c1d940e1862e1ec206fc07b0e9a0482058c0df027a02c4092814301c21944017896d06e904f609e8028828b0bbc2f581a70bde05143e9856705e61e920c7c5cf061a17aa0a7c28b05ee0a820a6c58110f9051e0a3814f0fce0534419855503361c543c582f50fa50536177814f0fce1d34182830305ee1e2c3d287d300f605340c7812180ce01ac03783710dda0484521418f8e9a1f9c2ac827f0376090c199858682ef1c2c0148207027e090a0a6c7a500f609fc4a783450a2a05340c784d90dd9051e0a787e70092203c3fd81770f16051c40f819b1066121c0ca876f019a062c43386850c92199c16187bd05122134523867f0c46165c20789b510b61c6c21485e100aa241404e83870712282c0bc8a01034a00f418f81f1146209343d28545140906560a78194833715545568319028a17a20a3c14f028e065616387e6828f05dc3c5814f0fce135c0ca86770cfe214c327814f0fce0b0c3de876f101e1fec02a814701e2114c413414794160a24024814702160ad406480bf0079065616187bd05120a840df88650f4a156413f831510e6049a0c8c28b05a1018603080c9039906162558555032905ee18b877e82ef053c3f382c30f7a0a24163876f00aa060c35f414f8a0220d40a78177103d054e02a8624829f00043b781530f16053c16284570f7a209c1448ab082a7054c0bd8501106a17244f389fd0aaa18bc24d84f90f9d05ee280883502ef03bc0a9c60b1065053e1b082ef02da0bc417d87d30f4a173c448414d8f4a0c3c3a6806b00ce01bc46c8583055d046608c888a828b17342e587ce81ab20cc1778303060a0bdc0b687a50f161f4c0ce849f00f6051437680d510dd05160358aa482670c3c0148150824317642eb87ce820b060c312410381e2033414480490d8a1b3c42986810c560ad415281ed021503ee2b8889881b3181441040b389761a1c34486b10dae) (q (ReplayFast.packedGroup 6 0x854157884908f20afc4454093805a008404685590496073c1388033082e08c2048c4530059005600a8021011a00b42ac824b037e053c33b868d10a60a2c17b85c1039e09c401984170722080c1558091073e056c418857d0662039408c82ce8123008404685590496073c1018252811b0234063802c811b16d421d802d00421564296839d08b61db402a82d512ca0b0c3f28501106202340df886b10be0e1c27885a30762055c04f86ac811b00540a78a450fa21e241a885d5005a0a540108abb08a611d43004071845a05b2016c10d0f1201c4010881d005a1f4403d80d700920b1c08e85d5002a176c0ae85ab0122074442f402d80920b1c3f2801500421fdc3a482cb0b820a2c17b808d058a1eec4f5826b03be1a14420868f0ab222cc0a780c3059e115c06881c30126209432a852d01ea00b2046c2c700920474131841504f501c640e80210eda00043f2816100420874086881d0eda00043f28a2104fe1e2400a85db058603343dd80710fa202344a7837502aa085c08189be80e30a240ef8049004209fc00a88b30cee214c4ab83c1056a0c7c41880f114622094038829e821b076c0cd881d019e005406f86f1060a050c3b6802100021f9413f8049058615643dd85870512077c2b486410219076e40e81430eda00043f281610041066e40e81430eda00043f280210a5a058610187c48287005418282c50f7618ec067848f0cfe216c0f040eb95260532060c5d301810236010831502ee00a42af854d11f9022e015808b02850186029820304a2141c12d822a8043018401082c50f75018601087a30eda005418187f70e92071c44b8501000209cc418881d01d6114c1cf805504c214b41ce81f90cca199c33586ef0ce221043598a3500c20ec41d985430d860f3404683fe81170a7c09340218f4600840b0801501160c7c15580490fca04744f582730baa0974296821882c30b1c045410d819e123c491408b8eda0a2400a83030092071c49d86770cfa214c313808b103a03340008015060624ec33e86270cfe216c32781c7101a1fdc3a489e100aa04340cd810b055a07c413a826f0c3e197c1dc800a81171db420f805511da080c22980eb073e03c44b9821480e315d44b180710aea01a4436402185361cec0ea82890042140441888f100a70814101821e80431f943d1829b05121cec153867d0cfe216c32786770e3a07540e388f10406087c01082051061008614488f10e760754101821f0ad2075c0ed80490566005440687f70e9216f42fa8161058e1db411d80e901d603344828053097e1b8437186170c6e0e2c0458020854f0054181886485370a2400a87a306061a14420886484bb08142ff4231840616b20aac78900fa019c03d81990616055409980d714820b6a0ffc16d034a08c4092813283c3115c4a0882482b723ac0ad886c831f08142fe40c18272030403a417185160bd415041578bfe17f42c380a302ea050412e814706b503f607e817102ce0dd2070c07d05cd024614d8156802b038440e882f009200541b0834d000207fc418876d03c21e8c0488789019e29540c780e3123619dc42982c504d71eec4f5895681231e8c18d832b116a02442f441e181c200540f0882e84c7105413141e185f62074000876d031e071c13982c50f7624ec0ef8082831f080c20a82c50552297c12940158fca0b1c41780e10eda063c451881d002a20c43668897019a1f94177830d062e213407187a30cee19f4429868d0c4e0db43008987099a0a243fb880d038209ac16b886c831f038422f417f85ea0a9a00ac7e5002a038c02ec30d1145005640e80150fca0b1c3b688a3062e0c642f287a30f120ba4101805c802b27f43f2818f01c6168c2e685cb10da00542b08aad0f461e2402ec7e500ba0b1c3b6405d85160bcc0e380cf054e19fc327867710a619f43fb880d00aa05fc44b8505133e0e1c02e802081c320bc17180e10be627f42d185cd10da21242b08504802b0c5c0f086bd120617ac00a8567136d03862e580e10a96179a070c5010fca172c07087a3115e1e24163876d05d6153c218827085d71404174c0c5038e011c02a867d0c4e23b444b42e3906203bc41742e1868a0c340a1424f8da21bbc54d42258a5a077c02a82890092213448e86770cfa061c37786271502093c04341f785de27d2058c1f5044a07da001c003016104f6001813c829b000c0a64177800605da099c003026506ee00181ba8053000c014415d80060572019c00300650b7e001858e8417000c105429f80061c2a13bc0031475079e001871e83cb000c3fc41a5800619420b7c00306fd05b60018276828f000c1ab41418006160a09cc0030b01049e001853c81bb000c1f340858006102203fc00307c501f6001837080eb000c042405f84061422023c30107a10096001830f07aa0f840358125028219441ca8247107e081c17082df004a0212022c7ad003a1dda00fc00300021c24023870707060e141bf83c3078a140435c805f0df618343e380450be61cac0c48153037e071c00f850a80bf04041b082ab0591011e000870908b205b2022c0030202176c1c1838514b222d414f82ef05861be40008709008a1c4c22c80dd002a0cec02a818915821a72022c003078a02f406288c90e2500de2ba83490c05002e24780cf060a002c153867f0c46216c38d800d9222) (ReplayFast.packedGroup 6 0x940ff8041027a008c05485d9025604cc033806b03ca0382011c07b00de054409481250d7200bc1ca8023048e081c1eb80a500e901060128309103200a40b2829f027e04ac103820b015100962ac8309004a09f403e827f03810096012802900f60c240df807103de0c7c03e833f00ce1f04121814b05b20b7405e802f0d72034c05a80af0ee623fc33b8853047620ac0fd80a907aa010405241fb88d2114402b8230804b04ac01280a883df0c24038817706e9009603d8129004a1ae20e0c07b11f2091c11f806b041e1ae435d80a882f7012448c416182c21b342f385e909560c643f5898503c505862a58a4d093627e20aec18111362342084c5ff023a051a03cc56f142a046403c40d98a0a0f4c2c240d584ca090a03cc0dd0b11005e00b8823058e0b0c3b487b70512036403c86770cfa214c313874512ae1f3419b81090f3e09fc1848195037e15644cc858701aa08fa084c7ef038101e60ae80d9002e05840df81c70f3e09fc08487c510d61564537858707a607bc03c80fe82c3057406c82c30f6e0a241638769002e208c0ca814d0cd60c7c198864f0f9a29d43c2830b0e022084473879f04fe05820aec0d90586089a06cc15d002e208c06c817b0f3e09fc055855d1372172c2e6858d07aa1c620bdc1fb05e60b1c3b4805502f507ee3e681fb00ba20820d6c301035907ee0ae8017152905865188177005204ac106415d858608920a6c1fb12ad035e0ef8291032a221c158401782ba053409c828300d20b1c06b8017033a03ec4b181a3142a1c620a6c2c701ae05342e985d10e320574301806900fe13440ce415d802e08120a6c25d002f005c17788a31042250c182802b0f09005e16187b7058e1da4098881b00aa0574549814d0506035c34981610f3e253c2ac801682f70b1c3b4817b114604144d94161850601543f786930f3e15643e2858d09e213e404d802710ae031450d415d8be2168c2ea86cd0f8a1f340b586930f3d035e0b080d70ba6174438c80d1058616143db82c701260574102416181ae174c2e8827a81af2a4c0b082750232035c03f80751036047416185890f6e081416381310ed10586549827902c2046403f8075023a162c2b7827b8aae1c620b0c601142a17f409c87190afe05841f0801484f3043413ac2c3031e089e3db82c7012605761138768806b00d40ae8014841b157c2a6871882c71f842808823127a0bec17e820d0f3e058c3c2426f81260e7a135c4570545098e2828507070e06fc4bc842883b71b34280801b03b6096e18b88a283b30764309422581260a8a0edc1db0b9617340e882250aaa168c28283db07a617bc1b9858c844b1b34280801a804f009c11241fd804e07f2128c027077108de0138844845b009c4e0422b804e220201ec0270079070601381c08453009c4ce421f804e197a10cc0271401085e0138a048427009c30f41d7804e18ca0c5c0271325046e013899e81ef009c47a40cf86620bd40b880cf09122ac433b867f0e7e062c429868d0c9e216c1e082cf14ea10a40eb811b071603da0d5c1ab03d5074e002800f03a507ee443819483b715540ed82130b9a172c2d1850b0bde0f6c0fd42138b46178c28341ed87820ad44bf875c83c31e144d5875683b7172c2e6884903b505ee0df81c702f61e7a0edc5cd0b96168c28285090ac2158c0e8c013109d000e0018a3100ce01f20dec75900021e520cac52d032903e61de80f8829316d40a441b7809206da016c0ef0059022e1a2808a80970b2c025419f89ae12c20cec4d708bd03fe26b80fe8337135c269416d89ae12ca00ac4ef002905860cf801482bb125400a415b892600520aac4e90029050e2758014824f13b400a411d880e005208cc4cb00290436262801481af132400a40d188020052063c4a10029030e2528014817f127400a409f88ba0052049c4550029023622c8014806b067400a402b824e00ac14f40318452237a013c08d01261d9401387dd0002201c2808817059206c413d402781261d9404682c30f660a2404f8807019a080c1098015017e1ad4340862b054a18644858905037e071c177878102f2092c28482790f3600c40138563006902fe04680930eca027c4038213002a080c066805507d60fa41d783870a1209a413881bf1026150c2438679001612e430281790f02038c0938816813f0b0c06180930eca01543d982890fda0edc39e83ed07d60fa402480f108861b6436a862b0d1618fc08582b5075e033405f80c903ae1aac1c74093858e1f742808817058a098c046c093011a0b1c3ee408d8126023422e860b0029024e0468093002a027c30587dc813f1d941f783eb07d2012429680d081271d94024845501250236409809f100e0fb41f783eb07d201240638acf0db21b54340863f0d6214b41d9851d011a07b42ce82a105de228a063c3ef07d60fa4024852d018e0b1c3b280d180aa0ecc35686ef0a3a077c16187b2818f1f7400084570ec9030e229880a813f012422d84530eca024e40583ed07d60fa402a852d07661ab436886ef087a166c04640918e2a038a046c3eb07de145a016ca4d094e125c21888db0151008619881bc802b023401680210ab209c421a8015004202342ac824b0406073c138803305320aa4048839e802b024c048802d004215640468271046e1f4400a87bb0496073c0198203073e)))) (q (q (ReplayFast.packedGroup 6 0xb1c20f875b033a015426684d1088a01fc04e88011396155c034858d0aea101403a409d8a5a0334243841f0b560a1c09b8303038e2194433891d124619fc324866702fa216c08581f5013a076200fc013003d04a60948770803f0044004801e82ff1efc0bf8770830f0b4c3ab401f803e1c0a035c52d00d505fe0988828801f096c00740c38186003a056c0ad001d008e011800e82d708740b540418082003a06ac0d5001d05ee439800e8007000c007408b843a022a0bbc197001d05d610e81d082cb08740e941218242003a0adc177001d0546122800e815702ac007414194aa003a09fc85f001d04f6462800e826f1f14007413384fa003a095c94f001d037606e800e81ef090400740d7862a003a063c67710a605ea061c1a5145502fe17c85c10522077c47886850d0e1a3c38b8627059a1784111822103e501e616180790ebe14043b98137050101e603c82c30ebd02de18c837680f31404366877306c2228c2aa802d149a0bbc0ab876908fa15bc2ba85ed0eae035c50f875d063a098c05b80790b5613ec3b5860103d6113416040b785de00c418d875705162ac2035c39d146e294451f4031816e1dcc280875f006226e400780bf06320c343ab875d058614043af8093011a287c03582a2817f00c42f7855b0ece17aa018c1430256152c05f80c30eae031c3b380b70ee614043af871501561d740078a1f006201ae0e3806b0cee214c16187450eb502de05b812b0286238203cc5c901ee01e405b812b82b604aa07bc5c906a21d741a381470be202dc4628757005a09243b480f7033d03662ab80d88257031c44f41298c161d7a092c26d04e6048e2c681178ab2003a07bc1db05920aec15e805300ae06343b5802902b627f206bca5500860b843af404386c2035c0ed82c915460a541a8804312d618042f28445089a03dc01288d30aea07aa06bc1db13f9032e065822d08fe0e3410b40ad84fe0c241ba4097839e003a031c76b0002206a014c28b05ea2ac2003c4531042115c3b880010fd21ffc3a782cb05861efc066800702f224143238649108223fc0e3800f01621e3408b80ad0051001e229882108ae1dc400087e9019a0b0c3df805500c6025c0e3847d091223fc3c6867f0cfa193c3598627120a065427080070736112c22383af100a0e1c524827080c71dc441080010fd20b0c3df82cb001e0c24058878d00c611f400140638f1a003c14480cd0092015400087e90ffe1d3c06b81170cee19fc429864f10b626d404e80630431045e06680010c320c1c47f40d7819a26bc0748a2c8163033453a84890c92212c12c8429037e0e1c3b1850c812f00043f487ff00aa0b0c3df8049051203340e382a504b219fc34286490cce216c53a810b136a02743c6818b04320c2c4a881f0811f025c047408785220cc4465401983be14b402a85b30b860a44198874501ae1a1434381bf0d1e189c4358087001e02c400c4109858a09aa080c5b710a61bbc28e851b0ad227c414940a98c0602a42ff40f784060b5c31740d390d6003a064c27f001d01e62b781090a9a01e205ac249001d00f62b7803d1429017e13382050b0e01fc0ab40218b86008202cc5fd0bfe0d2c0cd403d8bfe05d40cd4039891a27a2012c2970e21003e05a800f019a012401c80d30f4e121c08081bd0f2e0b0c3c8828900aa009402c806d013a24441c3805f037e0b9412c88ff0cf209c434286670c4605e40c3817d0a861c6c10c803d0bc20c7c0fb81f080bf003c05a803901a61e9c08081bd05861e44066802500da0e1c46d84870846166c3cb850d00be14244428557004e168c2d589a105de0bdc18280e30eea04ac0e24025801e00e406987a7016a04040de82c30f22015414480cd00921e5c36286cf10a61a04315884d004a0a9445989b502160bbc0e180e3043203dc04583370f5102d63cf80d30f4e00e405a84530f42034c3d38039001e0d844d6813101c20322079c1df02f5034e00780d30f2a140408081bd005a1e7a070c1b104c1034e16180d30eea1e4400780c503b600e43cb8a750c8e193442986270c7e038416b81db13fa0a3c218826881c3015414480490a5a077c4ab88ed14e6021c12681bf0386072c07b8a7f07f9034e0ed83190bd217ac24d854f136100e601c80930f4100e601c8361001e0b0c4d6843b026202341514039801e04040de808d0f3d003e00780e10f5203cc2ed847d0071003e3ac800f08ae1e82007c1250f2204a43ca80f301a61e7c07081170f52048c2ed843b081a06843ba8133001e00e63b1889c801f068401c87930eea12b424d89a1001e05740c081bf0d0a1b1c4904133916a0f942f4849b134214dc29585fd02ea019a094c2c70eb103863ac850101c1049616287588247027c3ac40f38eb21e9c04f860b01c30b1c3ca404d8a5a0e740ef85b9081a108436286cb0da21bbc127863f0826146c07983ad076213d427983fb009a08da069c45b0eb1032630287a8816b182c3ca400f8bca172c1e3828d045e08e42fe8175035206e4007823303660a142278067017e1072054c5d30335029626a862e80f721a44f740718c1620a2037c6050f1901ae145817e80cf11a40cd40418baa0c3c0698a4302820d4c1aa819312a500be18687690e2a069c2a58210804b072c06488fe804701ec01183bf078e048c35c806b061215340dd40238612) (q (ReplayFast.packedGroup 6 0x2400d841f02120b1400985c9027a27f423e8049030205743428689037e210442586d701a61f24504803f070e01343c34013807a004c0e3815c80271ee430580290f7e1ddc2e4893713f90016005800108ae00f416280110012006c00287b90026071c30587bf025e1ddc03d84fe8027000416280050016002400d8141013100162ea800108ae004420f81090012006c14481df002a00740098041000a1cec34288410f9201ac3c34005853a001400e800108ae0454088800b0012006c18f8abd003e16a405d812d03ce066a00fc1170baa000422b8011083e16b4282862f01720f4c0bb858c803b025c0a840138012175400d800b0002004420f8109002a045c0ab814108ae004c27880710ad20a242ea804915060e7403586f5157a1b5c06d401583be0a245548273038e020a009c117027e00cc28240118002116c00880e30516002400d804902c61d04000800b0be2042416284570a5a1edc40d83210302077c1ce8235147e28dc342868701ea15a425b868f0c7e1ac42fe83d90a3616ec27982cd04aa01ca008c0090036000400585d502120b1422b852d0f6e206c0ef839d02021994032814104e600ea000c00b0012006c000801301c20044229801c80230024000800b02520054071801f0012006c00880e0803f002400d80e1002a0004005811708a6182c4148055003e2434323864d0dde18fc51a401f8016114c01e811702be048420f80bd018a1e343a1843910920e5c2e9805b04ee16b401280dd00ea140c10d858d013603da00ac00b0012006c00a85d5003e0d4430084b7154615a4053800108a600ac13981c70c1620a402a852d073a07e4336814880570d4405385d5031218045518575022e057c01281eb11a603940b98067139e10e41c3860b10520154296839d009d0076004801b0016000400e401f88a6000400580090036038400ec60b02fd0056005800900362494000c5f1005a002400d80010086038a000c5c90016002400d82cb003a01e400080ef002a015c4fe88a30aaa06740ab82df0ade007c38c83cb0169007e0c682bd08d9004629680550021007600482c8802b172400580090036017c0c7819d0a96156c266801e8027249400080648023071c13980e703f1002e004809f0592004c0088147023a0d440718359056e0c7c00d808d0126018c00e852d0056005437b800b01ba048a00ac2f1063e012409280350ad215bc2fd8a83079213c42d6862f08d600540bc81170c220daa01ac5fd02ae04342a4801e8057004c004801b013e0234296801d0126018c164801106a2038c0a382b7063e012405a800b0dee00ac54185690aae055a015c3bd09e216b420e855702ca141a005c273038e0a2c17886a50d0219b41b58a2711ce07e4083800a803b002404f82c9002600440a3801b0ba2174c2fc801f0aae028a009c26f04c1004604980110012006c04f84370ba6007c06885a70b460b242ab85050b1a141c2c283db04be06ac2fb80150582059c0424011886e027c004801b0bfe18042b48575096e043408c801f00ea023405a80630a5a01241ce81490d022aa42ce859f14a5002e04f80310ee1002602482c3058e01fc01b852d00120ef42ab80690b1a15a42ba840507a60f54068813900ea1414286889d09e2168c2bd81bf01d605a40bf819d06ea0164177828910ea274c150400980a615bc00585a30ba6259c0458009002205bc08b85048017014c2b7800b0792002400880130b5605bc282850902ea045a005c5750ade0b0c03f8037058e0d842f880c100ee002c2c680a1023a026c00e860108da12dc266889d02fe02a401580c30256077c0c380e3006a05c40df815100c100d633b867f0da21bbc327808914ea1daa00ec2c3006e015c163836d11460254229810f031a05b423780fd015e052a005c2c300fe00dc2968057058e0d842a18555022e15fc0e380a9039a1804071831f06da0bcc005809308a6043c0c6801708fa05b4072801d14ca02fc3b8400b82fe02740468035002e002c0c340a9838e17c425b810d099a05fc015890906061a4c0ef867700aa1b4437780890ed5014e161807f006e0b1c0a2858b0b0e15542a48117038e014c0aa808b0bfe18542668095813a05fa045c5a30ba6259c004801102ea05bc28440538c0617f418f85d3113e05344e5403781f6081402980a9034617f401b896703d101fe16382c306de01fc06483730116035407182f304da071c29680950cfa189c0fc81f300aa077c3ad40d581f60814455839e81530814034409d8be20d8401582ab063e0d14071809d05ee255c3428841127602540df813906da05ea04ec39f01f500f61e3803c80c3086c07b402b80360b0c16387c10eb6018404e801708a601543dc852d073a01641e385d31526030403b8283015215a401581170b1a0fe4050809b076604ac35a80d50c5629d4550402b8f720e742968303038e0414169804500560db404a86010d0212dc0a440a9803605142c380a901c6045c1b682f7038e0414022405980b200f62e8803c80b30b0c3dc839d0a5a0b1c3ad8055009221244e5855701f2259428684f10b4606fc02c814f0ad2038c28b802b0dee061c3158a7480c30b0c07d8205040601841cf896301b2217204ec2c3058e1d6c066848700ae02740e680e303920bdc43389230c92102c20687b908a201544e8409d8586) (ReplayFast.packedGroup 5 0x2400880e300660034009c773151e00240ed80b6801b038c0198001001200441618017003e00b40158049019a004c30c86770cfe214c346864f10b6281c47b8815136a11fc09d81d70426194c114800d066215f416780e9023d003600880cd0c3219fc42d847f009219dc42988150c461c6c346800102c220dc2438a47001a124401c81910a62241a009c0e30066000417b801302c220da009c0e305e6032400082c30012004400b801f005600b401880330026045c2c6813701fe080c1e980188067000400480110586005c00f802b005a00c43c785c3066200cc451804a80671d5c06687290092078439f86770cfe03a407688530d1a193c42d88f7059e26d423f811f0ca6075a018c04905de00c43ab878f0e521df40f080cd066219dc33f873f10a61a34327885b01d203b447b83c1136a11fc115818b090a0e32018c2ef00920c6406b88f30cee214c503802511e619dc3468853130e188c38d867f10b6193c02480cd102a26d409d8213006220dc08d80870402032a018c47f090e0944006402d86c21f0402287770632044a015c3610512072449f8044803f0b0c0088001003e001414480110002002400f80250306287c0158305047900ae00b80010012004400f8025001602c2012ca8f0ee5007e0048a1f002e004424482c30002007c3b987250ec21d6c0ed82890156071c023867f10b624442aa80cf0121007e008800b001d0056302801080270a0c0cc835f06e90046046801300120054161801f012600940bf80c9022e161c2c680110002005c09b80cd09e213e426a81030102049c05680c301c6061c0db80df081a1a1441587450f71005600a801a805304c43e040138012024c00a801b0586007c012817f0606004a012c0150036076c451855513fa0dcc0a1858c803f02341124013802a004c00d40158012000404681e280270b0c1b081c70092024c008852d00aa1a4c3dc872f073a023400b88e9019a278419a867f0cfa0564359885b0c4e023c02881f503ba087a008c009002202343b44011800200243b9850100360044064841f05861d6c14480310ee225542de8225022e024c2c3876b026e15a4206839d0a5a13c44dd85a08023107c00480010ee6140400d81c700621dc418182c30eb61d843928225012607f43b5400b838e06b2004c001058e2612002c1130f810006000800b0012006c22b801500e20054004801b00020b1400580990012006c00580110002107c08482c508ae0014071801303920c840ae81bf027e168c03540158012006c00580110002107c08482c508ae001407180130b9204f400a87b900521dda00ac00b0022000422b800501c6))) (q (ReplayFast.packedGroup 4 0x6c000850102c2252a001c2c3000e000c0088001030a00140018009000e06140088001004a000c229839f000e0614161813500560004006882b106e03c4014820304a6085400e81d5038e031c473400d8006114c003818500220d74001845300120e7c003818500920b0c00884bb002a05fc10182d104a6085410482a901c600740da856902d6170c19880210e4217d2003c00305860044004800108a60e7c003878f030e0ae4037400780120b0c0088001000e1d6c3e086050016003c3df40078006114c00482c3002200040098017000e20ac005800f0019005e009800308a60e7c16180110406094c005801c8027000c2298009073e107c161801100021dcc00982b90049004e3b582890092077c05981ed005e0036302817e800f03c40d7868301e5000e000801f00061e3c006801100ba01ba001c00d0002002400882c3002e007c0168013019a006401188ff0cfe216c09d8003000e0334036891306060e1c2cd802704e1008e18581bf038e04cc064807d02b60dd200cc5430032001e006830b001200440ce88a3000d006600b80110026033400082c3003e00b4015848700320c0c49d825712450066008800d00021814011401380220024000801280070324006830b0012000408b815b0b1a161c056800306820f54052400d8002) (q (ReplayFast.packedGroup 1 0x6240f182fd000e29d402a81530c9a06fc31f811701a6092c1c3852d07620e7441e40078002000c00d8501000a1e3c004877300160042002c0110006) (ReplayFast.packedGroup 0 0x2000c00d8501000a1e3c00880090ee6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724043 : (runProg 6 (evenMask 217) (s1724043,get4 s1724043 0) p1724043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h26 h36 h56 h58 h64 h84 h90 h100 h114 h120 h122 h123 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u124 (R u120 (R u114 Z2684 114) 120) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u108 := (R (R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124) u128 128)
  have u28 := (R u92 Z1394 92)
  have u44 := (R u108 Z2223 108)
  have good : Claims4 f s1724043 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4100,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,(R u120 Z2051 120),(R (R Z3260 u123 123) u128 128)⟩,⟨(R u71 Z330 71),(R u120 Z1224 120),Z2335,Z3570⟩,⟨Z546,(R u26 Z1517 26),(R u121 Z2532 121),Z3824⟩,⟨Z770,(R u101 (R u65 Z1698 65) 101),(R u120 Z2889 120),Z3969⟩⟩,⟨⟨⟨Z61,Z4138,Z61,Z61⟩,Z1080,(R (R Z2138 u44 44) u58 58),Z3331⟩,⟨(R u71 Z369 71),(R (R (R u26 Z1310 26) u28 28) u58 58),Z2369,Z3615⟩,⟨(R Z625 u5 5),Z1554,Z2633,Z3886⟩,⟨Z809,(R Z1814 u100 100),(R (R u57 Z2929 57) u58 58),Z4009⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1125,(R Z2194 u44 44),Z3424⟩,⟨Z444,(R Z1393 u123 123),Z2406,Z3689⟩,⟨Z682,Z1581,Z2748,Z3921⟩,⟨(R u20 Z865 20),(R u101 Z1895 101),(R u57 Z3112 57),Z4049⟩⟩,⟨⟨(R Z269 u5 5),(R u71 Z1167 71),(R u37 Z2278 37),Z3473⟩,⟨(R Z490 u90 90),Z1493,Z2450,Z3753⟩,⟨(R u7 Z723 7),Z1606,(R u114 Z2796 114),Z3946⟩,⟨Z932,(R u101 Z1939 101),(R Z3183 u58 58),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4115,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1053,(R Z2059 u100 100),(R u64 Z3274 64)⟩,⟨(R u7 Z335 7),(R u57 (R u26 Z1239 26) 57),Z2342,Z3578⟩,⟨(R (R Z569 u28 28) u44 44),Z1528,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3839⟩,⟨Z777,(R u36 Z1723 36),(R (R u120 Z2909 120) u128 128),Z3973⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4145,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1100,(R (R Z2143 u44 44) u58 58),Z3337⟩,⟨(R u1 Z389 1),(R (R (R u26 Z1314 26) u28 28) u58 58),Z2373,Z3632⟩,⟨Z631,Z1559,(R (R Z2645 u116 116) u123 123),Z3897⟩,⟨(R u1 Z830 1),(R u36 Z1828 36),(R u121 Z2942 121),Z4016⟩⟩,⟨⟨(R u20 Z155 20),Z1129,(R u108 Z2200 108),Z3433⟩,⟨(R u26 Z454 26),(R u92 (R (R Z1441 u84 84) u90 90) 92),Z2414,Z3710⟩,⟨Z696,Z1588,(R u120 (R u114 Z2780 114) 120),Z3925⟩,⟨(R u20 Z876 20),(R u101 (R Z1904 u69 69) 101),(R u121 Z3132 121),Z4054⟩⟩,⟨⟨Z288,(R u71 Z1174 71),(R u101 Z2304 101),Z3512⟩,⟨Z496,Z1497,(R u108 Z2466 108),Z3759⟩,⟨(R u71 Z740 71),(R u64 Z1626 64),Z2806,Z3951⟩,⟨(R Z964 u84 84),(R u37 (R u7 Z1962 7) 37),(R (R Z3206 u122 122) u128 128),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4123,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1067,(R u57 Z2074 57),Z3318⟩,⟨(R u7 Z340 7),(R u57 Z1248 57),Z2353,Z3596⟩,⟨(R u108 (R u92 Z582 92) 108),Z1535,Z2604,Z3866⟩,⟨Z788,(R u114 Z1755 114),(R u57 Z2920 57),Z4000⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4152,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1105,(R u108 Z2154 108),Z3382⟩,⟨(R u65 Z418 65),(R Z1363 u28 28),Z2377,Z3656⟩,⟨(R Z647 u69 69),Z1566,(R u37 Z2710 37),Z3906⟩,⟨(R u65 Z847 65),(R (R u36 Z1842 36) u44 44),(R u57 Z3011 57),Z4037⟩⟩,⟨⟨(R u36 Z159 36),(R u7 Z1141 7),(R Z2222 u123 123),Z3439⟩,⟨(R u26 Z460 26),Z1472,Z2427,Z3716⟩,⟨Z702,Z1592,(R u114 Z2786 114),Z3936⟩,⟨(R u114 Z909 114),(R u37 Z1911 37),(R u121 Z3142 121),Z4058⟩⟩,⟨⟨(R Z296 u69 69),(R u20 Z1187 20),(R u101 Z2313 101),Z3528⟩,⟨Z503,(R u26 Z1501 26),Z2488,Z3786⟩,⟨(R u71 Z748 71),(R u92 Z1638 92),(R u120 Z2837 120),Z3958⟩,⟨(R (R u20 Z991 20) u28 28),(R u101 (R u71 Z1988 71) 101),Z3211,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4131,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1074 u69 69),(R u121 Z2102 121),Z3324⟩,⟨(R u71 Z362 71),(R u121 Z1277 121),Z2362,Z3610⟩,⟨Z599,Z1542,Z2616,Z3875⟩,⟨Z798,(R Z1760 u100 100),(R u57 Z2925 57),Z4004⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1114,(R Z2168 u122 122),Z3388⟩,⟨(R u65 Z431 65),(R u92 Z1369 92),Z2383,Z3663⟩,⟨Z675,Z1572,(R u101 Z2736 101),Z3910⟩,⟨(R u65 Z854 65),(R u37 (R Z1888 u5 5) 37),(R u57 Z3015 57),Z4042⟩⟩,⟨⟨Z247,(R u71 Z1158 71),(R u124 (R u108 Z2261 108) 124),Z3449⟩,⟨Z481,Z1484,(R u64 Z2438 64),Z3724⟩,⟨(R u7 Z710 7),Z1598,(R u120 (R u114 Z2792 114) 120),Z3941⟩,⟨(R u20 Z921 20),(R u101 Z1935 101),(R u121 Z3150 121),Z4065⟩⟩,⟨⟨(R u71 Z321 71),(R u120 Z1212 120),(R u101 Z2322 101),Z3564⟩,⟨Z519,Z1509,(R u121 (R u114 Z2519 114) 121),Z3801⟩,⟨Z758,(R u37 (R u1 Z1672 1) 37),Z2847,Z3964⟩,⟨(R (R u20 Z996 20) u28 28),Z2011,Z3252,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4101,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1038,Z2052,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u71 Z332 71),(R u120 Z1228 120),Z2336,Z3572⟩,⟨Z547,(R u26 Z1518 26),(R u114 Z2577 114),Z3830⟩,⟨Z771,(R u101 (R u65 Z1703 65) 101),(R u120 Z2895 120),Z3970⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4139,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1083,(R (R Z2140 u44 44) u58 58),Z3333⟩,⟨(R u71 Z370 71),(R (R (R u26 Z1311 26) u28 28) u58 58),Z2370,Z3616⟩,⟨Z626,Z1555,(R (R Z2641 u116 116) u123 123),Z3891⟩,⟨(R u1 Z814 1),(R u36 Z1821 36),(R u121 Z2939 121),Z4010⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1126,(R Z2195 u44 44),Z3425⟩,⟨(R u26 Z450 26),(R u124 (R u92 Z1427 92) 124),Z2408,Z3691⟩,⟨Z683,Z1582,Z2753,Z3922⟩,⟨(R u26 (R u20 Z866 20) 26),(R u101 Z1898 101),(R u57 Z3118 57),Z4050⟩⟩,⟨⟨Z284,(R u71 Z1169 71),(R u37 Z2285 37),Z3501⟩,⟨(R Z492 u90 90),Z1494,(R u64 Z2451 64),Z3754⟩,⟨(R u7 Z725 7),(R u64 Z1610 64),(R u114 Z2797 114),Z3947⟩,⟨Z935,(R u101 Z1940 101),Z3193,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1054,Z2064,(R u64 Z3280 64)⟩,⟨(R u7 Z336 7),(R u57 (R u26 Z1242 26) 57),Z2343,Z3579⟩,⟨(R (R Z570 u28 28) u44 44),Z1529,(R (R u114 Z2592 114) u122 122),Z3841⟩,⟨Z778,(R u36 Z1727 36),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3975⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4146,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1102,(R u108 Z2144 108),Z3339⟩,⟨(R u1 Z398 1),Z1341,Z2374,Z3641⟩,⟨Z635,Z1560,(R Z2646 u123 123),Z3898⟩,⟨(R u65 Z840 65),(R u36 Z1834 36),(R u121 Z2943 121),Z4034⟩⟩,⟨⟨(R u36 Z156 36),(R u7 Z1135 7),(R u108 Z2201 108),Z3434⟩,⟨Z455,Z1447,Z2418,Z3712⟩,⟨Z699,Z1589,(R u120 Z2781 120),Z3926⟩,⟨(R u26 (R u20 Z878 20) 26),Z1905,(R u121 Z3136 121),Z4055⟩⟩,⟨⟨Z290,(R u71 Z1175 71),(R u101 Z2307 101),Z3514⟩,⟨Z497,Z1498,(R u108 Z2472 108),Z3762⟩,⟨(R u71 Z742 71),(R Z1627 u28 28),(R Z2830 u56 56),Z3952⟩,⟨(R Z966 u84 84),(R u37 (R u7 Z1971 7) 37),(R (R Z3207 u122 122) u128 128),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4128,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1070 u69 69),(R u57 Z2076 57),Z3319⟩,⟨(R u7 Z341 7),(R u57 Z1251 57),Z2358,Z3603⟩,⟨(R u92 Z586 92),Z1536,Z2610,Z3868⟩,⟨Z795,Z1756,(R u57 Z2921 57),Z4001⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4160,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1107,(R u108 Z2156 108),Z3384⟩,⟨(R u65 Z421 65),(R Z1364 u28 28),Z2378,Z3658⟩,⟨(R Z651 u69 69),Z1568,(R u37 Z2716 37),Z3907⟩,⟨(R u65 Z849 65),(R (R u36 Z1843 36) u44 44),(R u57 Z3012 57),Z4039⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u7 Z1143 7),(R u124 (R u108 Z2252 108) 124),Z3443⟩,⟨Z467,Z1475,Z2430,Z3718⟩,⟨Z703,Z1594,Z2788,Z3937⟩,⟨(R (R Z911 u84 84) u90 90),(R u101 Z1932 101),(R u121 Z3143 121),Z4060⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u20 Z1193 20),(R u101 Z2316 101),Z3530⟩,⟨Z509,(R u26 Z1505 26),(R u57 Z2499 57),Z3789⟩,⟨(R u71 Z749 71),(R u92 Z1643 92),(R u120 Z2839 120),Z3959⟩,⟨(R (R u20 Z992 20) u28 28),(R u101 (R u71 Z1997 71) 101),(R u64 Z3220 64),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4132,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1075 u69 69),(R u121 Z2109 121),Z3325⟩,⟨(R u71 Z364 71),(R u121 Z1279 121),Z2365,Z3611⟩,⟨Z602,Z1546,Z2618,Z3876⟩,⟨Z799,Z1765,(R u57 Z2926 57),Z4006⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1121,Z2170,Z3390⟩,⟨Z436,(R u92 Z1372 92),Z2388,Z3665⟩,⟨Z678,Z1578,(R u101 Z2742 101),Z3914⟩,⟨(R u65 Z856 65),(R u101 Z1890 101),Z3105,Z4043⟩⟩,⟨⟨Z261,(R u71 Z1161 71),(R u124 (R u108 Z2265 108) 124),Z3456⟩,⟨Z484,Z1487,Z2439,Z3746⟩,⟨(R u7 Z713 7),Z1600,(R u120 Z2793 120),Z3943⟩,⟨(R u20 Z922 20),(R u101 Z1936 101),Z3158,Z4066⟩⟩,⟨⟨(R u71 Z322 71),(R u120 Z1217 120),Z2325,Z3566⟩,⟨Z531,(R u26 Z1511 26),(R u121 (R u114 Z2523 114) 121),Z3808⟩,⟨Z764,(R u37 (R u1 Z1677 1) 37),Z2850,Z3965⟩,⟨Z1023,(R u36 Z2022 36),Z3257,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4102,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1044 u5 5),(R u120 Z2053 120),(R u64 Z3267 64)⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1229 u84 84),Z2340,Z3574⟩,⟨Z551,(R u26 Z1519 26),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3833⟩,⟨Z775,(R u101 (R u65 Z1704 65) 101),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3971⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4140,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1087,(R (R Z2141 u44 44) u58 58),Z3334⟩,⟨Z386,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2371,Z3619⟩,⟨Z628,Z1557,(R (R Z2642 u116 116) u123 123),Z3895⟩,⟨(R u1 Z819 1),(R u36 Z1822 36),(R u121 Z2940 121),Z4012⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1127,(R u108 Z2197 108),Z3427⟩,⟨(R u26 Z452 26),(R u124 (R u92 Z1430 92) 124),Z2411,Z3707⟩,⟨Z685,Z1583,Z2762,Z3923⟩,⟨(R u26 Z869 26),(R u101 Z1899 101),(R u57 Z3123 57),Z4051⟩⟩,⟨⟨Z285,(R u71 Z1171 71),(R u37 Z2291 37),Z3508⟩,⟨Z493,Z1495,(R Z2457 u44 44),Z3756⟩,⟨(R u71 Z733 71),(R u64 Z1615 64),(R u114 Z2798 114),Z3949⟩,⟨Z943,(R u101 Z1941 101),Z3204,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4118,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1056,(R u57 Z2067 57),(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩,⟨(R u7 Z338 7),(R u57 (R u26 Z1244 26) 57),Z2346,Z3589⟩,⟨(R (R Z571 u28 28) u44 44),Z1530,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3854⟩,⟨Z782,Z1730,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3978⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4148,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1103,(R u108 Z2145 108),Z3341⟩,⟨Z410,Z1358,Z2375,Z3652⟩,⟨Z637,Z1564,(R u36 (R u20 Z2657 20) 36),Z3902⟩,⟨(R u65 Z843 65),(R (R u36 Z1839 36) u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4035⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),(R u7 Z1137 7),(R u108 Z2203 108),Z3436⟩,⟨(R u26 Z456 26),Z1469,Z2420,Z3713⟩,⟨Z700,Z1590,(R u120 Z2783 120),Z3930⟩,⟨(R u26 Z881 26),(R u37 Z1906 37),(R u121 Z3137 121),Z4056⟩⟩,⟨⟨Z291,Z1182,(R u101 Z2310 101),Z3515⟩,⟨Z499,Z1499,(R u108 Z2479 108),Z3763⟩,⟨(R u71 Z745 71),(R u92 Z1633 92),(R u120 Z2833 120),Z3953⟩,⟨(R u20 Z973 20),(R u37 (R u7 Z1973 7) 37),(R Z3209 u122 122),Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4129,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1072 u69 69),(R u121 Z2096 121),Z3321⟩,⟨(R u7 Z342 7),(R u121 Z1274 121),Z2359,Z3608⟩,⟨(R u108 (R u92 Z588 92) 108),Z1540,Z2614,Z3873⟩,⟨Z796,(R u114 Z1757 114),(R u57 Z2922 57),Z4002⟩⟩,⟨⟨⟨Z87,Z4161,Z87,Z87⟩,Z1109,(R u108 Z2158 108),Z3385⟩,⟨(R u65 Z422 65),(R Z1365 u28 28),Z2381,Z3660⟩,⟨Z652,Z1569,Z2722,Z3908⟩,⟨(R u65 Z851 65),(R (R u36 Z1844 36) u44 44),(R u57 Z3013 57),Z4040⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R u7 Z1145 7),(R u124 (R u108 Z2255 108) 124),Z3445⟩,⟨Z473,Z1477,Z2434,Z3721⟩,⟨Z704,Z1595,(R u120 (R u114 Z2790 114) 120),Z3938⟩,⟨Z917,(R u101 Z1933 101),(R u121 Z3144 121),Z4063⟩⟩,⟨⟨(R u71 Z319 71),(R u20 Z1194 20),(R u101 Z2317 101),Z3531⟩,⟨Z512,(R u26 Z1506 26),(R u57 Z2503 57),Z3791⟩,⟨(R u71 Z751 71),(R Z1656 u128 128),(R u120 Z2841 120),Z3961⟩,⟨(R (R u20 Z994 20) u28 28),(R u101 (R u71 Z1999 71) 101),Z3237,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4133,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1076,Z2112,Z3327⟩,⟨(R u71 Z366 71),(R u121 Z1280 121),Z2367,Z3613⟩,⟨Z605,(R Z1547 u90 90),Z2619,Z3880⟩,⟨Z800,(R u36 Z1773 36),(R u57 Z2927 57),Z4007⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1123,(R Z2191 u44 44),Z3401⟩,⟨Z440,(R u92 Z1373 92),Z2389,Z3666⟩,⟨Z679,Z1579,(R u101 Z2745 101),Z3917⟩,⟨Z859,(R u101 Z1891 101),(R u57 Z3106 57),Z4045⟩⟩,⟨⟨Z264,(R u71 Z1163 71),(R u124 (R u108 Z2268 108) 124),Z3458⟩,⟨(R Z487 u90 90),Z1488,Z2444,Z3749⟩,⟨(R u7 Z716 7),Z1604,(R u120 Z2794 120),Z3944⟩,⟨(R u20 Z924 20),(R u101 Z1937 101),(R u64 Z3161 64),Z4068⟩⟩,⟨⟨(R u71 Z327 71),Z1222,Z2329,Z3568⟩,⟨Z540,(R u26 Z1512 26),(R u121 Z2525 121),Z3821⟩,⟨Z765,(R u37 (R u1 Z1678 1) 37),Z2858,Z3966⟩,⟨Z1025,(R u36 Z2029 36),(R (R Z3258 u123 123) u128 128),Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1051,(R u120 Z2057 120),(R u64 Z3268 64)⟩,⟨Z334,Z1235,Z2341,Z3577⟩,⟨Z557,Z1524,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3835⟩,⟨Z776,Z1712,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3972⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4142,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1098,(R Z2142 u58 58),Z3335⟩,⟨Z387,(R (R u26 Z1313 26) u58 58),Z2372,Z3620⟩,⟨Z629,Z1558,(R (R Z2644 u116 116) u123 123),Z3896⟩,⟨(R u1 Z827 1),(R u36 Z1825 36),(R u121 Z2941 121),Z4015⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1128,(R u108 Z2198 108),Z3432⟩,⟨Z453,(R u124 (R u92 Z1439 92) 124),Z2412,Z3708⟩,⟨Z691,Z1586,Z2773,Z3924⟩,⟨(R u26 (R u20 Z875 20) 26),(R u101 Z1901 101),(R u57 Z3124 57),Z4052⟩⟩,⟨⟨Z287,(R u71 Z1172 71),(R u37 Z2294 37),Z3509⟩,⟨Z494,Z1496,(R u108 Z2462 108),Z3757⟩,⟨(R u71 Z736 71),(R u64 Z1616 64),Z2799,Z3950⟩,⟨Z958,Z1957,(R (R Z3205 u122 122) u128 128),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4122,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1058,(R u57 Z2070 57),Z3317⟩,⟨(R u7 Z339 7),(R u57 (R u26 Z1245 26) 57),Z2348,Z3591⟩,⟨(R (R Z572 u28 28) u44 44),Z1534,Z2594,Z3861⟩,⟨Z787,(R Z1737 u50 50),(R u57 Z2919 57),Z3979⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4151,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1104,(R u108 Z2147 108),Z3372⟩,⟨(R u65 Z415 65),Z1361,Z2376,Z3653⟩,⟨Z644,Z1565,(R u37 Z2703 37),Z3905⟩,⟨(R u65 Z845 65),(R (R u36 Z1840 36) u44 44),(R u57 Z3010 57),Z4036⟩⟩,⟨⟨(R u20 Z158 20),(R u7 Z1139 7),Z2207,Z3437⟩,⟨(R u26 Z459 26),Z1470,Z2424,Z3715⟩,⟨Z701,Z1591,(R u114 Z2784 114),Z3935⟩,⟨(R u114 Z897 114),(R u37 Z1910 37),(R u121 Z3138 121),Z4057⟩⟩,⟨⟨Z293,(R u20 Z1183 20),(R u101 Z2311 101),Z3521⟩,⟨Z500,Z1500,(R Z2485 u128 128),Z3784⟩,⟨(R u71 Z746 71),(R u92 Z1637 92),(R u120 Z2834 120),Z3955⟩,⟨(R u20 Z976 20),(R u37 (R u7 Z1974 7) 37),(R (R Z3210 u122 122) u128 128),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4130,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1073 u69 69),(R u121 Z2100 121),Z3322⟩,⟨(R u7 Z343 7),(R u121 Z1276 121),Z2361,Z3609⟩,⟨(R u108 (R u92 Z591 92) 108),Z1541,Z2615,Z3874⟩,⟨Z797,(R u114 Z1758 114),(R u57 Z2924 57),Z4003⟩⟩,⟨⟨⟨Z88,Z4167,Z88,Z88⟩,Z1113,Z2161,Z3386⟩,⟨(R u65 Z424 65),(R u92 Z1368 92),Z2382,Z3661⟩,⟨Z673,Z1571,(R u101 Z2729 101),Z3909⟩,⟨(R u65 Z853 65),(R u37 Z1873 37),(R u57 Z3014 57),Z4041⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R u7 Z1148 7),(R u124 (R u108 Z2259 108) 124),Z3446⟩,⟨Z477,Z1483,Z2435,Z3722⟩,⟨Z705,Z1597,(R u120 (R u114 Z2791 114) 120),Z3939⟩,⟨(R u20 Z919 20),(R u101 Z1934 101),(R u121 Z3149 121),Z4064⟩⟩,⟨⟨(R u71 Z320 71),Z1210,(R u101 Z2320 101),Z3563⟩,⟨Z515,(R u26 Z1507 26),(R u121 (R u114 Z2516 114) 121),Z3792⟩,⟨Z754,(R u37 (R u1 Z1666 1) 37),Z2843,Z3963⟩,⟨(R (R u20 Z995 20) u28 28),(R u101 (R u71 Z2000 71) 101),Z3251,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4135,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1077,Z2117,Z3328⟩,⟨(R u71 Z368 71),(R Z1282 u90 90),Z2368,Z3614⟩,⟨(R Z621 u5 5),Z1553,Z2620,Z3881⟩,⟨Z804,(R Z1813 u100 100),(R u57 Z2928 57),Z4008⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1124,(R Z2193 u44 44),Z3408⟩,⟨(R u26 Z443 26),(R u92 Z1375 92),Z2404,Z3670⟩,⟨Z680,Z1580,(R u101 Z2746 101),Z3920⟩,⟨Z864,(R u101 Z1892 101),(R u57 Z3110 57),Z4048⟩⟩,⟨⟨Z267,(R u71 Z1165 71),(R u108 (R Z2271 u100 100) 108),Z3469⟩,⟨(R Z489 u90 90),Z1490,(R u64 Z2449 64),Z3752⟩,⟨(R u7 Z722 7),Z1605,(R u120 Z2795 120),Z3945⟩,⟨(R u20 Z926 20),(R u101 Z1938 101),(R u64 Z3172 64),Z4069⟩⟩,⟨⟨(R u71 Z328 71),(R u120 Z1223 120),Z2330,Z3569⟩,⟨Z541,(R u26 Z1513 26),(R u121 Z2529 121),Z3823⟩,⟨Z769,(R u101 (R u65 Z1692 65) 101),(R u120 Z2888 120),Z3967⟩,⟨Z1028,(R Z2035 u56 56),(R (R Z3259 u123 123) u128 128),Z4099⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724043 ok1724043)
