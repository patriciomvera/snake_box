import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2480832 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139648178307096) (lf 155653) (lf 155653)) (lf 3615787041520735256611) (lf 96114251522628260181950494) (lf 15906676941)) (node (node (lf 147335631970308) (lf 126456051843126) (lf 147335631970308) (lf 147335631970308)) (lf 100617059360931) (lf 1053962173398220994) (lf 16443547829)) (node (lf 3556974613) (lf 1062946280693907620) (lf 729161) (lf 3211529)) (node (lf 120407060603027) (lf 12550856883) (lf 8707908163813707907236) (lf 3244383))) (node (node (node (lf 2483101701) (lf 94569274638376) (lf 2483101701) (lf 2483101701)) (lf 55528357437477) (lf 1613893) (lf 140203773485287)) (node (node (lf 647199) (lf 117660629778496) (lf 647199) (lf 647199)) (lf 468396903785332744) (lf 184723389923344) (lf 16577781975)) (node (lf 30238650343447) (lf 11879702695) (lf 1576329145188204574) (lf 3244315)) (node (lf 87971467526284) (lf 134152566636692) (lf 9076870068535266394310) (lf 10201653272))) (node (node (node (lf 7231862348606289805445) (lf 102266124582956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565667) (lf 12027664488512367419398) (lf 1153052362330144976)) (node (node (lf 3288604689) (lf 15034024008) (lf 3288604689) (lf 3288604689)) (lf 10994736874783114616866) (lf 14698569875) (lf 1007725)) (node (lf 118209782210711) (lf 97318524526761) (lf 141302345441489) (lf 3162411)) (node (lf 999887088878043286) (lf 1107986125593821334) (lf 7047028777) (lf 1597575))) (node (node (node (lf 40134926082057) (lf 12080242740) (lf 40134926082057) (lf 40134926082057)) (lf 30239321546787) (lf 7969930299079227113608) (lf 2023669)) (node (node (lf 5570207763) (lf 126458199326806) (lf 5570207763) (lf 5570207763)) (lf 59926403964965) (lf 4353827965996922093590) (lf 1148555360443678942)) (node (lf 88520954929289) (lf 7084346957107568115856) (lf 15504023779) (lf 3178821)) (node (lf 123705863938193) (lf 35738356244527) (lf 7449960547) (lf 17046757502)))) (node (node (node (node (lf 1106053) (lf 12215091254) (lf 1106053) (lf 1106053)) (lf 11476983971) (lf 4362584096) (lf 1067481769849749676)) (node (node (lf 95118293082253) (lf 109963645616186) (lf 95118293082253) (lf 95118293082253)) (lf 6715398561535624495238) (lf 13758931085) (lf 974951)) (node (lf 99516071190675) (lf 1062946280693858444) (lf 123709622509769) (lf 3211535)) (node (lf 120409073901723) (lf 12550824083) (lf 1892455) (lf 3309923))) (node (node (node (lf 4630683653) (lf 105564391079976) (lf 4630683653) (lf 4630683653)) (lf 29140078338053) (lf 6778560517) (lf 16040960233)) (node (node (lf 1433745) (lf 139650862661696) (lf 1433745) (lf 1433745)) (lf 92919941079177) (lf 15101206733) (lf 1040507)) (node (lf 84022336846697872777953286) (lf 16040452263) (lf 140202833862871) (lf 3211553)) (node (lf 4228128799) (lf 34638307581975) (lf 9076870068535266164902) (lf 11275395112))) (node (node (node (lf 319495) (lf 11543371820) (lf 319495) (lf 319495)) (lf 125905692598437) (lf 7896134315035445444742) (lf 1153052362061512880)) (node (node (lf 10805715085) (lf 14362001487) (lf 10805715085) (lf 10805715085)) (lf 102816082665643) (lf 5570600981) (lf 69826438225983)) (node (lf 1253401) (lf 11879702697) (lf 1153045214564909216) (lf 3326251)) (node (lf 1297054836638023696) (lf 549473243359494170) (lf 15638257865) (lf 1695751))) (node (node (node (lf 110510650499205) (lf 125356405981236) (lf 110510650499205) (lf 110510650499205)) (lf 56628540153895) (lf 8560262142083443753096) (lf 2007219)) (node (node (lf 10134659219) (lf 17047486590) (lf 10134659219) (lf 10134659219)) (lf 486415151055323148) (lf 8191327264458147414166) (lf 17248821441)) (node (lf 7969714099905612644488) (lf 3557187619) (lf 15504007331) (lf 3227975)) (node (lf 123708011454617) (lf 35738356211743) (lf 16846266603) (lf 98966247473176)))) (node (node (node (node (lf 1204359) (lf 13423050824) (lf 1204359) (lf 1204359)) (lf 24741763391523) (lf 17181450400) (lf 13503516619794991923246)) (node (node (lf 112711552966797) (lf 15033909306) (lf 112711552966797) (lf 112711552966797)) (lf 26940786663461) (lf 647239) (lf 8523800663)) (node (lf 99516071190661) (lf 4228259887) (lf 123159866687688) (lf 3326223)) (node (lf 88521223397517) (lf 3557179412) (lf 61029808136231) (lf 3211631))) (node (node (node (lf 11074084997) (lf 13892911144) (lf 11074084997) (lf 11074084997)) (lf 88253503491431971867082756) (lf 125907571875973) (lf 17248936169)) (node (node (lf 1695903) (lf 14362894422) (lf 1695903) (lf 1695903)) (lf 1044931881915957412) (lf 14027399313) (lf 8523833403)) (node (lf 100615582834835) (lf 35737416622125) (lf 122610245099679) (lf 3178789)) (node (lf 4228112407) (lf 531454995955236886) (lf 57731273498697) (lf 12080701492))) (node (node (node (lf 1368199) (lf 125355869110316) (lf 1368199) (lf 1368199)) (lf 99517413499013) (lf 40136939708425) (lf 974931)) (node (node (lf 11879456905) (lf 15301640271) (lf 11879456905) (lf 11879456905)) (lf 129205167038635) (lf 48384015106068) (lf 572024230268092478)) (node (lf 18143619751945) (lf 11879686313) (lf 1859683) (lf 3309873)) (node (lf 123705863954589) (lf 138001260044443) (lf 15638241449) (lf 14362402902))) (node (node (node (lf 92919001391241) (lf 105565330604086) (lf 92919001391241) (lf 92919001391241)) (lf 88859811084653856798556166) (lf 1679555) (lf 2023603)) (node (lf 10403111059) (lf 97318390292621) (lf 9076798001593970114710) (lf 3219847)) (node (lf 972865490711117960) (lf 3691405331) (lf 59930162274341) (lf 3195211)) (node (lf 2617548835) (lf 34638576148527) (lf 1941613) (lf 13087473688)))) (node (node (node (node (lf 1597603) (lf 1835164) (lf 1597603) (lf 1597603)) (lf 55528357404707) (lf 1614019) (lf 16040943791)) (node (node (lf 253969) (lf 13087801408) (lf 253969) (lf 253969)) (lf 57727649128485) (lf 1695943) (lf 7986667575)) (node (lf 1237015) (lf 4228243495) (lf 1126021967331868826) (lf 3277079)) (node (lf 720662262378037388) (lf 134152566751396) (lf 4353927054535982366758) (lf 3252619))) (node (node (node (lf 13221601413) (lf 126455112319016) (lf 13221601413) (lf 13221601413)) (lf 95119098552483) (lf 1026930679425286276) (lf 16040730801)) (node (node (lf 2214731789) (lf 17047249022) (lf 2214731789) (lf 2214731789)) (lf 1044931881915941000) (lf 679955) (lf 17114816699)) (node (lf 118209782161559) (lf 35737416605713) (lf 9371954918371161129118) (lf 3211559)) (node (lf 10805829783) (lf 135252212596902) (lf 57731273269289) (lf 12483354682))) (node (node (node (lf 40134925950981) (lf 102266661453876) (lf 40134925950981) (lf 40134925950981)) (lf 8412490009117514285188) (lf 3837319128084159971336) (lf 811091)) (node (node (lf 1204243) (lf 17046683727) (lf 1204243) (lf 1204243)) (lf 1053944578930204834) (lf 47834326425623) (lf 1153061709118619886)) (node (lf 396334361072533512) (lf 106114751733905) (lf 7181492323) (lf 3211583)) (node (lf 88521223381137) (lf 137451504222362) (lf 1925227) (lf 15301927012))) (node (node (node (lf 6198790635083801870468) (lf 13893025846) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127004935774371) (lf 1925327) (lf 1859795)) (node (lf 1677893651) (lf 130303739125901) (lf 5973401625) (lf 3293443)) (node (lf 87421711769747) (lf 12282405043) (lf 486445941139210276) (lf 3178833)) (node (lf 2886000675) (lf 69823216705567) (lf 1639370194860933164) (lf 117657945423896))))) (node (node (node (node (node (lf 286725) (lf 11275567144) (lf 286725) (lf 286725)) (lf 11208532131) (lf 1581121) (lf 15906676909)) (node (node (lf 86321394720901) (lf 139650191573046) (lf 86321394720901) (lf 86321394720901)) (lf 127005338427555) (lf 14027432133) (lf 16443539636)) (node (lf 3556941829) (lf 8707655931444491223180) (lf 5973286937) (lf 3178765)) (node (lf 120409073885339) (lf 12282388643) (lf 9003056068993060733092) (lf 3277151))) (node (node (node (lf 4630585349) (lf 98967321215016) (lf 4630585349) (lf 4630585349)) (lf 29139809902597) (lf 6778593349) (lf 140203773485231)) (node (node (lf 647215) (lf 15033958464) (lf 647215) (lf 647215)) (lf 468400752277372936) (lf 123709085556937) (lf 16577781943)) (node (lf 47832447000599) (lf 16040468655) (lf 123710025195735) (lf 3277083)) (node (lf 1302559) (lf 1499191) (lf 9076870068535266394278) (lf 1277959))) (node (node (node (lf 1105927) (lf 105564659515436) (lf 1105927) (lf 1105927)) (lf 125906229436579) (lf 12027736546106405347334) (lf 1153052362330144944)) (node (node (lf 5436088337) (lf 125357748158536) (lf 5436088337) (lf 5436088337)) (lf 10994736881380318609451) (lf 981902380672499858) (lf 999532)) (node (lf 6715326495144419672198) (lf 106114751783085) (lf 141302345441441) (lf 3195179)) (node (lf 1318945) (lf 1531963) (lf 15638257893) (lf 13422362631))) (node (node (node (lf 79790579942186610048679940) (lf 13893009460) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 56627600613411) (lf 8560226109437932765320) (lf 2056437)) (node (node (lf 1812127763) (lf 139652339056726) (lf 1812127763) (lf 1812127763)) (lf 59926672416805) (lf 4353854988144777674774) (lf 17249067233)) (node (lf 119307280507017) (lf 1466419) (lf 15772459235) (lf 3227973)) (node (lf 123708011454621) (lf 35738356244511) (lf 7449960491) (lf 10470227992)))) (node (node (node (node (lf 1204357) (lf 12483526714) (lf 1204357) (lf 1204357)) (lf 15235113123) (lf 4362469408) (lf 1957999)) (node (node (lf 112710479126669) (lf 12482895930) (lf 112710479126669) (lf 112710479126669)) (lf 8486285992611741450374) (lf 1062963875027648652) (lf 974935)) (node (lf 99516339626131) (lf 1433647) (lf 123709622509721) (lf 3244303)) (node (lf 120409073868947) (lf 1482805) (lf 61029808365639) (lf 3178861))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (lf 55528894341157) (lf 1459221259681832964) (lf 17248936173)) (node (node (lf 1695889) (lf 13423370312) (lf 1695889) (lf 1695889)) (lf 128104447402149) (lf 14027432081) (lf 1007723)) (node (lf 84023517438318590189256710) (lf 1071953480082866342) (lf 123710025162911) (lf 3244321)) (node (lf 6375612447) (lf 279253416822489110) (lf 9076870067985174806694) (lf 11543085063))) (node (node (node (lf 581639) (lf 13892943916) (lf 581639) (lf 581639)) (lf 99517145063557) (lf 8486430125394151096454) (lf 1153051262549885104)) (node (node (lf 11879456909) (lf 14362992726) (lf 11879456909) (lf 11879456909)) (lf 129204361732267) (lf 729157) (lf 572024230805094494)) (node (lf 18143619768341) (lf 12953460911) (lf 1153045214564843680) (lf 3178801)) (node (lf 1297071879269629968) (lf 549473243359428634) (lf 15638257833) (lf 1105999))) (node (node (node (lf 92919001325701) (lf 126455917625396) (lf 92919001325701) (lf 92919001325701)) (lf 56628540137507) (lf 876623) (lf 2056439)) (node (node (lf 10403094675) (lf 126459138850916) (lf 10403094675) (lf 10403094675)) (lf 486413501586505740) (lf 9076798002144061571222) (lf 3162371)) (node (lf 972865490711134356) (lf 3557187603) (lf 1876069) (lf 3293511)) (node (lf 123708011454609) (lf 69823350956087) (lf 15906726059) (lf 100065759117336)))) (node (node (node (node (lf 1335431) (lf 1278031) (lf 1335431) (lf 1335431)) (lf 29139809902627) (lf 140750441808032) (lf 13503584176538449985582)) (node (node (lf 918820095555379332) (lf 125356808634426) (lf 918820095555379332) (lf 918820095555379332)) (lf 22542605918217) (lf 778319) (lf 8523800631)) (node (lf 99516339626117) (lf 7449485359) (lf 119311374549144) (lf 3277077)) (node (lf 86322065875085) (lf 29140413874196) (lf 4353927054535982596166) (lf 3244399))) (node (node (node (lf 13221568645) (lf 117659019165736) (lf 13221568645) (lf 13221568645)) (lf 88255274378863047984037892) (lf 125907840311429) (lf 16040927409)) (node (node (lf 1695919) (lf 1835203) (lf 1695919) (lf 1695919)) (lf 8560081976655523119240) (lf 15101206673) (lf 8255266875)) (node (lf 118207768879251) (lf 35737416622121) (lf 140202699612319) (lf 3227941)) (node (lf 6375596055) (lf 531458844581478422) (lf 57731273498665) (lf 12214255623))) (node (node (node (lf 1630343) (lf 126455380754476) (lf 1630343) (lf 1630343)) (lf 125906229502117) (lf 3837319128084159971396) (lf 974899)) (node (node (lf 11879587985) (lf 15302516836) (lf 11879587985) (lf 11879587985)) (lf 102816082649251) (lf 1761367) (lf 572022031244836926)) (node (lf 396334361072549908) (lf 106114751766673) (lf 6913040483) (lf 3326257)) (node (lf 106113677910169) (lf 102816283967642) (lf 128108474212521) (lf 1835015))) (node (node (node (lf 110511187435657) (lf 13087719478) (lf 110511187435657) (lf 110511187435657)) (lf 88859811120685952352403462) (lf 1794253) (lf 2056419)) (node (lf 7748434236364146507923) (lf 130304007577771) (lf 1777753) (lf 3227907)) (node (lf 1269787) (lf 3959840803) (lf 486445941139456068) (lf 3244363)) (node (lf 2885984291) (lf 34638576148511) (lf 7315742821) (lf 109961363914776)))) (node (node (node (node (lf 873787397950718084) (lf 15302099044) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894275619) (lf 1630403) (lf 17114718439)) (node (node (lf 385041) (lf 109964048269376) (lf 385041) (lf 385041)) (lf 57727649128457) (lf 1827023) (lf 17114783975)) (node (lf 17044108140563) (lf 7449468967) (lf 1826911) (lf 3326231)) (node (lf 87971467575444) (lf 134152566751380) (lf 4353927053985891008550) (lf 3187075))) (node (node (node (lf 11074183301) (lf 139649252048936) (lf 11074183301) (lf 11074183301)) (lf 99517145063587) (lf 1026932878448541828) (lf 17248919785)) (node (node (lf 2214731785) (lf 13422420040) (lf 2214731785) (lf 2214731785)) (lf 1400875) (lf 5839151123) (lf 16846250171)) (node (lf 100615985488019) (lf 35737416572945) (lf 9371954918370892693662) (lf 3227943)) (node (lf 14966595743) (lf 135252212596886) (lf 7047258185) (lf 12885426183))) (node (node (node (lf 22541666230281) (lf 105565196386356) (lf 22541666230281) (lf 22541666230281)) (lf 8412526037914533249156) (lf 3837319128084159954952) (lf 811059)) (node (node (lf 1543675923) (lf 17047347326) (lf 1543675923) (lf 1543675923)) (lf 1053944579064422562) (lf 52232641372183) (lf 1153061709118619870)) (node (lf 88520954929301) (lf 12953460905) (lf 6913024035) (lf 3277119)) (node (lf 106113677893785) (lf 1126002723126591642) (lf 7449976939) (lf 15435874311))) (node (node (node (lf 7379382255801213173892) (lf 117659958689846) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 100617059377319) (lf 1794243) (lf 1859763)) (node (lf 3556941843) (lf 97318390243469) (lf 5973401673) (lf 3326211)) (node (lf 102815008792731) (lf 12550840499) (lf 130307497435301) (lf 3211601)) (node (lf 3422871587) (lf 69823216672815) (lf 15906726117) (lf 15033630744))))) (node (node (node (node (node (lf 286727) (lf 11544002604) (lf 286727) (lf 286727)) (lf 11476967587) (lf 35738356162593) (lf 15906480301)) (node (node (lf 95117487743109) (lf 105565599039546) (lf 95117487743109) (lf 95117487743109)) (lf 127005875298467) (lf 15906513101) (lf 2023543)) (node (lf 10182836929063844724740) (lf 1062946280693907596) (lf 729113) (lf 3326221)) (node (lf 102815008776339) (lf 12282388627) (lf 9003074083391570215076) (lf 3318163))) (node (node (node (lf 2483134469) (lf 100066832859176) (lf 2483134469) (lf 2483134469)) (lf 55528894308389) (lf 4899512325) (lf 140203773452463)) (node (node (lf 9961593105864873607174) (lf 125357211287616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 468400752277356552) (lf 14027432137) (lf 16577650871)) (node (lf 47832446984211) (lf 11745452199) (lf 140202833862875) (lf 3326235)) (node (lf 2214846491) (lf 34638307680279) (lf 8781695141208057757862) (lf 1278087))) (node (node (node (lf 73735) (lf 13087637548) (lf 73735) (lf 73735)) (lf 99517413531813) (lf 12027736550504854511622) (lf 1071986469257216176)) (node (node (lf 5436219409) (lf 126457259802696) (lf 5436219409) (lf 5436219409)) (lf 10994736881380318601250) (lf 680005) (lf 2089087)) (node (lf 7895918115861830975622) (lf 11879702701) (lf 1153045214564909264) (lf 3260715)) (node (lf 35736342749209) (lf 279255615845777434) (lf 128108608659657) (lf 13422878792))) (node (node (node (lf 79791760605864921497911300) (lf 117659824472116) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 30239724216359) (lf 8560262138234951729288) (lf 2007267)) (node (node (lf 3422740499) (lf 15302656100) (lf 3422740499) (lf 3422740499)) (lf 216197523944275980) (lf 122609976533143) (lf 17249067201)) (node (lf 119307280490633) (lf 3691421747) (lf 15369789603) (lf 3342661)) (node (lf 106113677861009) (lf 69823350956091) (lf 7181459499) (lf 92369177608216)))) (node (node (node (node (lf 1335429) (lf 12886179904) (lf 1335429) (lf 1335429)) (lf 8338730055520019054755) (lf 12953452704) (lf 69826438324327)) (node (node (lf 112711552868493) (lf 13893058618) (lf 112711552868493) (lf 112711552868493)) (lf 8486322024707295297670) (lf 1695823) (lf 974903)) (node (lf 86321931657349) (lf 3288719403) (lf 119311441666201) (lf 3260687)) (node (lf 981871590655615122) (lf 29140480991253) (lf 61029808365607) (lf 3195245))) (node (node (node (lf 9463472261) (lf 109962437656616) (lf 9463472261) (lf 9463472261)) (lf 55528357404677) (lf 125907840344261) (lf 16040960209)) (node (node (lf 1433735) (lf 1597519) (lf 1433735) (lf 1433735)) (lf 128104447402121) (lf 15101206729) (lf 1007675)) (node (lf 84023517546408279781031942) (lf 1450033) (lf 140202833862815) (lf 3277089)) (node (lf 2080595991) (lf 531458844581576742) (lf 1908841) (lf 11543830572))) (node (node (node (lf 1122439) (lf 117659287601196) (lf 1122439) (lf 1122439)) (lf 125906229469349) (lf 8486466157489704943750) (lf 1007735)) (node (node (lf 14026940557) (lf 1835087) (lf 14026940557) (lf 14026940557)) (lf 102815948431523) (lf 729109) (lf 572024230805094462)) (node (lf 13745439023113) (lf 106114751766697) (lf 9445746397715736690848) (lf 3211569)) (node (lf 88521357631641) (lf 549471593488007194) (lf 128108608430249) (lf 1695879))) (node (node (node (lf 110511187370117) (lf 139650057355316) (lf 110511187370117) (lf 110511187370117)) (lf 56628540203047) (lf 22146793550) (lf 2023651)) (node (node (lf 12013707411) (lf 139653278580836) (lf 12013707411) (lf 12013707411)) (lf 486415151055273996) (lf 9076770979996205891734) (lf 3187075)) (node (lf 972861642219094152) (lf 3959873587) (lf 59930162520133) (lf 3342663)) (node (lf 7084274890716363292816) (lf 69823350956079) (lf 16040943787) (lf 102264782405656)))) (node (node (node (node (lf 1335443) (lf 1695900) (lf 1335443) (lf 1335443)) (lf 55528088969251) (lf 140750441808032) (lf 16040943847)) (node (node (lf 918828891648401540) (lf 126456320278586) (lf 918828891648401540) (lf 918828891648401540)) (lf 26940786663433) (lf 909391) (lf 7986798679)) (node (lf 702645114753925252) (lf 4228243499) (lf 123159866572952) (lf 3211543)) (node (lf 88521223348365) (lf 3557064724) (lf 4353927054535982596134) (lf 3285391))) (node (node (node (lf 10000375941) (lf 15033761832) (lf 10000375941) (lf 10000375941)) (lf 88255274414894044026257412) (lf 1026932878649893058) (lf 17248936145)) (node (node (lf 927837191354318982) (lf 15302418532) (lf 927837191354318982) (lf 927837191354318982)) (lf 1044928033423917192) (lf 1728595) (lf 17114816747)) (node (lf 100615985504407) (lf 35737416605737) (lf 140202699579551) (lf 3309861)) (node (lf 6375858207) (lf 100617327796375) (lf 7047274569) (lf 12214919222))) (node (node (node (lf 1122313) (lf 139649520484396) (lf 1122313) (lf 1122313)) (lf 125905692565637) (lf 3246987285079943315464) (lf 1007715)) (node (node (lf 14027202705) (lf 15435874383) (lf 14027202705) (lf 14027202705)) (lf 129205167022243) (lf 52232775721031) (lf 140204578824415)) (node (lf 396330512580509704) (lf 12953460909) (lf 7181475939) (lf 3195187)) (node (lf 123705863954585) (lf 137451504287914) (lf 15638012073) (lf 1835143))) (node (node (node (lf 110512261177481) (lf 109963377180726) (lf 110512261177481) (lf 110512261177481)) (lf 96218610196643) (lf 1925325) (lf 2056403)) (node (lf 1220629) (lf 95119232770189) (lf 5973401673) (lf 3252619)) (node (lf 155033153003538) (lf 3959840787) (lf 486445941139456036) (lf 3293515)) (node (lf 3422855203) (lf 69823216705591) (lf 7315742765) (lf 10201194520)))) (node (node (node (node (lf 1089541) (lf 15436316774) (lf 1089541) (lf 1089541)) (lf 29140078370853) (lf 1728707) (lf 16040911023)) (node (node (lf 647185) (lf 12885549120) (lf 647185) (lf 647185)) (lf 216195324652584968) (lf 1958095) (lf 17114783959)) (node (lf 30238247673875) (lf 7449600047) (lf 69825364418591) (lf 3162395)) (node (lf 87971467575436) (lf 1098977826827436180) (lf 128108608413863) (lf 3219847))) (node (node (node (lf 13221666949) (lf 98967589650476) (lf 13221666949) (lf 13221666949)) (lf 125905424130211) (lf 1630279) (lf 17248919729)) (node (node (lf 3288473609) (lf 13893173320) (lf 3288473609) (lf 3288473609)) (lf 32438747504683) (lf 14698602707) (lf 16846119099)) (node (lf 118208171532435) (lf 11215841098488869093392) (lf 9371950412022486253726) (lf 3309863)) (node (lf 10671579287) (lf 1107986125593821334) (lf 7047258153) (lf 12886007872))) (node (node (node (lf 40133852274697) (lf 13087703092) (lf 40133852274697) (lf 40133852274697)) (lf 8412526040113556504708) (lf 114912455614661) (lf 679987)) (node (node (lf 1812111379) (lf 15034138710) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 4353854988144777773126) (lf 1153061709118554334)) (node (lf 84122774184073) (lf 11879653521) (lf 7181459491) (lf 3309887)) (node (lf 123705863938201) (lf 1126002723126591642) (lf 7315742819) (lf 15436144742))) (node (node (node (lf 7379454313395251101828) (lf 15033876534) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 127005338443943) (lf 1925315) (lf 1728691)) (node (lf 29138736029701) (lf 130304007577741) (lf 48934106505241) (lf 3350935)) (node (lf 120407194837147) (lf 12148170915) (lf 9003074085041039229124) (lf 3244369)) (node (lf 6644097059) (lf 69823216672799) (lf 15906726061) (lf 125354526933016))))) (node (node (node (node (node (lf 1161947396767268868) (lf 12080873524) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 12013838499) (lf 4362584112) (lf 130307497500845)) (node (node (lf 112709673787525) (lf 13087752250) (lf 112709673787525) (lf 112709673787525)) (lf 127005875364007) (lf 15906480325) (lf 1040503)) (node (lf 86321931657363) (lf 1062944631225090188) (lf 5973286937) (lf 3162383)) (node (lf 120407194820755) (lf 12550824099) (lf 9003074085041038983332) (lf 3342687))) (node (node (node (lf 2483200005) (lf 102265856147496) (lf 2483200005) (lf 2483200005)) (lf 55528088969221) (lf 55530236715013) (lf 9372022478413690945710)) (node (node (lf 1302673) (lf 126456722931776) (lf 1302673) (lf 1302673)) (lf 97318121824421) (lf 114912724066449) (lf 2056315)) (node (lf 47832447049751) (lf 16040452267) (lf 123710025195679) (lf 3178785)) (node (lf 2214846487) (lf 30239992635415) (lf 9076843046387410583718) (lf 11274616839))) (node (node (node (lf 188423) (lf 109962706092076) (lf 188423) (lf 188423)) (lf 95119098552453) (lf 127008023060679) (lf 1153052362329948336)) (node (node (lf 9731940489) (lf 139651399532616) (lf 9731940489) (lf 9731940489)) (lf 96218878664867) (lf 679957) (lf 69827243532351)) (node (lf 7896026205551422750854) (lf 106114751783081) (lf 1013431976446263456) (lf 3309867)) (node (lf 35736342700049) (lf 549473243359494186) (lf 128108608659625) (lf 647175))) (node (node (node (lf 92918464454789) (lf 15033860148) (lf 92918464454789) (lf 92918464454789)) (lf 56628003282983) (lf 8560262142083443769480) (lf 2007251)) (node (node (lf 3025491222364862709779) (lf 15436873830) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 486415151055323172) (lf 9076798002144061571270) (lf 141304358772929)) (node (lf 720660063086346376) (lf 3959857203) (lf 15772475619) (lf 3211591)) (node (lf 123705863905425) (lf 35738356211759) (lf 4501501009324950700074) (lf 94568200896536)))) (node (node (node (node (lf 1597573) (lf 1597596) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 17181450416) (lf 69826438291503)) (node (node (lf 95118293049477) (lf 117660227125306) (lf 95118293049477) (lf 95118293049477)) (lf 1384489) (lf 663631) (lf 8523800679)) (node (lf 99516339658901) (lf 3288719399) (lf 123709622395033) (lf 3293455)) (node (lf 981886983952621714) (lf 3557179428) (lf 56631493189671) (lf 3309933))) (node (node (node (lf 10000343173) (lf 11274936360) (lf 10000343173) (lf 10000343173)) (lf 55528894275589) (lf 112713432342661) (lf 16040960177)) (node (node (lf 1433759) (lf 1695939) (lf 1433759) (lf 1433759)) (lf 792726454291169416) (lf 123709085524113) (lf 8523833451)) (node (lf 87421443301523) (lf 26941189365801) (lf 140202699612375) (lf 3326241)) (node (lf 4228112411) (lf 531458844581576726) (lf 7047274597) (lf 12080021511))) (node (node (node (lf 1237127) (lf 15033794604) (lf 1237127) (lf 1237127)) (lf 125905424130181) (lf 1646665) (lf 974947)) (node (node (lf 10805715081) (lf 1835215) (lf 10805715081) (lf 10805715081)) (lf 129204227498147) (lf 565269) (lf 572024230804963390)) (node (lf 18143619768329) (lf 97318390276241) (lf 1153045214162190496) (lf 3260721)) (node (lf 106113677910173) (lf 4501284809600976371738) (lf 15638241481) (lf 14362001415))) (node (node (node (lf 110512261111941) (lf 102266795671606) (lf 110512261111941) (lf 110512261111941)) (lf 88858040197222780681601030) (lf 1695949) (lf 2023635)) (node (node (lf 14161191059) (lf 139653412798566) (lf 14161191059) (lf 14161191059)) (lf 97318390292645) (lf 9076798002144061472918) (lf 3195139)) (node (lf 972865490711134344) (lf 3691405347) (lf 59930162520101) (lf 3162443)) (node (lf 1335331) (lf 69823350956063) (lf 9224444023324234498218) (lf 105563317338136)))) (node (node (node (node (lf 1597587) (lf 14362574934) (lf 1597587) (lf 1597587)) (lf 29140078338083) (lf 140750441808032) (lf 17114718443)) (node (node (lf 139271) (lf 139650460008506) (lf 139271) (lf 139271)) (lf 26940786647049) (lf 1712335) (lf 7986798647)) (node (lf 810731505810817156) (lf 7449468971) (lf 14967070875) (lf 3227927)) (node (lf 720662262378037388) (lf 99517749035156) (lf 4353900032388126785574) (lf 3309935))) (node (node (node (lf 11074117765) (lf 125355600674856) (lf 11074117765) (lf 11074117765)) (lf 88255274414894044227608580) (lf 918844288368394372) (lf 17248936113)) (node (node (lf 1187857) (lf 15436636262) (lf 1187857) (lf 1187857)) (lf 1044931881915957384) (lf 712787) (lf 17114816731)) (node (lf 118208171548823) (lf 26941055115281) (lf 8265145767599913156766) (lf 3326245)) (node (lf 10805829787) (lf 100617260679318) (lf 7047274537) (lf 12482723847))) (node (node (node (lf 22541666164741) (lf 100067638165556) (lf 22541666164741) (lf 22541666164741)) (lf 125906229436549) (lf 3837319124235667931144) (lf 1007667)) (node (node (lf 7674638256168252833928) (lf 15436734566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1053937981860438178) (lf 52232641470487) (lf 9445881521099734106334)) (node (lf 396334361072549896) (lf 11879686289) (lf 6778806307) (lf 3309875)) (node (lf 123708011454623) (lf 137451504287898) (lf 1049465172316979368) (lf 15301640199))) (node (node (node (lf 110512261243017) (lf 12214460470) (lf 110512261243017) (lf 110512261243017)) (lf 100616656707747) (lf 1794255) (lf 2056371)) (node (lf 29138736029715) (lf 130303739125925) (lf 729175) (lf 3260675)) (node (lf 155035032076315) (lf 92484965266054652776169490) (lf 468429893160960036) (lf 3342667)) (node (lf 6644080675) (lf 69823216705583) (lf 7315693613) (lf 13892780056)))) (node (node (node (node (lf 1409359877) (lf 17046929534) (lf 1409359877) (lf 1409359877)) (lf 24741763391493) (lf 1859779) (lf 17114718383)) (node (node (lf 253959) (lf 13893107776) (lf 253959) (lf 253959)) (lf 468400752277372964) (lf 1712209) (lf 17114783927)) (node (lf 47830433718291) (lf 11879702699) (lf 1576312102153994270) (lf 3195163)) (node (lf 86321998758028) (lf 1098977826827436180) (lf 131407143297191) (lf 10200743943))) (node (node (node (lf 13221798021) (lf 100067101294636) (lf 13221798021) (lf 13221798021)) (lf 99517413499043) (lf 56630687899719) (lf 17248886961)) (node (node (lf 5435957257) (lf 117661166649416) (lf 5435957257) (lf 5435957257)) (lf 32438613270563) (lf 14430134419) (lf 1144052309766652090)) (node (lf 118209782145171) (lf 11215908654132681342992) (lf 141302345490593) (lf 3326247)) (node (lf 14966579355) (lf 135252212498582) (lf 57731139051561) (lf 1597447))) (node (node (node (lf 40134926016521) (lf 109963242962996) (lf 40134926016521) (lf 40134926016521)) (lf 1368103) (lf 8560262142083443769540) (lf 549504032302579762)) (node (node (lf 3422724115) (lf 125358687682646) (lf 3422724115) (lf 3422724115)) (lf 59926672416811) (lf 4353854988144777773078) (lf 1153061708850118878)) (node (lf 119307280507029) (lf 12953460881) (lf 13060772241828668530722) (lf 3350935)) (node (lf 106113677893777) (lf 35738356244535) (lf 7315742763) (lf 17046683655))) (node (node (node (lf 1155085) (lf 125356540198966) (lf 1155085) (lf 1155085)) (lf 127005875314855) (lf 1925339) (lf 9224480056518695862450)) (node (lf 1677893637) (lf 792728653582860428) (lf 5973401625) (lf 3178761)) (node (lf 102814874558611) (lf 12148170899) (lf 9003074085041039229092) (lf 3211615)) (node (lf 6644129827) (lf 96114251527134608856825886) (lf 130307900350637) (lf 126454038577176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x424088823b0035 0x19c433083990736 0x237427d88c091e3 0x137c32e83ae91e7) (w 0x165432d83ac91eb 0x11f400d48f784d2 0x23e610282d708fb 0x23ee2e5827f056d)) (q (w 0x23f611d824b0035 0x16f4462827f1059 0x74405a48ff8b5e 0x1adc240490183c2) (w 0x94c2eb49038d6a 0x1e6c3a54905848a 0x1d2e052833d0e0e 0x9a413689078182))) (q (q (w 0x24261d684070812 0x2224485c6ad0d85 0x1c37e86fa921b 0x24461968406921f) (w 0x1dca489c5f10d85 0x1c23686f30f32 0x245e1b28390922b 0xe3a48cc4bd09e1)) (q (w 0x8ac461491b86ce 0x1bd637a86f2923b 0x1e74384491f800e 0x248600380a50dde) (w 0x248e005801504b1 0x154c492c2210ae9 0x24a6259854a924f 0xc24182820505b5)))) (q (q (q (w 0x24b61b383909257 0xe3a497c5f70ae9 0x1a7c36d4931844a 0xd7403882b69267) (w 0x23de34b88f6926b 0x24de30182530afd 0xeb249cc42109a1 0x7ac05a493b84d2)) (q (w 0x131c32f493d83ae 0x15fc4618553127f 0x83c34b86c30be2 0x217c1b28391071e) (w 0x15fc48e494190ea 0x19841a8862f108e 0xac448ec20f0cda 0x165412f8269105a))) (q (q (w 0x1a5c30589410caa 0xe3c107866d0cc2 0x250643a885f06ca 0xa324a1c3550825) (w 0x250446249458412 0x1b6c49986dd0c36 0x251e06383089283 0x1f1403d802d0611)) (q (w 0x8340c2801a805b 0x6141eb494987ba 0x1ac4a482cd0036 0x22ac4a380b5005a) (w 0x19c433687c5117a 0xab41c7822b108e 0xe3a016c5d11186 0x22406b42ad8456))))) (q (q (q (q (w 0xb412f82ae928f 0x174446185530b2a 0x21d442f83650d2e 0x1bac3cd878a805b) (w 0x88c10e80070bf2 0xe3a4a4c6c3071e 0x156c4a4494b843a 0x165409286550ab2)) (q (w 0x175c134856b0762 0x1a5c3e1802d105a 0x21d442f8365118a 0xe3a016c69d117e) (w 0xd940168949841e 0x2302016c87510be 0x29405b80b503ae 0x1bbc1f986f10e12))) (q (q (w 0x12ec26c8007075e 0x164c2ca865f04da 0x22ec3e185530436 0xd9434b87c5117a) (w 0x79405a44d98d5a 0x1fcc4a6c1d30de3 0x20b413483b10246 0x104c26c88c30ba2)) (q (w 0x9c45f87c5117a 0xd9434b838f0722 0x69c170890889b3 0x1b0c1d783c70812) (w 0xe3c26c889b07be 0x1a7401688890d5a 0x182c45d87c30db6 0x186c46286970c3e)))) (q (q (q (w 0x24cc43a885f06ca 0x1b744a086290c66 0x10240d38908805b 0x1c4226cc697075e) (w 0x1db4314c0a50dfa 0x1c4604483088dfb 0x9344618553125d 0xabc4828847041e)) (q (w 0x230a484c8c5056e 0x154c15c892f8ba2 0x97c14685950476 0x21d434b87c51212) (w 0x196c1d84941918a 0x25024a7c6970b2a 0x15324a8c35d019e 0x254e46084b30a26))) (q (q (w 0x254c1ae80711281 0x1974268494192a2 0x254e0bd83d692a3 0x25441d783df1112) (w 0x1bb437f80650046 0x71c40880a50e0e 0x22ec3e1815302aa 0x23f2032c1a3051e)) (q (w 0x22ac1eb839f030a 0xeba37fc0f50f8a 0x1bfc444836d07be 0x1540ab406580ca) (w 0xd6c20a89090386 0x97c13680651136 0x1a5c09184ff129e 0x74c20a4065918a)))))) (q (q (q (q (q (w 0x23c43f944ff86b6 0x22ac4a080b500ca 0x19c433087c5117a 0x15fa032c875117e) (w 0x18bc37fc29f041e 0x1052478c32d0c66 0x90c16b4909929a 0x43c1cf83d504a6)) (q (w 0x226c1ef88891022 0x230c3f988f11212 0x196c2a98123075a 0x20b41348595129e) (w 0x19c434e88bf00ca 0x22f436d86610cda 0x185c30f860b0f8a 0x231449988750d2e))) (q (q (w 0xb601686dd0c36 0xd6c27f86f10829 0x1942db882c80cb 0x19646287c5117a) (w 0xb427fc5b71189 0x2482378c6dd0c36 0x9b413580270672 0x101c20480db034e)) (q (w 0xebc1d6838f0722 0x9ae1b2869709b2 0xf72136c1e70169 0x251424080b50312) (w 0xae4158848700e2 0x83c48e85830afe 0x1f1445e88ab071e 0x626338866d0cc2)))) (q (q (q (w 0x15fc0888487086d 0x1984126839d0b06 0x222226cc6710cda 0x9ac1ef83650312) (w 0x1a7c43a84d910be 0x187c45588bb0f86 0x1b6c30d88c50c2e 0x226c378882d0b5a)) (q (w 0x16bc461861f00ca 0xb436e861b118a 0xc24066864a805b 0x1652032c60306ae) (w 0x146c365418984d2 0x15842e385a284d7 0x1bc63ce877089b3 0x2426052846d0e12))) (q (q (w 0x63248ec3f50d9d 0x93415a4941837e 0x24bc416494d8ba6 0x143c0f4816e925f) (w 0x1c8c3ca874492ab 0x221c3dc801a8e8b 0x22ac3e288fc92af 0x154c2d7857691fb)) (q (w 0x256e256846692b3 0x21424aec6810731 0x1e743a1495f848a 0x9242e982b28e87) (w 0xd441ad884292c3 0xdfc084839a92c7 0x1c7e3ce871e92cb 0x111c2d349678e2a))))) (q (q (q (q (w 0x25ae34e84ea92d3 0x25b625686e90c95 0x13424b7c60306aa 0x25ce27b8971896e) (w 0x119c23284830875 0x25de1be839892eb 0x9724bcc23b0731 0x97615c82b70406)) (q (w 0x119a4bdc3470169 0xeda4bec4970932 0xefa4bfc2770706 0x9ec1dfc3b70ce2) (w 0x260e1b283ac9303 0x261620c841b08c9 0x1a7c36c49878036 0x262e1b283929313))) (q (q (w 0xef24c6c9630571 0xaca4c7c2770706 0x19ac1eb499184ea 0x26562cf86e09327) (w 0x1aa44cbc5f70d85 0x111c35084ec9333 0x267635c83dc9337 0xad24cfc61f0169)) (q (w 0x111c3fc49a184fe 0x268e344868b0ffe 0x15f24d2c69f0775 0x8f415a49a78ac2) (w 0xe241c3801a9353 0x143c0ee816e9357 0xd4412482b8935b 0x26c61a482b6935f)))) (q (q (q (w 0x2d24d9c2cd0601 0x80c15c49b584f6 0x143c2a749b7856e 0x128c2a749b9895a) (w 0xbb42ef82c49377 0x9ec1db42ed85ca 0x26fe0ee8168937b 0x13aa4e0c2cd07b5)) (q (w 0x5ec05a49c38cea 0x271e1fa88a8938b 0x2726294869d0db5 0xe724e5c17b0381) (w 0xbe40ce49cd849a 0x27463b8846c939f 0xeea4e9c5650afd 0xb244e249d58d4a))) (q (q (w 0x275e16483d4938b 0x27664eb89530169 0xeba4dfc50f137d 0x228a4edc69307ea) (w 0x19224eec1db03ba 0x27624efc61f0692 0x278633486630112 0x278e32986570d9d)) (q (w 0x1b424f2c6b1078d 0xe42368c6d30c9a 0x40428186d392a2 0x115c05f845293cf) (w 0x27a625b84de817f 0x27ae0df85170a71 0x17862ed85e10ae5 0x11224f6c6a90d85))))))) (q (q (q (q (q (q (w 0x1bba4f7c44d0b9a 0x154c2ba49f18f3a 0x4e422384ec93e7 0x1bb43b7846c93eb) (w 0x34c19180b48ddb 0xd7c1a580b48647 0x27de33986d886bf 0x27e630d827f0b45)) (q (w 0x27ee2fd85630af9 0x101a4fec3490169 0x70c20449ff87d6 0x148c25e84e69403) (w 0xd7c29686de9407 0x281630d869b0c92 0x168436b85290891 0x281e30d869b1206))) (q (q (w 0x6ec504c0d30169 0x283612782b49417 0x100438687950eb5 0xdec1cc475b814a) (w 0x1052508c681141f 0xf5a509c1e506b2 0x4041ca4a158702 0x9a42dc82a0942f)) (q (w 0x16cc134829e9433 0x15d432a86c29437 0x11c02483b0943b 0xe5c33483a0943f) (w 0xe8634b893a872f 0x1a8422385c50b4d 0x4e41de493b8ac2 0x9b60ea826c9443)))) (q (q (q (w 0x160c2438033086d 0x288e12782b50afe 0x160a512c3671295 0x141c0aa4a278862) (w 0x82416d4a2980c2 0xfc41d64a2b864a 0x2441844a2d84ca 0x28c610f82a4945f)) (q (w 0x192a519c2770771 0x5841574a358baa 0x5cc15d83cc82c3 0x4042684a37860e) (w 0x28ee04881a09473 0x15fa51ec0f50341 0x4e41dd4a3f8b8e 0x198c2e9857e9483))) (q (q (w 0x1a244774a438ce6 0x291e0308158948b 0x196426845038a06 0x97c14f4a498aee) (w 0x293609c84ec9497 0x11b2527c5530ae5 0x1a3444147738ee6 0x294e2e1857e94a3)) (q (w 0xe6252ac253073d 0x9fc1dc4a57849a 0xc1e048830694b3 0x102a52dc1bf031d) (w 0x1c240524a5d866a 0xd4c1a180b48e13 0x297e21f859686a7 0x29860918699075d))))) (q (q (q (q (w 0x293a531c25f0545 0x97c1de4a4f8846 0x48408e892094cb 0x29a61b2838e94cf) (w 0x245252bc68114ad 0x1342535c5590ab6 0x12dc27a8a6d8846 0x434083801a94df)) (q (w 0x29ce080815894e3 0xe7253ac0f502b1 0xedc1dd82a90cc2 0x29de2fb88548553) (w 0xec253cc6ad132d 0xdec1cf4a7b86ca 0x29fe3bb846c94fb 0x13b427784bd0a71))) (q (q (w 0x1a6c30d85a08a73 0x2a0e08c84e09503 0x1d8a542c077056d 0x1bac00347638f32) (w 0x7640d04a878f36 0x19a44ec89e11513 0x22454449e18cc6 0x2a2e35486ce9513)) (q (w 0x832546c17f0335 0x17b416b4a8f859a 0x21c435c89329523 0x240a499c8851152) (w 0x2d2443c6b9110e 0xd6c20a49038f72 0x2a562b08a809527 0xe4254bc61b0dad)))) (q (q (q (w 0x1bc5064a998ca6 0x2a6e5128890941b 0x104254ec5cf0af9 0x2a860ed8a9f8dca) (w 0x1382551ca6910f9 0x19942c04aa5896e 0x125c32445878b0e 0x19ac36e4aa7893a)) (q (w 0x1c406b46dd8dbe 0x12dc21f84e08dbf 0x2aae09a83ba9553 0x1b721acc35912f5) (w 0x229a4bdc49d0936 0x16b42db86410c36 0x2abe10e8a68955b 0x281227fc4ff1059))) (q (q (w 0x16dc3f987ff095a 0x1f943d087f70b82 0x20e2558c5ad0dce 0x13fe27f85c10b6a) (w 0x126450284a9140d 0x168c54080510836 0x1a6c37385c30ac2 0x87441b4a078c36)) (q (w 0x182c1354ab38456 0x29163438a44956b 0x2ade270811902cd 0x59a55cc27b0771) (w 0x17442c34abb8262 0xee409a89b4957b 0x15842c049b58776 0x4cc27545818492)))))) (q (q (q (q (q (w 0x19642648576957f 0x2b0616883d48993 0x139a561c6bb0901 0x12b45564ac5888e) (w 0x14244e186da955b 0x24c24e1c69d0a52 0x187c36e4ac786ca 0x185c2fe86469593)) (q (w 0x172430d86489597 0x1e944df87a0959b 0x10ea4dfc04f009a 0x91c15c443b8832) (w 0x2b463028646959f 0x2b4e1aa86e90829 0x251a56ac089032d 0x1a3443d49478962))) (q (q (w 0x27141824ad78d16 0x2b6e1aa840c95b3 0x214256ec4f711b9 0x14143fd4adf844a) (w 0x29463438a5095c3 0xf661ec867707a5 0x27dc5404ae38592 0x17c418449f78c36)) (q (w 0x2b9e372840e95cb 0x65a386c7950e19 0xf6416682f114e2 0x4640b54a7182f6) (w 0x1a8422384ee95d3 0x13a433784ee95d7 0x13c026895489d3 0x4dc29584e889df)))) (q (q (q (w 0x2bb631086d892ab 0x2bbe30182490b0d 0x2bc6383879b0e4d 0x1b82579c5011181) (w 0x29257ac6b90d3a 0x186c3214af195e2 0x1b942094af78dca 0xe1c54886d895f3)) (q (w 0x5ec1ec83d70ce2 0x1ae41a586e506be 0x2bf628e890895f7 0x20c257fc1e315a5) (w 0x2bec2094b018ba2 0x2c0e301858695f7 0xc0a582c2cd0035 0x185c36c4b07841e))) (q (q (w 0x2b0635d8ac09613 0x4e44d64b0b8702 0x1dc0b849ad80ee 0x240e4468902961b) (w 0xf02587c13909d1 0x13c02887e10d3e 0x2c4e33b86da9623 0x2c5635281410775)) (q (w 0x2c5e27b85050ff1 0x1cb63a787950e59 0x1d3e28784ad0a8d 0x18443b8879d0f21) (w 0x1bd4390477188da 0x40c37ac175000e 0xe3c0f980e3035a 0xebc1e383c9125a))))) (q (q (q (q (w 0x1a3458cc6ad06ca 0x251e03989469637 0x2c7609784c101e5 0x6c240817b020e) (w 0xb3416889ab016a 0xc04517808f0592 0x1aec1ea4b1f8612 0xc240448b1e9643)) (q (w 0x60c4e783d8963f 0x273e30285fd0902 0x22644e78949163d 0x2c8e1b287bd113e) (w 0x27160ce89c505fd 0xf641ea81831585 0x23c17c8ac39356 0x41c0868b04964b))) (q (q (w 0x2c160448a89060a 0x2b0a56ccad90339 0x2b64048808f05ea 0xf5256ccb1f160a) (w 0x27745914b05859a 0xaec2f88b06963f 0x5cc1e686c3071e 0xd941c880f50332)) (q (w 0x13344964b078d5a 0x229c2e185869647 0x17c41078437114a 0xe3c4dc856f14d6) (w 0x22a4371865f0d86 0x3ec2638091011e 0xe4458383f50206 0x227444c87bb1636)))) (q (q (q (w 0x228c35683650d1a 0x2c1e58f888513ba 0xf324e7c9cf15b1 0xfcc2f28ad982ea) (w 0x1ddc3568b1908da 0x1e6439086fb0ebe 0xe3c0fb80070de6 0x24b407d810306ca)) (q (w 0xd5c1a280b48bcb 0x2c1c44c8a710de7 0x2b0a37dc89f0f7a 0x1c8604882f1011e) (w 0x2c1c37d81cd0de5 0x197a37dc89f0f7a 0x1a341c884c70bca 0x1eec2f2c6ad06ca))) (q (q (w 0x18e436e4777913a 0x2212538c52d0a96 0x1bee43886fb0eee 0x26ac0bf86bd07ad) (w 0xb44047801b0902 0xc045178309059a 0xbc24280d68eef 0x5fc2f581170902)) (q (w 0x6840ce82ff0306 0x24459249ab938a 0x2b0e48088a2938b 0x271417f89ab0592) (w 0xe2c4c5820f0eee 0x4043de889f1132 0x5ec3794b078fde 0x1ef444f8b19833a)))))))) (q (q (q (q (q (q (q (w 0x227c1a28ac29637 0x1c8458d8ac38f7a 0x1ef444f8899160e 0x12b42848544960f) (w 0x17944424b1b8a52 0x22743dd86fb160e 0x20322f2c80d10e2 0x1ef444f8899139e)) (q (w 0x1bec4ee880c8df7 0x7dc2ee89148df7 0xd9c32f86c3071e 0x26541e049cf8d5a) (w 0x25ac274867d0cea 0x229c09c850b0a52 0x1a2c34488a91142 0x273a4cac6850d0e))) (q (q (w 0xe4408180fb098e 0x1e2c2fc49cf86ce 0x1dbe236876f0f36 0x265444e87bb139d) (w 0x221445185e5132b 0x1e6c39846fb8df6 0x1bae00382330dd6 0x67401d817f022d)) (q (w 0x24b44424b078342 0x1ddc4e289aa963f 0x12040c183d28eef 0x1ddc583809105ea) (w 0xeea3bbc3811616 0x1ddc58f49ab827e 0x227c44c838b101a 0x1fbc08085e50f7a)))) (q (q (q (w 0x196c2ba47778df6 0x2c1e3028304938b 0x1af41e984810322 0x78448089d90592) (w 0x22641c08b0b1146 0x1ddc2f287bd113e 0x19cc2d143d3901a 0x4041e98b1e8eef)) (q (w 0x273a1e9c6fb0fde 0x159410646fb8d0e 0xf4c3908b18963f 0x1c8644c889f0f7a) (w 0xe4258cc6e31371 0x26543f78b258202 0x22141b385e51146 0x28dc0ce45e58e42))) (q (q (w 0x17962f2880c8e43 0x20342f28ac307a5 0x1796211857887a7 0x108c22949958b7a) (w 0x2b0e33183d4946f 0x1b821e9c40d07a5 0xb3c1804b278a36 0x2cae13482a09653)) (q (w 0x1a596c42308ad 0x1bc43bf46ef8dde 0x2cbe28f86f188da 0x1612598c1011259) (w 0xec2599c66d0cc2 0x40454c4b358246 0xda4111891e9533 0x1ae43704b3786d6))))) (q (q (q (q (w 0x27c438a4b398d3e 0x1c3405249f1800e 0x2cee09184de8e1b 0x111c2d04b3d896e) (w 0x14a42a44b3f8d42 0x2d0e2a985949683 0x2a424f5c49b13d5 0x106c2254a91864e)) (q (w 0x189e24e86268897 0x1132224c41b0891 0x126c29d444d8836 0x14de24d85368a77) (w 0x10e229ec49b0a79 0x106421a44398832 0x130e20e84c2886b 0xa22146c0510519))) (q (q (w 0x144145428980a2 0x251619289448517 0x51a0a1c04f0285 0x13c0a24147809e) (w 0x1ee026807a828b 0x1f203cc04d00f1 0x106421b407d809a 0x282e24d8a0a886f)) (q (w 0x24da191c49d0645 0x11c09549378d02 0x4b6023812c8257 0x1102250c48f0941) (w 0x12c22144418096 0x111602584448887 0x1482031c04500c5 0x124c28f45218926)))) (q (q (q (w 0x184624a86108a3f 0x9c2309c4950c25 0x11c09442718092 0x9be024826e8253) (w 0x23fa139c04904e5 0x1dc4a648ff8b76 0x25be2e7896e929b 0x276a4d7c5d1135d)) (q (w 0xe044de49db86da 0x275e1c089d6937b 0x27ca4f7c41b13dd 0x171c2c049f38b5e) (w 0x2d161aa8af88b03 0x2cf2539c50514e5 0x16cc4934b3d89f2 0x25d64c28974924f))) (q (q (w 0x27623b8c4950ee1 0x1b9c50249858702 0x28160078a2293b3 0x2bea511c04714cd) (w 0x1bdc0034a67968a 0x1e37c80068def 0x29237cc70b0149 0x1c3c05247078e0e)) (q (w 0x1c2e3aa8376814b 0x11b21bbc75706ed 0x1e242af446d8eea 0x1c3e3cd871c8abf) (w 0x1c1a38ec79b0e81 0x1e743c647078f36 0x1bbe3ce86ee8e83 0x1c2a3aac79d13a1)))))) (q (q (q (q (q (w 0x1e643b4470b8f3a 0x1c5e3cc87168eaf 0x1cea399c7990e65 0x1e5437b473b8f32) (w 0x1da63c2876a8def 0x292003c785000d 0x1e1423640a58f0a 0x1c163af870488db)) (q (w 0x1c9238dc75f0e35 0x1d7c39747258ebe 0x1cde3af87368e5f 0x1d2239fc75f0e7d) (w 0x1d7c3a947498ebe 0x107e20f801a8ea7 0x6a20cc4190035 0x107400d447188e2))) (q (q (w 0x106e20d801a883b 0x6a23dc47b0035 0x22b400d475f8f7e 0x1dd6457801a8ed7) (w 0x6a3c2c8ab0035 0x20ac00d4789908a 0x1e5645c801a8f1b 0x6a3ccc8b50035)) (q (w 0x22dc00d479b901e 0x1efe458801a8f3b 0x6a407c85d0035 0x21cc00d482b9132) (w 0x1fc63f8801a908b 0x120200dc8b30035 0x3c2404017802e 0x6600c8480801f)))) (q (q (q (w 0x1102240c7c10901 0x124422144418922 0x111624884448887 0x112a3bac7cd0ee9) (w 0x1264224444b8932 0x113624c844c8893 0x106a3e0c0511289 0x10c3af441b80a6)) (q (w 0x1dae3e5876a8ebf 0x27ba240c7cd0901 0x1f143c2485d8932 0x1e263d687888f0b) (w 0x1e523c6c7a90f19 0x1f643cc47958fc2 0x1e6e3d2879a8f33 0x1efa3cec7dd0f39))) (q (q (w 0x1ec440747a58fa2 0x203e3de882a8f7f 0x1fc2415c7b51089 0x1f5400d47f18f42) (w 0x211634c8b3c8037 0x96a439c6e514cd 0x17f43018019001e 0x24a12dc30505fe)) (q (w 0x1dd405a48998072 0x11ea455c2c9059a 0x19b42d4418b8316 0xd941d745a58b4a) (w 0x200c112881a8b53 0x22be1c383da915b 0x264a458c5570cbd 0x19c06b48b38ce2))))) (q (q (q (q (w 0xe0435c83d4916b 0x1af40c583d6916f 0xda41b5891e8317 0x251625880d69173) (w 0xe1c23d499380e6 0xe044ce49d18712 0x13ac350844a933b 0x1af428c49ef89d2)) (q (w 0x2bee33183d694cf 0x2cf61c48ac1002d 0x2d161668b210031 0x1a8c1ea82cd0515) (w 0xe041db83bb0cd6 0x2d1e1a6840c876f 0xd0c1a98135076d 0xee21dbcb47081a))) (q (q (w 0x8e413b820d0cda 0x24825a4c381059a 0x159c2f74b4b8ed6 0x18a43c34b4d8c42) (w 0x6ac28f80c1169f 0x2d465458409080e 0x2d4e12f8ae90761 0x2d5625986e30c95)) (q (w 0x2d5e25986e30a9d 0x2d6646687d31241 0x51e0de80f1028d 0x20d25adc82f1241) (w 0x16825aec8e50b7a 0xf1a5afc69b0c42 0x99415e83ad0c9a 0x1a4c1d642bd86da)))) (q (q (q (w 0x15fc243843696c3 0x1bf42224b638b06 0x8441504b658922 0x9845114b6784c2) (w 0xaf61f882bc96d3 0x1e6a5b4c26516d1 0x255a5b5c019002e 0xeb25b6c019002e)) (q (w 0x1a4c1b689db16d2 0xcd42034b6f87ea 0x5c00c878896e3 0x674085818e96e7) (w 0x1d1c160418f8342 0x10f42744b75800e 0x12fc00c841c96ef 0x13a42758053097a))) (q (q (w 0xdfc085839a96f3 0x2df608981a096f7 0x2dfe1be823f0731 0x1d160ba87450581) (w 0x6400b800f101d 0x5c00787be9703 0x3c5b94b838032 0x12e408e80e696e7)) (q (w 0xafc2ad820081cf 0x2db60078b6c970b 0x16cc5c3c5530b2d 0x110a5c4c69704d2) (w 0x15da5c5c6f90eae 0x40c48a4b8d8846 0x2e461bc8398971f 0x6400780171055))))))) (q (q (q (q (q (q (w 0x108c22d4b9390f2 0x2e5e0748144972b 0x15d25c1c8631705 0x1be25ccc5530b66) (w 0xe525cdc3ed07de 0x1140aa4b9d843a 0x87456f4b9f808e 0x2dae0078b6a95bf)) (q (w 0x2e025d0c5ab11ad 0x4641e04b81913e 0x17142be4ba384be 0x10b454e4ba5885a) (w 0xfe61fc86ce953b 0x1e325d3c0eb022d 0x2ea60078019002e 0xe5a5d5c3e50d9d))) (q (q (w 0x20c45d44bad84a2 0x155c264865e9753 0x1b2a264c373042a 0x72a5d7c4950926) (w 0x6ac3674bb195e2 0x10ac2684bb38352 0x1c243b086ef0972 0x6cc1fc4bb58e0e)) (q (w 0x27c409643f98d62 0x2ee625b84b9176f 0x1ac45d983f902a5 0x2eee3bf851e87f3) (w 0x2ef619983e1080d 0x402b812d02a9 0x1c343b087190856 0x10225dfcb9f0e0e)))) (q (q (q (w 0xa7a5e0c1c507c6 0x147c3674bc3865a 0x2f1635883f514c2 0x2f1e39c877f04e6) (w 0xac5e4c6ef0e71 0x15c01582a49797 0x2f3e1b9891e979b 0x1d841b988b10855)) (q (w 0x2f4653f86ed121e 0x2f4e20e841f0cfd 0x55a5eac3790735 0x165a5ebc047008a) (w 0x1841504bd98ab6 0x2f761f28b7097b7 0x2f7e427825311c9 0x2f8608581130fe1))) (q (q (w 0x8614f80210545 0x2f8e11f8a2f0031 0x2f9602d81c702b1 0x255a5f3c1b102a5) (w 0x2fae0858be98226 0x1dca5f6c2150ae9 0x4641dd4bef9172 0x2fce256854a97e3)) (q (w 0x152a5fac68b13d1 0x10842c24bf78952 0x2b845a08b1697f3 0x182c2f74b4189e6) (w 0x2ff653282a297f7 0x54a5ffc3790771 0x46e28280f90236 0xeba600c0e30799))))) (q (q (q (q (w 0x132448f4c0387e6 0xa92602c0f901fe 0x3d40a88397041e 0x3026048848a980f) (w 0xfe2605c2730545 0x7c41514c0d8d0e 0x304648f8c0f854a 0xa92609c08f0081)) (q (w 0x1b7260ac057044e 0x2240c74c178a52 0x30662968525016a 0xb925cac0611729) (w 0x306e10882bf0102 0x10dc60ec5650b09 0x3086294854a983f 0xeba611c1c70df1))) (q (q (w 0xa7a5b4c3ad16d2 0xd7a612c21104c2 0x28c2538c41314e2 0x309448f8a3180ae) (w 0x30a62848548984f 0x30ae46887d71211 0x161449cc0f51271 0x1eac4844c2d872e)) (q (w 0x2e7c4844c2f9092 0x15842e2857e9863 0x2fb62ab8bec9867 0x10aa50fca1f0f65) (w 0xdb45e24c35979a 0x30de1bf882a978b 0x90c3c4810b1009 0x2f541cc825704a6)))) (q (q (q (w 0xbec2064c3986f2 0x18422c4c3b872e 0x42c089801a987b 0xfc44844c3f9032) (w 0x16c02b8b6907e6 0xfce0d683c887e3 0x12e41f8812d0362 0x13444b9865d0ca2)) (q (w 0x1bb438d87610856 0xfc602b850514fe 0x2da62068b1506a5 0x1b32620c06108ad) (w 0x23b2621c68707ca 0x1162622c8e50dc6 0x2d943bc80610942 0x13441f18707177e))) (q (q (w 0x1a2c3468689078e 0x2f945cf86530ca2 0x28bc21b4b658a0a 0x15fc5dfc63f0b9e) (w 0x44c623c5650b0a 0x213c5ef8397187e 0x1e52624c6811032 0xe5c0858113188e)) (q (w 0x1b8c42a881f04a6 0x310c62286811892 0x1ab42fa85db0be6 0x1b8c46c4c498be2) (w 0x312e24a88cd1886 0xcec626c1c70815 0x31463e98908989f 0x2cba629c7df1211)))))) (q (q (q (q (q (w 0x52c484804b09c2 0x1a1c1f284090d9e 0x131c62886e318a6 0x2f046258c4f1862) (w 0x1ab45de86c31892 0x94c1cb4b2f8a0a 0x25cc08f8bd09893 0x1b3c02b851f096e)) (q (w 0xfdc281815302b2 0x30343438c310396 0x1dfc53f872f0a0a 0x154c5e34c4b8eaa) (w 0x247c1ba84b90cbe 0x3040ac4bc7982a 0x44c623880e982b 0x1a0412983970216))) (q (q (w 0x17d42f98843114a 0xdd46004c478be2 0xb8410f890f1803 0xa8c1528bc70bf2) (w 0x5640aa80c1181e 0x3034625809b00b6 0x1d5453f86870a0a 0x1e3e236878f0ee6)) (q (w 0xf341e381af02e9 0x243c1b9865f03fe 0x1e3c07c80ff098e 0x1a1c6238a7f0e4a) (w 0x203445186e31152 0x2cbc44e87bb0d86 0x2f1443e41ff8d5a 0x2f1c47286811872)))) (q (q (q (w 0x5640608c0f0546 0x3034625809b00b6 0x1b943bf88e90d0e 0x100c46687550ee6) (w 0x2f163748505173e 0xe7c1bf837d0f29 0x6843408253011e 0x2f1e40f88ed10aa)) (q (w 0x20fc606c6811871 0x1b341fa8adb10a2 0x2f1e3728bc70d0e 0x207c42a8c3b0341) (w 0x1d4419f4c3b8d0e 0xf3e1fa83ce867f 0x21f23a8c3f50d99 0x30e434386cd07ea))) (q (q (w 0x1b9447288e90d02 0x17d42ed85f30dd2 0x13244874c398d5a 0x1f4c4668c3b14fe) (w 0x30ee07a86e90dca 0x30ec5e384950edd 0x2f1407a80f901fe 0xdcc15f83cc978b)) (q (w 0x3fc0cd890f02e6 0x29fc3c780f501f2 0x1f4c466881911d2 0x100c5e286e90dca) (w 0x1ab40ff890b1872 0x2f161b683a083ff 0x313c62185db1211 0x216c4368bbd1782))))) (q (q (q (q (w 0x218443386e90dc6 0x1ab459886c30f5e 0x30e610986ee978f 0x24220ffc1ff178d) (w 0x101c2ed8bb30676 0x1a1c1f28c430812 0x1b0c3fd86e31002 0x1fd43cf86ad177a)) (q (w 0xdb41e74bc78fde 0x15945f0839e9877 0x1fea625c6810cf6 0x89c5244c558dd2) (w 0x94c1cc4c578852 0x31545e34c598d02 0xdf45f441ff83fe 0x2f1e1cc839706fe))) (q (q (w 0x1a8c2b482850b45 0x255c0c08b6c97d3 0x6840cd808f0122 0x2fa20c0c88d17d6) (w 0x23c0d04c5b8b92 0x46e0e2811a98bb 0x159449b8bbf0b09 0x94c1cb811317d6)) (q (w 0x22425dfc6030d02 0x7fc4f688970dc6 0xccc1f6840698bf 0x7141f7840898c3) (w 0x225c631cc611212 0x222c3db88910dc6 0x319e2f98c65989e 0x31945df85f51081)))) (q (q (q (w 0x224c44287ed1016 0x7fc44287ed18ce 0xea41514bbf98be 0x3196374889098bf) (w 0x4b25dfc1ff177e 0x69c22c8895087e 0x28a428184a10b86 0x1084215858700c2)) (q (w 0x1df438a87610be2 0x2a1c44986c31472 0xdac1b288b90dde 0x84c11286570cba) (w 0x2f94592820f0446 0x40428287b7072a 0x319e1aa83d28efb 0x31944424c699082))) (q (q (w 0x1fb45df88590efa 0x14a461441ff83fe 0x2e04048818e977f 0x13c2614c5250a5a) (w 0x116425e8119087a 0x2e0434e80611452 0x12b425485131136 0x30a42a58549093e)) (q (w 0x2b2c1a28c189853 0x158c2c24c658a96 0x108c452868104a6 0x226c030845b0842) (w 0x17f4632849f095a 0x1ef444f85051852 0x197425c8ad89853 0x1594635cc2d15b3))))))))) (q (q (q (q (q (q (q (q (w 0x2f7c3408397187e 0x1c8c2ef85f311ca 0x1f4c466870d18a2 0x562636c5f10d5a) (w 0x15c5e683cb080a 0xdcc1ba891f02ea 0x1c8c56c84d10cbe 0x2e7c5b286f90e1a)) (q (w 0xdcc1e64b658a0a 0x1be448f8173179b 0x312440d87d70336 0x2d9407a80f901fe) (w 0x11ac2ee85df0be6 0x25dc3b54c6f8d5a 0x31c61cb810b0226 0x1a2c2568c211191))) (q (q (w 0x15b4211865f1176 0x14a454b4c2189a2 0x12dc2c988c911aa 0x125424886510cb2) (w 0x305a328c6630cc2 0x23544648a978c36 0x15b4329859309ba 0x125424884d11842)) (q (w 0x83c6384c218926 0x308426286511492 0xb0463546518a0a 0x44c3b581ef0aca) (w 0xe5c387871d0216 0x17e434082530f16 0x30c440986511856 0xf2a328c5f10a0a)))) (q (q (q (w 0x1d2415182c1080a 0x114024800517ae 0x66c0b9890914fe 0x1c3e3d18908800b) (w 0x2b3446a471d800a 0x83c17d84ad12b2 0x114c1cb81a11176 0x1c7424784911026)) (q (w 0x3d42678c491856 0x31b43568c6f0ca2 0x14146278bbd1782 0x247c0ba8bcc8ca3) (w 0x1c8c5b280f901fe 0x1c342ee85df0be6 0x21243d58c2f0df2 0x2f04328871d8d5a))) (q (q (w 0x247a328cc4f177a 0x15dc610c7730aae 0xe5c452820f0be6 0x3e407f84cf1892) (w 0x228c4218c2901ea 0x194444e87bb101a 0x12328c90b03fe 0x1ab43878c3101ea)) (q (w 0x14145e08bbd189e 0x125462188d8800b 0x1c7463780049853 0x30a46278bbd1782) (w 0x176c62140058d5a 0x12a460f880e8e3b 0x152c0858113095a 0x146c34082531892))))) (q (q (q (q (w 0x176c2f986cb114a 0x30143c74c6b8be2 0x1a1c635876f0ee6 0x203445188431152) (w 0x1944002889d0f76 0x1648586ad03fe 0x10842e784531175 0x90c2b285850afe)) (q (w 0x1946248848f0d02 0x1e3e08581130ed5 0x3c41e0869f11b1 0x95c14f876b04be) (w 0x1e3c0cd8397041e 0x204c43b83790ca2 0xee2328cc071862 0x19423c7c29f04be))) (q (q (w 0x2dc4615840b07be 0x2ef45e0833517ba 0xfc2328c505189e 0x14140ac81530a06) (w 0x3fc60d891e87e3 0x72c19783f101f2 0x1cbc38287730c52 0xdd44874c0594fe)) (q (w 0xf2c1e48057057e 0x69c0d481a502aa 0x306e53f850507e2 0xafc1e681af078d) (w 0x3e407f891f06e6 0x55215fc7731836 0xdd407c83cd01c6 0xa94170821f121e)))) (q (q (q (w 0x301402d8337181e 0x22743dd8a7f057e 0x142fb85f50ca2 0x242c2f885050d5a) (w 0x194632c8596800b 0x306e51481a70a05 0x300e1b681211805 0x15ca516c36d1459)) (q (w 0xc4c3b84c6b8aaa 0x72c60d842a98db 0x1bb41f887290ec2 0x31be2828b9f0eaa) (w 0x15c0e581a702a9 0x1ca45cf83f118de 0xf22637c5050eaa 0x19740d48c71834a))) (q (q (w 0x31bc39484d10396 0x14145cf875507e2 0x31ce129858498df 0x31d604f81cb17ad) (w 0x31de18d8313053d 0xdd463cc4b90cbd 0x87c600891e98f7 0x303c152815505c2)) (q (w 0xfc463780c100b6 0xfc62828b9f0ee6 0x3012600c7650855 0x1ca42828c75057e) (w 0xcdc60842bf8eaa 0x1dcc15f809700b6 0x7fc2088004980b 0x22c61b988b0800b)))))) (q (q (q (q (q (w 0x1d0e3a187910c21 0x197421b80910e41 0x16140898c2d0b9e 0x94c6248c4b0afe) (w 0x17d43fe87e70d02 0x1c862f886ad0be6 0x30461f18c710811 0x1fe460b8141133d)) (q (w 0x1a7c1e0811917ea 0x267e3fb87a106f2 0x97c4cf83df0fd5 0xf9415188010a42) (w 0xcec20584070176 0x2ef43cf8909016e 0x1fd43aa877f0ff6 0xb040d283ca933f))) (q (q (w 0x30445b8840906e6 0x29fc3a4899f07c6 0x1b0c3908bbd0fea 0x6963f786ad0fc6) (w 0x200428d86871755 0x6942798b410a92 0x104435687ef0ff6 0x1bba002c1ff000a)) (q (w 0x3e407f8175179a 0x17742ef85f316ca 0x2f0438489090e3e 0x218442d8c4f177a) (w 0x1ab459886c30f5e 0x3e407f8c04834b 0x1b0c2fb85f507e2 0x2b4c41e43cb8d5a)))) (q (q (q (w 0x2cc443088670796 0x69600281a50806 0x20043fc8a970ffd 0x1fec37d868b0d12) (w 0x1e7c3fa87e9139e 0x160ff8005034a 0x30640a282810781 0x22343dc85290a5a)) (q (w 0x69634f837d002a 0x152c25488870db5 0x696446869f034a 0x223c2a5852b031d) (w 0x12dc23984a90122 0x161461685cf086e 0x1a043018565126e 0x1b621e5c23f001a))) (q (q (w 0x6041f8c6170d6a 0x24120d2c69f034a 0xbd42568643169a 0x319430b86b505f6) (w 0x6040d083970bfa 0x60644687b917d6 0xdc408d817701cd 0x243c62b889281cf)) (q (w 0x3d407381ef0796 0x21bc0c0823f072e 0x14143db81ff034a 0x1440588850fda) (w 0xf2c5f540e78e4a 0x2240d0411b9892 0x17cc08d889282ef 0x318a08dc7ed0a0a))))) (q (q (q (q (w 0x39c44b4181989e 0x7fc08d8a7f0302 0x1b0c442888b0f6e 0x143f688911016) (w 0x69625c84d08237 0x1841088c35121e 0x301c18c82a3053e 0x29fc0e287611212)) (q (w 0x102c2038a310dda 0x210419a85f50bee 0x313c44587b70236 0x1fb428286c3110a) (w 0xc54174411b800a 0x28c40e280811212 0x210419a840b080e 0x1bb453f870301ce))) (q (q (w 0x313c44587b71122 0x225c35587ed110a 0x1b04002811b0d52 0x127c5ca40e78236) (w 0x7fc20880e68237 0x285c10e8c6881cf 0x21643be81ff910a 0x1600287ed01ce)) (q (w 0x24da073c6e3182d 0x229445382f58ac2 0x19021e5cb2f05f7 0x2d7425687218c36) (w 0x1df62d688c311d6 0x221e40e810b0f39 0x2c0c2b08565007a 0x24161298c49126e)))) (q (q (q (w 0x1df43b7871d11d9 0xbec1e5890511a2 0x16b416e86c30be2 0x16f42e085b70d5a) (w 0xf2e2238a9485f7 0x241646e88c111ce 0x111c540499f8dc6 0x2a5e59788a4939f)) (q (w 0x25420c810b0341 0x15f454e82570486 0xafc2b08c33016e 0x229c4068843188e) (w 0x2cbc44e87bd1136 0x1a042f886ad0b5a 0x16dc17d890b152e 0x2a5e00285bd0b82))) (q (q (w 0x2b4e460844711b9 0xd82597c8cd18a1 0x190432184b30642 0x2d362b0861b0b46) (w 0x170444d8aad1145 0x213c2fa8b2e955b 0x2d3634d8b4c96cb 0x1f6c5cac5f51211)) (q (w 0x2d945a6885311aa 0x2ab46278bbd1782 0x17042de85ad0efa 0x21523bec5f10b6e) (w 0x314a38ecc2f0e3a 0x30a438e8bdd0bea 0x1ab46278bbd1782 0x1a1c55a86408e3b))))))) (q (q (q (q (q (q (w 0x22a445184ad17e6 0x16b43be871d1136 0x242c2f886ad0b82 0xbee00282fb152e) (w 0x200238ec6e30ff5 0x1fbc38e877d97ba 0x137428d86dc952f 0x268c22387f9096e)) (q (w 0x2d0430d8a81087a 0x1f9c3beca970efa 0x1ffc3f78561126e 0x16b417d87fd0fe6) (w 0x142db85c10b7a 0x1a043018c3285f7 0x2d7446088e717be 0x6824d1c6e905ba))) (q (q (w 0x90c05b8c3f012a 0x30cc54e82bf04ae 0x206436185f10bea 0x230447386810ac2) (w 0x268c42788cd16ba 0x16dc20186ad0dd2 0x21d215fc5bd0b82 0x1a3456b88810796)) (q (w 0xafe15f84108797 0xbec15f8c550821 0x17d453f42bf800a 0x5c007841a85f7) (w 0x305c45f8bf30a4a 0x2fa430085fb0932 0x158430d8b4d1502 0x13fc5df88e09347)))) (q (q (q (w 0xf2c48289a3152f 0x5a1e5c5ad0d16 0x18540198419085a 0x16842338a0308be) (w 0x142449d8447050a 0x231c4718561095a 0x291452887e111b6 0x268e34286870d16)) (q (w 0x15f23bec77d0fdd 0x2cc44344aad8cce 0x12b460b88be956b 0x180c54b861b0c82) (w 0x16b44cf89050796 0x268c47443cb8d16 0x16b434383cb152f 0x267c5df88648797))) (q (q (w 0x110c290886d09ba 0x1e1c38f8c4315b2 0x1c242ed85df0eda 0x2ef45e089090c52) (w 0x217c42d8867189e 0x2cc436187af10c2 0x16f42d68ab50796 0x141435685b70b82)) (q (w 0x126c3e88a708797 0x267e3728bf3177e 0x24144cf8a0709fd 0x1a1c3458a970b5a) (w 0x1b2c43649058b5a 0x152c4ec860b0a36 0x17c425686e90c82 0x218c42f886b10ce))))) (q (q (q (q (w 0x241459886c30f62 0x16f42d683cb156a 0xf2e35685b70b82 0x200238ec71d0e41) (w 0x180c38e86fb8df6 0x1fd43cf877d0fce 0x1ff42b087fb095a 0x16b42db87ff0b7a)) (q (w 0x1bea38ec5c10fe6 0x1fa43fd871d1562 0xafc1e5879f0fea 0x17ec5b642bf800a) (w 0x2fcc32085250c02 0x12b444686e30c36 0x1b0c2fa81808797 0x1ba420846fb8d52))) (q (q (w 0x225c37d88850e3b 0x24dc42088910796 0x1584444888b0f6e 0xf2e1e588908df7) (w 0xa6445c8b9b080d 0x313c1ca83910446 0x4041e5889703fe 0x222444a86fb10b2)) (q (w 0x1edc44587ed1126 0x16f42e085b7057e 0xe7a002c0050b5a 0x13e44b841ff8216) (w 0x4fc25f899a8533 0x2024089882a857f 0x207408988868797 0x20145bd87888df7)))) (q (q (q (w 0x1df612b87888e43 0xe5c1bf837d04a6 0x90c39048878736 0x29fa390c25304ae) (w 0xf242ef81750e4a 0x24160718725878e 0x159449b49718792 0x267e1298b029337)) (q (w 0x24924ecc3290511 0xcdc5114a078bee 0x2d9c1d882a3043e 0x16e434b82691432) (w 0x1a4c3674a7180c2 0x1b6254bc6a907d6 0x1a7c58446238c46 0x2b42558c6bb0dc6))) (q (q (w 0x1bba55ac3570956 0x1062568c36f06e2 0x245256cc383070a 0xde41de4b098976) (w 0x2d3625684689683 0x11025b2c1b90285 0x16542c982670dfa 0x2eae1c083ba8dfb)) (q (w 0xeba5e6c245141d 0x27f25eec36507d6 0x82416b49fd86ba 0xe240bf83d697d7) (w 0x2c161c38b04980b 0x2faa1c9c22f0725 0x12942454beb864a 0x1bbc3b38440980f)))))) (q (q (q (q (q (w 0x306633384e6982f 0x5c2614c3290db1 0x4aa616c0f50386 0xeb437b81b10e32) (w 0x1ab44374c358762 0x311e12683969887 0x28ca624c5610b4d 0x243c3b24c4b86fa)) (q (w 0x10fc2c947658856 0x315601f843698a3 0x224a5ccc2251731 0x19642c94c638aa6) (w 0x31a608c84e898cb 0x224a637c4b709b9 0x2992638c859044a 0x1c0c0404a6586c6))) (q (q (w 0x31542be4c758e0e 0x14e433e8b1498ab 0xa141e0453989da 0x255a63ec3830d46) (w 0xeea63fc24104aa 0x19b45264b139626 0x36c0944c818cf2 0x321612f85989907)) (q (w 0x321e019803f0569 0x32261ca8b370721 0x322e1f683ef1211 0x166a646c225053d) (w 0x6ec5894c8f84be 0x27141c74b138372 0x22e407b83909923 0x324e38486f90dde)))) (q (q (q (w 0xe541c780fd1171 0x325632a857281fb 0x325e1f586931305 0x1bba62fcc5f02ad) (w 0x55464cc0f901fe 0x1a5c0918aa89937 0x17cc10a89149553 0x327e32e84e0993b)) (q (w 0x255a650cad10e11 0xec2651c37d06fe 0x13f421f84e10cba 0x10da27ec6970246) (w 0x9844904ca58906 0x1dfc2904ca784ca 0x32ae10d838e9953 0x32b635585f50d85))) (q (q (w 0x2d2657c3510c85 0x191c36e84b30a5a 0x5f60be85189963 0x165a659c50f0009) (w 0x49421f891f03ee 0x186c34d86d8996b 0x14a437186d6996f 0x325664a86c29973)) (q (w 0x54a54ac5c31529 0x122421b4cbb8386 0x16041848cbd8072 0x2cfa65fc6030492) (w 0x33062b0893b13b2 0x28ba661c1cf0169 0x159c2d14cc586a2 0xd6c1584cc78c2a))))) (q (q (q (q (w 0x18542b38b3e9993 0x330e0ef8cc29997 0x247a17ac5c305e9 0x196c2bb4ccd8436) (w 0x196c4984ccf871e 0x334e28084d099a3 0x9fc66ac6a30771 0xc4c187859499af)) (q (w 0x108c28086d299b3 0x5c40dc816c99b7 0x337e09a816e99bb 0x1b62670c3eb1515) (w 0x195c3614ce38c4a 0x17dc673c38f19cb 0x338a675c22b19d3 0x15546104ce38d36))) (q (q (w 0x33b610482ae9843 0x15ca677c3650559 0x3242678c4d10cb2 0x1b0a679c5f70456) (w 0x2ca267ac6ab0be6 0x8744124b298bfa 0x142c0a14cf7907e 0x14a434e84f109ce)) (q (w 0x6420e841b0f4a 0x25da67cc481002e 0x28224bbc6810486 0x20545b54a09836e) (w 0x2dae1bd83d6902b 0x93c11e841b0b4d 0x34415a4cfb8ac2 0xe0c20d40d18562)))) (q (q (q (w 0x33fe019843a99fb 0x5ba2cec59d0895 0x1b6a680c16b005e 0x512681c5250d6e) (w 0x1acc1e44145837a 0x1c34391890902ea 0x1c8e03a82b8837b 0x117a682c0770571)) (q (w 0x11bc24b849919fe 0x127424d86d69a0f 0x342e30f86d89a13 0x29fa686c44708c9) (w 0xe1440747538ea6 0x121c21d4d0f8706 0x1e64085881a9a23 0x25e61be89789a27))) (q (q (w 0x345611d824b0f29 0xae268bc4870c95 0x346e0378d19849e 0x1a3c1f6860f0d99) (w 0x166c0fc826e9a3b 0x17cc30685e70e76 0x1a3c35489090df2 0x3c40a245e78aa6)) (q (w 0x347e13f83bc828b 0x28ca328c65109c1 0xc415b4a338706 0x1441de4d218562) (w 0x92c20e4d23809e 0x130c33f4d258476 0x34a635c86d89a4f 0x344e40d81131a25)))))))) (q (q (q (q (q (q (q (w 0x297a695c4271229 0x67a52fc5b10aa6 0x4fc2784d2d82fe 0x10842c14d2f897e) (w 0x2e1e2d88b869a63 0x2ae2699c67d09cd 0x14c2244d358702 0x31262e38c488893)) (q (w 0x34de33d866d14b1 0x25a2506c5d31419 0x1a8c13f85cd1a6e 0x34de352814492d3) (w 0x312269cc3810771 0x15fa624c27f0d46 0x138269dc66d0cc2 0x2c0c54c6598ca))) (q (q (w 0x122a0c5c389002a 0x216042803f05ee 0x236c00c80170f29 0x18a43c385209a7b) (w 0x109c11785769a7f 0x17c02c8920884f 0x13f613484fc9a83 0x1e525e2c3df1789)) (q (w 0xb441ed4d4396f6 0x444125839c9a8b 0xae4190828c9a8f 0x154c2d88b8c9a93) (w 0x16c02b8ca0971b 0x352e104828a9943 0x34f26a6c50f1699 0x1e5269ec8db001e)))) (q (q (q (w 0x6840cd808f02fe 0x112e029844a9a9f 0x2172226c0530899 0x122444c485d80a6) (w 0x328e1bd8ca29133 0x2db22cec0510b39 0x212c5b94b6d911a 0x2d7e2b38b5e96e7)) (q (w 0x332a5f0c10f17c1 0x1a946974ccb8b92 0x2fd627b8bf49a5f 0x2e9254ec6011539) (w 0xdfc0ff4ba58ac2 0x221e340888683ff 0x2932529c56114a5 0x1a7465c4a4d8d4a))) (q (q (w 0x354634f8ab89973 0x346a6a9c6e51a15 0x341c4be4d1b8ba6 0x293e2d88a4e9a0f) (w 0x1c825c2c3731709 0x171466047218d02 0x27de34d89f69983 0x2aa2662c6051989)) (q (w 0x171c67d4aa989ea 0x27d628689f499f7 0x2d12502ca0d1409 0x1e9c5ad4a0d870e) (w 0x1c3e409870e968b 0x2ee25adc8d918a5 0x1a546324bb9808e 0x2d2e3af8b4a98a7))))) (q (q (q (q (w 0x2bf2632c6910d95 0x1246534afd8926 0x23d634c88f4994f 0x32c2650c0451941) (w 0x11c65a4cb18dc6 0x126424e85a4996b 0x14402985a49aab 0x1ad435b8b6c9aaf)) (q (w 0x440c54d598d72 0x2c4e34f8b128317 0x32fa4fac6a513e9 0x1a5c65a4cbf86a2) (w 0x2ab633c8aac996b 0x17ba533c18314cd 0x356e16885fd0c2a 0x190a614cc290781))) (q (q (w 0x1a4c5ee4d5d8c3e 0x1a5c13483b097bb 0x8e45474d5f86ca 0x2ce26b0c3870ad2) (w 0x2bc40e44d638a36 0x2624671828895e3 0x16942d086730ad2 0x84c48f4d658d36)) (q (w 0x43c1cd4d678446 0x35ae03081569ad3 0x21fa6b6c5b3140d 0x2a326b7c8ed07d6) (w 0x2afa6b8c10903ba 0x20c0d04abf897e 0x17ae2f58b208107 0x1af4590c18307ad)))) (q (q (q (w 0x35d616482fe9ae7 0x22ba6bbc5fb0afd 0x16dc15248af8d76 0x35ee1b382ac9af3) (w 0x1e5a6bec6730db5 0xc743654d7f814a 0xdf461b4d818d9e 0x360e0478308986f)) (q (w 0xe7a6c2c6e910f9 0x3d44964d878486 0x108c2808cf09b13 0x27b26c6c5bb1b17) (w 0x36142084d8f8be2 0x36140f1887c9b0b 0x364622584f09b0b 0x121632484850c85))) (q (q (w 0x354a6c9c6b91aa5 0xb1c17f4d958cee 0x36662f8890a9b2f 0x315a6cdc0910609) (w 0x27444e04d9d81fe 0x2d824e0c1830d7a 0x1b2426e4b6187ea 0xe842cb85990cb2)) (q (w 0x9a421f869909f6 0x181c00c4d9f8b72 0xc14302825a9b43 0x368e1b28a6084b7) (w 0x15d26d0c5ff1b41 0xc1417f85f1041e 0x358613c8d609b4b 0x344e080911419)))))) (q (q (q (q (q (w 0x16f46464a0d8026 0x3ec4f88c82991b 0x193c1d649f18206 0x14a42244da78cb6) (w 0xecc32983aa9b53 0xece1968a4a8757 0x344e085fd0031 0x1bcc1824a4b8026)) (q (w 0x64457817b1496 0x344e082cd141a 0x1bcc58348af8026 0xb3450683d902f6) (w 0x22e2457c8af0026 0xc841dc49c18206 0x27b446d4a099412 0x22366cc888c941b))) (q (q (w 0x3422525c36d16c1 0x1a6c3704b078d36 0x2d8624d849d0d72 0x13cc2808d071179) (w 0x5fc08987749a13 0x28326ccc19d0342 0x235c44685f116c2 0x36ae59c8a0c96c3)) (q (w 0x36b61b8811d0761 0x18ec6d7c97b1419 0x1b7446d463b8be2 0x36ce4bd88da9b63) (w 0xe5c0b2802f00f1 0x22f42108d0708c6 0x2e64527857310c6 0x154c24c80ab092e)))) (q (q (q (w 0x59646988310b66 0x233c2a18d991029 0x2e6623b847908de 0x2e644318ce51649) (w 0x341c23180770fee 0x293c2b988bd0842 0x17c424c84970b5e 0x17c40b288d30aa6)) (q (w 0xbdc44682cd0c06 0x5961798aa705f2 0x592179c6e51419 0xbca0b2cb610c76) (w 0xbce2f88daf0be2 0x6a41f3821f18e9 0xb9c17488790172 0x236c59c840b080e))) (q (q (w 0x127436183350d52 0xbde3e4848d0936 0x1b7417cc6e3119d 0x27fc46d849b093a) (w 0x27b417c88da8c77 0x127431d832d0c92 0xbdc41885d1092e 0xbdc6d5887885ef)) (q (w 0x212c30482f3113e 0x11bc24e888d02ca 0xaec2f884790936 0xbce2e58d5482cb) (w 0xbde2e8824d1991 0x25f217cc3391211 0x36c1d8463b80ee 0x2a9e10789f2911b))))) (q (q (q (q (w 0x1aa45b68b3911b5 0x126c237849d0d5a 0x2db25b0c47708f2 0x1b0c35386ad07aa) (w 0x2e6623b847908de 0x2e6433886770dc1 0x363c46d849b093a 0x292a0b2c1650be2)) (q (w 0xb743044b9984d2 0x12743438db098eb 0x43c5ea4ce58936 0x1ba40f4854a9a0f) (w 0x366624b849b119e 0x218c6d5c37912b9 0x184152820f043a 0x17dc46985cf117a))) (q (q (w 0x25ec46d832d13da 0x16b437483551096 0x1ba43238d990fee 0x233c24b8165093a) (w 0x1b9436e497b913e 0x234c50888629b33 0xa7c1078221043a 0xd54425832d0b5a)) (q (w 0x36be2fb89f29423 0x11bc5258a1116d9 0x36cc508c47708f2 0x21e42e188d704d2) (w 0x2c1c5064db38dd2 0x17dc1108a1b11ae 0x1ba443c8db311a6 0x28361aa884b065a)))) (q (q (q (w 0x127412f82691741 0x286e33586730932 0x283450d8a111b61 0x1ba443c849b093a) (w 0x25ec46786e90c8e 0x227c0b28497093a 0x2836122839692f7 0x233a508c2471b05)) (q (w 0x20c41ad86470dd2 0x125c24e889f12f6 0xbbc1ea497b82ca 0x43c6b483970cc6) (w 0x9a41d54a1b86f6 0x127437186dc960f 0x70c2a54ba18936 0x126c196863f0816))) (q (q (w 0x176c57e4d83892e 0x22f462888d69b63 0x17cc46985cf0b86 0x36ce2d685dd0bb6) (w 0xe7c18081131155 0x2c4055868104a6 0x7742a340b18f9a 0x17cc0c087f70a16)) (q (w 0xf945b680b111a6 0x11bc4658b511a5e 0x11dc23c84970936 0x233c3e48499091a) (w 0x1dd2058cc6106f2 0xdc11f807d1576 0x43c3a781a1072e 0x36cc0c087f703ba))))))) (q (q (q (q (q (q (w 0x1234055849b0162 0x236c14781650f92 0x2c64678d831742 0x6043408d690fed) (w 0x212c2fb8cad11a6 0x2e8446d88150162 0x11dc23c846f0d86 0xde446787c9091a)) (q (w 0x1b8c46d40b196c2 0x212a0c0c68719ca 0x17444698351132e 0x1dd4676830099cb) (w 0x43c085811300f6 0xe5c40a82450156 0x33944cb884b048a 0x20c42e885d511a6))) (q (q (w 0x11dc23c846f0162 0x2d84467818102ca 0x304484407b92f6 0x10242ed83131766) (w 0xfac4ff86cd13da 0x12345d088db0d52 0x94c53e40b18f92 0x2c443c4b618d02)) (q (w 0x25ec467818100f6 0x1b2c1f7851e80f7 0x1dcc2ed8db30d9a 0x22e4655891e8163) (w 0x232c6d987730ede 0x1fdc0ee85470a16 0x11bc07d8101102a 0x11dc23c84970936)))) (q (q (q (w 0x27b416e87c9091a 0x2c2655cba111b6 0x22e43c086a9091a 0x27b43e48cab0722) (w 0x234a058cba111b6 0x2c0611782231602 0x2c04655c1030729 0x218c46781810162)) (q (w 0x3502058c97b00f6 0xdac20382a507de 0x8744a5833506d2 0x173c41888bd18c2) (w 0x33ac46d88d30ba2 0x16b43e4848d1742 0x218c058884b119e 0x1dd203dc97b00f6))) (q (q (w 0x2902058c2550482 0x323446947758d4a 0x2cc12f828b14a6 0xef24bdc83102ca) (w 0x2c469d4b018262 0x32361bc839c9743 0x15fa672c9ff10f1 0x2c42b28ba11832)) (q (w 0x13a4099841906c2 0x25f422f806d0c76 0x140427b88bd1196 0x2ac24d84f31a12) (w 0x19143e684990166 0x125c0b286410dd2 0x70c2a340b1893a 0x126e24b849b0816))))) (q (q (q (q (w 0xbca31dc89f065a 0x16d422c42f384fe 0x30c17988d7087e 0xfb443c89090176) (w 0x2ecc20389ff195a 0x1aa43e4848d0816 0x191419683511096 0x22f424e849702ca)) (q (w 0x17742a9876e85e7 0x1b0c20386c90b26 0x10fc26e86a9091a 0x83c4bd4879896e) (w 0x168412f8665053e 0x235c6aa8be90d46 0x2db450d886310f2 0x11bc20383e5102a))) (q (q (w 0xcb424c847708f2 0x170437188db0302 0x1914059836105ba 0x227c41880b10156) (w 0x125c0b286410dd2 0x22f41798ce5093a 0x18ec285850f1196 0x1b8c44f88db0162)) (q (w 0xcb446786e90302 0x59403d86410c8a 0x1062055c49d092e 0x266c5b084310216) (w 0x2cdc50b40b1933e 0x197c05888630167 0x147c26984b70a26 0x176c2f986cb11a6)))) (q (q (q (w 0x2db43c387550bba 0x2e6c40a86290e12 0x27b46278bb307ca 0x126c2058c61080e) (w 0x123423b847908de 0x1fdc19687cd0f92 0x1ba444f81810156 0x190437188db0d52)) (q (w 0x1ec32283511062 0x2c60b28497093a 0x101c65683ed1211 0x212c20581c7038a) (w 0x1b8c44f88db0162 0xcb43e4848d0dd2 0x59403d86410c8a 0x2ac3fb849d092e))) (q (q (w 0x464271407b919e 0x2c610482888157 0xe5a0b2c5570401 0x4340d04181821e) (w 0x76c20642f3811e 0xee469b83be88df 0x11e63408a5488ef 0x67a246c1250ddd)) (q (w 0x248224bc113011e 0x10fc26e449983e2 0x1c39a82308937 0x18ee1a683d2893b) (w 0x11023c3c1db168d 0xe0452047c98eae 0xf7c20347cd8d4a 0x20c61c083bc8fef)))))) (q (q (q (q (q (w 0x117a425c3e50811 0x115a431c5c9095a 0x33c03c4879887a 0x5d44b3812c819f) (w 0x1aec6ad40e381c6 0x129c234489f8ace 0x3432253c069085e 0x240245ec06f085e)) (q (w 0x1ec05a48cb80f6 0x233e03d8984816b 0x9b2469c07b1279 0x1ec1af426d80f6) (w 0x235e03d89e086bf 0x26d2379c07b0de5 0x1ec43948db80f6 0xede03d83b690e7))) (q (q (w 0x2de200cc07b0031 0x1ec1a9490180f6 0x248603d8b3c86a7 0x3a00bc07b002d) (w 0x1ec5b4400f80f6 0x259e03d8be2927b 0x330a4bdc07b13f9 0x1ec658497d80f6)) (q (w 0x14e603d8538930b 0x96a4dac07b19f1 0x1ec6d0425b80f6 0xd6603d835893c3) (w 0x22ba4fec07b1411 0x17c42bf407b80f6 0x2acc56f8820915f 0x205c34a881c9413)))) (q (q (q (w 0x295630d85a29437 0xefa56fc2030511 0x83c4574b3784be 0x2cf62f88710915f) (w 0x239a5a3c1b102ad 0xefa5b4c8e5149e 0x15225bcc04f00a2 0x187c05a4ba19196)) (q (w 0x1b6c36c853517c7 0x306600c878497d3 0x2a024e7c5c9139d 0x17243204cb18b92) (w 0x2a544704cc38c36 0x24c446f4ce58892 0x33e63298ce519db 0x39a562c5091589))) (q (q (w 0x186c65c40e78c36 0x186c2e48d649a13 0x294a686c6e5088e 0x3c3ce4d378be2) (w 0x26226a0c0170032 0x194c67649898c36 0x16f44614d558d16 0x194c4984d5b8b82)) (q (w 0x3c00c801a9acb 0x643d24d83802e 0x33f26d0c00f002e 0x9ec05a4cfd870a) (w 0x36d60c18d829b67 0x9fc2d38d2119f9 0x22bc3614db78cf6 0x22be3268653071e))))) (q (q (q (q (w 0x36e6344868b11c1 0x16aa071c1ad01c5 0x32e20d6c6210ace 0x186c2d245678eee) (w 0x21742d147778b96 0x172c2b3485d8b56 0x148c69e45678c36 0x31b62ed8c6c9b77)) (q (w 0x1b826dec27f077d 0x1cc05a4dbf8a6e 0xa1c09a80b49b83 0x370e69183b90776) (w 0x108c6e2c64f0aed 0x3ec61c4dc7844a 0x194c1c8838f004e 0x26a613b89a89873))) (q (q (w 0x169a6e4cd2311b5 0x3543214dcb850a 0x7644a340d58c82 0x79c2a6494786ae) (w 0x13ac33a8be9095a 0x142c29484e90896 0x189442e4dcd8272 0x372405a867b0c4b)) (q (w 0x25ec47d4dcf84fe 0x26d600789b49ba3 0x3c00b80190f31 0x375600b87f09ba7) (w 0x304a6ebc42d0b05 0x14bc36b4c13821a 0x172c657452f8d6e 0x7940e980b4995f)))) (q (q (q (w 0x376635c8c0483cb 0x2692576c6b515d9 0x133c43c4ddb826a 0x199c0b48a4d00aa) (w 0x14041c888af01ea 0x238c52881390ca6 0x1a1c54c88010d16 0x20ec47489a30b82)) (q (w 0x4e42b085c31b7a 0x200434588e314a2 0x233a4d1c6871532 0x35944764947928e) (w 0x36f24d1c6871346 0x142c4744d658272 0x29446b2883b1346 0x1a2c4718a991002))) (q (q (w 0x1a1c47449a38d0e 0x37740ee881e9bbb 0x1a1c54c88011346 0x377654c87fa9347) (w 0x37726efc05f08b1 0x1a2c3fc89a301ce 0x194c1c74ddd9532 0x191424f84529bc3)) (q (w 0x379634588dc9bc7 0x107405a84a7001d 0x14414382850a6a 0x24ec5758b5f097a) (w 0x111c4fa82bf0b8a 0x1bcc6f144a78272 0x213c26785f10a6a 0x199c4a586c309d6)))))))))) (q (q (q (w 0x2a544578d57087a 0x17041c8861b0b86 0x4e42538af31182 0x268c32686530d0a) (w 0x21f46f285611bba 0x14d66aa84a78d1a 0x2a02457c93110fd 0x230456985c91902)) (q (w 0x23941128dc50846 0xa3c4d1868b16ba 0x21f429a84a71bba 0x77458c44a78d1a) (w 0x205c4d1868919ca 0x1a2c3298ced0d16 0x25ac33a8d088a6b 0x14d4294813912d7))) (w 0xaf39346 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,837761900406308905),(3,1823976541990731780),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,123156175143044),(16,468400752277372933),(22,77380661420835825108852808),(49,9740061028098951421956),(50,9445777926758532939921),(60,756688309946753156),(61,102815948365981),(62,900812294115631236),(65,720662261975359621),(66,62871706564247692854304901),(82,14942214005766452543494),(85,5571448186699267104838),(88,819750801170038951),(89,14646953513345932795910),(90,95668115996806),(95,3837319124235667931153),(103,756693258285949060),(104,1044928033423917201),(106,1153052362330144913),(113,47282624094231),(115,140203236532439),(126,1787958191540346886),(141,63170211452543651740459033),(148,10256632915856673923090),(149,10256777031044749778962),(150,10256777044239291965458),(161,819742003801809042),(162,117658147291287),(163,117659959255191),(176,53198971810228306418278551),(178,3726467505962992566307),(187,779210707002622097),(190,9224371956382669463709),(192,99516809453721),(196,35667370430758769427669033),(197,14698373267),(199,65893320173032214063456396),(210,48383075188755),(214,9408947492308324499622),(222,1582181471483202401127201115340806),(242,869290396399902854),(255,1098977825887854739),(301,65893098789592479042961548),(302,574473093641755076055350182020),(309,1004372544080232558),(310,1013405584475758726),(311,10846928735012546469922),(312,10847144907794660253730),(313,10847144912193109418018),(324,819750800968704162),(325,1035923583082487970),(326,1035927981531652258),(332,47833319415828),(340,55315034770457620072530057),(342,55528894382125),(350,265742617739108393),(351,8523368657784315240595),(374,737829794609565677363315097612),(377,779210707002663045),(378,127008962420909),(379,1031430429688012966),(380,262466864780280534803291553798),(381,224307687571501),(387,8707786535833684967581),(401,1076457628526428294),(415,14905257468874591666192),(425,869292046472691846),(428,869292046204256390),(431,106114751643782),(443,122103647846613067556470802),(457,454892702778163205),(459,12148048020),(464,463904850171019305),(469,34088551759894),(473,797228950245154852),(475,58337570702943275355152518),(479,12282282134),(485,6715430083433273114678),(487,38387896044061079367925786),(489,792728652910952501),(492,12550750362),(504,140754603131115),(505,4501284809600976281623),(508,38387748600715076633305108),(524,887298196832829572),(525,109412279795844),(526,950348591616016516),(527,1022406185653944452),(531,3837377684774920298501),(538,125358017413317),(539,112163609419908),(540,125357748953220),(541,125358017388676),(544,179226167279687),(545,179227241021511),(546,179227241136199),(548,14362935495),(549,15436677319),(550,15436792007),(566,27179958350),(567,106114684526745),(568,923326993851793540),(571,824256599485014168),(572,1031423832416952468),(573,986377388634980484),(574,1058434982672908420),(576,128657491853447),(578,1153052362061488304),(582,118780171758322814623465476),(587,815246650847215749),(588,1582141851356836483475150779498500),(589,35667112131297494145056841),(590,128759063745601487286313205764),(592,22549241872),(595,8523404687125586026537),(609,119861130453138),(612,302093036734689081968336068629),(620,9076870067985375895718),(628,999917878962077846),(631,1013420430030217351),(638,3800421132487614603289),(639,126457260343401),(641,328785314934104084),(655,192420910907422),(656,192422991355934),(663,9445881518900173824215),(666,69823768081432445020708905),(667,1008928926708973726),(668,628947897159993720095179726998),(669,1144037465621446814),(670,1144036915530088606),(687,14905446649199623692322),(691,77078097838972098397413542),(704,8707903660212067082409),(707,1062977070777794724),(718,128106528039079),(722,1071984270166769830),(724,531458844581601302),(752,499958389490360388),(754,486445941139251236),(755,172880558254998980004399468036342298050566),(757,130307900006578),(776,1648378493627318318),(777,1648386740300103726),(785,9445881521099734081711),(786,631423777496863933121885970598),(787,1144045712696983726),(788,15089787958356128956422),(797,7121222428106892509237),(808,292185285143085369019565654038),(872,69826371108926),(873,48383075459092),(878,140754603065566),(879,62870636635070971071570060),(885,247601307516997993676629131268),(886,26106216526),(887,1769933346462285828),(888,23556079694),(889,97318390186118),(890,1254513719845685608452),(891,1805962143481249796),(892,14610172612439680614406),(893,1035927430970384486),(894,1315893708236805254329856215789287278739849222),(895,4949492321115697447237826419957798),(898,3350797),(899,14351918195407746891782),(900,14462598659850004201478),(901,118779101842672837326028818),(902,14794640053176776130566),(903,702619819073323024),(904,8707655931444088512657),(907,3252503),(909,3350807),(910,15101075616),(911,3219739),(912,125906229436460),(913,8560194570494699405457),(914,302090315692188616834932785170),(918,2498849),(919,3350817),(921,3252517),(923,3350821),(925,3252519),(927,3350823),(928,3219821),(929,1346637318593495086),(930,262457192598933338478252089362),(932,3350827),(933,193133457167108237248782532614),(935,1013431975439237273),(936,4686022498755333808183),(937,20469071950),(938,26374651982),(939,3252551),(941,2555776747748960717202868393869318),(943,89070240825351),(945,3252549),(946,30225802132279410737332228),(948,3318087),(949,89070240825423),(951,490950640211181612),(952,61030009716782),(953,26575978574),(954,118209782366361),(955,1148544911861424294),(958,69217681669002059599462444),(962,900808995714924616),(963,869289847180992665),(964,774708206148550700),(966,756693807639068712),(967,74355690216328583438475300),(970,1144003375592931454),(972,1026909785281298532),(973,89070912028804),(974,1035916984536039526),(978,963859390498111574),(991,810737003167514676),(992,126456052408487),(996,218258830065735),(998,118210050842777),(1016,729666712316706840),(1019,35738087776304),(1031,864780198695960640),(1034,128657491853468),(1045,819744202422255670),(1048,1107988324952621206),(1058,51682885427225),(1061,69823350923296),(1070,74357719596934553090203814),(1073,8523409190730717511876),(1081,9408708775135029731462),(1084,7342272564081059201032),(1091,125906229297196),(1094,4353679326865300561939),(1100,108312365498509),(1103,129208119943341),(1109,463041867043928677747883294852),(1110,1026913084486623269),(1111,8412534982434108096553),(1112,4501537034272000925731),(1113,16577421466),(1114,62870636635070970534658181),(1115,140200283398314),(1116,1787958192546824196),(1118,574474001664461018863875989637),(1125,1013405584475791494),(1127,75564763632451740893315206),(1129,1013416030708703366),(1131,74053606312888661789802630),(1133,74355690216364324613652614),(1144,604186980938614244832480403494),(1145,123159665246297),(1146,3468384250457521315862),(1147,4058752127206357917737),(1148,52594619603403980974112900),(1149,1040432131049070728),(1150,7379512873936181411912),(1151,900820541996081253),(1152,609137229680181815514833797252),(1153,837765198806908986),(1154,2474723866150409149111769376186391),(1155,193133457167108237248983973894),(1156,3911061049688140677126),(1157,884795),(1158,109963645911112),(1159,1841990940500213764),(1160,11878801470),(1161,1941626),(1162,3911061043090265522180),(1163,3691421716),(1164,9076798003793328914582),(1165,3959857188),(1166,4686022498754260066359),(1167,1787947744971767812),(1168,981896881503576211),(1169,1026915284316102803),(1170,3984965149814423920681),(1171,486445391383207977),(1172,1153045214564450449),(1173,71335257271255916770336908),(1174,3959857172),(1175,1049448671051579432),(1176,55528894382121),(1177,77379443674465396205240374),(1178,1044928033423827089),(1179,1044961022799421613),(1180,108311895277650),(1181,1040457422434017446),(1182,64986884071755369982197894),(1183,549504032302317589),(1184,1004422574141300882),(1185,140750441783456),(1186,7416383839136319111304),(1187,619030775065032309983065350278),(1188,11073396786),(1189,29140413947945),(1190,8449514108801221181593),(1191,4058752127205888016406),(1192,48383075442708),(1193,1126002723126501533),(1194,8302007728899599098009),(1195,837758600931737658),(1196,56631627382820),(1197,8560302678878136615048),(1198,125906229543076),(1199,8412530542063915925548),(1200,69218419556783805007446152),(1201,97318120980524),(1202,134152566546579),(1203,584378428746742609997659922589),(1204,1040449724912951465),(1205,77077544409626640146686102),(1206,8707908161613006905520),(1207,1031448023216431277),(1208,302090315692188616834932785175),(1209,5839028244),(1210,70126110225834137407783044),(1211,15369412771),(1212,134152566677667),(1213,97318121750662),(1214,869290396399935622),(1215,100616656674966),(1216,100617059377302),(1217,531458844581601318),(1218,77077802713584914564235398),(1219,574469467638996418572978274436),(1220,1153061709118496951),(1221,30240126828564),(1222,8560050448707338371116),(1223,1107986124989816982),(1224,70124191579785292424700040),(1225,7416383839136856023180),(1226,486444289992499236),(1227,8188108845),(1228,8523653165),(1229,1044961019779457187),(1230,1148520721598988442),(1231,1044961020786155693),(1232,8560329682331811217544),(1233,139653479850037),(1234,140200014921878),(1235,9003074085041173471428),(1236,8560320675132556468360),(1237,1108003718115508371),(1238,68010010358598727942512793),(1239,125905692598408),(1240,1044931332160143496),(1241,8707705472689861066915),(1242,631420150498008126055739801686),(1243,1044931881915932808),(1244,1153045213155164313),(1245,9445746394416463552672),(1246,842273747377660054),(1247,1013420427010170904),(1248,1787958192546947078),(1249,9445881507353758081174),(1250,486445941139071012),(1251,9371810715761507786807),(1252,1153061709118447831),(1253,8191196629828961018006),(1254,9003042531802678108308),(1255,1148544913740849353),(1256,986391134744920196),(1257,9003074085041038721187),(1258,118209782366358),(1259,1126002723462176941),(1260,1076460377775333538),(1261,69822948237334),(1262,88521223381056),(1263,9445881511201578803369),(1264,1067479020399337635),(1265,69825297104947),(1266,571991241496346666),(1267,40136738250777),(1268,531476438982516758),(1269,139653010940059),(1270,1040492),(1271,67103352950441143751065734),(1272,133713543764444681722424107014),(1273,59380540940324),(1274,8523364151435908800665),(1275,1153061707910537414),(1276,77078097843478997297979561),(1277,1099007517265797316),(1278,74355690216368723197124742),(1279,69823350890544),(1280,10805059646),(1281,9076811514592278274246),(1282,73753035317191151713566853),(1283,468429893160771625),(1284,1026915284315185189),(1285,1004400035360940166),(1286,99517413531796),(1287,134152969429156),(1288,8707655931444424056965),(1289,1153027618821578897),(1290,137451504328858),(1291,3557064729),(1292,3800358072196287201288),(1293,126458199769207),(1294,59380608049188),(1295,100063477383175),(1296,9076766458802244731033),(1297,193135270555792614949463916548),(1298,32439150157865),(1299,73753035317191153861034117),(1300,328785314464317460),(1301,128655344099495),(1302,531457195314110505),(1303,8707786537483153735837),(1304,3837138964855463813125),(1305,135252212523171),(1306,9445795929614049476777),(1307,3837377679277832085574),(1308,396361851749179417),(1309,923333042105458836),(1310,87971467460629),(1311,73753182900152593737392292),(1312,1108003718115508377),(1313,9261328500421825994916),(1314,17047535735),(1315,3246955742287815188500),(1316,3837377679277026476052),(1317,69822948237350),(1318,7969961829224420925593),(1319,59380540940361),(1320,17047142519),(1321,1099008066954502308),(1322,9408947490659057287334),(1323,125906229543081),(1324,1108012514208530601),(1325,1004422576154566802),(1326,35737148137504),(1327,4353895527688249614374),(1328,391847256133091353),(1329,752158315597078536),(1330,1107986123713830951),(1331,999919527893885085),(1332,3691421732),(1333,3800475178429438803972),(1334,454911946379567124),(1335,55531176271892),(1336,2089281329887176148009814791102489),(1337,29139205824520),(1338,671084725137514504),(1339,1144008871808704613),(1340,6778478637),(1341,531454996156563478),(1342,1098981125563646100),(1343,27381284942),(1344,1148545463832297670),(1345,5571448183400665071686),(1346,8560194570494699421849),(1347,1751918947952803844),(1348,779209057466744977),(1349,69826907979838),(1350,842261101785809043),(1351,68311208692245968312369315),(1352,131403183644834),(1353,140750441750688),(1354,140203236565190),(1355,69825297129527),(1356,7986389017),(1357,1008908574669512745),(1358,1099004218328064201),(1359,17114341536),(1360,140200685838489),(1361,123157516558372),(1362,531473140380385302),(1363,90716957892709),(1364,463918595274367001),(1365,1107986125593763993),(1366,1062977070777917636),(1367,30240126902313),(1368,1148547112696766647),(1369,1026913077574344741),(1370,1153052360249286801),(1371,3245564390971561965798148180426822),(1372,1107986125593895081),(1373,6752228991040648011912),(1374,1062975419295539364),(1375,9076798002144061104275),(1376,129205167079597),(1377,134702725218474),(1378,74357461315493724436447433),(1379,55529028624425),(1380,140754602934447),(1381,9445881512850846253229),(1382,9445881510651823202480),(1383,8560081978854747472005),(1384,1769944893548969988),(1385,1040454672580264008),(1386,6383294111765882896529),(1387,14362787959),(1388,887309743919513732),(1389,12953428128),(1390,15034138713),(1391,819750800968704165),(1392,15033630809),(1393,102816082665626),(1394,792728653180010605),(1395,17114341552),(1396,972865490711117847),(1397,8523395679932774949014),(1398,1153061708850094311),(1399,1044961020786090153),(1400,23575750731575332173905926),(1401,571996308197016692589433626665),(1402,1148548761763111099),(1403,9408902454662783312048),(1404,140200685994144),(1405,134702725218458),(1406,38387305910397899165007878),(1407,123708011552925),(1408,9076622340864584392851),(1409,1044961020786090148),(1410,137451504246947),(1411,463904850170945558),(1412,32039744327098150898679812),(1413,129205167120557),(1414,7969898756287098986644),(1415,8191327264457341984921),(1416,100617260425342),(1417,1153061704621629599),(1418,118209782366367),(1419,14362542169),(1421,1153061707440644297),(1422,66195256380948201331654803),(1423,8449410519962276364451),(1424,1126020315916681373),(1425,5973172277),(1426,3557179417),(1427,1148555360443678815),(1428,1058442681066487971),(1429,3837386668332527419400),(1430,3837377679277362298888),(1431,1008864593734516752),(1432,3959857177),(1433,1112518865702125732),(1434,4353823444802960932889),(1435,12282150951),(1436,1148548761762881719),(1437,35666780062882019517325337),(1438,6494033126851788021869),(1439,8781695141208057897161),(1440,1107986125795147926),(1441,4353927054535982620710),(1442,415961757322706005379592093700),(1443,3246910701343672049672),(1444,842273747243442339),(1445,3286111874179291240596150509764612),(1446,8560302678878136598664),(1447,12949965645805820968966),(1448,314472436463356518572298190854),(1449,534840575527900425226289602610),(1450,9408902454662380519569),(1451,1148541614534426769),(1452,67701543152012896275398660),(1453,9371513501274704429072),(1454,125359359328361),(1455,1148547113166889158),(1456,1031427131153162388),(1457,73753035317191153793925252),(1458,819743653069250706),(1459,3837170490052855488520),(1460,1035953273654050889),(1461,137451504312474),(1462,1053962173263855674),(1463,314460346208932596312183013380),(1464,35738289020969),(1465,1053962173263740972),(1466,262457192598933338477446610948),(1467,999917878961684551),(1468,1499271),(1469,134152566579347),(1470,815239504021520517),(1471,134152566710435),(1472,1053962173263904832),(1473,1053962173263806516),(1474,3800295016303744548899),(1475,4353895527687310065702),(1476,463926291654434857),(1477,252563344724350988826827685894),(1478,56631627423780),(1479,32039412150572645177507846),(1480,134152700993700),(1481,1053962173263822902),(1482,32946106483764467584860166),(1483,963857191877664917),(1484,572013781484757033),(1485,119688341966159519812812806),(1486,29140078370836),(1487,48380189507591),(1488,77379554490087312689700998),(1489,1107986125592780823),(1490,9003074084491283243209),(1491,810733155279609988),(1492,1053962173263708200),(1493,135252481073302),(1494,99517413359749),(1495,69827176611919),(1496,23576414872910430543675398),(1497,572024230804463647),(1498,136127569858535245814340611962074212384772),(1499,212942008510163922423170252804),(1500,3062402729309374701572),(1501,215510655090718),(1502,35738087710761),(1503,9445881507353758081184),(1504,35738087579673),(1505,797194311400996900),(1506,463906499706937385),(1507,9002848877017761554490),(1508,1328580582979977220),(1509,10883889772206170980358),(1510,1098981125563719849),(1511,14646980534942153359364),(1512,166077403320494261409482131297028286758916),(1513,619044377583409274917980520580),(1514,134152700993684),(1515,48380659310599),(1516,4353900032386247475235),(1517,3837251552646923583513),(1518,571992890495377430),(1519,1008905833407086636),(1520,815240603533221912),(1521,1148549307223376006),(1522,3246919713490326421521),(1523,3246910701343672049684),(1524,77380661420849020254945414),(1525,128654404575399),(1526,486445941138989091),(1527,3911061053537840578564),(1528,135252212596759),(1529,1153045214564786336),(1530,6308945942),(1531,1153045214564819104),(1532,9003074083391569952837),(1533,9224435015574619504751),(1534,609121814252370951897644081160),(1535,135252212621478),(1536,1837523628380954628),(1537,531457195313979417),(1538,137451504115859),(1539,1062962225491771532),(1540,8707800064226498027677),(1541,5963285945831363328468749115473928),(1542,125906363785260),(1543,468400752277348360),(1544,549474892626935839),(1545,59243748473242993885773957),(1546,3246847647099859902472),(1547,25994561772635407880601604),(1548,70730204146716229030150216),(1549,328785314866995220),(1550,9003074083389556687011),(1551,604186074244150467317208473732),(1552,3726688202134600597508),(1553,980472087565787576298069237766),(1554,3837170491702391414819),(1555,8052374120802385627220989945462790),(1556,633902378359595156338608824470),(1557,8412192734150725451792),(1558,972861641278627861),(1559,6346157368208307503120),(1560,262469887574431397696359268368),(1561,9003074084491283210404),(1562,19607857361241940465230311890937233412),(1563,819754649997312054),(1564,1769980078055563270),(1565,4686022466316049661978),(1566,31435318297265438485454873),(1567,123157450342549),(1568,31435318265738591692202009),(1569,102266796204086),(1570,141302546022500),(1571,125906229469332),(1572,1040457421293019305),(1573,1107986125795172515),(1574,35737349333009),(1575,35736879570961),(1576,35667370430758769427931209),(1577,33249297426088779860983830),(1578,604186074354943536046485864613),(1579,3837377679275214405637),(1580,125906229543085),(1581,1071983718397567139),(1582,779210707002622085),(1583,2109588495269298967992738181750792),(1584,69823350825001),(1585,1026922976534880314),(1586,572024230268092503),(1587,869289846576250933),(1588,999917878962077719),(1589,486447590608248900),(1590,61030211043377),(1591,531476438982516806),(1592,8412553066102185599013),(1593,73753182891143743202042029),(1594,1067481769849749549),(1595,499956736397221924),(1596,549504032302317587),(1597,549504032302391315),(1598,127005875265686),(1599,8449446550408495513658),(1601,10256632915856673923093),(1602,6161744005855139651654),(1603,1044943426788049029),(1604,1787958191875850246),(1605,38387305833824612012654598),(1606,1098978926540390548),(1607,6161744005855072501830),(1608,486445941139087396),(1609,1582159184632895982664006456360964),(1610,59380608049220),(1611,571992890495377446),(1612,1769933346932170758),(1613,118780208557230421998370822),(1614,269901456819034912740255776772),(1615,4353827965996116631574),(1616,193135270740314107678650736649),(1617,99517815881786),(1618,114912388489348),(1619,193135270371347694958948777988),(1620,215512735539230),(1621,3557064709),(1622,876589),(1623,9445804952208480247977),(1624,1148544913740734662),(1625,68010084145576671981076521),(1626,65965048916467174889412824328619352068),(1627,140754603163879),(1628,1148555359906701527),(1629,725127920196173844),(1630,13423386765),(1631,1040457421427155113),(1632,69823915659915026832359586),(1633,9445881513402145833161),(1634,923333042709495965),(1635,1108014716520554662),(1636,1044941227764793508),(1637,129208120172745),(1638,119989614077765957342773252),(1639,468429891147571236),(1640,55531981414441),(1641,45084876242964),(1642,127005875388582),(1643,127005875388585),(1644,4353900032388126613551),(1645,55530236583956),(1646,972864940955304072),(1647,7969817686545936883848),(1648,572022030170857527),(1649,1153061709118496943),(1651,7248191524),(1652,55528894341156),(1653,6778429485),(1655,55529028624429),(1656,3984965149813753020436),(1657,57181383073837),(1658,876645),(1659,6715389554328785559589),(1660,631414104946126936779742683177),(1661,74357461333478982599090322),(1662,109413689352324),(1663,125358017388681),(1664,972865490711134341),(1665,1153061708850012379),(1666,8560194570494699405465),(1667,1098978926540333209),(1668,1148555359436939479),(1669,1153061709118619823),(1670,9408879927316784357544),(1671,864791745782644800),(1672,130307430326404),(1673,1026920231715643492),(1674,9371761233896812986494),(1675,9445777915215808602288),(1676,8560320671284265549957),(1677,1031434827398979717),(1678,572024229798092847),(1679,9076838516396282683542),(1680,1044931881915957381),(1681,135252212596871),(1682,7785341243557791547526),(1683,619044377583625478490983645330),(1684,1153061708850118843),(1685,262473816583466763872196771846),(1686,842259451914379404),(1687,999917328065290387),(1688,9003056068993060470853),(1689,9076798002144061472947),(1690,1107988324952694953),(1691,1099005318040682605),(1692,135252481073318),(1693,1112518865903722660),(1694,1144042962843959422),(1695,38084668550540885533786118),(1696,1053968771273293926),(1697,76775792371877526388113534),(1698,9224430485583491866778),(1699,9002826357370692771973),(1700,574473698178420331718269747336),(1701,1035923583283822759),(1702,8560302670631463493768),(1703,628930063622343284177279025278),(1704,1148518522240229545),(1705,1148555360443310255),(1708,140204578537530),(1709,125357748199465),(1710,9445881513402212679855),(1711,463901001746030614),(1712,1040434329870999715),(1713,1148548759414038623),(1714,1040449723704877209),(1715,14646953507848106164230),(1716,1098977826827378841),(1717,3246955742287815188502),(1718,463926293533401129),(1719,9371972910221762240575),(1720,8301877105815956168851),(1721,120409074057373),(1722,6899875013320668119180),(1723,9003069581441411858596),(1724,463897152649986056),(1725,55529297059885),(1726,1153061708850028766),(1727,13540261456164526620678),(1728,572024230804963375),(1729,128657894621388),(1730,106115087179830),(1731,9003042531802678059156),(1732,9999704117),(1733,486445941139251220),(1734,59380406493204),(1735,1941631),(1736,74357424408490929508909206),(1737,1148553157863235759),(1738,1148553157863170223),(1739,6494042138999314997388),(1740,140203706269889),(1741,8707786537483153784989),(1742,3837377679275214446597),(1743,38387195193896963911598121),(1744,1053962173935091798),(1745,391847256133115929),(1746,53199119402182096639008866),(1747,54429986775078),(1748,1148541615004516551),(1749,125906363785380),(1750,531454995149824019),(1751,56631627194404),(1752,314470321691798993649101045766),(1753,6752269531134546804870),(1754,8634085144975337824411),(1755,74357498235982026726834345),(1756,15436791927),(1757,76775423635187974798934142),(1758,127005875314838),(1759,631424986976139918658319859870),(1760,7416374830838089588870),(1761,9076838516396282552464),(1763,4390793519434356400169),(1764,9076622340864785719440),(1765,74357498236005667501957283),(1766,5192928282312287594472421461270662),(1767,42374132410399674193197736920903450758),(1768,8523220013704958509190),(1769,1053967671761666148),(1770,70730204146695338711875608),(1771,73753035317191154129772708),(1772,140200283185299),(1773,1148518522240098457),(1774,127003794530357),(1775,31435318297265438485454865),(1776,7986389028),(1778,15034138743)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480832,get4 s2480832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d7c556842d1725 0x111c2e28a0309ce 0x280c4f04b198a52 0x27862238cc11632) (w 0x280e35a86b70031 0x1db4267844508ad 0x3ec0b8890f00aa 0x20241c881dd01ea)) (q (w 0x278443a85c10a02 0x378467b82230426 0x1a243298af30f66 0x129c29a828f0d16) (w 0x1a1434689a31bba 0x14d457988ae8a6b 0x129c6ee868d0ca6 0x14d62e08dc6894f))) (q (q (w 0x1fe46f2850f19f1 0x268c34586891532 0x14d446048af894e 0x2a643fd88e50a1a) (w 0x268c4e785148a6b 0x14562b088af094e 0x111422980bf0941 0x30e43b3877b099e)) (q (w 0x23044e7c5c10722 0x194c28a850d0fa6 0x129c279868b0d12 0x22bc2538535115e) (w 0x1e7c4e787f28a2b 0x22bc28a850b0a12 0x2a6432984a709e6 0x3752253c68b0d12)))) (q (q (q (w 0x160a28ac00f0032 0x36144044535807a 0x22be115884e8ca7 0x4d46e780711ba1) (w 0x268c3428dbd16f2 0x1a2c3fc84a71066 0x129c41a49cf9532 0x1b8427283c093c3)) (q (w 0x16942d186730cf6 0x268c342861b0b96 0x21f44f0827f139e 0x5fc07949e18d1a) (w 0x14a4285896a95e7 0x2a643f288330272 0x278425389a30d16 0x273c13f8566894f))) (q (q (w 0x1a144d189e1094e 0x129c0738ad6894f 0x3732073c9a313c2 0x14a427480530dc6) (w 0x142c34688810272 0x1a1454c87ff1b72 0x39c34488e7148a 0xc401f846281cf)) (q (w 0x159e2b48dca894f 0x25c2342c27f17fd 0x9443ca43f387e6 0xa9419a8855047e) (w 0x27ac697496b841e 0x25c625f813f01e6 0x268e35182870781 0xe044e7c1310775))))) (q (q (q (q (w 0x41c08687a493c3 0x2d414383b893d7 0x5ec35183811a46 0x36043b886ca948b) (w 0x169c33d83b88ee3 0x2a6613f86a30b96 0x1f3a58cc2231955 0x30e6023804b154a)) (q (w 0xe425c5c4911715 0x3206641812901ca 0x184407d8d670f25 0x278c3578391071e) (w 0xfbc0d58bb30da2 0x1da439e461198c2 0xa8c22c8273088a 0xcec02f80c3181e))) (q (q (w 0x1704630861115e2 0x212c5d588908d5f 0x4e428688c10d5e 0x23341d1814909a6) (w 0x13cc43388350fa6 0x1cf6081891e8d5f 0xe541b4836b171d 0x1da610e894b195a)) (q (w 0x360c0488a450339 0x213c58588cf0d7a 0x101c1f288910ed2 0x184457880b70676) (w 0x23342c481490386 0x184663087d50fa6 0x2e2c38b8c811549 0x102419d83ef1736)))) (q (q (q (w 0x237422786110816 0xe8c0a486af0a22 0x1f4c46686a30b12 0x13cc433883518c2) (w 0x2bc2308c8e91032 0x228a357c4070182 0xd8c1dc46118c22 0x17344d0820f071e)) (q (w 0x278e13f86a300ee 0x34e25c7c10d0f7d 0x2a62641c27f0d46 0x18444f18d650892) (w 0x1aa4366461190ce 0x18441bc8cd493c7 0x1a8c1bc8a409533 0x26644274a418c22))) (q (q (w 0x6c47282511983 0x35a41cb89e10d02 0x36c24f0c10f06f2 0x27b454586cd0676) (w 0x22441f28bbd080e 0x290435488dd13c2 0xa1447487d3106a 0x228c30886a31532)) (q (w 0x95c40749e19032 0x29644f04a418486 0x1846351861106f2 0xf041ea83250515) (w 0xf0410483d493c3 0x5fc56a80b494b3 0x1346e04a998022 0x335621f881095ab)))))) (q (q (q (q (q (w 0x29644f04ce5903a 0xf94060840693c3 0x212c5de8c1115e2 0x2bc2676c6b106ce) (w 0xfbc1528cf78176 0x2dc410e8a5d18c2 0x7340cb4cf9866a 0x162e2c5865e9a5f)) (q (w 0x35563aa87151901 0x1b2c4f483ef0c1a 0x2bc26abc6a91516 0x359620384090676) (w 0x165445c82911955 0x2bc42ac840b0cbe 0x35942db8b9b1212 0x2a744724d819a3a))) (q (q (w 0x2ec6c182a5044a 0x102c33986630d7a 0x360405b833b119e 0x14746b286c91616) (w 0xe8c25b85111aae 0x22443548d1d0faa 0x13cc67c884f19da 0x237446687d30b6e)) (q (w 0x52467688910f9a 0x20d447387d3119a 0x1844433881911d2 0xc946a54d579146) (w 0xe041ea83b91a97 0x361637983089b03 0xde43ba4db18c06 0xde43ba88dc9b83)))) (q (q (q (w 0x31ec5e84dc59aae 0x10a442788d71122 0x266467a85530aee 0xe5c340820f11ca) (w 0x1f543e988cd1a0e 0x113c40c810f0d52 0x16dc26984b70a22 0x18446ab8dc511ce)) (q (w 0x90c00d48d7906a 0x235c4744bd184ae 0x2de46d983be91af 0x25c61c289709aaf) (w 0x76603881d902cd 0x59c0e6c1cd0169 0x36ce035810d03b2 0x137432c8b370b2d))) (q (q (w 0x3716088839c966f 0x1e926e3c6610775 0xe726e5c1090222 0x22426e6c24d0d02) (w 0x70c4258dcf8f9a 0x25c400d806b02ce 0x6a6eac6a5131e 0x24b46e74ddd820e)) (q (w 0x14342258dd501ea 0x1bbc39c826e9b9f 0x1b2464283be9bab 0x20640ec81cc9bc3) (w 0x70c4258891137a 0x1f54288807702ce 0x37760868ddc839b 0x373c0e6897f1032))))) (q (q (q (q (w 0x25ec4a482ae839b 0x197432c859704be 0x23042da843f09c2 0x237443384f30faa) (w 0x23942a98cd89293 0xcb40608d1b15e2 0x1f4c4668409080e 0x346e4bd8d1a9b9f)) (q (w 0x16541b4836b1ba9 0x346c47285530cbe 0x373c1f686c90d8e 0x1f543e9828f003a) (w 0x3041988af08d8f 0x23926e7c409080e 0xaba6f1c23d19e6 0x2d244278de312f6))) (q (q (w 0x524363801b04ee 0x1b1e45187d50746 0x23944d48d1b0035 0x1b1c3ea85ad0b5e) (w 0x212c68e86ae9bc7 0x378c44886b107ca 0x228c3e988cd0292 0x252425b8bf50a3a)) (q (w 0x4c409a816311ba 0x219c0e681190272 0x228c30888e711ae 0x1846088801a839b) (w 0x213c357c99911c9 0x14424a4c245049a 0x92c00d4de39b82 0x371c1ce4de58476)))) (q (q (q (w 0x235c0e6894906f2 0x9dc2ea82b49293 0x4240888de50036 0x235c6f180771292) (w 0x25ec15c4949839a 0x58c6f285110baa 0x252409c8131026a 0x58e46b87d5039a)) (q (w 0x2d20e6c27b055d 0x8e41578341069e 0x12ec06d84e08a23 0x25263c8861291af) (w 0x23a26f1c3790775 0x33f4526416382c6 0xe044f04a4d8cfa 0x33f60368cfc93c3))) (q (q (w 0x112a6b6c5531ad9 0x14e43ba816d19fa 0x162467ec6a50272 0xf444fe83049bcf) (w 0x360c048819f0342 0x233c33586bb0d7a 0x1f544f685f11512 0x33e442789fd8702)) (q (w 0x1f4c46681491032 0x2dc57e4de98b6e 0x19843318d8095fb 0xe042c48d691bd7) (w 0x20d46f488671032 0x1b3c28e8d649bd3 0x1f4c1f286b11a3a 0x37a44488149119a))))))) (q (q (q (q (q (q (w 0x379e41a8de711ba 0x33e46ee807b109d 0x1f4c46681491032 0x43c40c4cf98b6e) (w 0x33e46f6c8671bd3 0x58c4518de7106a 0x22446768dec99f3 0x20d44518de719f2)) (q (w 0x58c0a488cd0fa6 0x34be0bd8d2e99f3 0x832668ccd10aed 0x44420d4de78576) (w 0x1ec6ee89fc9bdf 0x1da4676884f1122 0x1f4c46681491032 0x27f6451883510ce))) (q (q (w 0x266447286811ad1 0x8fc4e7801a99db 0x33b4427839704a2 0x1a8c40c8379021e) (w 0x27f667c88e713fa 0x119a29cc1390a71 0x2ac59b4ced8962 0x4c4083816c8157)) (q (w 0x43466e8d1a966f 0x2cdc2e989a9130e 0x43420d4cf980ee 0x4e467e8539131e) (w 0x261c56c89ce9a37 0x174c4d484650862 0x41c68d498780ee 0x41c3cc4d1b99fa)))) (q (q (q (w 0x171c67d89a09be3 0x2aa4d0c27f0d46 0x346a055c5b5087e 0x25fc6ee4cfb8d4a) (w 0x46403b8d1b82da 0x37ce05589e91182 0x1b1c0e1884b1121 0x346c09a8b3702e2)) (q (w 0x22ba363c8a300ee 0x37741ca82770a22 0x1f542d786c701ea 0x1b1e03b8d1b026a) (w 0x212e6f08a0102dd 0x1b241c88c2d0811 0x4642708c530cba 0x2ac21f85b51096))) (q (q (w 0x1024061870c9097 0x320422c8de10e32 0x212c55280550232 0xe8c0a485b5087e) (w 0x33e447247198a3a 0x147438c88c10d8e 0x33ec46e84b71be6 0x23344fe81631032)) (q (w 0x228c68e87d50fa6 0x2062363c6a911ce 0x58c3638add19f6 0x6a363c86713fa) (w 0x1a8c63e83bd070a 0x4c4519801a8e33 0x9fc351806b0e32 0x346c09a8dd08e33))))) (q (q (q (q (w 0x1b1c38c88190faa 0x25ea363c9fd02c6 0x4c40b647199556 0x263c308484b8212) (w 0x10fc552811902da 0x239c46088dd15ba 0x27f4363884b0a72 0x2d8a308c44b02c6)) (q (w 0x9342e8839d0222 0x37946f4839c915f 0x212c1bc86110cc2 0x18460b189fd0d8e) (w 0x33f429c898f1bdd 0x92c15c45398272 0xde42ea871912ea 0x2de429c844d130e))) (q (q (w 0x58c4fe86c71096 0x14420c45398c22 0x25d44a689a90862 0x175438cc84b08ca) (w 0x1984352844d1a8e 0x1b1c1bc86110a72 0x27f466b816313fa 0x236a0b1c6c706f2)) (q (w 0x14e6038804d06f2 0x2b742d7843f1659 0x239c46088dd11ca 0x58c29c86c68c23) (w 0xde4457453993fa 0x1844330866d00ee 0x14e4352807700aa 0x14e64fe81630d8e)))) (q (q (q (w 0x1c429c86a311b5 0xde44fe8163009a 0x95460941638d8e 0x3ec1c845398862) (w 0x19d41eb461186d6 0x1a12363c17f01e6 0x58c47446858d46 0x27f625f8af282c7)) (q (w 0x28063408a41073d 0x29061f583e510dd 0x211a555c2571055 0x15da56ec8510846) (w 0x30c5784af38852 0x168410189d8965b 0x4cc4fe49d98b4e 0x90c55549fd8712))) (q (q (w 0x11c02483aa9557 0x27f608389fc9827 0xe7a616c6711a65 0x43c1bd89fd1556) (w 0x14e6036853898fb 0x320612182570f39 0xe7a67cc2510f31 0x89c5794cfb84a2)) (q (w 0x25d401f846495e7 0x26ce11f89b292eb 0x133c67ecc210aed 0x34ce1348b429a37) (w 0x16644a7843d18d1 0x2d2634c2690b6e 0x351400b4de18592 0x35a26a2c38902fe)))))) (q (q (q (q (q (w 0x4dc2744d6986f6 0x2eb60888bac9bdf 0xe3a6f9c0f5122d 0x35d210bc8b9042e) (w 0x92469d4d758682 0x91c11c882a9beb 0x169c02a88789bef 0x124c3684879856a)) (q (w 0x3ec0d246d1892a 0xe4e0818392834b 0x37e61bf81090739 0x2ecc5784dfb8036) (w 0x27fc20480c10626 0x1f4c46681490d9a 0x1b326fec6a907d6 0xfac32f8c970b1a))) (q (q (w 0x37f443e458d86ca 0x2a2a0b1c8a302c6 0xfac2c685a909ae 0xc3c24c44d78d52) (w 0x101c20489830182 0x42408887948933 0x44412b83968b1b 0x2d6a4c1c9770f2a)) (q (w 0x58c4744c978666 0x37f62ee86c282c7 0x9c2d480db0931 0x16a619d8c968933) (w 0x197a138c60d04e1 0x313c5cd4c97896e 0x32b42ed82330d9a 0x22e454387730e62)))) (q (q (q (w 0x28e44f6802b0ae2 0x19741b4836b072a 0x40457083910d52 0x58c3fd88cd0fa6) (w 0x2fbe5f783909bff 0x1c42700c05702b1 0x2cba388c8cf06ae 0x32b45f74e038bb6)) (q (w 0x89410e876e97df 0xbe665682f89c0b 0x1af40c189d107ad 0x37fe6ff88a29c0f) (w 0x1112704c5cf0c89 0x115622a845b0b6a 0x1ec08581130f19 0xe6a22dc8031042))) (q (q (w 0x382e1bc8979187e 0x383603085c10549 0x383e1cb807b17c1 0x384625f813f09d5) (w 0x36c2709c6030c95 0xb2412d4e1584aa 0x380607f8e0084b7 0x24dc089810b083d)) (q (w 0xc2270bc07b16c2 0xdcc0de4e19832a 0x2f820dec7a7168a 0x346a70dc39b12ee) (w 0x36743e988cd01f2 0x1fec472828f16ba 0x100c362816315c2 0x15542f985749a37))))) (q (q (q (q (w 0x239468d8be51212 0xa3c3e988cd16ba 0x2b843fd83ef07da 0x346e20186c502c6) (w 0x213c6278cad165d 0x2d8270ec3ef07da 0x346c70e807b187e 0x1fec6ff88671032)) (q (w 0x100c1f2889102c6 0x30fc1cb4d1b8d8a 0x388640c807b1c3f 0xf944488d1b041e) (w 0x100c3628dff10ce 0x100c0b187fb1c3a 0x90c4e94d1b8d8a 0x944602801a93a7))) (q (q (w 0x30fc1cd83970cc6 0x1b0a70ec37b00f6 0x2f046308c4f1c06 0x20643668e1d1122) (w 0x346c6ff88670d52 0x100c36281630ff6 0x346e68d8b71109e 0x30fa701c1c70e11)) (q (w 0x2f341cb86611466 0xf941f5889110fa 0x9147104e1d848a 0x100c6ff8867109e) (w 0x388668d88350d8a 0x102406083130e95 0x38844488bc1080e 0x1f4c46686a90d9a)))) (q (q (q (w 0x213c0b187fb1c3a 0x37fc4338d1b106a 0x23925e0c6c50806 0x26647058e1d8d02) (w 0x37fc43383eb10fa 0x346c41a86c50806 0x71417c4d1b9782 0x37fe20384090662)) (q (w 0x58c3fd87d3119a 0x346c5e086c50806 0x346e19882f89783 0xde40988dc712c9) (w 0x82423d818c9b8f 0xee41eb83d5026a 0x198c08781110776 0xde41cc83970cc2))) (q (q (w 0x1e32104cdc716f2 0x38864108251047e 0x91411d824b0f11 0xf45a64e219c42) (w 0x92c3cd4e23805e 0x1b242cc4e259006 0x389e05585b5087e 0x1b246294e2989ee)) (q (w 0x314e05585b5087e 0x12dc24dc4f50935 0x38b612281809c57 0x2c3a717c81b10a2) (w 0x2fc2f34e318a16 0x205c211843f0a3a 0x83c0c045e79036 0x38ce46f842312b2)))))))) (q (q (q (q (q (q (q (w 0x22be3cd8565115d 0x38d62258b0f117d 0x11344adc5d512b5 0x266471688469c6f) (w 0x1c6271cc8c31022 0x38ee28780770ba6 0x20744cc8e2d10a5 0x10f42704e3d91d6)) (q (w 0x1dc4ad4e3f8b56 0x3704462844d0a1e 0x41c5c74e419782 0x2a24522819a971f) (w 0x2e1c532865e948b 0x35246434a658aa6 0x7740878170970f 0x5b409c844c990f))) (q (q (w 0x5b6287807712b6 0x17544bd87230169 0x4ec0bc80f28e47 0x1c8c13d82b08277) (w 0xe526a4c5d512f6 0x1ec4f54e43899e 0x6ac6b24e45902e 0x12626b2cc610812)) (q (w 0xf2c53e4e47834e 0x5a724c80903fe 0x1af46a2cd450d76 0x5fc696809107ae) (w 0x393601588b89c97 0xa8a059c0b31649 0x97c14e4e4f80c2 0x11402482a29ca3)))) (q (q (q (w 0x23c0bf87be9ca7 0x395603d81a10336 0xf6416488cb0339 0x94472587989caf) (w 0x214403d8d1314fa 0x29f272cc37b1036 0x303c6054e5b88b6 0x308e0e28c229817)) (q (w 0x351272ec1ab15e1 0x20fa696cd2d0122 0x397e3da88091c2e 0x1c2c0fa81fb0541) (w 0x1c2e6278c610e12 0x396c22d8d2d1c41 0x3192696c8031042 0x319646484950926))) (q (q (w 0x306600b800f1831 0x380a72dc3651649 0x2445c14e03838a 0x2a0c5324e6194ce) (w 0x17c43204a65887e 0x181c2ff8b829507 0x181e3528a208bff 0x33da510cc4f1211)) (q (w 0x2e8c0ab4045808a 0x33de6b286ce9747 0x2f1a6b2c27f11c1 0x383a5e3c681049a) (w 0x1fa43f187e7048a 0x398e6e38e209c1f 0x2e3c72a4e658412 0x20f40ee8b491ccf))))) (q (q (q (q (w 0xa3c7078e65100e 0x2f1e5e388929cd3 0x31f2735c077190d 0x215c43d8c7d8d02) (w 0x2f344024e6d9012 0x39be71786811ad2 0x19843408a331a25 0x2f361228bcd072e)) (q (w 0x39c620581c71915 0x1342739c1191549 0x165426a826f1796 0x196c1b4836b0b26) (w 0x135625b8391072a 0x2f2e3f387cd1099 0x241a73acaa50a3d 0x102428e831305f2))) (q (q (w 0x1aa454586cd080e 0x101c1898b5085f3 0xbe635486cd05f2 0x1b242ed8d5513d1) (w 0x143c735451d89ee 0x245c7238a68920f 0x2d25a8cbdd0812 0xe425eec04f0282)) (q (w 0xbcc4154d5586d6 0x39ae6028b051c8f 0x30da73bc071055d 0xc940584c3786f2) (w 0xc9635185668163 0x2bb20d6c69b0359 0x1a7c5d545678d36 0x39e634f883095db)))) (q (q (q (w 0x268a297c69d0a5d 0xa3c27f49a38702 0x274e34089d29cf7 0x2e3a708c6a51c21) (w 0x142c4aa4b8f821e 0x297e34a8a5e92ab 0x2e2a4a9c38112a5 0x1a547154b8b8096)) (q (w 0x4ee1c2813a9c57 0x22f273ec0e714f5 0x19c46db48bd8b9a 0x370e3518dc29b6f) (w 0x1442363c3890d8d 0x16cc69945118026 0x34ce0048db28b67 0x126d9c0091c29))) (q (q (w 0x1ec6a74005851e 0x2fa634f8be89a9f 0x135a52cc38314b1 0x123c59644d78d22) (w 0x24f65bc893c8d23 0x38fa596c28f1965 0xdec62c4cb38d16 0x372634f8dc898b3)) (q (w 0x17922d9c6970b65 0x1dc38c45e58b76 0x31a634b8c688e33 0x39720dec82f0379) (w 0x385620484070182 0x1b3a71fc10d0f39 0x202c72ec6b11c2a 0x225273fc6d10f46)))))) (q (q (q (q (q (w 0x397636887db1cba 0x69c5d98657075d 0x3a0e71083969d03 0x1dd41dc8d651065) (w 0x14d45b14d658702 0x1e72742c39f0a6b 0x645e94e87980a 0x232c0bb4e89801e)) (q (w 0x18402d8b8a82ef 0x3a2e27c8aa502ae 0x347a746c20f072d 0x7bc3c64d1f8d46) (w 0x66c5a2803702fe 0x2d160e181c50342 0x3a3e0d0808f1055 0x2f8446786630735))) (q (q (w 0x1f9c645807b016e 0x1e7c1bc8d6d19ea 0xf943f68b790fea 0x386e3408e1a9d23) (w 0x33dc7488e938ffa 0x1f8c3fa879f06f2 0x1fb2748c6870d52 0xbe42fb83e51cd2)) (q (w 0x1e7c3438bc10d86 0x39a63f286a90fea 0x3a443f2837914ad 0x3a5473487fc9d2b) (w 0x2ec1524e699d22 0x30e4384833b0816 0x83c4ac84cb0eaa 0xde41f787750412)))) (q (q (q (w 0x132e3438c610b6e 0x3a4602580490b2d 0x3a4467b8cf50995 0x1a1c5d785b70aa6) (w 0x206c6f58d688997 0x132e14785890996 0x8fc6f5cdc712ad 0x281c420818104a2)) (q (w 0x3a4467b83e51016 0x33da74acbaf0aa6 0x1f5c4498e9787ca 0x2ebc2658e951d33) (w 0x132e35486870b6e 0x3d4599842112e5 0x83c12f839d0772 0x1dd415282a3102e))) (q (q (w 0x1b0c1f780450be2 0x201419a8b7114ba 0x31841bc8c591ad2 0x1141524e958d02) (w 0xf94683880a9d37 0x3a746838e7e9d3b 0x1a1c6308baf1d2a 0x16dc26586a90d02)) (q (w 0x1ec5468cf88997 0x22fc03b8e3699f3 0x13dc28087751066 0x1c6273fc37909e6) (w 0x5b428785d51c46 0xe5c5468e2082db 0x20dc08781dd1332 0x179c71547199006))))) (q (q (q (q (w 0x35c43cc45e7902e 0x12dc125823b14ca 0x35a471983970cc2 0x38e42da85e7021e) (w 0x37042268c3902da 0x39fc68e8baf0e32 0x29963438bc10b12 0x274c1ce81090f35)) (q (w 0x17c42e8824d1a8e 0x1a046b489ed1006 0x132c354837914ca 0xf9417c4a659cd2) (w 0x1a1c41787a7104e 0xf9463185929c47 0x38ac21f8e150d92 0x140461c85e71c66))) (q (q (w 0x1a1c5d78d1d1c72 0x16bc46145e79c46 0x11340b685e70b6a 0x1aa42c48e231b82) (w 0x5b626586871782 0x38ec0878109115d 0x9346a3844d073a 0x5b43408e231b82)) (q (w 0x2f042c4837914ca 0x5b673484cb0d0e 0x275c3f881e11531 0x198c1288953119e) (w 0x1ec5f0839b072e 0x3a5c3f644cb86f2 0x1a1c4cc87e70996 0x1f8c35487f50f3e)))) (q (q (q (w 0x1a1c5e087e31d26 0x1f92265cb7906f2 0xde43ff84cb19ae 0x944546879c8997) (w 0x60403d810f03ba 0x2a3a2f3c853103a 0x1e6c2b48285047e 0x43c0848111100a)) (q (w 0x371c3cd48af86f2 0x20141cb8251047e 0xdc0d049539332 0xee201bc39703ba) (w 0xde401b8259050a 0x77452283970d46 0x22bc1478bc112a6 0x26642f386871332))) (q (q (w 0xee201bc6871782 0x31841f780451ca2 0x179e19a8b7114ba 0xe5c1078cf910a2) (w 0x23ac08781dd0d46 0x2f0401b88d11036 0x397201bc3790d0e 0x22be44a83e5177a)) (q (w 0x2ebc42087ab1d2d 0x1e8c74b880a92a7 0x37aa522c6a9175e 0x1d7c67b4a6587ca) (w 0x29946e386a9175e 0x29140c0823f04a2 0x1aa4343899912a6 0x29944688e9894cb))))))) (q (q (q (q (q (q (w 0x1a1c26586a9006e 0x83c69b89ec94cb 0x207440286a30bce 0xde462c8d691026) (w 0x83c2f34a8f8d02 0x43c5d78953073a 0x22bc52286a305ea 0x1aa45328681151e)) (q (w 0x132e265868706f2 0x444457c2570739 0x1a1c720883892a7 0x43c6e68e3c948b) (w 0x29961bc881d1072 0x2a3e08786851005 0x320c4018e1b0e31 0x2a3c1cb471986f2))) (q (q (w 0x2a666b3838e951f 0xe045858d730a29 0x38ac36485928a2b 0x323c1df4c61887e) (w 0x2a9471581190d92 0x4d44e54c63887e 0x1b42188d4c9397 0x335c71b4c838b9e)) (q (w 0x323e28780770f9a 0xfb41f78e9b0815 0x347601f841899f3 0x170c529857d064a) (w 0x75466f4d378ac2 0x35de2b18d769a9b 0x302625486051811 0x192a64fcc9f14c1)))) (q (q (q (w 0x48c64f4deb8c0a 0x176c2ac8592993f 0x388e0598c229c37 0x237443e84fd11cd) (w 0x1c2c32f44fd9182 0x12ec69584569c67 0x98c364860d09ba 0x154c2df8a5f0b26)) (q (w 0x10945f744bb887e 0x67a2dfc10113ce 0xe0452b43d187a2 0x31b663689ec8c1b) (w 0xe52695c0f51911 0x35143ce4e37841e 0x31da6a2c85300f6 0x176c3b74e398ae2))) (q (q (w 0x38f629189009c77 0x39063f68dc1111d 0x238401b86a31ac9 0xde1f28e410ff2) (w 0x17c20580c308a9 0x322c3f287670676 0x1b0c2f98e0f0eaa 0x1fcc35485010846)) (q (w 0xda6b2c79f0fea 0x39046b28dc102da 0xde1c583eb07ca 0x17c39c84bb1815) (w 0x322c3aa87e50676 0x1fcc67a85bb1c1e 0xfac1f287f50fda 0x1a1c27b8c3907da))))) (q (q (q (q (w 0x335c41344bb89a6 0x132c73288951acb 0xf9401b84bb02da 0x26641bc838b07d6) (w 0x35c403d8e8e806f 0x20fc40481dd021e 0x1fac707ca410977 0xde1f58999006e)) (q (w 0x16ec4628cd71059 0x39061c085af0b7a 0xf446783d1060d 0x2dc21c8009007e) (w 0x145464580911812 0x1b0c3f185f10be6 0x1fd43f687e70d52 0xc1e4cc83e50f3e))) (q (q (w 0x201c0ee807b1ccd 0x86c48a43d1907a 0x39462a98b8d084e 0x3a4472887cd117d) (w 0x3342728ce410aa6 0x2eec3b84cd1844a 0x39445ddcbaf0eaa 0x394634386a9175e)) (q (w 0x1b2c0818af309a9 0xda453f851d121e 0x18445d785530cbe 0x1a1c2698c39096e) (w 0xe342bb44d589ee 0x29bc0818c210cbe 0x13821c6c4b70846 0x1d9c38a84430252)))) (q (q (q (w 0x30e426a838d0eaa 0x394426984b709ee 0x27b45d783d10c22 0xfbc1f586a919ea) (w 0x13563438e4107da 0x10f409c89551aad 0x2dc05f888f104e 0x17cc484838d19a2)) (q (w 0x108c35481a50d86 0x222442c85bb0a02 0xc1c26a888b0f6e 0xfb41f783e50d0e) (w 0x3312183c0371332 0x21ec5c989fd1bee 0xe3435d86bd104a 0x20240ee8e6b19a2))) (q (q (w 0x140421186a9034a 0x21dc3d9883f0b76 0x1fac43a88571482 0xfac3438999060e) (w 0x1c644754037806e 0x1ff41c5816d0996 0x314c475430790fe 0x4a43e68cd711be)) (q (w 0xbec3b4871b106e 0xe0446887d70ffa 0x140430889ed10fe 0x43421c41298d0e) (w 0x374c0488c090342 0x7741c08b0b1ae6 0xe340948850871b 0x224c40d830710d2)))))) (q (q (q (q (q (w 0xdc3fe88c310fe 0xde1f783eb07ca 0x44094c17f1cad 0x244604842f0fe2) (w 0x1f9c3f1851500f6 0x1fac1f287ed1332 0x39946b2430787d6 0xde40b684cb148a)) (q (w 0xe2c1f583e51332 0x29044cc84ba871b 0xc1c22783eb071a 0xfac707438d806e) (w 0x12ee1c08c8e8873 0x2084504833b19f1 0x13561f683ef185e 0x25561128e4319a1))) (q (q (w 0x684217810708e1 0x35cc5d480911812 0x1ea440181dd00f6 0x2ebc26a8b0b12aa) (w 0x1aa434386c30be6 0x14f226ac381191e 0x2444fa819d02f6 0x251c3a78ba90cea)) (q (w 0x200c44f81dd1ae6 0x16f441c87a91042 0x323c1e884d50b5e 0x223a26ac6c50702) (w 0x255428e8827135a 0x1aa434386c30d96 0x2a124a3c80b1116 0x2254413827f06a2)))) (q (q (q (w 0x251c2d685af0b7a 0x202c0ee874f0a36 0xf9426a884110b2 0x13564cc83ef07d6) (w 0x68421781071055 0x1af45c980911812 0x77403d8e6b0d76 0x29044cc883f1012)) (q (w 0xdc18383eb09aa 0x5b42654307871a 0x1f5c3b4438d8716 0x37c2265c83711a2) (w 0x24460481a1085e 0x1ec5858d731ba6 0x206c0ee84cb10a2 0x323c41b838d10d2))) (q (q (w 0x1ff443f88930702 0xfac1f28037060e 0xc1e3438bc0806f 0x1c645324037806e) (w 0x359453244cb82da 0xe2c1bc838d02da 0x1fc226ac3e507d6 0xbe24a3c0110012)) (q (w 0x1aa434382f999ee 0x1fd43cf8037135b 0x21843d789ac9413 0x314e2de8954950b) (w 0x2ecc19e872d0391 0x101c20483130182 0x1aa44cc872d8d9a 0x3882647cc530d0e))))) (q (q (q (q (w 0x29943518a8f139e 0xe340b683791332 0xdc64783a3150a 0x10bc0074a099412) (w 0x12f4431832517a6 0xafc223867d0cea 0xafe3528ccb13ea 0x28243eb88d11359)) (q (w 0x17543244325806e 0x27d433382be885f 0x1b443d989ac857f 0xbe2192c037064a) (w 0x1aa43438c130da2 0x1cb201bc325006e 0x334c3f942f98d0e 0x274c2c285cf0842))) (q (q (w 0x12e407a8be10aca 0x83c10f890f072e 0x1a043cf82a5181e 0x68412b8094864b) (w 0x1ffc5f08a53174a 0x17042db89d30fe6 0x2dc17d83250b5a 0x70c0228af10be2)) (q (w 0xdc3408a5d13da 0xfbc3f187f50f3e 0x25619a82dd07da 0x16dc3ff86a30bcd) (w 0x2543f4821d19f2 0x1fac1c087f5066a 0x2561f287ed07d6 0x13341ca822917dd)))) (q (q (q (w 0x10cc0948470864b 0x1ec28a8c090122 0x85c48f41298f42 0xc11482ec842f) (w 0x1dcc3a480b9042e 0x32b420582fb1212 0xbb668d861113da 0x2543f2860d0fd2)) (q (w 0xfac3f581290fce 0xfb401b87e30fda 0x1e7c3fa83e507de 0x8a41ca4095860e) (w 0x26b2094c2170206 0x2563fa879f012a 0xfb41f783e505d9 0x1f0c71487da8a2b))) (q (q (w 0x1f3425d8cd70f9e 0x1243d987b70702 0xf941f585150d0e 0x319228ac307012a) (w 0x9ba2f3c8770f9a 0x318c713873f03fa 0x219442f886b05f6 0xfac4f684cb0d0e)) (q (w 0x39fc43241fd87da 0x12ec66b81fd09ee 0x179c14783810f9a 0x20220fec3eb0d52) (w 0x7f442b86811ad2 0xdc18385e70a2a 0x7f635483eb012a 0x1354445851510b1))))))))) (q (q (q (q (q (q (q (q (w 0xf9404a81fd10de 0x177463141fd87d6 0x145642388530ede 0x26bc69d807111b5) (w 0x1b465bc85d10492 0x17c436885151795 0x335c2b5868713da 0x140445f45158702)) (q (w 0x1f3425d851509ee 0x1d3c295818c8977 0xe1c03d847f07ba 0x189c22687c1002a) (w 0xca42cf826d051a 0x290c322895b12c2 0x174428784ad00ee 0x6361a882490c06))) (q (q (w 0x3314184808f086d 0xd44581818d1012 0x1ed441f86030492 0x174436285e70976) (w 0xfac0fe86a9006e 0x2b620c6c307012a 0x26bc3688b0300d6 0x2104301824916f2)) (q (w 0xfac0fe818d10de 0xdc2e8809507ca 0x7f63438bae831b 0x2ecc0e487550e51) (w 0x101c2048cad0672 0x2ebc25dc6a90d0e 0x63428ac6a90d0e 0xbe635482f88bcf)))) (q (q (q (w 0x6362f3818d051e 0x1e9c39781c914b9 0x63417682fb012e 0x2ebc1f683ef07ca) (w 0x179e34389ed0d52 0x1dc42c885b70545 0x1d3c28d8c6f0d96 0xcd452e81dd008a)) (q (w 0xfb41f78823100e 0x29122c8c687175e 0x5b61c6871902da 0x16dc09c86a517f9) (w 0x29745dd8865008a 0x5b44118591066a 0xfbc1f5844f0702 0x32b43548baf07da))) (q (q (w 0x274c415416d8d0e 0x5b440488571ae2 0x6344f685f10bce 0xc1c01b8c830b9e) (w 0x27820b6c3eb012a 0x1a9409c857f0cc6 0x17ec71e8ba88b23 0x159410185910c02)) (q (w 0xafc4fe83c10f1a 0x200c41981390d4a 0x320c2e7850f0f52 0x13341ca45e78702) (w 0x25418385e7043a 0x5b427b8037031a 0x1b443d983248da3 0x1aa40fe816d07d6))))) (q (q (q (q (w 0x80c2f88590864b 0x1efc1e086c30aca 0xafc4fe81390d4a 0xe343d8880710ca) (w 0x1aa40c683810bce 0xdc64185cf0a1e 0x39b41f58095060e 0xc941f58095006e)) (q (w 0x21620b6c16d09ee 0x13543db888b05da 0xfbc1f6816d1482 0x5b628a809507ca) (w 0x774365851b0e9d 0x1a1c5d788030a3a 0x2e6c4e08c88857f 0x1d3c0e1840b0676))) (q (q (w 0x1774365865f0a36 0x15ac183876f0a3a 0xfbc1f58095006e 0xafc25b8687175e) (w 0x25418384d31872 0x1a1c1f783eb031a 0x1ec54687a4857f 0x213440b8e4503ba)) (q (w 0x24042168aac864b 0x176c365851b09d6 0x16463b785f10bb2 0x15ac2f3c1390d4a) (w 0x20aa368c687175e 0x20fc404807b13fa 0x143c35483250da2 0x179c44746d187d6)))) (q (q (q (w 0x27b415f86d11482 0x143c354856b175e 0xdc3438c830b9e 0xf940b68095060e) (w 0x179e03d879c857f 0x320c2e786d113d9 0x1a942c886c28da3 0x1b44520888f0272)) (q (w 0x15ac15f84f703fa 0x320c2e7850f0d52 0x25418380370d0e 0x208215fc3e502da) (w 0x200c41188271c2e 0xe3472f45918f52 0x25401b830707a2 0x290426a88588da3))) (q (q (w 0x1b442c844d587ca 0x5b401b85cf031a 0xafc26a83eb07ca 0x70c3a7416d812a) (w 0x1a1c54584090a36 0x1b3471d89ec857f 0x1aa434380370ad6 0x1b4603d883e8b23)) (q (w 0x7f635481fd0b21 0xc1c04a816d057d 0x21ec1c6886482db 0xbb42658822857f) (w 0xfbc1f68827104a 0x1e9c25d83e507d6 0x30e43b442ed905e 0x1a1c26984f718ca)))))) (q (q (q (q (q (w 0x16dc5dd44bb8d52 0x2ebc6568045054a 0xcd435486870816 0x12ec10e83ed07de) (w 0x1cfc21f82728977 0xbec22c82a3181e 0xe7a265c85f0b82 0x20246b88aab021e)) (q (w 0x132c340838d06f6 0x11461c89ed0d22 0x134c27b8c650816 0xcd43548687006e) (w 0x13541f683ef07d6 0x5b40c682ed0976 0x298a265c095060e 0x1a9442f83c10b82))) (q (q (w 0x16461c0838d0272 0x1c664048c7d10ad 0x218452e80450b21 0x132c15f8719071a) (w 0xfbc1f684bb09aa 0xbb419a803707d6 0xc1c04a818d02da 0x41c0d042bf8a2a)) (q (w 0x302424484330832 0xe045858d731752 0xfac413882500f6 0x20840ee82f907ca) (w 0xdc18387a91006 0x63615f818d012a 0xf6412a817f0831 0x198c164857f0afa)))) (q (q (q (w 0x1ec46780b50ce6 0x2a246958b9a85db 0x146c4e582ed016e 0x204428e81dd0d96) (w 0xdc18388470f8a 0x2ebc1f783eb012a 0x302a176c5f10d0e 0x33e402282231792)) (q (w 0xfb41f783eb0816 0x1cf464442f98c22 0xda417c833b1736 0x1dbc2ee865f18c2) (w 0x18445d780370ad6 0x1a1c2698c39096e 0x378418042f98b82 0x33e4578820f016e))) (q (q (w 0x12ee1f683ef0816 0xa445cd873d0729 0x272c37984bb0676 0x16b42e188c50b2a) (w 0x30e42f8861105da 0x222442387c509a6 0x25440881dd07ca 0x1474365851b060e)) (q (w 0x197c1b483eb07de 0x15ac17c876f0bba 0x1a1c25b8baf006e 0xbb61f582f910ea) (w 0x7744fe82f30f09 0x211c40888bf00f6 0x39140ee8c5c85e7 0xbe64268817064a))))) (q (q (q (q (w 0x112c25989a30169 0x142c4e58b0f0a8e 0x4e435283c100a2 0x1b2a192c1dd0702) (w 0x2ebc25dc51b1c76 0x2f4c21988148997 0x2ab4402889f050a 0x112c3338675097a)) (q (w 0x384458789ef064a 0x142c2f8856b0996 0x4e435283c100a2 0x12ec71843258702) (w 0x1a941e083250b3a 0x15ac1c082f90272 0xbe634386a9175e 0x31fc225866714a5))) (q (q (w 0x146c7088b0f09d6 0x4e435285db0d96 0x2104447876f0a16 0x2ebc1f2856b05f2) (w 0xbe62f886870d52 0x1ec0ee89fd1c8d 0x290441f880910f6 0xc1c4f682ed05f2)) (q (w 0x5b43548095006e 0xbb61f5818d057e 0x13dc28082f31111 0xf441c6843885e7) (w 0xfac17982ed09aa 0x5b404a830707ca 0xafc0fe818d057e 0x63662a857e82db)))) (q (q (q (w 0x392a0fec4ad1c11 0x3bc73042bf8712 0x96a077c2bf033a 0x74446581830de6) (w 0x96e3d88e55033e 0xb240bf88cb01dd 0x24401f83050f7e 0x35cc5c18c09198a)) (q (w 0x146c42b83811616 0x1a1c36686cb07d6 0x3be03d87b106a2 0x2404782511b09) (w 0xb240bb88aa85db 0xbce08586c682ef 0x15ca17cc0bd0e95 0xc966108577193a))) (q (q (w 0x35a1c6c2750419 0x254410043d180ea 0x17742ef8bb50856 0xa543b18c3119ea) (w 0x2e6c7008503052e 0x2f5c1f683ef0e96 0x27b42058159017a 0x1aa45d744338a0a)) (q (w 0x12ee34384330873 0x233c38884a90109 0x198c6e9879907aa 0x39643ec8d7305e6) (w 0x216585837b1036 0x1a1c2de8c211c65 0x35ba265c3ef07d6 0x2164d98b61010a))))))) (q (q (q (q (q (q (w 0xbcc1cb81ef0ef9 0x21440288510dde 0x1b1408c814d0996 0x21607a838b0786) (w 0x1b2c2ca8e8b0a3d 0x33f42fc85dd0bb6 0x55c14b82950536 0x1c243c1878b010a)) (q (w 0xfbc3a5870d0e0e 0x3fc07c8bd707da 0x17c426384cf0d52 0x102c19684bb13da) (w 0x21634385051782 0x35cc46786631a59 0x1ea440188251042 0x13561bd80b7189e))) (q (q (w 0x13543548baf0109 0x10aa042c68707d6 0x1c2c1bb85c10006 0xfbc1f5814f023e) (w 0xe1f68c230ec6 0x28a40aa80230855 0x2e7c61187630006 0x2d8441b400387da)) (q (w 0x197c001882108b6 0x1b2c28f84b70532 0x33d42ee85db0f06 0x2e7c618870d014a) (w 0x13541f683ef0716 0x21428289ed0d52 0x8e34383c307d6 0x197c0fd81f50539)))) (q (q (q (w 0x132c2fc85dd123e 0x2445d4411f8d0e 0x20846b98b0b0342 0x47a0a7c803104a) (w 0xfb46118e030e82 0x16f43eb411f880a 0x1243d582a316c2 0x544263814f023e)) (q (w 0x8c07a80f901fe 0x27b435484050716 0xdec1f580850386 0x1a1c3548baf0786) (w 0x20bc5ca89ec8047 0x102c5eb8a5d0672 0x2161f683ef0a0a 0xa7417281f91695))) (q (q (w 0x90c5a2807f02fe 0x6840cd820f04ae 0x3e407f8151073e 0x30ac618868101ea) (w 0x141465689990e1e 0x70c1f683ef06f6 0x8c0428405038e 0x20141798e828047)) (q (w 0x2f40ab8119141a 0x2f5c25d874b01ea 0xa3c1f683ef0816 0x1a1c28284390046) (w 0x183467a885080ff 0x392208fc83f185e 0x33d45e68d130d02 0x26cc50680f51862))))) (q (q (q (q (w 0x17c408f824506a2 0xfac03f81c713da 0x10e401183ed07de 0x346a03fc6870a0a) (w 0x53e205811f97ae 0x30c461580f51b99 0x32b44cc814f038e 0x10e401183ed07de)) (q (w 0x1fc1bd86870a0a 0x284415f87be8047 0x404403883d00f6 0x102c219832d01ea) (w 0x27b42f880230872 0x395441e407f8d0e 0x54607a8101100e 0x201a0fdce4d142d))) (q (q (w 0x197c0fd883d01de 0x1b2c28f84b70532 0x1c342ee85db0f06 0x5445cf8c311846) (w 0x2f0403f81c3038e 0x8c1f683ef0872 0x14144f685f10d52 0x10e40a7407f8d0e)) (q (w 0x322a077c5050d0e 0x71c61881010f5e 0x10e403f8cad01de 0xfb41f786870a0a) (w 0x2c2c5c1407f8046 0xe046b9825b0122 0x40442b8807107a 0x2f04042843301ea)))) (q (q (q (w 0x1fc1f586870872 0xc41140858046 0x12dc14c865f03f6 0x176c3c186cb0a3e) (w 0x1c340528cf50bba 0x10e45cf8c311846 0x141434389ed0d52 0xe0e383ef07da)) (q (w 0x4040a887af1729 0x2140e181c70006 0x27b41e1843900fe 0xfbc1f680230d0e) (w 0x28440bb83008007 0x1d2c6178e210086 0x30aa011c28f065a 0xdec01189991b9a))) (q (q (w 0x1d7c2de83248047 0x2d840478c2b0f1a 0x2d141cb407f9366 0x8c03f8c2f066a) (w 0x6840cd817b02fe 0x3d407c80ff099e 0xc4c2ed8c310e1e 0x1aa44f686cd0be2)) (q (w 0x30419684391782 0x10240e281c3080e 0x8e34385050006 0x4040a887af1a35) (w 0x1b3418985db1862 0x30421c86a913da 0x10240e281c3080e 0x8c34385050006)))))) (q (q (q (q (q (w 0x335c4ac88948007 0x197c413890f03ea 0x33d46108a2114fe 0x133c26384791126) (w 0x10e407a80f901fe 0x1edc1f683ef0d0e 0xf9452083790d52 0x33d45e340238006)) (q (w 0x71c0028909104e 0x210401184330386 0xfbc34384390292 0xf9440587b707da) (w 0x346c73840238006 0x308a03fc3ef195a 0x2c94369843303f6 0x1fc01188590202))) (q (q (w 0x10e41f283ed0f6e 0x8e00186870a0a 0x346a03fc7530679 0x19e422584e71872) (w 0x19142bf8a530a82 0x17441268d3b0c86 0x2f0419681fd0d02 0x6f441340858d0e)) (q (w 0x1fc4cc8c2b010a 0x1461880f901fe 0x146c30583130bb6 0x27b454586cd0be2) (w 0xc21c81490d52 0x7140e184070182 0x1a1c28280230812 0x4043d789088007)))) (q (q (q (w 0x1b342ed83131862 0x71435489ed0006 0x8c20384090182 0xe34385050872) (w 0x1dbc3608c210cbd 0x21345488cb88047 0x205a03fc855109e 0x207c40c881d1a12)) (q (w 0x13402882b2810b 0xb24042817b016a 0x8dc2b985ad00fe 0xf54100859b041e) (w 0x1b0c353865507ae 0x131c22a84410046 0x1d9c14780b7099e 0x243c0f787370eaa))) (q (q (w 0x48c1b7809714fe 0x100430982c30752 0x1d643c88749121e 0x3e41e1875514fe) (w 0x8e04b850501fe 0x2834428860d107d 0x1774263865f074a 0x3d467a86ab0d86)) (q (w 0xdec1c5802280ff 0x2f4062815700fe 0x1414001840b065a 0x20fc66b88528047) (w 0x8c344868d141a 0x3a0a011c0f506f6 0x1fe401883b1bb2 0x8c03f833b0815))))) (q (q (q (q (w 0x802011c0f50006 0x32645688ca70aba 0x1c2407f80f91212 0xdec1ea82bb041e) (w 0x1d2c1cb839b0cc6 0xc2058bd70eb6 0x141407a837b0786 0x2f3443f40238046)) (q (w 0x2722042c37b08f2 0x31635c80978dc6 0x3be42a884f109a 0x3bc0428cf50ea9) (w 0x3d4147833d0e9a 0x239435c89c8810b 0x11e446f88ed188a 0x33f40a7c37b01de))) (q (q (w 0x133c03f82970536 0x2fd40ab808501ea 0x3fc07c80030816 0xfa40d881b50a0a) (w 0x8e011809f0132 0x102c5eb82f902b1 0x59203fc0230a0a 0x53a042ccf50586)) (q (w 0x7bc62c80851a26 0xa5c511874701de 0x2941d48123074a 0x2f5c0a981591c02) (w 0xf0c001840b0676 0x216282807f0046 0x1d6a04cc04702a5 0x1fc5f28099010a)))) (q (q (q (w 0x141401183c30006 0x8e011850517ce 0x242203fc51b1089 0xc44205408599ea) (w 0x47a011c0230133 0x1d6208fc50507d2 0xbaa0a8c4010eaa 0xdec1ea82bb1d1a)) (q (w 0x1b0437687030102 0x1b6434f887a82cb 0x23920bbc6e31972 0x17dc0bb887d0c1a) (w 0x6f40bb8834837b 0x7ee30688ec837b 0x17dc0de883b1106 0x7bc54881650d86))) (q (q (w 0xdec1ea8773123e 0x3e407f8cad05ba 0x596282815301ea 0x20ec44185f703f5) (w 0x6f635386b90d86 0x6c40da8bf502c9 0x32b41e18151013e 0xce419a811f037a)) (q (w 0x26420580230006 0x211437885208047 0x2faa04cc00307d2 0x94040411f8bda) (w 0x19fa012c2e905ce 0xf542618a910416 0x1ae46b98c050db2 0x1e540488b7c8103)))))))) (q (q (q (q (q (q (w 0xb446b98c051a7a 0x54642a881f160a 0x67407581130f29 0x34f403d80911a9e) (w 0x1aec35e8855103e 0x22c51e41658d72 0x26d400980b51862 0x1b8419385ed1522)) (q (w 0x24220fdc69d0a52 0x5ec0fd41fd8f9e 0x7f46b983d707aa 0x32b4597870f16b6) (w 0xdec00183a307ce 0x8c0e381c50386 0x6a0fdc2dd0a0a 0x2302100cc3f0106))) (q (q (w 0x2a7408c80f51452 0x82c00c8a59072e 0x20d4100820505aa 0x17dc47286810c1a) (w 0x32b453f8705004a 0x21f43ad830b016a 0x1a7404b87d50fa6 0x35cc1ea82bb0786)) (q (w 0xdec1eb817b180a 0x20e0898082846f 0x296418587a5016a 0x514588869f0eb6) (w 0x5ec11b887b0f9e 0xf5c1e18149180a 0x25c40b423786f6 0xc11b825b9032)))) (q (q (q (w 0x10140e381c50386 0x22ba11bc1fb0046 0x231a14bc6810226 0x46454e80f51452) (w 0x82c52c8019072e 0xa5c3ca88f905aa 0x23b4340860d1076 0x29fc38280250bee)) (q (w 0x3014352830b195a 0x207c471875b1ae6 0x8dc3ef87e11106 0xf0c00183d50576) (w 0x10140e381c506f6 0x7ee0fd82dd0046 0x2aac2108b330101 0x21fc26886e30d02))) (q (q (w 0x2fd42f885f70296 0x1dfc3828521004a 0xb741bd875514fe 0x141465684b709a6) (w 0xb5c041847c846f 0x2c4434f8a59016a 0xf5416e81c3046e 0x30140a484d3028a)) (q (w 0x8de1bd83d702f6 0x2d434f8a590401 0x5ec11b87d510fa 0xf5c0a281c3180a) (w 0x8060a484d306f6 0x1a7c52c8ab105ad 0xc10088191012 0xf5416e81c7038a))))) (q (q (q (q (w 0x134c1bd83d7028a 0x2ccc4f042018292 0xa5c69b842111f2 0x23b426886810c1a) (w 0x17c42fb814b087a 0x14840128bf518de 0x29fc602877f0e0a 0x1f84441881f0eaa)) (q (w 0xf5c1ea81450402 0x7141bd80030292 0x12dc26982dd038e 0xc54282868b195a) (w 0x32b404c875b0616 0x7ec269868b1872 0x71c0e283c30006 0x962828023080a))) (q (q (w 0xf9c3848cad0ea9 0x7ee2e08e4e8133 0x17dc4768a9d118e 0x1d6c18c81bd0d86) (w 0x1af43ef8d3d0132 0x198c35386b90d76 0xf0c00180250ce6 0x8c20281c7038a)) (q (w 0x26600180ee804b 0x68408980970f49 0x8064da8091037b 0x1f4c61f8085029d) (w 0xf541688b050402 0xf5c0bd8c051ae6 0x26412d837b02ca 0x70c0b281c7038a)))) (q (q (q (w 0x30e469f40998006 0x1a3404c84d3108a 0x71400183a307ce 0x942828023038e) (w 0x1d7c0448b7c8133 0x1ecc58288cf180a 0x53e02187ab0f46 0x21f44da83cb1475)) (q (w 0x233c04481bc8403 0xf5416882011622 0x30141eb817b160a 0x6f60b2837b1ae6) (w 0x2240de8c3f0341 0xb441008b11119e 0x30140bd80ef160a 0x5941ea83d71ae6))) (q (q (w 0xc0b2825b06f6 0x20c3c441bd8386 0x2c4434f8a59016a 0xf5c0bd8c05107e) (w 0xf2c747408386f6 0x30140418b0515da 0x2bb4404408382ca 0x6f426981450106)) (q (w 0x2640a7875b0616 0x71c0e283c30292 0x70c012816507ae 0x5441bd80030046) (w 0x70c012816507aa 0x8e1bd80030046 0x14a44e4854309d1 0x232c00480530f4a)))))) (q (q (w 0x20e30282ec804b 0x250204cc11319f5 0x1a2c637414f8a2e 0x54406288c882a3) (w 0x236424884930a0a 0x8c46681658006 0x6f64bd83d08047 0x2e4c04486051255)) (q (w 0x187c30b86f3016a 0x78448142018f6a 0x2aa44448bf303a2 0x1b7434d861f112a) (w 0x211428d86e30db6 0x8c437888f1016 0x237812e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8523358233),(2,102265320046633),(3,1823976541990731780),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,123156175143044),(16,468400752277372933),(17,842272640483188761),(18,42374213525170718295459442676594786390),(22,77380661420835825108852808),(27,125352848924696),(34,2877899259225504415753),(49,9740061028098951421956),(50,9445777926758532939921),(60,756688309946753156),(61,102815948365981),(62,900812294115631236),(63,122601385418777),(64,5192928282312804053751495929462941),(65,7563980316871830511749),(66,3726593608951045160966),(74,83571407069208),(75,140204511600855),(76,9002826357370961240197),(82,14942214005766452543494),(85,55312710142893124768948297),(88,100067035119783),(89,1787958191875891206),(90,95668115996806),(95,3837319124235667931153),(98,140202833797307),(103,756693258285949060),(104,1044928033423917201),(106,1153052362330144913),(113,47282624094231),(115,974901),(119,842267696774692908),(126,1787958191540346886),(141,63170211452543651740459033),(143,131403183644839),(148,1787958192144269318),(149,10256777031044749778962),(150,10256777044239291965458),(157,7748456757111532191891),(161,819742003801809042),(162,117658147291287),(163,117659959255191),(167,122606016749714),(168,51682952798278),(176,53198971810228306418278551),(177,1144037463540572278),(178,1013412725797691417),(182,8523358232),(187,9408965508355697852470),(190,9224371956382669463709),(192,99516809453721),(196,35667370430758769427669033),(197,14698373267),(198,73753182904656193365049544),(199,65893320173032214063456396),(210,48383075459091),(214,1148547113099509926),(222,515043811100873989199422914694),(230,6752301060730723270792),(236,6235706646178032681105),(242,869290396399902854),(253,328789163828887577),(254,64681442446478739266322448),(255,1098977825887854739),(256,5172606250163274547420911375720502),(260,842273747780272281),(267,14646953510045854253060),(283,5172633486959611431596990904352793),(301,140204511035478),(302,574473093641755076055350182020),(309,1004372544080232558),(310,1013405584475758726),(311,10846928735012546469922),(312,727947130590235460932083179554),(313,10847144912193109418018),(324,819750800968704162),(325,1035923583082487970),(326,1035927981531652258),(332,47833319415828),(340,55315034770457620072530057),(342,55528894382125),(350,265742617739108393),(374,8707678449441822711941),(377,842272646657917075),(378,127008962420909),(379,1031430429688012966),(381,224307687571501),(387,15033425985),(401,1076457628526428294),(402,257522056426302709380226793476),(415,14905257468874591666192),(425,869292046472691846),(428,869292046204256390),(431,106114751643782),(454,68310876637340193592213667),(457,55528894382085),(459,12148048020),(464,463904850171019305),(469,34088551759894),(473,797228950245154852),(475,58337570702943275355152518),(479,12282282134),(485,6715430083433273114678),(487,38387896044061079367925786),(489,792728652910952501),(492,12550750362),(504,140754603131115),(505,36876259239769118265982999),(508,38387748600715076633305108),(524,887298196832829572),(525,109412279795844),(526,950348591616016516),(527,1022406185653944452),(531,3837377684774920298501),(535,9445804936813304217769),(538,125358017413317),(539,112163609419908),(540,8523792463),(541,125358017388676),(544,179226167279687),(545,179227241021511),(546,179227241136199),(548,14362935495),(549,15436677319),(550,15436792007),(554,98530701312902803938115592),(566,27179958350),(567,106114684526745),(568,923326993851793540),(571,824256599485014168),(572,1031423832416952468),(573,986377388634980484),(574,1058434982672908420),(576,128657491853447),(578,1153052362061488304),(582,118780171758322814623465476),(587,815246650847215749),(588,19607695126727539442308243745109352454),(589,4353895523839958990921),(590,128759063745601487286313205764),(592,22549241872),(595,8560226109437932511365),(612,302093036734689081968336068629),(619,4685936913316963606581),(620,9076870067985375895718),(628,999917878962077846),(631,1013420430030217351),(638,69521499733066483058941977),(639,126457260343401),(641,328785314934104084),(648,6383334649110935617672),(655,192420910907422),(656,192422991355934),(663,1153061708313092311),(666,73753035317191153793925269),(667,1008928926708973726),(668,8449514104402369257605),(669,1144037465621446814),(670,1144036915530088606),(687,14905446649199623692322),(691,140754603040999),(704,8707903660212067082409),(707,1062977070777794724),(709,36876591429803774273183794),(710,9371761230047717007486),(722,1071984270166769830),(724,76771438602452825318694942),(729,495452590638030889),(735,2878020867411566338054),(752,499958389490360388),(754,59380406493220),(755,69520134489333801914761318),(757,130307900006578),(767,8744788135111843749940),(771,968374537145335961),(776,434195),(777,1648386740300103726),(785,9445881521099734081711),(786,631423777496863933121885970598),(787,1144045712696983726),(788,15089787958356128956422),(797,7121222428106892509237),(808,292185285143085369019565654038),(809,12953501750),(834,127005875413161),(840,2988579723667761725446),(855,125359358992429),(872,6899902028320287932460),(873,48383075459092),(878,140754603065566),(879,62870636635070971071570060),(885,247601307516997993676629131268),(886,26106216526),(887,1769933346462285828),(889,97318390186118),(890,1254513719845685608452),(891,1805962143481249796),(892,14610172612439680614406),(893,1035927430970384486),(894,1315893708236805254329856215789287278739849222),(895,4949492321115697447237826419957798),(900,14462598659850004201478),(902,14794640053176776130566),(903,702619819073323024),(904,619041353165953937988813824134),(907,3252503),(909,3350807),(910,15101075616),(911,3219739),(912,125906229436460),(913,7416374836886141911174),(914,302090315692188616834932785170),(921,3252517),(925,3252519),(927,3350823),(929,1346637318593495086),(930,262457192598933338478252089362),(933,193133457167108237248782532614),(936,4686022498755333808183),(938,26374651982),(939,3252551),(941,2555776747748960717202868393869318),(943,89070240825351),(946,30225802132279410737332228),(948,351309911013269510),(949,89070240825423),(951,490950640211181612),(952,4686022498755065725022),(953,26575978574),(954,118209782366361),(955,1148544911861424294),(958,69217681669002059599462444),(962,900808995714924616),(963,869289847180992665),(964,774708206148550700),(966,756693807639068712),(967,74355690216328583438475300),(970,1144003375592931454),(972,1026909785281298532),(973,89070912028804),(974,1035916984536039526),(978,963859390498111574),(991,810737003167514676),(992,126456052408487),(996,218258830065735),(1016,729666712316706840),(1019,35738087776304),(1031,864780198695960640),(1034,128657491853468),(1045,819744202422255670),(1048,1107988324952621206),(1058,51682885427225),(1061,7969817698090406273160),(1070,74357719596934553090203814),(1081,9408708775135029731462),(1084,334876401347877429032808620331751103340612),(1091,125906229297196),(1094,4353679326865300561939),(1100,108312365498509),(1103,129208119943341),(1110,1026913084486623269),(1112,4501537034272000925731),(1113,16577421466),(1114,62870636635070970534658181),(1115,140200283398314),(1116,1787958192546824196),(1118,69823436044571310682349701),(1125,1013405584475791494),(1127,75564763632451740893315206),(1129,1013416030708703366),(1131,4353827965996116385811),(1144,604186980938614244832480403494),(1145,123159665246297),(1146,3468384250457521315862),(1147,4058752127206357917737),(1148,52594619603403980974112900),(1149,1040432131049070728),(1150,7379512873936181411912),(1151,900820541996081253),(1154,2474723866150409149111769376186391),(1155,8301940156211544694937),(1156,3911061049688140677126),(1157,884795),(1158,109963645911112),(1159,1841990940500213764),(1160,11878801470),(1161,1941626),(1162,3911061043090265522180),(1163,3691421716),(1164,9076798003793328914582),(1165,3959857188),(1166,4686022498754260066359),(1167,1787947744971767812),(1168,981896881503576211),(1169,1026915284316102803),(1170,3984965149814423920681),(1171,486445391383207977),(1172,1153045214564450449),(1173,71335257271255916770336908),(1174,3959857172),(1175,1049448671051579432),(1176,55528894382121),(1177,77379443674465396205240374),(1178,1044928033423827089),(1179,1044961022799421613),(1180,108311895277650),(1181,1040457422434017446),(1182,7932969247040450437280),(1183,549504032302317589),(1185,140750441783456),(1186,7416383839136319111304),(1187,89070643503128),(1188,1765480330611736622),(1189,29140413947945),(1190,8449514108801221181593),(1191,4058752127205888016406),(1193,9003042531802677977221),(1194,57181383073833),(1195,837758600931737658),(1196,56631627382820),(1198,125906229543076),(1199,8412530542063915925548),(1200,69218419556783805007446152),(1201,97318120980524),(1202,134152566546579),(1203,584378428746742609997659922589),(1204,1040449724912951465),(1205,5152180223495322671225823971057672),(1206,8707908161613006905520),(1207,1031448023216431277),(1208,76775054655256758290907283),(1209,5839028244),(1210,70126110225834137408020616),(1211,15369412771),(1212,134152566677667),(1213,97318121750662),(1214,869290396399935622),(1215,100616656674966),(1216,100617059377302),(1217,9371977413275191230590),(1218,77077802713584914564235398),(1219,4990039804325714370577877165088902),(1220,1153061709118496951),(1221,30240126828564),(1222,8560050448707338371116),(1223,1107986124989816982),(1224,70124191579785292424700040),(1225,7416383839136856023180),(1226,486444289992499236),(1227,8188108845),(1228,8523653165),(1229,1044961019779457187),(1230,1148520721598988442),(1231,1044961020786155693),(1232,8523427186985137225864),(1234,140200014921878),(1235,9003074085041173471428),(1236,8560320675132556468360),(1237,1108003718115508371),(1239,125905692598408),(1240,1044931332160143496),(1241,8707705475438841536675),(1243,1044931881915932808),(1244,1153045213155164313),(1245,9445746394416463552672),(1246,842273747377660054),(1247,1013420427010170904),(1249,9445881507353758081174),(1250,486445941139071012),(1251,9371810715761507786807),(1252,1153061709118447831),(1254,9003042531802678108308),(1255,1107986125593714835),(1256,986391134744920196),(1257,1062977070777671843),(1258,118209782366358),(1259,1126002723462176941),(1260,609136625549358428175966994597),(1261,69822948237334),(1262,88521223381056),(1263,9445881511201578803369),(1264,75566940559929319433240726),(1265,69826908110910),(1266,571991241496346666),(1267,40136738250777),(1268,531476438982516758),(1269,7895936133009253769302),(1270,1040492),(1271,67103352950441143751065734),(1272,133713543764444681722424107014),(1273,59380540940324),(1275,1153061707910537414),(1276,77078097843478997297979561),(1277,1099007517265797316),(1278,968376734759198867),(1279,69823350890544),(1280,69218087537911223741988928),(1281,140204578537635),(1282,73753035317191151713566853),(1283,468429893160771625),(1285,1004400035360940166),(1286,99517413531796),(1287,134152969429156),(1288,8707655931444424056965),(1289,1153027618821578897),(1290,137451504328858),(1291,3557064729),(1292,3800358072196287201288),(1293,126458199769207),(1294,59380608049188),(1295,100063477383175),(1297,193135270555792614949463916548),(1298,32439150157865),(1299,73753035317191153861034117),(1300,328785314464317460),(1301,128655344099495),(1302,531457195314110505),(1303,8707786537483153735837),(1304,3837138964855463813125),(1305,135252212523171),(1306,9445795929614049476777),(1307,3837377679277832085574),(1308,396361851749179417),(1311,73753182900152593737392292),(1315,3246955742287815188500),(1316,3837377679277026476052),(1317,69822948237350),(1318,7969961814379738636420),(1319,59380540940361),(1320,17047142519),(1321,1099008066954502308),(1322,9408947490659057287334),(1323,125906229543081),(1325,1004422576154566802),(1326,35737148137504),(1327,463926292795432998),(1328,391847256133091353),(1329,752158315597078536),(1331,999919527893885085),(1332,3691421732),(1333,3800475178429438803972),(1334,454911946379567124),(1335,55531176271892),(1336,2089281329887176148009814791102489),(1337,29139205824520),(1338,671084725137514504),(1339,1144008871808704613),(1340,6778478637),(1341,531454996156563478),(1342,1098981125563646100),(1343,27381284942),(1344,1148545463832297670),(1345,1153052362061512813),(1347,1751918947952803844),(1348,779209057466744977),(1349,69826907979838),(1350,842261101785809043),(1352,131403183644834),(1353,140750441750688),(1354,140203236565190),(1355,69825297129527),(1356,14646953512796176924678),(1357,1008908574669512745),(1358,1099004218328064201),(1359,17114341536),(1360,140200685838489),(1361,123157516558372),(1362,531473140380385302),(1363,90716957892709),(1364,463918595274367001),(1367,30240126902313),(1368,1148547112696766647),(1369,1026913077574344741),(1370,1153052360249286801),(1371,3245564390971561965798148180426822),(1372,1107986125593895081),(1373,6752228991040648011912),(1374,1062975419295539364),(1375,9076798002144061104275),(1376,129205167079597),(1377,134702725218474),(1378,74357461315493724436447433),(1379,55529028624425),(1380,140754602934447),(1381,9445881512850846253229),(1382,9445881510651823202480),(1383,8560081978854747472005),(1384,1769944893548969988),(1385,1040454672580264008),(1386,905319193217540233),(1387,14362787959),(1388,887309743919513732),(1389,12953428128),(1390,1026930677746540588),(1391,819750800968704165),(1392,15033630809),(1393,102816082665626),(1394,792728653180010605),(1395,17114341552),(1396,972865490711117847),(1397,8523395679932774949014),(1398,140200283398294),(1399,1044961020786090153),(1400,23575750731575332173905926),(1401,468429893160738821),(1402,1148548761763111099),(1403,9408902454662783312048),(1404,140200685994144),(1405,134702725218458),(1406,43828246911458822951649286),(1407,123708011552925),(1408,9076622340864584392851),(1409,1044961020786090148),(1410,137451504246947),(1411,463904850170945558),(1412,32039744327098150898679812),(1413,129205167120557),(1414,7969898756287098986644),(1415,8191327264457341984921),(1416,100617260425342),(1417,1153061704621629599),(1418,118209782366367),(1419,14362542169),(1420,3557105669),(1421,1153061707440644297),(1422,66195256380948201331654803),(1423,8449410519962276364451),(1424,1126020315916681373),(1425,5973172277),(1426,3557179417),(1427,1148555360443678815),(1428,1058442681066487971),(1429,3837386668332527419400),(1430,8302012224801839775785),(1431,1008864593734516752),(1432,3959857177),(1433,1112518865702125732),(1434,4353823444802960932889),(1435,7969817684896266739848),(1436,1148548761762881719),(1437,35666780062882019517325337),(1438,6494033126851788021869),(1439,8781695141208057897161),(1440,1107986125795147926),(1441,4353927054535982620710),(1443,3246910701343672049672),(1444,842273747243442339),(1446,8560302678878136598664),(1447,12949965645805820968966),(1448,314472436168150064948052402182),(1449,534840575527900425226289602610),(1450,9408902454662380519569),(1451,1148541614534426769),(1452,67701543152012896275398660),(1454,125359359328361),(1455,1148547113166889158),(1456,1031427131153162388),(1457,73753035317191153793925252),(1458,819743653069250706),(1459,3837170490052855488520),(1460,1035953273654050889),(1461,137451504312474),(1462,1053962173263855674),(1463,314460346208932596312183013380),(1464,35738289020969),(1465,1053962173263740972),(1466,262457192598933338477446610948),(1467,999917878961684551),(1468,1499271),(1469,134152566579347),(1471,134152566710435),(1472,1053962173263904832),(1473,1053962173263806516),(1474,3800295016303744548899),(1475,4706088540011570805344040878407813),(1476,463926291654434857),(1477,3763460089245669244944),(1478,56631627423780),(1479,729669461565677620),(1480,134152700993700),(1481,1053962173263822902),(1483,963857191877664917),(1484,572013781484757033),(1486,29140078370836),(1487,48380189507591),(1488,77379554490087312689700998),(1489,609121814252091692985545334792),(1491,810733155279609988),(1492,1053962173263708200),(1493,135252481073302),(1494,99517413400709),(1496,23576414872910430543675398),(1497,572024230804463647),(1499,212942008510163922423170252804),(1500,3062402729309374701572),(1502,35738087710761),(1503,9445881507353758081184),(1505,797194311400996900),(1506,463906499706937385),(1511,14646980534942153359364),(1512,1031447472118210706),(1513,619044377583409274917980520580),(1514,134152700993684),(1515,48380659310599),(1516,4353900032386247475235),(1517,3837251552646923583513),(1518,968374536876777616),(1519,1008905833407086636),(1520,815240603533221912),(1521,1148549307223376006),(1523,3246910701343672049684),(1524,77380661420831975677231238),(1525,128654404575399),(1526,486445941138989091),(1527,2877930791019294539780),(1528,135252212596759),(1529,1153045214564786336),(1530,6308945942),(1531,1153045214564819104),(1532,9003074083391569952837),(1533,9224435015574619504751),(1534,609121814252370951897644081160),(1535,135252212621478),(1536,1837523628380954628),(1537,531457195313979417),(1538,137451504115859),(1539,1062962225491771532),(1540,1013422629254963357),(1542,125906363785260),(1544,549474892626935839),(1545,4161200135),(1546,3246847647099859902472),(1547,25994561772635407880601604),(1548,1053962173263970376),(1549,328785314866995220),(1550,9003074083389556687011),(1551,604186074244150467317208473732),(1552,3726688202134600597508),(1553,119686534126683053747281926),(1554,3837170491702391414819),(1555,8052374120802385627220989945462790),(1556,633902378359595156338608824470),(1557,8412192734150725451792),(1558,999917878962077875),(1560,262469887574431397696359268368),(1561,9003074084491283210404),(1562,19607857361241940465230311890937233412),(1563,99517815881782),(1564,117655663738887),(1565,4686022466316049661978),(1566,31435318297265438485454873),(1567,123157450342549),(1568,31435318265738591692202009),(1569,102266796204086),(1570,141302546022500),(1571,125906229469332),(1572,1040457421293019305),(1573,1107986125795172515),(1574,35737349333009),(1575,35736879570961),(1576,35667370430758769427931209),(1577,6778429481),(1579,3837377679275214405637),(1580,125906632220845),(1581,1071983718397567139),(1583,2109588495269298967992738181750792),(1586,117656267997263),(1587,869289846576250933),(1588,67103352950386161659338793),(1589,486447590608248900),(1590,69826438283313),(1591,531476438982516806),(1592,8412553066102185599013),(1593,73753182891143743202042029),(1594,1067481769849749549),(1595,499956736397221924),(1596,549504032302317587),(1597,549504032302391315),(1600,8486533697737938059366),(1602,6161744005855139651654),(1603,8302007710205149913224),(1604,1787958191875850246),(1606,1098978926540390548),(1608,486445941139087396),(1609,1582159184632895982664006456360964),(1610,59380608049220),(1611,549504032302620722),(1612,1769933346932170758),(1613,118780208557230421998370822),(1615,35666558697440188184322073),(1616,193135270740314107678650736649),(1617,99517815881786),(1618,114912388489348),(1620,215512735539230),(1621,3557064709),(1622,876589),(1623,9445804952208480247977),(1624,1148544913740734662),(1625,4990062091780815524013949850370070),(1626,65965048916467174889412824328619352068),(1627,140754603163879),(1628,1148555359906701527),(1629,725127920196173844),(1630,13423386765),(1631,1040457421427155113),(1632,123156846076005),(1633,9445881513402145833161),(1634,923333042709495965),(1635,1108014716520554662),(1636,1044941227764793508),(1637,129208120172745),(1638,119989614077765957342773252),(1639,468429891147571236),(1642,900805694293991495),(1643,127005875388585),(1644,4353900032388126613551),(1645,55530236583956),(1646,972864940955304072),(1647,7969817686545936883848),(1648,572022030170857527),(1649,1153061709118496943),(1650,1035937875927687239),(1651,7248191524),(1652,55528894341156),(1653,6778429485),(1654,8560262138234951311496),(1655,55529028624429),(1656,3984965149813753020436),(1657,57181383073837),(1658,876645),(1662,257522056426302706631447724036),(1663,125358017388681),(1664,972865490711134341),(1665,1153061708850012379),(1666,8560194570494699405465),(1667,1098978926540333209),(1668,1148555359436939479),(1669,1153061709118619823),(1670,9408879927316784357544),(1671,864791745782644800),(1672,130307430326404),(1674,9371761233896812986494),(1675,9445777915215808602288),(1676,8560320671284265549957),(1677,2877984836415524159494),(1678,887299847174111366),(1679,1040432131183288470),(1680,1044931881915957381),(1681,135252212596871),(1682,7785341243557791547526),(1683,619044377583625478490983645330),(1684,1153061708850118843),(1687,6899798442230055862412),(1688,9003056068993060470853),(1689,6420228132309881241733),(1690,1107988324952694953),(1692,135252481073318),(1693,1112518865903722660),(1694,1144042962843959422),(1696,1053968771273293926),(1697,76775792371877526388113534),(1698,569518312055557765267955957804),(1699,9002826357370692771973),(1700,7416415369282788245638),(1701,126455314186407),(1702,8302007711304795758728),(1703,76773689407023226968768638),(1704,1148518522240229545),(1705,1148555360443310255),(1706,3556933651),(1707,824251651145777296),(1708,140204578537530),(1709,125357748199465),(1710,9445881513402212679855),(1711,463901001746030614),(1712,1040434329870999715),(1713,1148548759414038623),(1715,14646953507848106164230),(1716,1098981125563588761),(1717,3246955742287815188502),(1718,56631627194409),(1719,9371972910221762240575),(1721,120409074057373),(1722,6899870508621260685452),(1723,1099007517265797284),(1724,463897152649986056),(1725,55529297059885),(1726,1153061708850028766),(1727,13540261456164526620678),(1728,9224480048819497001128),(1729,128657894621388),(1731,9003042531802678059156),(1732,9999704117),(1733,486445941139251220),(1734,59380406493204),(1735,1941631),(1736,74357424408490929508909206),(1737,1148553157863235759),(1738,1148553157863170223),(1739,6494042138999314997388),(1740,140203706269889),(1741,8707786537483153784989),(1742,3837377679275214446597),(1743,38387195193896963911598121),(1744,1053962173935091798),(1745,391847256133115929),(1746,53199119402182096639008866),(1747,54429986775078),(1748,1148541615004516551),(1749,125906363785380),(1750,531454995149824019),(1751,56631627194404),(1752,8449387998665067561094),(1753,1031419433027993733),(1754,8634085144975337824411),(1755,8560329682332482404521),(1756,15436791927),(1757,76775423635187974798934142),(1758,127005875314838),(1759,631424986976139918658319859870),(1760,118209782390937),(1761,1040432131183157392),(1762,9002826357370357227653),(1763,100617461899411),(1764,9408663734191557648528),(1765,7896021704150952878166),(1767,23576451838462769070538758),(1768,8523220013704958509190),(1769,1053967671761666148),(1770,133711428365661822899751796740),(1771,73753035317191154129772708),(1772,140200283185299),(1773,1148518522240098457),(1774,1008895387510186133),(1775,31435318297265438485454865),(1777,135252212621462),(1778,1008905833676054674),(1779,8338730053320861573163),(1780,123157450268821),(1781,9445777915215808430253),(1782,123155571187764),(1783,8191327264457341788313),(1785,9999671349),(1786,9113754549483296104617),(1788,1098977825887821971),(1789,73752739953079104916627588),(1790,8188158051),(1791,2877984843562349699078),(1792,396339309344661509),(1793,118477608307068424572575750),(1794,4021867632513694113829),(1795,986391133268525188),(1797,1099001466663116969),(1798,328789163828871193),(1800,999917878961954963),(1801,9445777926760881848493),(1802,28714866200691005316071430),(1804,71333117390389973364220053),(1805,4353922552585689817158),(1806,134705208270948),(1807,123157450358946),(1808,815242252061605928),(1809,193138293128650120546627035142),(1810,6678464537692285845544),(1813,56631157776457),(1814,815246651652546713),(1815,8412530542063110619180),(1818,569519521424157798756376035400),(1819,11073396756),(1820,33551713352943919494979625),(1823,69519212080070323577438310),(1831,3837251556495415623705),(1833,57177826205703),(1837,3691421721),(1841,6752323573230227259432),(1847,6899897528018927386668),(1849,680108420825276486),(1850,105785363075771796050657302),(1851,6494015113553259995281),(1852,1148520721598955670),(1853,126457259827241),(1854,30240126844950),(1856,4686004453566807547935),(1857,815232906212769832),(1858,604184865318429931880976892068),(1859,75566350070450431110185062),(1860,5071211541165355067697819817230470),(1862,12147916837),(1864,531481937547378695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32b468d8c4d1211 0x340c2968200852f 0x80637186db0db2 0xf2a14dc2450731) (w 0xe641cd8b7b047e 0x20fc10086710cc2 0xf7c43b8809052e 0x30e411b83e107c6)) (q (w 0x1414011809715ae 0x8de01188908403 0xf7c43e429d8402 0x806100829d057f) (w 0x1b6c36c852d17c5 0x464614429d8dc6 0x146c2968bf5016a 0xa72161c69f0db6))) (q (q (w 0x2c441d1875b016e 0x80434f83790006 0xb9e011888b0f6e 0x6d45fa8097111d) (w 0x209a175c0230362 0x70c4448005037a 0x102c405843f0116 0x185c0a8889516da)) (q (w 0x12cc447851b0c36 0x1b6c36c8d03014e 0x524371829d1392 0xde40018b110a0a) (w 0xbac17383110d3e 0x8c44882010046 0xbae68d874a85cf 0x204217cc0b7000a)))) (q (q (q (w 0x38ac245881b085a 0x205c40e8815010a 0x2dc17c81e10192 0x31bc46440c98966) (w 0x22c0de42f98922 0xc4e0538da11066 0xc4c18acbf117e9 0x12cc1bc80031622)) (q (w 0xc5440b43138386 0x145ab85130626 0xbe4064840b0386 0x36e461c86c30be2) (w 0x340c28d861b0c2e 0xa744e486db0db2 0x2c4428281490dc6 0x1ab434f83790006))) (q (q (w 0xc4e09f8e828193 0xcf623c82531c31 0x28cc4ea8c3f0625 0x11e2189c379051e) (w 0x2144728bdf1c32 0xc4c41a833b000a 0x1f4c4668379065a 0x20d21bbc84f1032)) (q (w 0x102c0e180050626 0x23343e9829706ee 0x1a7c0a486c30be2 0x91470f43138d5a) (w 0x2d621e5ca33074b 0x177432f8c7b06e6 0x233419d8e011212 0x20d21e8c50517ae))))) (q (q (q (q (w 0x213c1e883cb8796 0x14142058bd7052e 0xf4635688cd0d86 0x70c42780050795) (w 0x1a2c1e887d3052e 0xc4c46688dd096e 0x324189c69f0292 0x80417383e107c6)) (q (w 0x4fc3ca40c98046 0xde451989d51422 0xcf447642018d4a 0x20ec19d8005010a) (w 0x23643ef832d0402 0x1ab436185f106f2 0x802173c897103e 0x70c002883b06a2))) (q (q (w 0x17c440f82e70816 0x80644b86ad0d86 0x1d2c1cb80bd14e9 0x2f3a173c28f048a) (w 0x1be42ee865f18f6 0x20ec19d8e010b52 0x23643ef840b05ce 0x2572173c00310aa)) (q (w 0x21441d88ed048a 0xb9c0e181c7000a 0x80447184b70d16 0x524361829710aa) (w 0x1ab446c87df0a0a 0x220c1bc8003112e 0x225c1f083e307be 0x8c00180c90403)))) (q (q (q (w 0x19d44e18d908193 0x232a173c5290cd6 0xcf636e854b0c3e 0x121432386010bad) (w 0x153c4658321050e 0x366a1e5c4a90a26 0xcf21e8c6050de6 0x13c17343ed8952)) (q (w 0x14a436e83ed0c36 0x1ee41f643ef8dc6 0xfbc44788450a36 0x1b8c4378d591016) (w 0x2e4c1f788088867 0x191a22dc6b50d6e 0x1b5441f84bb8de6 0xfb414b85f10a5a))) (q (q (w 0x1ecc25488090d86 0xf7c5c988770f6a 0x1b8c21983e107c6 0x1ad435b86a70046) (w 0xfbc40544338192 0x146c18a44c39ab2 0x223c40583ed062b 0x2c443358d590986)) (q (w 0x132e37186770006 0xe7445a80f51975 0xfbc2388e25010e 0xb9c08c86630cee) (w 0x1b8c29486dd0c36 0x2052043c28f0966 0x25ec04384d5867a 0x1ad435b866b1466)))))) (q (q (q (q (q (w 0x2f74259813f0282 0x1b7430f861b05ce 0x35aa043c6e30a52 0x17742a586fd0386) (w 0x1a242db86c30e1e 0x1e8c4098803103a 0x182c26986a707de 0x1b7430d82e70232)) (q (w 0x135428286e30a52 0x2f7405b84b3010e 0x1b7430f861b05ce 0x141435a86b70a52) (w 0x1b8c33b80031622 0x1b544bd898485cf 0x17545aa44d58a5a 0x2c4c0f683230a26))) (q (q (w 0x1b7419e854b0a8a 0x144c5d041ed8dc6 0x7b425484ad102a 0x354436185f109aa) (w 0x1adc35384030292 0x19dc0018b110d6a 0x265c41b41ed8dc6 0x244c323433d9042)) (q (w 0xcf400288cb0642 0x28ac1e583d1153a 0xcb4205433d8952 0x70c36185f10c8e) (w 0x4645fa8833000a 0x14b436a833d0782 0x19cc0a483ed0a36 0x1ad4353866b0cc6)))) (q (q (q (w 0x1b8c33b80031622 0x12ea19ec4a903da 0xf2e371852d0daa 0xf2c54e85130a89) (w 0x17c467a88051036 0x1c3c3d18813052e 0xcf44018c4f0d86 0x198c33981490952)) (q (w 0x19dc0018b110d4e 0xf2e17381ed0dc6 0xbec6e98c7316e5 0x1b0c31480850be2) (w 0x10643af876b189e 0x3c5d48a03002e 0xf8c17381ed0796 0x19cc01184cb07c2))) (q (q (w 0x1ad435b86a70cc6 0x32433b80031622 0xafc44840c98866 0x32411b42bf8046) (w 0xf841f18312846f 0x32401182bf046e 0x8e00180230402 0x21843d7808510d1)) (q (w 0x7f646481fc8193 0x19bc30b8a671705 0x201c36d86dd07da 0x21940918bf50a36) (w 0x216435c86e31392 0x8c1ef8e5b0f62 0x30246818b928403 0x20fc2ec8b330dc6))))) (q (q (q (q (w 0x17c45f7891510fe 0x83c01584210ae2 0x202450b86d30d86 0xe4432b836906d6) (w 0x215c43b87b30202 0x80628280230402 0x8de43e8e5b10cd 0x2d52100c0230402)) (q (w 0x32441e86030b9e 0x218419683111a36 0x2cb205bc0b70f5e 0x26ec0de882315da) (w 0x102c0e188070116 0x6c421f885f016e 0x2fd44358b830232 0x146c30d861702a2))) (q (q (w 0x1b6405384b310ca 0xa7468189c90db6 0x1ec4100869f0dc6 0x219205bc5050046) (w 0x1b8c1f783ed062a 0x2e0c33b87b10d3e 0x2dc40386b70d6a 0x2f9a05bc0230402)) (q (w 0x134c61c42bf8352 0x124c17c42e789f2 0x16fc0fd823285f7 0x10ac05183190622) (w 0x1d6439a87610802 0x15c43778007150e 0x2e7c36986c30056 0xda41b58a17057e)))) (q (q (q (w 0x14141c8865706ce 0x40410083a30006 0x8c4338007816e 0x2fbc388884e816f) (w 0x1b0c107802b0be2 0x224440c8a170da6 0x14141c8865706ce 0x1f4c3ea88cd0202)) (q (w 0x12ac1ab8dea83f7 0x8040fd80b68627 0x145c29b4201800e 0x2cc444841bf837e) (w 0x1c10086b9016e 0x30246b98d3c800f 0x2fbc48a88550bb2 0x285c369802b0842))) (q (q (w 0xd8c1b4836b103e 0x23643ef8505164a 0x2de00188e90202 0x1c44b802310da) (w 0x1c4368b310006 0x2e12003c0030046 0x3a22011c21104c6 0x2645e94201802e)) (q (w 0x80624082008797 0xe621e8c60b164d 0xde45ea810b1a2a 0x21344e4884e87c3) (w 0x2cbc0b2829687df 0x304c0778331195a 0x102420381c5038e 0x6a077c0070006))))))) (q (q (q (q (q (q (w 0x2c1404c87a5012e 0x3be1bd8c0501de 0x21f20b2c9c910f9 0x21ec0b282978dc6) (w 0x20aa077c25b01de 0x59603d809916f6 0x3bc44780971121 0x70c3718bf681df)) (q (w 0x223c44885290812 0x1c07786b91ab2 0xebc1f986c281df 0x21ec56b836d04b7) (w 0x1ab400389c91192 0x10ce00384088857 0x7e42ef82df0e89 0x101c361811d061e))) (q (q (w 0xebc1d683c9078e 0x1ab4003868d1806 0x10ac07741f986da 0x12ae0fc80ee8857) (w 0x20245c9852907d9 0x1adc255887b0f6a 0x96a215c42b0d6a 0x21f4466836d0d1a)) (q (w 0x3bc00386ad0856 0x3bc0fc829684b7 0xc3c5a740ef84b6 0x21141d584910a42) (w 0x13e461c8123193e 0xdec0b2425b89a6 0x15220b2c83f1012 0xa6a14bcbf30a26)))) (q (q (q (w 0x144128a11186e 0x59462186c30be2 0x21dc4048d1b107e 0x7140e3832d04b6) (w 0x30e420484070386 0x1c00181490d16 0x3be07784f909a6 0x1ab400380e30791)) (q (w 0x5962b28bf881c7 0xf2a045c08b031d 0x22dc6028081059a 0x2061bc869f0d72) (w 0xde45ea8b970775 0x1ad419e8da0831f 0x7840458da08797 0xf2c36c829d0c2e))) (q (q (w 0x2c44294852d0102 0x1a7c68183790006 0x21c0028ba88117 0x187c35c8da11196) (w 0x1b741f686db0c2e 0x5245888d030116 0x14141bc869f0006 0x22e1bc8d22810f)) (q (w 0xa6a043c6e3010d 0x39e416d429b86f2 0x2a45658015027e 0x352c04980cd022a) (w 0x2fdc1808309006a 0x180c17a825308f2 0x200c19980851036 0x346c40286e30536))))) (q (q (q (q (w 0x70c0e281c7065a 0x204c2948409080e 0x52404388170f46 0x20d2043c379000e) (w 0x280c5f440939c16 0xc245178c3f0112 0x23945ef860308f2 0xcb4199884f010a)) (q (w 0x101c6278b71038a 0x23341bc80070812 0x4563ea88190fa6 0xc0461f82cd06ed) (w 0x31145ef860308f2 0xcb4199884f010a 0x101c6278b71038a 0x1f4c04981150812))) (q (q (w 0x52404388dd119a 0xde434f80070006 0xb0c053818e810f 0x134c34f808b06f2) (w 0xcf40f68ba8822b 0x340c04081150d6a 0x1a7c04584d30292 0x346c14d88048103)) (q (w 0x202045c8131006 0x134c61c808b0dc6 0x1a2c20481c5080e 0x2622040c0070a0a) (w 0x5144f086e30d72 0xa3c00286b907ae 0xde434f81490102 0x1c20481c309a6)))) (q (q (q (w 0x1ae46028bd28103 0x213c002809900f6 0x20643ea80931a36 0x70c0e28081119a) (w 0x1a2c61c8409080e 0x524282808709a6 0x3bc1bc869f000e 0x116c0fc84c28103)) (q (w 0x1902043c6e31392 0xbaa045c6010b9e 0x102420381c5038e 0x127c2a54093800e) (w 0x10fc71584590a36 0x31404340ef8386 0x219472d887a810f 0x21ac6d18880822b))) (q (q (w 0x54428d8548831f 0x21d20f6c4f9087e 0x63c0f6885f1b46 0x144c08a84330386) (w 0x20220c7c0070292 0x336a0f6c8071cb6 0x21d443f82c38202 0x7140e3825b10ae)) (q (w 0x2a5456b8409080e 0x21c2248115031e 0x21e00380030dc6 0x96c42c80c510c9) (w 0xc34681f91cb6 0x10240e381c5080e 0x14945c940c5800e 0x20fc5f98c091596)))))) (q (q (q (q (q (w 0x4043698d1b0842 0x31442b87b310ee 0x101c0e181c5065a 0x12b437185050812) (w 0x8dc04381ed000e 0x2162062c081010f 0x4b457680e501c6 0x2162071c3a30232)) (q (w 0x7cc0fa8b39078a 0x98c2ca82a10c16 0x3e464c81750ab6 0x1c7c38b80e31452) (w 0x24c38486f900c2 0x16d434487af10c2 0x1c20481c7038a 0x15643b786c281c7))) (q (q (w 0x38a08ac6550aa6 0x18407788650a52 0x346c08a8cd90126 0x16d42048407038a) (w 0x217c43585050d12 0x1b8c00388610f5e 0x1be4059874a8127 0x32e430b82008167)) (q (w 0x13c433e8675097a 0x12a4059830b17ba 0x1a7c494854b1bfe 0x101c29486e30896) (w 0x1c20481c70386 0x1ae41b384c28167 0x10c071cbe9164a 0x1f2c07140ef8dc6)))) (q (q (q (w 0x70c49480ef0166 0x14a437180070812 0x2ce0038409038a 0x71c66c84251925) (w 0xda420489e7038a 0x2c9420385b50cb6 0x23843e788c9117e 0x2ce07380070166)) (q (w 0x22543ee88cf10a5 0x10fc558888881c7 0x37fc6ac80e30402 0xd8c1b3849119ca) (w 0x14942548b2502a2 0x15242a78b570a36 0x1a7c00384090386 0x39c17384f90dc6))) (q (q (w 0x52405984d30a26 0x1b8c5df40938126 0x22403480d68167 0x1ec4678c050f7e) (w 0x201c35386ad10b2 0x322034c83d0f62 0x192c2d685cf19b2 0x45403486c30be2)) (q (w 0x7140e3832d1a36 0x1a2420484070386 0x1c43087af10d6 0xa741078b3c80d3) (w 0x1ae44268a170d86 0x195c1b3888f1bfe 0x232440b87d1164a 0x101c196869f0f9e))))) (q (q (q (q (w 0x15c43b240c9800e 0x285c36986c30056 0x2c9432b836906d6 0x113c06484f905ce) (w 0x70c059810101ce 0x2c6a071c0070812 0x38c03440ef8dc6 0x1a604984ad0dc6)) (q (w 0x14bc5fb86b51705 0x186c37185291a12 0x52c28d8bf48127 0x21a421189730a92) (w 0x144c2248865152a 0x1b8c0a481c30126 0x24e003840910be 0x24c25689111599))) (q (q (w 0x1c42049c6e3000e 0x1f6442888930d72 0x17c41718a531036 0x1b4c361820f0ae2) (w 0x101c32b8367142e 0x4040038505164a 0x31404080690126 0xd9c35c889080d3)) (q (w 0x24e4338b2503f6 0x24a096c5330db5 0x1a604080c500d2 0x152a040c07508c5) (w 0x31630f862d1196 0x63e1b2836710dd 0xa720f6cda311b9 0x12c451a41f58d3e)))) (q (q (q (w 0x21f40f6886683f7 0x1a4331809683db 0x2141998406812f 0x80621981c5038e) (w 0x8de33386611589 0x71c2038cd90109 0x154c2d78433038a 0x114a173c0070d12)) (q (w 0x1d5c3bc84450942 0x33d40e387730dda 0x1c21185bb0812 0x23045698cb085d7) (w 0x239417388e705d6 0x25c28288cd0fa6 0x1a434084d30cca 0x21c04b8092867b))) (q (q (w 0x110c5524097867a 0xdde3718cb6867b 0x198c46f82e711c2 0x22021e2c09700d2) (w 0x96c43f82e706ee 0xbec61c8407078a 0x21c0e281c70d02 0x198c00380030866)) (q (w 0x25c56b850500d2 0xeac1878406810f 0x10cc0e281c7010a 0x21f4340812311ca) (w 0x7b446e88cd0fa6 0x25c0348087000e 0x198c30d8176810f 0x238446e80870746)))))))) (q (q (q (q (q (q (q (w 0x1a446487cf05ce 0x219434088df012e 0x1b6a0bbc09700d2 0x198c3308669062a) (w 0x1b8c0348177010e 0x23ac340886a82ef 0x5dc70e809283db 0x217212dc08700d2)) (q (w 0x101c199883504fe 0x71c47380850c36 0x1f4c21982e7038a 0x1c12d8177119a) (w 0x25c03486610cca 0x14840a84177810e 0x1d543ab877f0886 0x21a0e3ca6f0ee6))) (q (q (w 0x5dc04b88dd0192 0x1f7421f87c48193 0x2d5c28d81f502a2 0x11240e18549152a) (w 0x1a0c21986e30a26 0x198c0a4809301c6 0x21c282809700d2 0x1a606481770716)) (q (w 0x1ec04c81ff0f29 0x101c68d8855048a 0x10cc44b81c506f6 0x1f7c003888303f2) (w 0x1a4001881f11b2 0x1f7c0038dfe810f 0x24e001806911b2 0xc40f83e1010d)))) (q (q (q (w 0x2dc44b408780d2 0x25e4368b2506ce 0x21e0348003010e 0xdec03d80991a85) (w 0x7e4049889710aa 0x1a4001881f1106 0x28bc60f8794816f 0x11e430182530216)) (q (w 0x2154042809911da 0x2dc40e2832d0666 0x1f7c2048407189e 0x21c41d881f11b2) (w 0xde40348003000e 0x7fc20c40c9816e 0x264129899f1336 0x1f842e7809310aa))) (q (q (w 0xde40348003103e 0x80204cc0c9016e 0x1a446c87df000e 0xccc71140b78006) (w 0x26443684070866 0x21c41d80b711da 0x1a446c87df000e 0x332c6dd40078006)) (q (w 0x238c17588c7046e 0x9146628cf5038e 0x24c2198855038a 0x23bc40f88e90a0a) (w 0x20ec46c87df05ce 0x1c34088ed016e 0x2832043c00300d2 0x24c043885501ea))))) (q (q (q (q (w 0x1a0447680b71076 0x25c0348003000e 0x102001c0690006 0x299a020c067048e) (w 0x14cc0be40678a4a 0x24ac04480b480d3 0x24e1178ccc810f 0x85a04bc1f10dd5)) (q (w 0x26645c839101ee 0x138a05bc23d0561 0x9fc3bb40c999ca 0x5de1c289aa81c7) (w 0x192a064c0c9102d 0xcc4203417d8c02 0x8a407e41c587ce 0x38432f40998132))) (q (q (w 0x12546bf861281fb 0x7d60d48b46838f 0x1a2c21f85b50b2d 0x79c0f2816283f3) (w 0x80c10383b883ff 0x81e2e882b88403 0xb7c3a5422f849a 0xf1c6088407061a)) (q (w 0x209a11bc6ad0d86 0x17dc50e425b94f2 0xb9e2de82df8442 0x20a2175c27d0c49) (w 0xc3e45288430442 0x197a019c033170d 0x172c4fc431581be 0x174470943318d3e)))) (q (q (q (w 0xf1613b851086ef 0x19cc2b183d705b1 0xf2e34d8a5485b3 0xc5c36643e18b96) (w 0xee218bc3f7078e 0x6dc0d043ed8d3e 0x6de176808f092e 0x25f2176c3791399)) (q (w 0x35cc490442b95c6 0xf1c12f8de68867 0x1dba22dc36d075a 0x11224bc6c31c36) (w 0xfac5a844ab8352 0x1b3463684068977 0xf94261c6a90d0e 0xa4614883b08997))) (q (q (w 0x328226ac0eb07ad 0x2c1c2d983b1063a 0x16e472744e384d2 0x16c64d876689e3) (w 0x9940da8b8b0886 0xec4530826104d2 0x48c25b84e1108a 0x352c5fd859484cb)) (q (w 0x13e6331866504be 0x1446107822b1319 0x197a28ac61b1a51 0x1ac43a8451d8d5a) (w 0x39c34588648a67 0x150635a86228a6f 0x56e0ad80e916c9 0x178c0f980dd16e9)))))) (q (q (q (q (q (w 0x9c4f283c90d9a 0x6c40954543862e 0x13b2095c3b1075a 0x335a099c4bf0266) (w 0x10ea1d6c5cb1b6e 0x296a276c0390912 0x18453945178a2e 0x164665687728abb)) (q (w 0x1844081859b842e 0x16a62b08a3e8b3b 0x16fe03b85cd0569 0x24522e6c4f702a1) (w 0x3dc6aa45ed8c22 0x84c1b4838e81ef 0x28e432e8b248bf3 0x188e2ee865e8c1b))) (q (q (w 0xa940d483190089 0x3a312c407053e 0x188a33cc5fb0c02 0xd9c07385ed098e) (w 0x1c0b646c7925a 0x9843a182c0800f 0x94411f879c84c3 0xe641be86fa8de3)) (q (w 0xc3ff46fd872e 0x1b0a382c10f0e07 0xebc1e48c11120a 0x1ab41ef836d0d1a) (w 0x3722383c8d50793 0x1c2e1c182771cee 0x1c3e6a3823b0f39 0x1e72388cd071039)))) (q (q (q (w 0xde44e747198496 0xb9c64088ea8e53 0xe5c396c6f110a6 0x20e417388ea8e5f) (w 0x1bc637888531902 0x229c39ac00302d9 0x1c443ff473791de 0x2aea388c8a70006)) (q (w 0x321c40e473d8212 0x239c1bc8dc900e2 0x229c00187ff0e6e 0x2074087872e8e83) (w 0x1cdc34f88390e52 0x1cbe45380030ffe 0x214c39bc5f71929 0x16ec211881d1c5a))) (q (q (w 0x1cbc3a0850f118a 0x7b400187ff11ce 0x1c46453838b0e22 0x1bec35282010df9) (w 0x1e7412586f08dfb 0x1a940bb86f18402 0x1bf637e8379073a 0x28cc37dc6fb072d)) (q (w 0xb9c429472f8d4a 0x2f7440e81df127a 0x1cbc41c86fb0502 0x2ffc1c586fd03da) (w 0xde435287110776 0x77e35281770de2 0x1cb40f68b7b1039 0x20720f6c38b05ce))))) (q (q (q (q (w 0x7b442988e715fe 0x17dc42941ed8e22 0xde452b824511d6 0x1bc40f688388de3) (w 0x10420f6c6ad0d86 0x1f745ff828111a6 0x1bc638886e90e22 0x7b437886611721)) (q (w 0x7b60f688e70df6 0x3a4102803b0f39 0x19841df8a0f17aa 0x22541ea8d811a96) (w 0x822378c37903da 0x11dc33081310e1e 0x28541bc8d39077e 0x1bee37881ed112a))) (q (q (w 0xa6c12580eb11f1 0x82237eca0f17aa 0xeec0a281310e32 0x9ec13b86fd0cc2) (w 0x28541ea86f10df6 0x22540ef83790fba 0x3a43ce414583da 0x2f541dd82010076)) (q (w 0x514331866b141e 0x3a61bc81ed112a 0x516177831f05ad 0x239a0efc429123d) (w 0x103a0f6c4110dd2 0x1a7436c42098696 0x239c0f1881c85af 0x19ec29a41ed83da)))) (q (q (q (w 0x35f2177c3970732 0x6ac47a431f8cda 0xafe0908153057e 0x22521a5c6b11239) (w 0x229c07488810e0e 0x1c0c45340e983da 0x3014396453583da 0x23bc35c881d1072)) (q (w 0x229c29a814902da 0x1792378c0e903da 0x231442986fb8bee 0x295c4838e2d11d6) (w 0x239c1bd820f0de2 0xe5c29a80e9103a 0x20740f688a70e0a 0x2447038d4481d3))) (q (q (w 0x1bc642987dd011e 0xc1237ec3670799 0x25f421582c90322 0x2de13b80b68e07) (w 0x3722382c06b1a31 0x1a7c50981e51b2a 0x1c3e1ad86e515f2 0x25f2388c22519d1)) (q (w 0x179a104c4110412 0x1dca2f3c107021a 0xac1ca47198126 0x1e72369c1030da6) (w 0x1cb634f806b1466 0x1c439683851b91 0x1cbe1c083d48e5b 0x11623a0c2550b09))))))) (q (q (q (q (q (q (w 0x1ec74347438176 0x150e35885428e8b 0x35720f6c1ed114d 0x53c1eb4749868a) (w 0x53a3a5c015070e 0x2a441ea83d90712 0x1ae436c86db0e96 0x1d360b688ee8e97)) (q (w 0x39ea3a7c6250815 0x52446a874f1372 0x1b8c29a881d03ba 0x21ac10e833511ce) (w 0x36cc3a2475181d2 0x214c37885e71a5e 0x1ae440e85350ea2 0x23ac629886a8e8b))) (q (q (w 0x20e43a2875181d2 0x1bc42f381a08e8b 0x20740ee8ceb10a6 0x14d447380e910d6) (w 0x9246978db08ea7 0x1f7442986f10bce 0x2f8c32145e78a6a 0x1bc6371897b16aa)) (q (w 0x149433780c50dad 0x17ec3008d4100ce 0x239c37186b90fba 0xf7412788f880cf) (w 0x7043388d3b025e 0x29c296817b053a 0xb7403386f1015e 0x1d4c47585d10bce)))) (q (q (q (w 0x7743ee86b90e8a 0x1d344738535103a 0xe42033c5350292 0x23543ed80c58b3a) (w 0x21ac033889506ce 0x86c363412f81d2 0x336c3618103071e 0x38fa14ec6ad06ce)) (q (w 0x2cdc6a68171078a 0x239c29a81dd0e5a 0xf743a8883887bb 0x220414e88c50a1e) (w 0x5b4477881d0e0e 0x52447388d50fb6 0x2254074886b0a6a 0x15ac097885300ce))) (q (q (w 0x4bc4d7885282db 0x23ba097c16d11d6 0x2204097872d0996 0x19c44a85350e0e) (w 0x5b610986c6825f 0xe44361838f0206 0xd9c356812f1072 0x23543ed8067112a)) (q (w 0x1b0a033c0e910d6 0x3a6356891b02da 0x7b2097c6110b35 0x6416d406780ce) (w 0x7b65bc87b482db 0x2a2c1f584ef0f79 0x13a428d85290fc2 0x1f443ea87c50f42))))) (q (q (q (q (w 0x13c27b85010a0a 0x13cc0f6868d00a6 0xf76330839a85b7 0x132e36d86350dc1) (w 0x6a277c0611655 0x14d600980090022 0x12022cdc7cb0791 0x6840cd80910306)) (q (w 0xa7c05e82a08903 0x13c5c78166817b 0x16760ed804d0026 0x146c26982970a69) (w 0x7b40098947108a 0xe2c2ce81e30dd2 0x2400880130f36 0x7740b342978a6a))) (q (q (w 0x134027879b17c2 0x203c00187a10a6a 0x4c0088009052e 0x1e6c0f1871c852f) (w 0x14d400480110026 0x33843f0459d8f7a 0x142c274851b0a52 0x1f442ce80030f42)) (q (w 0x1a34029804f052e 0x1ec214bc53503da 0x444ab82971b12 0x1e822f3c0130012) (w 0x1340278e5b02ce 0x78c0f682970f62 0x10222f3c5e70a6a 0x166c0f64635834e)))) (q (q (q (w 0x4c004801112ae 0x1ef42f3879a8b37 0x4c00480110b36 0x24008879a8b37) (w 0x1e4c30945e78026 0x2a941d48cb50b32 0x26fc3e2843f0b6a 0x14d420483e71cb6)) (q (w 0xe3c01380f50b3a 0xb6c1b283910d1a 0xea60f682970f62 0xf9c255869108b1) (w 0x10fc2da81ab0932 0x396c4df87c51c56 0x167429a87cb0086 0xe4407a868d071e))) (q (q (w 0xa5c3d882db06ca 0x1b142ec83a903da 0x14c02881ad00ce 0x396c28587a0835b) (w 0x6b43e8852909d2 0x1ec429a8053009e 0x1f82029c1ed052e 0x1f2c02180530976)) (q (w 0x7b434682970f62 0xa443d440538b3a 0xcb401282af0246 0x70c0ee840b128e) (w 0x2b4028804d009e 0x1ae41b2838f041e 0x14d42f384bb0f2a 0x1a343e580430b3a)))))) (q (q (q (q (q (w 0x440f682970f62 0x262cd80130012 0x1eb43e58043025d 0x3d401380090902) (w 0x179c0298391071e 0xa5c3d883650b36 0x17ec320400983da 0x4e35c82d68023)) (q (w 0x19a012c5c300cd 0x1624225404391f6 0x13e2c48626809b 0x19a028c5890899) (w 0x186c03340538ac2 0x6b62d08066815b 0x19a0f6c5a700cd 0x169403342918b46))) (q (q (w 0xb5e2d58066852f 0xa2a146c5890519 0x16243e0428b8b12 0xea62e4806685b7) (w 0x19a225c5c500cd 0x16242eb444d8d46 0x12ae2e380668903 0x19a25dc5cb00cd)) (q (w 0x1a6c03345358d42 0x9fe13f80668ac3 0x19a2b4c56900cd 0x1884033459b8c2a) (w 0x168630e80668b3b 0x19a223c44700cd 0x9e40334285850a 0x167e2cf806684f3)))) (q (q (q (w 0x19a13ec27d00cd 0xa0c0334287850e 0x168e49d80668507 0x19a2d2ca8100cd) (w 0x160403345a7959a 0x13fe2c484fe8b03 0x19a2d5cb5f00cd 0x2bdc03345c398b6)) (q (w 0x171e61980668b8b 0x19a2e4cad300cd 0x32dc03345cb952a 0x179e52980668baf) (w 0x19a30accc700cd 0x2cfc033461b93ee 0x188665f80668c3b 0x19a17ac2f500cd))) (q (q (w 0x3584033462799c6 0x1a6e44f80668d23 0x19a350c96900cd 0x22f403346a395d6) (w 0x1c1e6de80668de3 0x19a38ecd0900cd 0x330c033472d9a1a 0x1d364d380668e8b)) (q (w 0x286a2b3c56700cd 0x374403347518b12 0x1d6e65780668ea7 0x19a3b0c58916d1) (w 0x370c03344d989b2 0x1a1634280668ec7 0x19a3b2c9d900cd 0x16246c047779342))))) (q (q (q (q (w 0x1e2e43c80668ef3 0x19a3c9c5891c69 0x335c033479d9892 0x1ea668f80668f43) (w 0x13f23d6ccb300cd 0x162406444fd8b12 0x38e07180668193 0x19a019c5890065)) (q (w 0xf8403343cb8796 0xcc6198806687c3 0x19a1d6c3ad00cd 0x162427c45bf8b7e) (w 0x16262d4806689f3 0x19a175c2eb00cd 0x12c404040678a2a 0xc3f840818baa))) (q (q (w 0x16a60238bb68a2b 0x1b4643786d11011 0x288c3d8c44117b1 0x1be41d882650eae) (w 0xa7c150832f1942 0x1ed634b85b704d2 0x2d23dcc2210bc9 0x2413640b58012)) (q (w 0x1ef60048a0a84db 0xc8a1afc00906bd 0x2437943238012 0x1f0600488728de7) (w 0x27ba1dbc009076d 0x2423847c58012 0x1076004841c88e3 0x11ea23ec00908f9)))) (q (q (q (w 0x2420f447b8012 0x10660048418883f 0x27421a9c00906a5 0x245e947cb8012) (w 0x1f46004897a8f9b 0x25f23eac00915b1 0x2469247d98012 0xd6600483588fb7)) (q (w 0x7923a9c0090ea5 0x246d841e58012 0x1f8600489868fbb 0x1c8a3ffc0091a91) (w 0x240de47238012 0x21e0048086837b 0x10aa409c0091a39 0x240ff442b8012))) (q (q (w 0x1c0e004870283ff 0x822387c0090e1d 0x8ac4f940098012 0x207622683c08413) (w 0xb4e1c382d30719 0xc840dc80d30169 0x40c61040d38822 0x48c4ed41b9834a)) (q (w 0x126631a8498871b 0x34cc31ac1350169 0x214e13f85be9073 0x1896205821d0c49) (w 0x34a242ec135077d 0xcb420a48638d3e 0x97c140829f03ca 0x4b609680b490d7))))))))) (q (q (q (q (q (q (q (q (w 0xa5a439c37f1bc9 0x2b436b42978976 0x220619a878e90f3 0x1ca244ac37912a5) (w 0x74c1af489f8d3e 0xdfc00d48a7881e 0xaf453848ab86fa 0x121430442bd86da)) (q (w 0x14c1e546098b8a 0x12146c143cb804a 0x107a457c5410c3e 0x8a409748b58aca) (w 0x23343e98a690453 0xc7430948b7909e 0x231600188a2917b 0x23343e980990b21))) (q (q (w 0xeb204cc7fb109e 0xb5423e43ad86b6 0x232e3ec87c085ab 0x196c2cb825f07d9) (w 0x8a4073838f06c6 0x23343e988dd087e 0x312114c8c10b6a 0x233e576889106ce)) (q (w 0x23343e982290272 0x22dc43e8099109e 0x364c435828a8453 0x28941b188910772) (w 0x20d410e85b71296 0x1a7c42786e50e1e 0x1c3e45b887d0132 0x8742db83350e9d)))) (q (q (q (w 0x213c46687e1106a 0x21f434f80990292 0x228c0288229116e 0x1b4c09742298e1e) (w 0x4be46687d309e6 0x4bc675822911c9 0x1f4c4674229909e 0x8a4387c139119a)) (q (w 0x26445b887d109e 0x20d45768a9a8453 0x213c45b887d0e0e 0x1dc224486b8452) (w 0x1c3c3a9c0e30ea6 0x12c40978468919f 0xf2c2188287016a 0x170c00d806d0752))) (q (q (w 0x4be0988135015a 0x2d742e1c5f71921 0x20d410e812f11ca 0x2392097c135119e) (w 0x11242e085cb0b86 0x20d410e812f1182 0x1c3c4358135119e 0x22dc43e884f0452)) (q (w 0x11bc40c412f8132 0x170e09a822986be 0x8a6073822902c5 0x1c1c5d58a9b1069) (w 0x1c1400d470f889a 0x21ae4bf85d106b6 0xcbc02c836b16b1 0xa844a581ef017a))))) (q (q (q (q (w 0x20d4145821d053e 0x97c38785b510d6 0x2bc0d185c3077e 0x21f407381630452) (w 0x5e440c41a39182 0x23cc055851b0382 0x74c58a876311ba 0x23042e180e7014e)) (q (w 0x68c114887d070a 0x1da2055c0e702c6 0x68e42788cd0fa6 0x20644ee8ddd02cd) (w 0x68c41a897f00ee 0x58c2e184030156 0x21f404c812f01ce 0x23a4357884f116e))) (q (q (w 0xb7a04cc84f025e 0x213c3d4883516ba 0x239404c886706f2 0x4be04c8dec8157) (w 0x26040f282a902cd 0x281c41a41a386f2 0x16bc2a9812f0346 0x264433884f0156)) (q (w 0x341c40c40ab91ca 0x26443380ab0d02 0x2d7416f88e48157 0x341c6f28681106a) (w 0x2ac098884f0302 0x2ae40c809910ce 0x2fac08f847f1b7d 0x35b44e988e4823f)))) (q (q (q (w 0x219c427828f0516 0x1c415c412f8132 0x2d409788351bca 0x18c431b861f015a) (w 0x6fc36d86e10c56 0x4c409a811f133a 0x1a7c57683ed1b82 0x1a9c35681631122)) (q (w 0x26443383790c9a 0x4be361811f8156 0x1a0402980250dfd 0x4bc2f885f711ca) (w 0x213c19a809910ce 0x6a097c0ab1146 0x2d74340889512ca 0x2644338285025e))) (q (q (w 0x2572097c83504be 0x16dc44088e5041e 0x213c41a812f1ada 0x219c05588a306f2) (w 0x37ea097c69f0132 0x68e3408895049a 0x9dc0d1899711c9 0x264433884f025e)) (q (w 0xde434f83b9023e 0x58a08fc09910ce 0x2ac08f88e90d0e 0x276c1f989ec8157) (w 0x47e354836d07ea 0x23943408d691031 0x23a408f889105ce 0x26443380ab10fa)))))) (q (q (q (q (q (w 0x4be41a88cd109e 0x23a20d1c3a90ec9 0x43c62388e51982 0x2644338819025e) (w 0x22420e9caa1025f 0xcd4055887d0fee 0x38741cf4229909e 0xaec172820f0442)) (q (w 0xfa457883d50172 0xdec5b88a5d038a 0x228c19a82290d72 0x213c46687d303a6) (w 0x21f441a812f0292 0x206404c88670156 0x15fc1908ade83a7 0x8a61e580530b8a))) (q (q (w 0x2a746c186b70bad 0x14bc22442a980a6 0xaa43008d830577 0x2b42d282290bf6) (w 0xbca114c02500a6 0x97c1d888190232 0x379433289f307c2 0x1a341cb839b041e)) (q (w 0x1ab4448865706f6 0x4bc055887d0d86 0xaa604c886703a6 0x175a172c5d3144d) (w 0x15fc15c80330c7a 0x22ac03585d10b06 0xe7433d867706fa 0x4bc0558681049a)))) (q (q (q (w 0xce04c886703a6 0xcc47285f70551 0x2644338de9109e 0x15a413c83e08067) (w 0x9e425d8cc88157 0x27b4474412f8476 0xa8417184f083a7 0x16dc42788c100c2)) (q (w 0xaa613480330ff6 0x219c1cb88730735 0x1cb446e42f38132 0x27143dc88c104ca) (w 0x23945ae85f70442 0x213c3e986e50452 0xcc3fd88350a0a 0x992114c87d0d1a))) (q (q (w 0xf8634689c50f72 0x940bf88b30ec9 0x2644338bd100a6 0x17dc5ae83e087e7) (w 0x138421e83f311ca 0x1f4c25b81231032 0x2334427811f1122 0xcc3fd88350a0a)) (q (w 0xfce107887d0d1a 0x23042e485510345 0x2d742fb87b9124a 0x14d441a884f11ca) (w 0x18043a641a391ba 0x18422b8d830842 0x10f42e486bb0b82 0x12fc0c587650cfe))))) (q (q (q (q (w 0x68c5e88053004a 0xe7c1f988dd0a6a 0x23a408f889106f6 0x20d428288cd0452) (w 0x21f401987fb05e6 0x115e04c886717aa 0x182c47486e50025 0x2244583894f07fa)) (q (w 0x16dc1348c030242 0x11fe34680330ff6 0x1b946c988cb0e95 0xa8c02d86f88a5f) (w 0xaf43da45a5984e 0x70c7008b590422 0x169419683370826 0xdb451683b1023a))) (q (q (w 0x1b9434e852f1122 0x9a442788cd0fa6 0xcc3fd85050b6e 0x1ed215ec47f0d1a) (w 0xa8427780bd00ae 0x22441bd839f041e 0x11fc15e88e9023e 0x9a442788cd0fa6)) (q (w 0xbcc41a84570b6e 0x21f401987fb0a0a 0x11fe04c886717aa 0x182c3648d9911d1) (w 0x48c28d8b07129e 0x9a423f88dd108a 0x2f5443e84570b6e 0x26443382f3106a)))) (q (q (q (w 0x27ca179c0330ff6 0x1a0447285f71d1a 0x264433884f05e6 0x74c37285d688af) (w 0x1a0447285f70cc6 0x264433884f05e6 0x173c69842f388ae 0x159446e84fd12e6)) (q (w 0x3d461f82431722 0x35b4472868105e6 0x219c42780330ff6 0xaf40e944578132) (w 0x90c5c8887d08ae 0x239434082f3187e 0x264433884f1ada 0x173c4e98c3e83a7))) (q (q (w 0x17c46b688e50552 0x219c179884f03a6 0x5dc5e842a98132 0xaa443e8b910d4a) (w 0x20d46b688e50d02 0x5de04c8867109e 0x30fc21082431839 0x1a0417980f512e6)) (q (w 0x2372154c09910ce 0x74c2f882a902ee 0x20d44278d6d11ca 0x23a43ec8a9e82ef) (w 0x206461f8cc104ea 0x264433817705e6 0x17543b088c083a7 0x213c2fb81771992))))))) (q (q (q (q (q (q (w 0x17dc0e98aa711ca 0x22aa0e9c84f11ca 0xbcc1178a57005e 0x264433817706b6) (w 0x4bc61f417783a6 0x219c0bb82f3025f 0x113469c41d38132 0x23a41f988dc845f)) (q (w 0x19842b085350732 0x264433837b02ee 0x25dc61f427583a6 0x219c17983f30346) (w 0x74c0bb822f0132 0x17241d481ec8347 0x8843dc83e11182 0x1a044728b5d0bee))) (q (q (w 0x141442787d30cca 0x20d40bb80330ff6 0x23a2154c09910ce 0xaa41cc82290346) (w 0x5dc117887d04ea 0x74c04c886706f6 0xbcc1018c3e8347 0x9d60d1809910ce)) (q (w 0x2c413a8ac3141d 0x26443381d306f6 0xa1461f41d38346 0x219c0d181d304eb) (w 0x68e0bb82f30132 0xbcc04c827510cd 0x198c2eb41d382ee 0x8a637281770452)))) (q (q (q (w 0x21f408f88e9025e 0x26443388cd03a6 0x68c448817705e6 0x12ec30a8608825f) (w 0x15841e5822906b6 0x47c47486e5015a 0x22440bb88cd10fa 0xee20d1c12f0346)) (q (w 0x4bc0d18379089a 0x23140bb809910ce 0x2c02019c0330ff6 0x246c4334099870a) (w 0x2244019820f048a 0x5de5158302825f 0x5da0d1c5d51a09 0xac421b84750122))) (q (q (w 0x26bc2e8806b1606 0x68c460829d11ca 0xd4440c8e2d10ce 0x4bc01988cd0fa6) (w 0xc3fd86c30be2 0x2bb2097c8910d5a 0x6c55181778262 0xcc1078239048e)) (q (w 0xc3fd8163025e 0x35d20e9c0e70806 0x376400d8d33011e 0x6a114c03300f6) (w 0x97c6ec82af00d6 0x1ec11481190762 0x4bc01983651032 0x100c00187fb02c6))))) (q (q (q (q (w 0x2372114c0e703a6 0x1dd43d0825f14be 0x8a443e838107da 0x4bc0e981a31182) (w 0x1fec0b1803306a2 0x74e07384030006 0x29a41c88499075d 0x2392114c36501ce)) (q (w 0xd4415841d383a6 0x74c12485d104eb 0x226418142858066 0x1c400d807b059a) (w 0x4bc4d7803300d6 0x180c00187fb06a2 0x74c12485d11606 0x3294322429d8066))) (q (q (w 0x9245818351015a 0xc02154c6030ba2 0x2c154817705b6 0x58c1a8812f053a) (w 0x39c20180030ff6 0xcc0e986030492 0x376400d412f850a 0xd440d1812e850b)) (q (w 0x74c12480030ff6 0x38b440c412f8066 0x1fec019812f10ce 0x1e1c451412f8006) (w 0x1fea0e9c033025e 0x365a0e9c1d31662 0x30fc20687d9032a 0x74c4338245141a)))) (q (q (q (w 0xcc09788a3069a 0x18142fe8db483a7 0xa7601987030856 0xcc451834d07a6) (w 0xaf61d280328553 0x1ec15e82a910cd 0xcc09781d31122 0x1adc096412f9032)) (q (w 0x9ec0b08980825b 0xd0405a416183ca 0xd5457341d3869e 0x1fec01980031146) (w 0x9440bf801a8553 0x18140488a2f032e 0x6a0cbc03300f6 0xcc03d808f0866))) (q (q (w 0xdec61f81970342 0x1ec14e8c6710ce 0xcc45183551032 0xcc56d88a2832f) (w 0x67a14ec7fb0006 0x28ac1638477187e 0xde440c80331b4a 0x14ec2728970857b)) (q (w 0x8fc1dd85190036 0xe5c33086630cce 0x6540c88d8317aa 0x73c15e808f0122) (w 0x23941bc88190fb2 0x73e01982dd181a 0xc1427c819517a9 0x17f416586190656)))))) (q (q (q (q (q (w 0x30344728553039e 0x1a2401982dd06aa 0x206414e87d90b6e 0x22445cc887d1146) (w 0x23a43fd8003032e 0x73e09788350552 0x22440e78b3110cd 0x73e3fd8003032e)) (q (w 0x65e3fd8003032d 0x191c460811b11c9 0x18142d683a9004a 0x150435b8d83115e) (w 0x20d437285610c4e 0xc4518355025e 0xc9208dc5a10066 0xaa62de80f9099e))) (q (q (w 0x2dbc43e8287077d 0x5640a9805b0232 0xaf60978835119a 0xaa443382f511c9) (w 0x23a470082bd0202 0xa740e187d90236 0x20d446687d315c2 0xc4518819025e)) (q (w 0x22440e780330ff6 0x1ae43bc411b832e 0xeda0cbc12f0d3e 0xcc0cb816303b6) (w 0xc1c0ed8c66832f 0x206401988e902c6 0x40c1c841cf8236 0x23343e980e981d2)))) (q (q (q (w 0xa761b3812f106a 0x65e34481971122 0x6c0478d2f0fb9 0x3d4107807b1bb2) (w 0xe44534889111ca 0x21f41b2829d158e 0x206401981cf032e 0x4bc41a86890236)) (q (w 0x5ec0418d82832f 0x2dac6b98ac10036 0x1ae4019807b1bb2 0x1a240b1808386f6) (w 0x22c4262895882c7 0x33d45798915042a 0x6dc455847911ca 0x1b0c08a85f118f6))) (q (q (w 0x1f4c0b188910d5a 0x1a2401982dd119a 0x43c09788350b6e 0x58c1aa846e82c7) (w 0x2064019819710ce 0x2b6c01941638236 0x65e08d881903b6 0xa12074c36701d1)) (q (w 0x170446081b78a72 0x1ec097883516ba 0x1ec0db41cf8066 0x34bc6d941b78066) (w 0x11244fe801b011e 0x1ec6ee85cb036e 0x2554472401b8066 0xa7444881cf0036))))) (q (q (q (q (w 0x219a00dc12f106a 0xc1c474801b0106 0x20640b181971146 0x23341e440838236) (w 0xde45448762825f 0x20c448812f10fa 0x23a400d8867021e 0x58c0cb88a3060e)) (q (w 0x6e01988190236 0x256450c84511711 0x20e38c876e8067 0x242a08dc22519cd) (w 0x164a097c91b0106 0x15320b1c491092a 0x1d24379826d0a5a 0x12b428785cf0c96))) (q (q (w 0x30f20cbc6e30c06 0x16dc0b141b78a0e 0x9b405941cf81ce 0x2ce25686e313be) (w 0xd6c4b6857b1a09 0x2cc46c8735113a 0x12b45a6846700a2 0x2ce2e8850f00ee)) (q (w 0x1fd428280ef05f5 0x39c46c801b0166 0x58c2da88bb0872 0x3be0e7882f01ce) (w 0x3bc46885af02c5 0x39c21c40ef81ce 0xa4c3808062839f 0x184422c80270dde)))) (q (q (q (w 0xe3c2cc8391164a 0x39c45d85b50a02 0x1f1c24a8491091e 0x3bc2ad865b013a) (w 0x1fd4001889c80c7 0x20ba0cbc19712de 0x2c943fa80b31296 0x18c0cb88490cb6)) (q (w 0x154c46881cf11b2 0x28da031c01b01de 0x2ce248848f0b62 0x2362077c5c1036d) (w 0x19d438e41978872 0x4e453d8876836f 0xa4c0db87c50232 0x14a4285806301ce))) (q (q (w 0x222c35c871c836f 0x10e446c81b71236 0xbec00d806301ce 0x3bc3fa850108b2) (w 0x124424780e70b82 0x36a436e41b7889e 0x236437180ad0c36 0x113c03184bb039e)) (q (w 0x6de00d81b7105e 0x73e29a844703d9 0x6400b800f0ed5 0x187c00981be83b7) (w 0x1ae46a9867107ae 0x78c37287d91592 0x78c00d40138f82 0x78e373801a837f)))))))) (q (q (q (q (q (q (w 0x6a10ac6e90035 0x77400d41e183c2 0x9b6371801a83bb 0x6a142c4a30035) (w 0x14a400d42938952 0xaa6292801a853b 0x6a15ec5270035 0x14fc00d42f38a5a)) (q (w 0xcae295801a860f 0x6a1a6c4ad0035 0x12cc00d43a5895e 0xfce287801a87c3) (w 0x6a215c5090035 0x7a400d44338a16 0x115e291801a83d3 0x6a0ebc1d70035))) (q (q (w 0x74400d41d583aa 0x7ae0f5801a83a3 0x6a0f3c1e70035 0x151400d44778a9e) (w 0x12662a4801a88ff 0x6a251c54b0035 0x153400d44a98a8e 0x12b62e88aee8037)) (q (w 0x2b220ffc0a903fd 0x129404544af8dca 0xd2e349834a8117 0x6f2252c6930a65) (w 0x1246ea41bd814e 0x13162dc84ee8967 0x3a0224dc6950935 0x1d4406444ef8352)))) (q (q (q (w 0x13e6201863a8193 0x319a18bc6b1062d 0x1a5c27144fd8806 0xd7c2d0864889c7) (w 0x6ec0f58507816a 0x17320ddc47f08ee 0x2c3a284c4930922 0x16ec51b450b853a)) (q (w 0x1404248848f0a1f 0x14961a6864a8a47 0x16bc2a9868902c5 0x14a634384388a4f) (w 0x2362295c2430ed5 0x123c077452d8a52 0x154c0b140ef8922 0x14be14e819682c7))) (q (q (w 0x14a6294826d11b1 0x114a299c5af02c5 0x2b54676453b8842 0x1a8c09b853f816a) (w 0x14fa2a0c50d088e 0xca42a0850d0656 0x111c2d180530c3a 0x9346fc43298896)) (q (w 0x14fe179835e8a1b 0x23222a0c4f718dd 0x124c24883290b9a 0xc396889c8653) (w 0x1fd428481fd051e 0x27405180a10652 0x10e2194c52d08d6 0x1bc40ed45458d1a))))) (q (q (q (q (w 0x139c25e84bf083a 0x151446c85ab053a 0x1a8413c88770856 0x7f429a84470b46) (w 0x28c050809d0a12 0xca4417844b08d6 0x172c15d86788653 0x21dc2a288d9015a)) (q (w 0x15fc2c1803d05da 0x14a4255824d16c6 0x6dc430868100a6 0x14aa15dc3291176) (w 0x942c142ed84ae 0xa742108abf05da 0x158417d84530866 0x151407788d90fea))) (q (q (w 0x14c248848f0d1a 0x6dc43086810a02 0x22ec15d882f0b82 0xf464642fb8652) (w 0x2184340858316c6 0x14ea284c8bb036e 0x17042808491091e 0xca445d82bb105e)) (q (w 0x19fc35b852c8577 0x15f430081db0982 0x142417682bb13f6 0x21dc2268379004a) (w 0x6dc430868105f6 0x6de02983291176 0x111c215834d08bd 0x111c215845e8577)))) (q (q (q (w 0xca617986dc85f7 0xea424982fb05f1 0xaec0fe42f9869a 0x28c050809d09ee) (w 0x186a15dc3a908d6 0x1a2c46c81fd088e 0x28c050809d0d0e 0xbee1d4852908d6)) (q (w 0x10ac23b87bd08fd 0x1aa463285231176 0x192c05685a111b2 0x234429484870c82) (w 0x10ac27344c1836e 0x5460a888c88a13 0x124c2488467088e 0x14ac21581508a57))) (q (q (w 0x1244260843519fe 0x22ea0a8c1b70926 0x23440a883a90a46 0x28dc45d4151836e) (w 0x124424785ad0752 0x15ca21ac1b711a2 0x2b42dd84231506 0x1a1c17d88d91176)) (q (w 0x6dc46885290c9e 0x148c46842fb886a 0xbe445d4435836e 0xd340a882fb086a) (w 0x54428788ba82a3 0x6dc4688491091e 0x192c195832282a3 0x121c23f84770c82)))))) (q (q (q (q (w 0xd3415d846719fe 0x7f445d84470752 0x54427984f70a02 0x11ac05180a1013a) (w 0xe720a8c1b70a52 0xd34230415b82b6 0x139c3338b90836f 0x54403188610d4a)) (q (w 0xd3400d41fd8856 0x2184294866702b6 0x30b4274815100c6 0x65a0adc1fd0856) (w 0x1a240ad84e70d3a 0x58a0adc42b02a2 0xbb441788d10b7a 0x1a7427384bf0fb6))) (q (q (w 0x2184344843911b2 0x23420b1c15100c6 0x56a0cbc2ed0a66 0x65a0adc42b02c6) (w 0x54403188610d12 0x65e293815082c7 0x5440318dab10c1 0x2740b181971856)) (q (w 0x384423580a30142 0x7ac00d41638856 0x75c00d41fd874a 0x13ac0ed8143050a) (w 0x1b6c33a86b50d6e 0x10ac294854511b2 0xd620a1c16310ee 0x7a40b78415026e)))) (q (q (q (w 0x2d209bc42b00ee 0x13ac09e81db8c3e 0x1b6c36e81430cea 0x4dc2a288d90d3a) (w 0x10ac0fe816310ee 0x9a42cc41378a52 0x1254248813d8b6e 0x20ba0a1c1510d12)) (q (w 0x58c43b8143026e 0x160c22e847e826f 0xae4190828d0aca 0x1a0412685d3129a) (w 0x58c0ad842b0a52 0xc3fa882f00ee 0x22740a8806310c2 0x65c615813d026e))) (q (q (w 0x1254248816310ee 0x11ac05180a1013a 0x20ba09bc1510d12 0x30b443b8c6914ae) (w 0xc3fa8433161e 0x2cc615804d092a 0x28409b88bb0a02 0x2184235809d0146)) (w 0x9ec15100c6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,532505),(2,102265320046633),(3,16375603265),(4,17181450397),(7,128657491853445),(8,9445804951658792001744),(9,140200686084253),(11,128657491853459),(12,128657491853475),(13,1153043564894748832),(16,468400752277372933),(17,463903200232415267),(18,15638241382),(22,77380661420835825108852808),(25,3800484182882397790244),(27,125352848924696),(32,59243748495756043683463301),(33,824255500174557286),(34,2877899259225504415753),(38,13423403111),(39,1144045712696524903),(40,14362927207),(41,15369789542),(49,6912860213),(50,9445777926758532939921),(51,1153061708849700966),(52,9408965497909331353757),(60,756688309946753156),(61,102815948365981),(62,900812294115631236),(63,122601385418777),(64,905332389907341457),(65,269902967976363478071818469382),(66,3726593608951045160966),(67,584378427566128470182600097949),(69,1153052361860161737),(73,14647169687227289714694),(74,83571407069208),(75,247601307517007002525151313924),(76,1107986124788408467),(82,14942214005766452543494),(85,140199075274854),(86,17114718310),(88,100067035119783),(89,463926292862591049),(90,11678236816),(91,8560320675133026279587),(94,468396903785332753),(95,3837319124235667931153),(98,351309911348846598),(100,64684910749630317695008790),(103,756693258285949060),(104,1044928033423917201),(105,1153027619358564503),(106,1153052362330144913),(113,1148526768912932966),(115,974901),(116,351313210085023750),(119,43435608580121),(123,3556974611),(126,4501537032620585689107),(138,56631493247020),(141,59380406329385),(143,69824223338551),(148,1787958192144269318),(149,688330328327437770552456183826),(150,9445881518898898387088),(151,32039412177604689845698566),(153,9076770979995400216723),(155,122060220735567),(157,7748456757111532191891),(158,122060219736129),(161,5302050857),(162,1053939631060721826),(163,117659959255191),(167,122606016749714),(168,835663),(176,58337423097463289532391577),(178,9003074083387409195077),(182,8634058123377506631851),(187,1148520721598849171),(190,9445777926760882086064),(192,99516809453721),(196,35667370430758769427669033),(197,14698373267),(198,73753182904656193365049544),(199,102266795630643),(209,905320293467455641),(210,48383075459091),(214,9076870068534930620518),(219,972888033719779464),(220,250093812096660552732465340422),(221,9445777919614056407142),(222,7674750851107746095244),(223,12953329821),(226,35737819275309),(227,38085258972452033805811718),(230,6752301060730723270792),(231,8560307181928007909478),(232,10805829789),(233,97318390276254),(234,10805829785),(235,12953329823),(236,6235706646178032681105),(237,140203772854416),(238,10805813401),(239,14647169696023181410310),(240,10805813393),(241,17249067201),(242,106114550341785),(243,10805780625),(244,12953329817),(245,12953329809),(246,9076843043636752203878),(250,396351403905458184),(252,463924643527991334),(253,9445795925764081000593),(254,9445732883617312940177),(255,1144002826306986102),(256,135252212490403),(259,1031421083033829512),(260,486445391383273517),(266,2105537),(267,14646953510045854253060),(276,2877984843563021017094),(279,102816619479142),(283,193138293460750065616826793990),(301,837761896446009384),(302,574473093641755076055350182020),(304,2251609940123301666887350513639463),(306,2393542236974604492444426670645254),(309,1004372544080232558),(310,2105599),(311,10846928735012546469922),(312,727947130590235460932083179554),(313,10847144912193109418018),(314,1044930232648515748),(316,92919941062758),(318,96218610196582),(319,100616656707686),(321,96218475946086),(323,100617059360870),(324,819750800968704162),(325,783718705347706983),(326,819750800901554279),(328,9076870068534930358374),(329,1712333),(331,1071965574308085862),(332,47833319415828),(333,1098978926540464297),(334,17114587351),(340,17114587355),(342,55528894382125),(350,14967070879),(351,3247018800379112661012),(353,55530236583961),(361,8338770590665645785251),(362,1058448728246075524),(363,9076870065234516426854),(364,69219378796482287537242266),(365,100067035111527),(367,57181383008297),(370,73752924623202166678782085),(371,6778363945),(373,77078097816448050262253670),(375,9003056068991315779748),(377,17114587295),(378,125906229502054),(379,1031430429688012966),(387,17248805025),(391,8412580083309285474341),(393,1153049061714403473),(394,4501537032622733172755),(395,572022027821924399),(399,140754602975454),(401,131403519107230),(402,257522056426302709380226793476),(404,140754603065503),(405,14967038111),(408,1148542162075721830),(414,98531808189609219535208470),(415,14905257468874591666192),(421,69825297080375),(422,1712329),(425,106114751766686),(428,106114751733918),(431,12953460894),(443,9445764404414980137129),(454,572004985391734809),(457,55528894382085),(459,12148048020),(464,463904850171019305),(466,14027399313),(468,15638012006),(469,34088551759894),(470,106115154387046),(473,797228950245154852),(475,7121285486199130292377),(479,12282282134),(482,6752287546632903573640),(484,42885316042807),(485,140203101831270),(487,38387896044061079367925786),(488,1148555360442638431),(489,792728652910952501),(492,12550750362),(494,135801834193044),(496,1712273),(502,140200014921894),(503,9445881521094766805036),(504,140754603131115),(505,14564270233),(508,38387748600715076633305108),(524,108312768168068),(525,109412279795844),(526,116009349562500),(527,124805442584708),(531,3837377684774920298501),(533,14564384969),(535,9445804936813304217769),(537,14564384921),(539,112163609419908),(541,125358017388676),(544,179226167279687),(545,179227241021511),(546,179227241136199),(547,118210990497894),(548,14362935495),(549,128108474212454),(550,16577388646),(554,98530701312902803938115592),(555,14967070935),(557,4584265326651235903461798242115639),(566,27179958350),(567,106114684526745),(568,112710814679172),(571,140751985574048),(572,1031423832416952468),(573,120407396073604),(574,129203489095812),(575,140752388292816),(576,1049464070926041191),(578,1153052362061488304),(582,118780171758322814623465476),(587,302093036734698111710062493740),(588,140752388292768),(589,463922444504809545),(590,128759063745601487286313205764),(592,22549241872),(593,140752388227232),(594,69826370822199),(595,8560226109437932511365),(596,122060287901856),(597,128108473950310),(598,125907236135081),(599,140202632290479),(601,16322195845417702990692356),(605,15637749862),(609,69825834000446),(610,3800358072196287201305),(612,302093036734689081968336068629),(613,1148555360443547857),(618,1126002723126419603),(619,4685936913316963606581),(620,9076870066881837711462),(625,2089338276640140509479552537509897),(628,999917878962077846),(630,15302434957),(631,572022027553349663),(632,3800358068347996520473),(636,869289847181017141),(638,106114483224629),(639,109962437927015),(641,328785314934104084),(643,77379812681441304382668902),(644,9076798001593970139334),(645,9408812373322172391577),(646,9003042531802073997459),(648,70123933149690484916396069),(650,729666712316706881),(651,122608030015634),(654,531478637602889778),(655,192420910907422),(656,192422991355934),(658,1153051262549827760),(663,122609975869519),(666,16577650790),(667,14362771575),(668,8449514104402369257605),(670,1144036915530088606),(671,140202699399345),(672,64877494984774),(673,2576158192253560638617800149213190),(686,328791912607907865),(687,14905446649199623692322),(688,17114783846),(691,140754603040870),(692,15235047526),(704,8707894634869326946406),(707,1062977070777794724),(708,9003074083387744747622),(709,36876591429803774273183794),(710,9371761230047717007486),(712,26575749165),(717,16040943718),(718,140203773485158),(719,131404995551334),(720,16040452198),(721,1031442525658071142),(722,1159744927561487876746815371979073710792523782),(723,9445881498006969516134),(724,25993897523213369436422148),(729,495452590638030889),(735,7416352317238737576038),(739,9003074083389892231270),(741,140203102093414),(742,6308945990),(747,140754603163750),(752,499958389490360388),(754,59380406493220),(755,1099008066819752038),(757,130307900006578),(758,3911061053536699727876),(764,3557105699),(767,8744788135111843749940),(771,968374537145335961),(774,48383075459097),(776,434195),(777,1648386740300103726),(778,1108014716520022118),(782,8781695138458540515430),(784,1031434277441839206),(785,4501537038671725346866),(786,257515104623157029201716256792),(788,15089787958356128956422),(794,824254399589310608),(808,292185285143085369019565654038),(809,12953501750),(834,100617462030438),(840,842268249416818790),(845,129205167038566),(867,302090315692175102736441851908),(872,819744746271850540),(873,5906014213),(878,140754603065566),(879,62870636635070971071570060),(885,247601307516997993676629131268),(886,26106216526),(887,1769933346462285828),(889,11879686302),(890,1254513719845685608452),(891,1805962143481249796),(892,14610172612439680614406),(893,55530236518436),(894,549471593689333786),(898,8560320671284265689221),(899,100616656568422),(900,14462598659850004201478),(901,77075773301490041740353689),(902,14794640053176776130566),(904,55528894341161),(907,3252503),(909,3350807),(911,3219739),(912,125906229436460),(913,905319193955827870),(914,302090315692188616834932785170),(916,1107986125795041427),(919,137451504328874),(921,3252517),(922,1040449),(923,57181383196717),(925,3252519),(926,6752323570481449033864),(927,3350823),(928,73753182891143743201976453),(929,31435318297265438485389329),(930,9445881513400602271846),(934,9003074085041038983270),(935,31434949294816224042319896),(937,77076917031147808721412198),(938,26374651982),(939,3252551),(941,9445804952204587901030),(943,89070240825351),(951,490950640211181612),(952,4686022498755065725022),(953,26575978574),(954,118209782366361),(955,8449433037409314996326),(956,9224480025179728445543),(958,69217681669002059599462444),(962,900808995714924616),(964,774708206148550700),(965,334876401246324254943303312956332473655364),(966,756693807639068712),(967,74355690216328583438475300),(969,549710666816489904365827178568),(970,1144003375592931454),(972,1026909785281298532),(973,89070912028804),(974,1031433178601300070),(978,963859390498111574),(982,4990062090267444351976442084081686),(984,807172572763133256171920867363),(991,810737003167514676),(996,218258830065735),(997,120409074065540),(998,75566940622974765004636292),(1000,11879653534),(1002,108314177724548),(1006,1031419433430794380),(1008,609135718301478805002182271129),(1016,729666712316706840),(1019,35738087776304),(1023,905324141758152862),(1031,864780198695960640),(1033,108312969625746),(1034,128657491853468),(1038,824256599484973158),(1045,819744202422255670),(1048,1107988324952621206),(1052,55314776475501594624000133),(1058,51682885427225),(1061,7969817698090406273160),(1065,7416415369282788204646),(1070,100616455315609),(1073,1153061708312830135),(1084,9445881521099733975142),(1091,125906229297196),(1094,4353679326865300561939),(1098,9003042532902390931589),(1100,108312365498509),(1103,1148518522441375891),(1107,140750441685145),(1110,1026913084486623269),(1113,16577421466),(1114,125909316288644),(1116,1787958192546824196),(1118,1648386740300103743),(1131,4353827965996116385811),(1144,604186980938614244832480403494),(1146,3468384250457521315862),(1147,4058752127206357917737),(1150,7379512873936181411912),(1151,900820541996081253),(1156,3911061049688140677126),(1157,884795),(1158,109963645911112),(1159,1841990940500213764),(1162,3911061043090265522180),(1163,3691421716),(1164,9076798003793328914582),(1165,3959857188),(1167,1787947744971767812),(1169,1026915284316102803),(1171,486445391383207977),(1173,71335257271255916770336908),(1174,3959857172),(1175,1049448671051579432),(1176,55528894382121),(1177,77379443674465396205240374),(1178,1044928033423827089),(1179,1044961022799421613),(1180,108311895277650),(1183,549504032302317589),(1185,140750441783456),(1186,7416383839136319111304),(1188,1765480330611736622),(1189,29140413947945),(1190,8449514108801221181593),(1191,4058752127205888016406),(1193,9003042531802677977221),(1195,837758600931737658),(1196,56631627382820),(1199,8412530542063915925548),(1200,69218419556783805007446152),(1201,97318120980524),(1202,134152566546579),(1203,584378428746742609997659922589),(1205,5152180223495322671225823971057672),(1209,5839028244),(1210,70126110225834137408020616),(1211,15369412771),(1212,134152566677667),(1217,9371977413275191230590),(1221,30240126828564),(1223,1107986124989816982),(1224,70124191579785292424700040),(1225,7416383839136856023180),(1226,486444289992499236),(1228,8523653165),(1229,1044961019779457187),(1234,140200014921878),(1236,8560320675132556468360),(1240,1044931332160143496),(1241,8707705475438841536675),(1243,1044931881915932808),(1246,842273747377660054),(1250,486445941139071012),(1251,9371810715761507786807),(1255,1107986125593714835),(1257,1062977070777671843),(1259,1126002723462176941),(1261,69822948237334),(1265,69826908110910),(1268,531476438982516758),(1269,7895936133009253769302),(1270,1040492),(1272,133713543764444681722424107014),(1273,59380540940324),(1278,968376734759198867),(1279,69823350890544),(1280,69218087537911223741988928),(1281,140204578537635),(1282,73753035317191151713566853),(1286,99517413531796),(1291,3557064729),(1292,3800358072196287201288),(1295,100063477383175),(1297,193135270555792614949463916548),(1298,32439150157865),(1299,73753035317191153861034117),(1300,328785314464317460),(1302,531457195314110505),(1303,8707786537483153735837),(1304,3837138964855463813125),(1305,135252212523171),(1315,3246955742287815188500),(1316,3837377679277026476052),(1317,69822948237350),(1318,7969961814379738636420),(1319,59380540940361),(1320,17047142519),(1326,35737148137504),(1327,463926292795432998),(1328,391847256133091353),(1329,752158315597078536),(1331,999919527893885085),(1332,3691421732),(1333,3800475178429438803972),(1334,454911946379567124),(1335,55531176271892),(1337,29139205824520),(1339,1144008871808704613),(1340,6778478637),(1342,1098981125563646100),(1343,27381284942),(1347,1751918947952803844),(1350,842261101785809043),(1353,140750441750688),(1355,69825297129527),(1356,14646953512796176924678),(1358,1099004218328064201),(1362,531473140380385302),(1364,463918595274367001),(1367,30240126902313),(1369,1026913077574344741),(1370,1153052360249286801),(1371,3245564390971561965798148180426822),(1372,1107986125593895081),(1374,1062975419295539364),(1379,55529028624425),(1383,8560081978854747472005),(1384,1769944893548969988),(1386,905319193217540233),(1387,14362787959),(1389,12953428128),(1390,1026930677746540588),(1394,792728653180010605),(1396,972865490711117847),(1398,140200283398294),(1400,23575750731575332173905926),(1401,468429893160738821),(1402,1148548761763111099),(1404,140200685994144),(1405,134702725218458),(1406,43828246911458822951649286),(1409,1044961020786090148),(1410,137451504246947),(1411,463904850170945558),(1412,32039744327098150898679812),(1413,129205167120557),(1414,7969898756287098986644),(1415,8191327264457341984921),(1418,118209782366367),(1419,14362542169),(1420,3557105669),(1422,66195256380948201331654803),(1423,8449410519962276364451),(1424,1126020315916681373),(1425,5973172277),(1426,3557179417),(1427,1148555360443678815),(1428,1058442681066487971),(1432,3959857177),(1433,1112518865702125732),(1434,4353823444802960932889),(1437,35666780062882019517325337),(1440,1107986125795147926),(1441,4353927054535982620710),(1444,842273747243442339),(1449,534840575527900425226289602610),(1456,1031427131153162388),(1457,73753035317191153793925252),(1459,3837170490052855488520),(1461,137451504312474),(1464,35738289020969),(1465,1053962173263740972),(1467,999917878961684551),(1471,134152566710435),(1472,1053962173263904832),(1473,1053962173263806516),(1476,463926291654434857),(1478,56631627423780),(1480,134152700993700),(1486,29140078370836),(1489,609121814252091692985545334792),(1491,810733155279609988),(1493,135252481073302),(1494,99517413400709),(1496,23576414872910430543675398),(1497,572024230804463647),(1500,3062402729309374701572),(1502,35738087710761),(1505,797194311400996900),(1506,463906499706937385),(1514,134152700993684),(1517,3837251552646923583513),(1518,968374536876777616),(1525,128654404575399),(1526,486445941138989091),(1530,6308945942),(1534,609121814252370951897644081160),(1535,135252212621478),(1536,1837523628380954628),(1537,531457195313979417),(1539,1062962225491771532),(1542,125906363785260),(1544,549474892626935839),(1546,3246847647099859902472),(1547,25994561772635407880601604),(1548,1053962173263970376),(1549,328785314866995220),(1550,9003074083389556687011),(1552,3726688202134600597508),(1553,119686534126683053747281926),(1554,3837170491702391414819),(1557,8412192734150725451792),(1560,262469887574431397696359268368),(1562,19607857361241940465230311890937233412),(1564,117655663738887),(1565,4686022466316049661978),(1568,31435318265738591692202009),(1569,102266796204086),(1570,141302546022500),(1573,1107986125795172515),(1576,35667370430758769427931209),(1577,6778429481),(1579,3837377679275214405637),(1580,125906632220845),(1583,2109588495269298967992738181750792),(1588,67103352950386161659338793),(1589,486447590608248900),(1591,531476438982516806),(1592,8412553066102185599013),(1594,1067481769849749549),(1595,499956736397221924),(1596,549504032302317587),(1597,549504032302391315),(1602,6161744005855139651654),(1604,1787958191875850246),(1606,1098978926540390548),(1608,486445941139087396),(1611,549504032302620722),(1617,99517815881786),(1618,114912388489348),(1620,215512735539230),(1621,3557064709),(1622,876589),(1630,13423386765),(1639,468429891147571236),(1642,900805694293991495),(1646,972864940955304072),(1647,7969817686545936883848),(1651,7248191524),(1653,6778429485),(1655,55529028624429),(1656,3984965149813753020436),(1657,57181383073837),(1658,876645),(1662,257522056426302706631447724036),(1664,972865490711134341),(1669,1153061709118619823),(1671,864791745782644800),(1672,130307430326404),(1674,9371761233896812986494),(1675,9445777915215808602288),(1677,2877984836415524159494),(1680,1044931881915957381),(1683,619044377583625478490983645330),(1689,6420228132309881241733),(1690,1107988324952694953),(1692,135252481073318),(1693,1112518865903722660),(1703,76773689407023226968768638),(1704,1148518522240229545),(1707,824251651145777296),(1709,125357748199465),(1711,463901001746030614),(1713,1148548759414038623),(1715,14646953507848106164230),(1718,56631627194409),(1719,9371972910221762240575),(1721,120409074057373),(1722,6899870508621260685452),(1723,1099007517265797284),(1724,463897152649986056),(1725,55529297059885),(1731,9003042531802678059156),(1733,486445941139251220),(1734,59380406493204),(1735,1941631),(1742,3837377679275214446597),(1743,38387195193896963911598121),(1744,1053962173935091798),(1747,54429986775078),(1750,531454995149824019),(1751,56631627194404),(1760,118209782390937),(1762,9002826357370357227653),(1763,100617461899411),(1764,9408663734191557648528),(1765,7896021704150952878166),(1767,23576451838462769070538758),(1769,1053967671761666148),(1771,73753035317191154129772708),(1773,1148518522240098457),(1775,31435318297265438485454865),(1777,135252212621462),(1783,8191327264457341788313),(1785,9999671349),(1786,9113754549483296104617),(1788,1098977825887821971),(1790,8188158051),(1792,396339309344661509),(1793,118477608307068424572575750),(1794,4021867632513694113829),(1798,328789163828871193),(1802,28714866200691005316071430),(1808,815242252061605928),(1813,56631157776457),(1814,815246651652546713),(1815,8412530542063110619180),(1819,11073396756),(1820,33551713352943919494979625),(1833,57177826205703),(1837,3691421721),(1841,6752323573230227259432),(1847,6899897528018927386668),(1849,680108420825276486),(1850,105785363075771796050657302),(1854,30240126844950),(1858,604184865318429931880976892068),(1862,12147916837),(1864,531481937547378695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480832 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12542488c8505ed 0x30ac2da806310c2 0x54434485010166 0x11ac04e80a30142) (w 0x21dc2198b0e80c7 0x20bc07781430fea 0x13409e889d00c6 0x14bc0a881371176)) (q (w 0x2322031c1510d12 0x124424980630a82 0x2d2031c1510d12 0x9344af409d83ae) (w 0x28e00188428143 0xf7c22d40b38fce 0xc14d8ad70fd6 0x3be356837d047e))) (q (q (w 0x12f407780050fc9 0x280c04380690cce 0xb3c105819502da 0xc041848a2f058e) (w 0x1fb411f80951002 0x44c08587f100f6 0x12034c10f0006 0x1fc403d840b0386)) (q (w 0x1a419681130216 0xd44001810f0fca 0x242c3f6406980d2 0x44c08587f100f6) (w 0x1a42f8810f0006 0x1d52034c10f0166 0x1e043bf873b04e2 0x12941a5831b0a3e)))) (q (q (q (w 0xfd46018a4b14c2 0x21e031868706da 0x16b42d7899b1149 0x4de2e8899a81df) (w 0x33c463d802b0939 0x3bc2a9868913e6 0x1eec1c580ab01df 0x1ab4282828f03de)) (q (w 0x4dc452807b110a 0x1eec1c580ee8157 0x21c43840ef83de 0x2ac45480ef0d0a) (w 0xa3c0f78137114a 0x1ec44286ad0a0a 0x42c089880f01ea 0x43c03487ef0166))) (q (q (w 0x13442b6851c810f 0xdb434584b70a0a 0x19844528c4b10e2 0x3d4450897912ee) (w 0x203c03d88850fde 0x43c059810b0226 0x2d2055c08700d2 0x22416385190a62)) (q (w 0x259c18483010326 0x198c33389631652 0x44c407823f12f2 0x21c05585f10216) (w 0x21e034810f0166 0x203c03d810f0009 0x2ae414810b0226 0x2d416386f305fd))))) (q (q (q (q (w 0x2ac0ca81d103c2 0x42c089880f047e 0x4640608bfc8157 0x3be02d815502b2) (w 0x2cc03480870155 0x138c0aa4087821e 0x2ae0318123057e 0x1eac26884b90649)) (q (w 0xca209bc0630b7a 0xe94230413d8c5e 0x196c1d385968287 0x556453841082a3) (w 0x11da0adc27f09b1 0x80c14541638526 0x64e0318a2282db 0x1be20cac06314d5))) (q (q (w 0x18c3b9419780c6 0x29603180a48407 0x1c32138c0630e11 0x18c314428580c6) (w 0xaee0318a7e8537 0x1bb215fc0630ea9 0x18c23642cf80c6 0xbde0318c3085db)) (q (w 0x242217cc0630edd 0x18c5d842fb80c6 0xca6031872485ff 0x30821d3c06315e1) (w 0x18c6e7443580c6 0x116e0318e048873 0x11222ec0631a35 0x18c70a404580c6)))) (q (q (q (w 0x11b60318c2288d7 0x33f2247c0631c05 0x18c042449180c6 0x124e0318914810b) (w 0x452192c0630649 0x18c11b411580c6 0x12560318496846f 0x17b224bc0630b21)) (q (w 0x18c584449d80c6 0x1306031874e897b 0xf2226cc0630d8d 0x18c0dc43c980c6) (w 0x138e03186248373 0x47a062c0630189 0x18c2d2411f80c6 0x8a603182288a1f))) (q (q (w 0x20a074c06301d1 0x18c097408380c6 0x4be0988b4080c7 0x21e228cc91f032d) (w 0x166c00845238ac2 0x149e012874c8023 0x8540f581d70a0d 0x14a61438bfe8a0f)) (q (w 0x21b44718dc114a1 0x1912295c0e70d16 0x176c17c452d8b42 0x124c2af80fc8a5f) (w 0x11340ad40fd85da 0x197c070839082b7 0x39c049856f06d6 0x6bc06e86f481c3)))))) (q (q (q (q (q (w 0x116c2ef86fd078e 0x1b6a06ec0270426 0x14920d7c69d053a 0x7a420a445b8baa) (w 0x8da298c26d0a4b 0x14ce3fb84090182 0x64a29dc1bf0825 0x2d9c10f832f066e)) (q (w 0x9a403084c509e2 0x15161f0801a8a83 0x2d8a233c34d08cd 0x1a04255894d140a) (w 0x4ba2a3c053049a 0x7ac05a412f889a 0x1bcc323454983ae 0x16dc091894e8a97))) (q (q (w 0x10ac23f454d84d2 0x9fc25d82748a9f 0x75c1ac4275848a 0x26922afc40f0822) (w 0xde46ed456d8262 0x12bc04e801a8af7 0x2761a6829d03fa 0x148a0fec6a70bad)) (q (w 0x7740b845238552 0x1b7418f88f08b23 0x276215809c863f 0x71c138848d129d) (w 0x309465683e90176 0x2dc40e282a30042 0xcd42db82690816 0x15f4241864084e3)))) (q (q (q (w 0x12360f080b48907 0x3142114c3df0451 0x4c43bb459b8b6a 0x9c48f45a58e0e) (w 0x3dc18681f308da 0x101c204891b125a 0x1e520f9c367078e 0x353c1e3c10d020e)) (q (w 0x225c24b885500f6 0x1f7c1c8892d1172 0x11b636980031002 0x1ab4485862300c5) (w 0x21546a7889706ce 0x125a031c0e70fbe 0x3d42638063042e 0x1b4c40f81dd08da))) (q (q (w 0xc40087df0c22 0x85e4fe879480c7 0x4a624b86110251 0x1a04286446d8fbe) (w 0xac01483948a1b 0x76409d80b48053 0x1e52015c131020e 0x4ee029827905ca)) (q (w 0x220c3fb835b1151 0x225c382832d04fe 0x4ec5b18dc506f6 0x12ac029850d0a8e) (w 0xa3209dc24d0d02 0x1c1444a82b50692 0x934340800d00d6 0x12ae087881e851b))))) (q (q (q (q (w 0x1e541be8547873a 0x14341268681051a 0x252209dc5d10276 0xde430345ab857e) (w 0x1a2c528827f11c6 0x1cdc42a45b18d12 0x16ec211881f1c5a 0x29da2dcc13b11da)) (q (w 0x207c09d88ed1c5a 0x23b474685788b87 0x170c40f810f0276 0x9f613e89b08b87) (w 0x34543e8810919b9 0x16b403b85bf056e 0x16fe09d88ed0b5e 0x33740b881ff0169))) (q (q (w 0x16c42df82790b1a 0x4ec47685af04fa 0x170c1f980770b5a 0x231a09dc5b9118e) (w 0x11a213cc5b907e6 0x164213ec5d5069a 0x9e413e4591821e 0x231c03b813b0842)) (q (w 0x164440f413b8b72 0xc6c2f081c684f3 0x297c2c980bf0366 0x154c2118e2b154a) (w 0x85420840bf887e 0x22a42c8c1bf04fb 0x207c09d88010006 0x16c61268d768277)))) (q (q (q (w 0x16e62ee85db0b35 0x19122dfc6ab0d86 0xfcc23b459f8b3e 0x17161a681dd0b87) (w 0x31e06680c708c5 0x65c0c987570f61 0x8ba066c1230242 0x854207422f84fe)) (q (w 0x85429245c986b6 0xb9612782e48a4b 0x792076c0ed09a9 0xd343204347868e) (w 0x13bc06083a689ab 0x27fc20486cd0c1e 0x1e8c34683eb0986 0x104440643a78d52))) (q (q (w 0xe9c40681e9042a 0xfcc58643a78292 0x13be19b82fe8987 0x144a2f0c34d08ed) (w 0x17b62518499069a 0x197a304c4d91215 0x75405a4619822a 0x2664423461b83ce)) (q (w 0x582312c8c70c47 0x58610a8a93068e 0x21a21a3c6550b29 0xec3c246278ba2) (w 0x188e12386228c53 0x9ec0f282a70819 0xd64292416182c2 0x1f420b0c16110ba))))))) (q (q (q (q (q (q (w 0x2de13b80b710ba 0x231c0b087351135 0x2dc3c283851b92 0x231a0f2c07100d6) (w 0xe140988735134a 0x16d4153c1611136 0x18ae699881086b3 0x1c143e88349026a)) (q (w 0x230c05b83590f0a 0xd662d685b50b5e 0x231a317cceb108d 0x35ec4448aed0e6a) (w 0x18de0358ace8c63 0x231a31dc2390561 0x193e6e4864d806e 0x189233cc7850706))) (q (q (w 0x230c1c182391b92 0xadc69081e50f0a 0x1f4405a827b0562 0x1ac0f28678856f) (w 0xadc09a81d502ce 0xade0b0889b0292 0x93c123862f1185 0xd7415c89b70f0a)) (q (w 0xd4431d462580e2 0x230c13b8631108e 0x1ac0f2815d0f0a 0x58444d8625056e) (w 0xae44db862882bb 0x26941b183908c53 0x1f4409a8735118e 0xadc07a815d0c52)))) (q (q (q (w 0x5760b0889b0c4a 0xade13b823b0569 0xd7401b8dc90275 0x1e14146824b0572) (w 0x58444d8149056e 0x79432742b786f2 0x217c1bc82b700e2 0x58444d814902ba)) (q (w 0x7660ec881082bb 0x22fc5fa83d10b29 0x37240ec81190272 0xee401b825f0276) (w 0x5241ce86610cc6 0x58444d83590d12 0x9dc1f641d986f2 0x44401b87850276))) (q (q (w 0x58444d814903b2 0xde4147892f0aa6 0x76647e815d0ba2 0x5241c183ed0c99) (w 0xe3a0f2c1611136 0x188c46383ed06c6 0x83c15581e50f0a 0x5742e8828f125e)) (q (w 0x33ca0f2c1d910be 0xa743c942b786b2 0xf4627984f7117e 0x1b72311c1390c55) (w 0x4644f4851b04da 0x1654305827b0c56 0x188c45f825f0aa6 0x9ec344835907a2))))) (q (q (q (q (w 0xadc4238351055e 0x150c49642b780d6 0x52415b864c87a3 0xa3c0ae892f0ba2) (w 0x58444d81d910be 0xf4448d42b783ca 0x231c1b383e507a3 0xd445a4870b1112)) (q (w 0x1f0c3448ceb108e 0x37222a1c1611136 0x188e1c1870b06ba 0x79415b85430f09) (w 0x57449781d910be 0xe0c6e4415d851e 0x7361a081cc83b3 0x2d20aec2a702b9))) (q (q (w 0x207a0c2c185137a 0x7fc0b381e5820e 0xe1403889a50d12 0x19bc1dd41ff8262) (w 0x11b2079c18501e6 0x6161c281ff1b92 0x1baa079c38501e5 0xa9e0fc8a5f0ab6)) (q (w 0x181c25f827b0055 0x2fc375402b870a 0x238c27d82a703e2 0x246c013881f0056) (w 0x7940798897125a 0x7fc6e487df030a 0xa3c06c83850262 0xae0ae83590d12)))) (q (q (q (w 0x1e92079c31b0965 0x616035807103b2 0x238a0ecc4330a15 0x7960b088a10e6a) (w 0x1a1c367831708d5 0x7fe1b383e50d62 0x93c035835d040d 0xc841da8d32840f)) (q (w 0x19a433d8705140a 0x7946e488170ba2 0xac4324207840e 0x1b1410387a50a1a) (w 0x28cc224879d03ca 0x1e92103c1e50d3e 0x26a421887d5139e 0x79434f80770ba6))) (q (q (w 0xe1417287a4856f 0x2046e4867b0cd2 0x16944d48051056e 0x79410380770ba6) (w 0x1441f98464840f 0x1dc0f2867b0662 0x204028827e856f 0x79415b8dc907da)) (q (w 0x21941b182ac856f 0x81c46f82ad86f2 0x21341a88636862f 0xe141c187a5062e) (w 0x37240538752862f 0x2e3445f433183ca 0x83c1a0c20711be 0x1c405387d10572)))))) (q (q (q (q (q (w 0xc5c19881e51b92 0x17dc52742b7856e 0x22fc25d820711be 0x188a18bc2b70baa) (w 0x10441c42398472 0x205c0e689eb011e 0x1b1401581850f4a 0x38b440b402b83ca)) (q (w 0x79411c802b10ca 0x91c04c87a48057 0x213411c802b0556 0xadc25d85d5062e) (w 0x15ca015c1e50d3e 0x68c1ac855315ca 0x81c46f83510086 0x61401580390842))) (q (q (w 0x204c20c884d03ca 0x2c21d40418056 0x121c046892a8087 0x35441a7804308ea) (w 0x1041c281771b92 0xac10381e5109a 0x7941c2856c8083 0x10c40987fe8087)) (q (w 0x7946e480a70056 0x68e1f080d6811b 0x81c46f822b0681 0x7341cb8864839b) (w 0x204c13f8041011a 0xac0218419007a 0x10410388df055a 0x18fc33b86d88083)))) (q (q (q (w 0xabc34f83b90c66 0x2640c28813056a 0xac0f2869f0082 0xae0f2869f1466) (w 0x340419581e71aad 0x19f42198a4d09d6 0xac35281390eea 0x10639a886c8057)) (q (w 0x10e040803f0e45 0x23605b87050f7d 0x3446e441858fa2 0x1efc3138383047a) (w 0x21b434f856b0132 0x1efc1c289ce81a3 0x21b434f80d104ee 0x1dc1f9846681a3))) (q (q (w 0x34639a80d0839b 0x1042c3826d0279 0x4d40ea8167007a 0x15ac313808d030a) (w 0x344127806b0016 0x10615f8ca8807b 0x21b2046c73f0575 0xf40a4803704da)) (q (w 0x1b6c17981da81a3 0x1a7c6e486770db2 0xf40a4803710da 0x79c23b413d81a2) (w 0x1efc12f8098830b 0x57c01a8a5f131e 0x10fc0c28ab70056 0x13b4040885f09ea))))) (q (q (q (q (w 0xf84028869501ae 0x21a426987530fa2 0x21b434f802b096e 0x34401e8149006e) (w 0x4f40f38071014e 0xefc1758634806b 0xac2698dc90cf6 0x151a01ec27f089a)) (q (w 0xeec330844d02da 0x4d40578379077e 0x1a0401b40998af6 0x26639a809881a3) (w 0x2d402a81e702cd 0xef412f82870542 0x6d4204413d889a 0xafc3bf85210356))) (q (q (w 0x155409e811917ea 0xde421988e30aee 0x140452480f5171a 0x4f6211820f0b7a) (w 0x4c44b5805504f1 0x2e34226813d1bc6 0x231a09ec20f0b7a 0x19845ea415f8752)) (q (w 0x6da0b6c4ab1bc6 0x25d40af89590842 0x2a944b5843d00aa 0x4c409c88e309ee) (w 0x15ac295816d0232 0x4f4463820f0b7a 0x231c1f980991076 0x26641d8099027a)))) (q (q (q (w 0x39ca09cc181103d 0x79c0a1816f087a 0x4e209ec0b515aa 0x35e422640998132) (w 0x4c44258de300aa 0x2a940d985188273 0x99c131805900be 0x4bc152843f1c56)) (q (w 0x231c2e0829f04be 0x238c27b813907e6 0x1e5419a80d91b82 0x83c129824310aa) (w 0x14ac34088950fbe 0x26447686810a8e 0xb5a02cc83b06f2 0x90c3c4405f8892))) (q (q (w 0x129a04cc89504a6 0x17540e6412f8962 0x2d4097825c8273 0x4be2ea87d10e46) (w 0x6f20a1c5f30105 0x152420a415f8962 0x174c15c416d842a 0x6de0498202830b)) (q (w 0x2cc27b87751099 0x29bc42841bd86f2 0xe5c34081cd81ea 0x9b42eb41d58732) (w 0x21544288b8d03b7 0xc33180d10d02 0x7320f2c20f108e 0x7944b28bd50132)))))))) (q (q (q (q (q (q (q (w 0xde46e0884d03aa 0x20f40598843108e 0xe5c0438804839b 0x7960598e6303ab) (w 0x81e08488871245 0x96204cc6810131 0x2645ea81110402 0x1182088c69f040e)) (q (w 0x146c21e84cb07e6 0x12dc0188bf509c2 0x96440981190d16 0x370410083bb109a) (w 0x215434f81110cc6 0xa3c1038099006e 0xc1bc81d503ca 0x7340de80b31086))) (q (q (w 0x9b40d74031907a 0x446121877c8133 0x18440818097054d 0x11243ce838f125a) (w 0x21041b387ab108e 0x2cc01584d30062 0x1f8204bc8511042 0x1dc2d2805107e6)) (q (w 0x215434f8851012e 0xac26988430e6a 0xaea04bc8210166 0x154c487865f0d66) (w 0x83c10d88530c22 0xe4c07387ab071e 0xac0188367096e 0x2fc07141bd8166)))) (q (q (q (w 0x6f442384490b76 0xac26984f7012e 0x210439a80b310aa 0x210c01880e70f56) (w 0x208411780979042 0x166c46b80f281c7 0x38c2a98a5f087e 0xe441c780270436)) (q (w 0x208401584fb0746 0x166a071c03101ce 0x109c1178a5f01e6 0x38c32d836906d6) (w 0xac2dd80970746 0x38e01880e71042 0x37246a880a7025d 0x25c1c080310716))) (q (q (w 0x38c42380770ad6 0x208401584d300a2 0x38c01b885481c7 0x8bc2b581491086) (w 0x2082071c821012e 0x8f416940f3926a 0x4d409880b50f12 0x198450280f3077e)) (q (w 0x208404b8d390cda 0x21442e880e310a2 0x2142079c82101c6 0x4be41080e30ba2) (w 0x1c120dec7351085 0x5dc6e4878906ba 0x9dc09781bd10aa 0x2084071885101e6))))) (q (q (q (q (w 0x25e05980970702 0x164c2cb831b04dd 0x3ce13685a681c7 0x9fa097c6b903b5) (w 0xfba0bbc25f1686 0x182c08a859b0d72 0x3a4420886300ce 0x215434f85c5108e)) (q (w 0x39c3d58735100a 0x1f9c04b88430062 0x9b442a40318146 0xc601888430e6a) (w 0x1b9425785490945 0x28e4f68854812f 0x116a0dec90b1081 0x75c1af41cd842a))) (q (q (w 0x34e069840e83ab 0x1cc09e893902e1 0x1ce25b83f30152 0x85420881d5081d) (w 0x2f6a018c0310153 0x624410413d8b82 0x161c2d685d1004a 0x20fc346898b041e)) (q (w 0x176c2ee85f10062 0x2dca0eac5f310a2 0xf84096c293025a 0x1a7414e8097095e) (w 0x2842db8820812f 0x1a042d685870e9a 0x28455e41e590a2 0x20840c48526840f)))) (q (q (q (w 0x20f434081e5040e 0x20fc2f8868d03aa 0x21442ed85dd0062 0xff428f41d58be6) (w 0x16220f2c6cb0d9a 0x20f2103c6810142 0x17c41038239922e 0x81e018883f10a2)) (q (w 0x2b741a6842b08ed 0x85440281bf026e 0x315c2b581490166 0xcf209bc84d0b7a) (w 0x4dc53781230156 0x80c3ab868d05f2 0x2012055c031107e 0x20844b182150a76))) (q (q (w 0x52405980030156 0x128c1498b728157 0x85440281bf14ce 0x1344420851b096a) (w 0x20fc34684a50d96 0x4de0a480b30062 0x1b9414c80971099 0x4dc42a81490166)) (q (w 0x1aac2ed81d50842 0x201204bc0ab0bb2 0x16ec524820f0302 0x2ae2b5884715ba) (w 0x27432f84b71099 0x1d142a983c91086 0xdb4136868d069a 0x24a09bc031107e)))))) (q (q (q (q (q (w 0x16ec524883d0972 0x211c56e80ab14da 0x1f9c2f887ab026e 0x1342055c56b012e) (w 0x19741b7837103be 0x14845fa884c826f 0x1a341d783e9035e 0x75642a8031107e)) (q (w 0x175c4268553192d 0xc441f868d035e 0x210435c81df84da 0x80c17c81370156) (w 0x1eac018883f10aa 0x258c29240ab8d82 0x15ac01b88430fce 0x4de055809705f2))) (q (q (w 0xc92127c34d0b85 0x211c56e8a6d0972 0x315c10a81e9049e 0x210c09b88210b7a) (w 0x2ac17c856b006e 0x2ae04b87e70f56 0x20f209bc37118f1 0x10841b2857d0d02)) (q (w 0x20fc34684d10cbe 0x127c6ef425d8062 0x139c00d8285087a 0x79421985350f06) (w 0x97425a84b7109a 0x17040c48053004a 0xfec365851b0f56 0x210c0f4821507fa)))) (q (q (q (w 0x20fc34686cd07d6 0xfcc00d41e58062 0x7a40f28847069a 0x146c1f58843042a) (w 0x20fc34686cb0d9a 0x25c3f385f10062 0x21442ed85dd0d56 0x6220f2c0ab0be6)) (q (w 0x4b20c4c68d0b6e 0x190c06a86410642 0x2b41e580250ac2 0x79442a412d84da) (w 0x21442ec85f1025a 0x176c41081890be6 0xc441f80ab0bba 0x2ac2f98207025b))) (q (q (w 0xa34286878883cb 0x79411c85d113a6 0x17c4018883f025a 0x17cc42880970fce) (w 0x4c05140978156 0x201405981bf000a 0x9f2009c0971042 0x4441cf40a383ba)) (q (w 0x44604b89ec8157 0x20141bd8a8d0155 0x6f4055c83d0d02 0x245c402883d021e) (w 0x211c6c68851025b 0x44442a826d0b8a 0x25c402801303ba 0xbba009c031107e))))) (q (q (q (q (w 0x245c41e80a10d02 0x20fc6c688510ba2 0x211c00980970062 0x2012050c26d013a) (w 0x2cc219849903ba 0x286136829d0142 0x7742e2812d15b9 0x20fc0598973100a)) (q (w 0x213413680970062 0xd6c57c40978142 0x2cea009c013012e 0x7a425787e70a36) (w 0x12dc04b80130a92 0x20fc34680a1109a 0x44442a40138062 0x164440240138026))) (q (q (w 0x2862638618812f 0x7741e48a8d1081 0x388407a8031107e 0xa3c07a8805072e) (w 0x4c04b80b31086 0x36c13681d48223 0x215435c801306e2 0xc441f83c91082)) (q (w 0x196c32a81de825b 0x1dfc096832515e6 0x1ae42de8cf5057e 0x20fc1e4884110aa) (w 0x4c26787ab0062 0x6f609b8324825b 0x154c2b98af30d82 0x214401b812c83ab)))) (q (q (q (w 0x7741e488410156 0x210c0598003100a 0x20841c5801301ea 0x2ae018883f0222) (w 0x214400980f5110d 0x4b61b8888c8167 0x7e00f80270541 0x12420efc4cf0025)) (q (w 0x28c3f380ff01f2 0x4c3d581df100a 0x44441085bd0156 0x3e40c087e68147) (w 0x16f43d58325100a 0x9c10781111042 0x80a051c0130146 0x133c05140ab8d56))) (q (q (w 0x3f2051c0b30026 0x6541c782131bfa 0xd9434687ab0cbe 0x2aa059c031107e) (w 0xd943d580b31532 0x2b1c00980fb0206 0x28c41e8031107e 0x211c1f981688167)) (q (w 0x39f40fc806b0232 0x7bc0f8812b0f12 0x124c1c7871702fe 0x1ab435580ab1082) (w 0x7740ca819b0cbe 0x3d434687ab098e 0x40c018883f06ca 0x201408087e701f6))))))) (q (q (q (q (q (q (w 0x197c6fe820281fb 0x1a341b280ab098e 0x1eac48f8031107e 0x28c41e80fb0206) (w 0x7dc49f41118026 0x4c1b286a9071e 0x20fc051883d0d1a 0x7f20efc1110062)) (q (w 0x7dc410865f01fa 0x131c136838f0166 0x1a3408881df10aa 0x20f4018883f06ca) (w 0x126a009c0130146 0xc01b40a38a36 0x2ce03b8184806f 0xc601883c9107d))) (q (q (w 0x4a07ec3e9075d 0x262009c84d09ee 0x1cd442a81118d72 0x4e00980311082) (w 0x80a018c26d0b89 0x27b42f9838f01c2 0xd7c20740e18d52 0x4c04b8842830b)) (q (w 0x25e05883d48027 0x12320efc34d1949 0x30c0ab41e583a2 0x65a02ec05d08b2) (w 0xc4c00941fd8f92 0x84e1aa8012840f 0x10d211cc0030fd1 0x1d04009425d81f2)))) (q (q (q (w 0x9de581801284df 0x6a13cc30d0581 0x2ecc22e401b8c36 0xfac35489ff0812) (w 0x264432427d8d1a 0x216413e886d0d72 0x2663d7885b0792 0xa161a6826d08fd)) (q (w 0x102420583e908b9 0x6ac0d38bf48533 0x201c018886c853f 0x1fa414f845d13fe) (w 0x26415f8299091e 0x216c0e28cad0f5e 0x30e06187428063 0x16d421f82fb0532))) (q (q (w 0x21b435c826d0bae 0xf7c1f583e910b2 0x217c27d8cad038a 0x1ebc42d80990062) (w 0x6ac0d388f4853f 0x69c0018438834f 0x217c27d829f0812 0x1ebc42d80990062)) (q (w 0x26634483468063 0x1fe20d5c2490025 0x15a420f42498006 0xa9649b8012853f) (w 0x106a153c0030ff9 0xaae00c800f002e 0x37d2120c2410025 0x342c30d42ad8ba2))))) (q (q (q (q (w 0x6e1a6801a855f 0x4a032c0650025 0xce411b42b58c06 0x95c2258a26846f) (w 0xae61d4861c856f 0xb4e136829d0db9 0x120a175cab50025 0x10ac02842ef8c02)) (q (w 0x9346eb430d88d2 0xf7c29943138d02 0xea4283431786da 0x40c62b431b869a) (w 0xcc604a87ee8643 0x27419cc5010fe5 0x9ac634409d842a 0x274400826b8d52))) (q (q (w 0x276279868d162e 0x104a19ec37d1b0d 0x841968341842a 0x6fc22081250926) (w 0x113c15f87e30ece 0x1a3432d83b10f3e 0xc4419b82fa824b 0x114450c82a3046a)) (q (w 0x4ac00080db09a2 0xafc16787150e62 0xe8413483b10362 0x621f868d0b6e) (w 0x1fca17dc12d1869 0xe2c3cf8001024a 0x9a42ac855b0cb2 0x6242cc85b70cb6)))) (q (q (q (w 0x16dc34685b3013a 0x114151400184d2 0x4c04ec33514ba 0x1ff41f483e718b2) (w 0xf243f685b311ee 0x43f782690b6e 0x6244a581148003 0x43f4812586ca)) (q (w 0xd1e19684f08003 0x7c62f83110325 0x305a0a5c14d0296 0x7f2010c4f10042) (w 0xc4408a8541066e 0x1f5c09181210042 0x23dc4a785990ab6 0x1a346d681890b66))) (q (q (w 0x53600082690b6e 0x8d2052c0a5067d 0x7c54387310202 0x291a0fec0c1148e) (w 0x7f40a580a5080a 0x9a42db84c50a82 0x2961888121008e 0xa6c02b801f1829)) (q (w 0x11043b3876d0dde 0x841888121014a 0x14142db8269008e 0x6242cc88f70ab6) (w 0x16dc3468dad129e 0x40a6856b04d2 0x2f0a000c0010a9a 0x860c0846f041e)))))) (q (q (q (q (q (w 0x1662052c5b711ed 0x171444d414b887e 0x9c408a414d901a 0x7a44a141fd89ae) (w 0x52c00081fd029a 0x1a342db818904d2 0x22a211acaaf0026 0x195426d86cb03fa)) (q (w 0x9b46af81890b32 0x9a42db868d042a 0x1a341d18a1f046a 0x173c32541fd86ca) (w 0x88c17d4235869a 0x156c1b2838f122e 0x524134868d0312 0x7f60fe87cf0002))) (q (q (w 0x1bcc009804514b9 0xcb418f82a305e6 0x16dc04e40458b6e 0x180c4d98dca813b) (w 0x274009825314fa 0xf9c44788e3008a 0x2a445083c907d6 0x253c0d886810292)) (q (w 0x16dc134800111ee 0x22841f588e2808b 0x23dc022821504da 0x16cc46f40458b6e) (w 0x1160fe8865008a 0x7f401881150311 0x4b40ca41b18152 0x134400f865b143e)))) (q (q (q (w 0xe8c27b84b70312 0x108413485b70d1a 0x1441a685cf08be 0x4240a74253808a) (w 0x2d840168b6b021e 0x231c009826d0d72 0x29444483eb04e2 0x43e1889b0792)) (q (w 0x1a342db82690296 0xb41f98252805b 0x2a402280010362 0xb2430d8476805b) (w 0xdec35c801307aa 0xfac449826d04e2 0xfcc1a683c91ade 0x21a446187d7114a))) (q (q (w 0x2a401680a50b66 0xe8c0fe80450296 0x413485b70d1a 0x2164088886c805b) (w 0xb40528bc507d6 0x1a341354045824a 0x52e000802d0866 0x52c436829d0931)) (q (w 0x7a4092802d0866 0x11442d82150002 0x4644a74045824a 0xcb4151805502de) (w 0x10cc13485b7082a 0x49600081e9005a 0x2940a5c3df138d 0x26cc2c6414f824a))))) (q (q (q (q (w 0x4c3018b610de6 0xf9c634832b013a 0x52413480a507d2 0x114000802d0866) (w 0x53c44b81251152 0x2742d988ec813b 0xb4219868d04d6 0x10cc634409d8002)) (q (w 0x27414e8001014b 0xa74634409d805a 0x496000802d0866 0x29600080a50059) (w 0x23b44bb858d02d5 0x4640c486550d96 0x10cc134868d0762 0x16cc0228001005a))) (q (q (w 0x294183851b024a 0x196c0c44001813a 0x28449640018002 0x207c010886d144a) (w 0x9a452585b70296 0x1a34356836d0742 0x13dc2c58c6e8043 0x1b74450851b096e)) (q (w 0xb6305826d05a6 0xdb45e286ad0042 0x14c2022c68d0002 0x1140f186dd0a7e) (w 0x86000860b0042 0x205a022ccad0b55 0xd4c29d87e30246 0x78c36e829d05e6)))) (q (q (q (w 0xb6305868d005a 0x52c40f81bf15b5 0xdb40228013005a 0x2f1400080210d5a) (w 0x9a41d88a4b145a 0x86346836d0742 0xb6438802b1051 0x4a022c2c90025)) (q (w 0x6d4020409d89f2 0x10cc24c40a188d6 0x4964d98012814b 0x4f415182e30d85) (w 0x7d40cb414b80c2 0x2c1c19b832f123e 0x15042788b67043e 0x53e1348061098a))) (q (q (w 0x211436481b507fd 0x196c1b685970882 0xc743ac87670006 0x64c19b850e82df) (w 0xc740b783b10242 0x9a46d6821f0dde 0x48c22041218422 0x4846d383ab0b2e)) (q (w 0x87c10886ef0ece 0x5ba090c2691b5a 0x33458383b115a2 0xa8405e8c7700ae) (w 0x4282814f0242 0x1a3413485b71b5a 0xb8448582c480af 0x4645bb8150819b))))))))) (q (q (q (q (q (q (q (q (w 0x4a090c3a1160e 0xd440094123848a 0x54612a8012829f 0x4a0b7c2510025) (w 0x91c0094189847e 0x6c630280128327 0x4a0dac5fd0025 0xc0400941e38612)) (q (w 0x246048801283eb 0x4a0fec3050025 0x24ac009423f8606 0x91e16e8360848b) (w 0x4a128c2dd04b1 0x23c0094253859a 0x9561688012811f 0x4a12cc3430025))) (q (q (w 0xd5c009426b868a 0xa6e178801284e3 0x4a150c2fd0025 0xb2c00942c5858e) (w 0x2260448012858f 0x4a164c9610025 0x2c2c00942cb93ae 0xb463798012859b)) (q (w 0x4a171c3d30025 0xd4c00942f1876e 0xbf64a1801285f7 0x4a180c2dd17d5) (w 0x353c0094303960a 0xc1e23c8012860b 0x4a184ca0d0025 0x1f74009407b80f6)))) (q (q (q (w 0xc7629c80128623 0x4a18fc4ad0025 0xb7418743379aea 0xcfe1bb8012861f) (w 0x4a16cc2dd05b1 0x188400942dd878a 0xd163ad80128687 0x4a17ac2f50025)) (q (w 0x1a6c009434f89fa 0xd4e348801286a3 0x4a1aacb7f0025 0x74c00943578b02) (w 0xd865d6801283a7 0x4a13ac2750025 0x17fc009436b8a96 0xdc631b801286df))) (q (q (w 0x2032009c2ad0025 0xa9c4524087810e 0x5c0078514854f 0xdde00187ea855b) (w 0x328c1cd437d90e2 0x108c192439386c2 0x16bc13a43998b7a 0xebe2e88d768757)) (q (w 0x3442156c0190559 0x29c0fd80810086 0x7ee00187f28087 0x369c1f483e70109) (w 0x3f609380fc8763 0x207a093c29302f9 0x2645482150012 0xb9c41d417d8006))))) (q (q (q (q (w 0x115c28943b58276 0x19a1dbc4770946 0x38ac40f83bd8ac2 0x146c40888170e6a) (w 0x58c25183f30866 0x19a457d43bf8526 0x7dc21a86ea878b 0xbc60f482f083ef)) (q (w 0x184a1e5c2a91029 0xafc3c881d51c72 0x16dc000852f0bb6 0x24fa0eac7350d12) (w 0x184448b8195832a 0xf4e34486d306ca 0x4243cd814f0249 0x201c091839706c2))) (q (q (w 0x1e8c0ea880307a6 0x2a440680030fc6 0xf2a084c6c10be2 0xfc415786db077e) (w 0x1ae400187e304da 0x203439a881f0d3e 0x42608488090152 0xe4407d81030329)) (q (w 0x20220cac68906ce 0x12dc1ef88171b82 0x1a24608865f0652 0x2a440680030fc6) (w 0x37e40b2879a83ab 0x1a04390889509a2 0x17cc389881b020a 0x17c43d184930dee)))) (q (q (q (w 0x107a082c8070fc6 0x1c842c28df9183a 0x1084214881b0d02 0xc1c40d4165803a) (w 0x134407a802712b2 0xdb4404810502ca 0x7541b1865d06e6 0x17c400187e318f6)) (q (w 0x4244058195100e 0x203434487a30d82 0x1e6a082c1150152 0x22545c88243113e) (w 0x274c3cd41098d02 0x200c28685d1051a 0x20240e286130002 0x1e4409488070212))) (q (q (w 0x17dc2fa881b057e 0xc3f187a3020a 0x203439a881f0be2 0x6bc06441058152) (w 0x1e8c0e2826d0142 0x203439a881f0006 0x44440f40c98152 0x41427b88170e6a)) (q (w 0xc5a084c0a9101a 0x201c6e088090042 0x205c084880b1646 0x1f8c3d1810509ee) (w 0x416054880d0006 0x1cd440f829d0509 0x203400187e30866 0x2bd440f41098152)))))) (q (q (q (q (q (w 0x16dc344812107d6 0x207a088c0010c16 0x48628d829d152e 0x1b0c65686a70191) (w 0x13a440181191cde 0x1f8c21981210222 0x202c527804d0006 0x41440885011216)) (q (w 0x207a064c0a9101a 0x32440481d90e6a 0xc3f18109009a 0x32640380a9101a) (w 0x1b0c0d986ab0081 0x204466a8e2b154a 0x1cd427b81050d12 0x358a084c0a9101a))) (q (q (w 0x46404c8bf50c16 0x202c1f68aed04be 0x207c082890b0d86 0x266054880d0e6a) (w 0x16dc40d87e11005 0x4241f980990b5e 0x1f8c39a881f0d3e 0xde4054880d0006)) (q (w 0x3240288817100e 0x445e83a08133 0x4e440141118f22 0x195c35582bf0222) (w 0x20241d381090d86 0x32440b80510132 0x2a440680030fc6 0x14409c4099820a)))) (q (q (q (w 0x1f8c09584d30212 0x200c38b86890006 0xe44081823303e2 0x2ac04987331ace) (w 0xe3c3d181290c22 0x203408286c30cae 0x1ca064c0990152 0x372430d8109014e)) (q (w 0xe0434f8d350056 0x359c40180c91012 0x2ac1c8838f099a 0x242c361880b0cae) (w 0x26439a881f0c22 0x1f8c34487a3020a 0x1ce054880d0006 0x333a04cc14f08b5))) (q (q (w 0x206c4568395099e 0x9b403340a7851e 0xbc44068735103e 0x202422687a30252) (w 0x1f8a064c07306ca 0x246c40580c9142e 0x7a417140c9871e 0x207a082c4030426)) (q (w 0x414406873503b6 0x22640f1410980e6 0x2034109821500ca 0x198c08487e30006) (w 0x87413b82b50afe 0x14c01280c9041e 0xbf2032c073014e 0x203410a831b0252))))) (q (q (q (q (w 0x204403987a30006 0x32610e80c8814f 0x207c1a6826d0e89 0xad4082880d0e6a) (w 0x204405387e30192 0x1942de85c11036 0x10426e406580e6 0x205c27b84b70d16)) (q (w 0x207c05688110572 0xb4c22440a780e6 0x172c21e80a7089e 0x1cd40d4881f015a) (w 0xbd46568b7114ba 0xdaa053c07300a6 0x205417981b10526 0x175c2b386dd0d6e))) (q (q (w 0x32640f826d015a 0x16f416f8073006e 0x19440380a71036 0x2052032c0a9101a) (w 0x29e2eb85670d6e 0x41610a8d8f0c85 0x12ec08285a102d9 0x194401835b00e6)) (q (w 0x1b9424280a6820b 0xd6c082881f015a 0x1cc03288030976 0x9fc49a803c814f) (w 0x344003403d8976 0xef440540078006 0xf4404826d0792 0x1944018007103e)))) (q (q (q (w 0x203400187e300e6 0x4a40644007814e 0x203400388070e6a 0x1e03987a3014e) (w 0x7fc35883e503e5 0x1961b380e0807b 0x23b2039c17d1001 0x77418240a7876a)) (q (w 0xc400840300d2 0x220c1e48897000e 0x4ec001880100b2 0x6fc0034059814e) (w 0x29e0c0800680d3 0x260a02cc0590011 0x1cc02c868112ca 0x326340833c80b3))) (q (q (w 0x21b43ef8129069d 0x11b443640d180b2 0x85c47140e180b2 0x18c44b84f700f6) (w 0x21b43ef831d01d2 0x1404031407b80b2 0x231c074c05910da 0x1c03dc07b020b)) (q (w 0x4461b4849c8213 0x333c67a838f0052 0x42447682250b7a 0xa602c886d0fbe) (w 0x42614082c5163d 0x1cc00480e10051 0xa60ee80068013 0x3d4004883b0986))))))) (q (q (q (q (q (q (w 0x20ec0b088a9020a 0x38a070c8830012 0xd6421f85bf011a 0xda41b38897045e) (w 0x39c46383910cb6 0x220c004883b0056 0x236070805910da 0x337c1e3812905b9)) (q (w 0x1dc00381dd0986 0x220c3ef808d07e6 0x16443680091076 0xc1444b400980e6) (w 0x1f7c6778229000e 0x21b4004891701ea 0x3a4454408d80b2 0x38612788c71526))) (q (q (w 0x382071c23d1321 0x23445440e18052 0x38400381dd042a 0x2d4c03b82c8811b) (w 0x4a427988c7029e 0x1f7c0ee806301d2 0x22a404688ed01ce 0x3d41b280e1042a)) (q (w 0x1644368009122e 0x1ec4544063800e 0x2abc00381dd01a2 0x20ec0048ac711da) (w 0x1cc02c886d00c6 0x3ca02cc5230013 0x26640044063869a 0x16bc203832d00c6)))) (q (q (q (w 0x209a031c5bb105a 0xfac1ef8009025e 0x18e2d7882500c6 0x24136806704b5) (w 0x16bc031844d1332 0xf7c11b87f680c7 0x10fc328406786da 0x1ee001882880e7)) (q (w 0xafc0ba85e3079d 0xdb428f877f0e3e 0x3460c98336811b 0x4a2018c03110ad) (w 0x1eec09440e18fae 0x4a2079c85b01d3 0x92445041058f3e 0x4ee0fd889a8243))) (q (q (w 0x5861128423199d 0x20da0b2c5011831 0x22920b6c5af0b6e 0x11341dd4175806e) (w 0x60622b854e82fb 0x64e4348d8b10bd 0x9ba0cac2c70bdd 0x24460341af8862)) (q (w 0xb4429680b4837f 0x766098879883ab 0x19943318097039d 0x6fe21681be812f) (w 0x24b448d80dd1215 0xd4406ec88506ce 0x73e42d87bb01e6 0x1f2a06ec7bb01b9))))) (q (q (q (q (w 0x60c59083c5035e 0x1aa402980dd0d7a 0x6fc5c08007056a 0x216c07982b5000e) (w 0x17ba0d7c6a9039e 0x68400340b18162 0x6fe6b980068343 0x9f40e7c0a91149)) (q (w 0xa8a0edc0090fae 0x5b405dc1c70176 0x1f5c097800104d2 0x224c1f486c5051e) (w 0x297420381c5195a 0x4be0ed83350fee 0x220b6c29d0011 0x2b400441c784da))) (q (q (w 0x76e19a84e2815b 0x1eca0eec2db047d 0x7a602380491cfa 0x7c61b380e707a1) (w 0xeea0f9c2931a2d 0x34e1bc8bff01a6 0x1a1c63b83f70d99 0xcac27541ff8d62)) (q (w 0x220a0c6a50282 0x2c9c00442178552 0x7960f280068453 0xac3ce84d30891) (w 0x1984338839c8467 0x8f61e48826846f 0x51212dc5d30625 0x1a0444a4145840a)))) (q (q (q (w 0x4e15a8012840b 0x254a136c14f067d 0x17442d8426f8d02 0x46012801084fb) (w 0x2ca0e6c35b0399 0x174405b40b3849a 0xa061ac84fe816f 0x422142c053056d)) (q (w 0x82c16c41098482 0xa362e8828c8417 0x18a00dc3f30035 0x1a6407e40638b7a) (w 0xa7634a859a81fb 0x69a151c68b0b71 0x1a5403941a78352 0xaa63408e8480e7))) (q (q (w 0x76a157c04713e1 0x1a5405f41db8006 0x33606682c0817f 0x992021c35d0085) (w 0x1ae400442658d32 0xae634f8008856f 0x22160c69d0011 0x1adc00442c58d6a)) (q (w 0xb262b08008858f 0x22169c6e50011 0x185c00442d98daa 0xb7e30f800885bb) (w 0x22178c59d0011 0x1b7400442f385e6 0xbf636c800885eb 0x22182c6db0011)))))) (q (q (q (q (q (w 0x1b1429e40098dae 0x13e362804e8627 0x1a18dc6c50d7d 0x644003417f82fe) (w 0x5e60bc80068323 0x1a0bdc17b000d 0x24400341838306 0x43e08780068123)) (q (w 0x1a085c10b000d 0x44c0034107820e 0x43608680068227 0x1a047c08f000d) (w 0x78400340898112 0x7460e8800683c3 0x1a0cdc19b000d 0x664003419f833e))) (q (q (w 0x1e0ce80068333 0xd340e380ad0c81 0x170444d85b7035e 0xc760bf83d6833b) (w 0x4a40a88241101e 0x221433186690f76 0x1a0442d820f1236 0xcae16f80b48653)) (q (w 0x182c05685530539 0xcde16f82fc853b 0x10ba19ec1b506d5 0x7cc040433f8fa2) (w 0xc32040c7d10baa 0x1f44040807503e6 0x1d62ea834d016a 0x2d2040c1e10945)))) (q (q (q (w 0x198418241f383a2 0x41c407430d8cc6 0x38ac4504359821a 0x203a1adc51b02da) (w 0x8321aec1130216 0x7844a2420d8ce6 0x1bc04780d1016a 0x5fc0e98303101e)) (q (w 0x1be33183c502f6 0x1b6036810d02e1 0xe3c08183690925 0xd640cf40d1872a) (w 0xda60bf880e833f 0x22821b9c51b0011 0x13cc27b849902da 0x2e044f68058873b))) (q (q (w 0x46c45286010bf6 0x27b416343a18be2 0x22942de8c90874f 0x2e040d886011566) (w 0x17a42f8828f074e 0x38dc2f343a18742 0x3d424481a0874f 0x941d3857d031a)) (q (w 0x113c2e08161114a 0x19cc331814d0052 0x5ec18941618742 0x128c0cc8433015a) (w 0x1224239816305de 0x15f40c6803f03be 0x14c01280290bce 0x9dc65e81a0807f))))) (q (q (q (q (w 0x221401f83290252 0x1eec1ca891b01ea 0x53422780250052 0x5ec0cf403f8742) (w 0xb4405580dd0606 0x359c13b8cbd05c6 0x184401f820f043a 0x5843dd814d089e)) (q (w 0xe6201fc0250052 0x140421181a50642 0xfc45285bd029a 0x2b417e403f8f76) (w 0xf620c6c2c902c3 0x67e0bd80070536 0x4a417182d101ba 0x71c01486a90f76))) (q (q (w 0x14143f7403f807e 0x243c60084d081bb 0x285c59282230cba 0xad207bc0f70202) (w 0x22943f78a17043a 0x87601f85f10236 0x72a0cec5ad0339 0x140c60d844d01de)) (q (w 0x3dc1b188710e56 0x17e45928e5b1912 0x1fbc3dd8101033a 0x3742b5821d0716) (w 0x89450b40dd807e 0x1fbc06e88a501ef 0xea426a403f807e 0x128c0e882d081bb)))) (q (q (q (w 0x7840ea419d8c96 0x2240d041cb83a2 0x22400341d586ba 0x88e0568296843b) (w 0x836129820d0605 0x61e00b81871639 0xb1414dc2ab0359 0xc4e1648673058e)) (q (w 0xc861a683a908d1 0x374a194c2b90011 0x2e021c5c2c7058a 0x71c19442ad855a) (w 0x164164829a8653 0x105a14dc1c70626 0x2fc41643a180d2 0xce21d3c8371066))) (q (q (w 0x107c16b43398a0a 0x3c1558019002e 0x5e15c82fc801f 0x260b682c10011) (w 0xaae16382c51831 0x4be43f812f1149 0xed617a82f306bd 0x20a21dec0030129)) (q (w 0x5fc0cd43bf807e 0x12fc172841c878f 0x1141ea43cb8cce 0x23c08681a0879f) (w 0x2b416982fc87a3 0x6b4004844887a7 0xb1405882d687bf 0x2282058c2c905e2)))))))) (q (q (q (q (q (q (w 0xe1c3df43e58006 0x19c43f43878712 0xf2443f43e78fae 0x137c056837287d3) (w 0x19c42b984bd0aa6 0xbcc6f743738cee 0xc4c1e943eb8866 0x4aa1f6c2c9015a)) (q (w 0x1d9c3b68ad10e36 0xfbe39a885a8257 0xfc66e982eb0169 0xf5a1fdc0890169) (w 0x4ac22043fd82f6 0xffe08782a68257 0xff21e7c2b7079d 0xffc1cb43fd856e))) (q (q (w 0x71c15b818c880b 0xbcc10b83f0831b 0x634000860b05ea 0x21fc1ea8255038e) (w 0x224c1bd83cf056e 0x636201817507d2 0xa9c0c68e2f106d 0x371c3cc418d8806)) (q (w 0x6341b084050312 0xf9a0c6c403054e 0x6341bd889306f2 0x4bc41b4255851e) (w 0x634201837904aa 0x806100825084ab 0xfcc6f1806d03b1 0x20dc097800d0052)))) (q (q (q (w 0xe5a0ecc18d0806 0x63409781d90402 0xae420183ff106e 0x634201812f0e6a) (w 0x9543c741d9906e 0x100c0c6812f066a 0x3a3441b81d91ab6 0xae20ecc40307fe)) (q (w 0x20dc09781d90e6a 0xf72097c403031a 0x76612a840307fe 0x8ec3cc817f0789) (w 0x224c1cb839b0496 0xffc0c687d700ce 0x100c097828f04aa 0x92c11d879880cf))) (q (q (w 0x21fc1dd8131072e 0x95409781d900ce 0x100c153840307fe 0x4be15c83ba80cf) (w 0x63630d85450169 0x1522033c067039d 0x73e207841104b2 0xfb2069c2b901a5)) (q (w 0x80605681d9890a 0x25a11dc68d1669 0x23c3cc40978752 0x9461bd83ce8497) (w 0x2b20c2c17b0309 0x55212ac60b0002 0xd3c434425985a6 0x229403488a500ce))))) (q (q (q (q (w 0xd3e1d183e8854f 0x66c0d0817f0495 0x3b408687988497 0xa415b83030496) (w 0x2242f8824481db 0xbcc05a86c305a2 0xbf418282dd05be 0x3ec0fb838e848b)) (q (w 0x12dc32f83910206 0x39c3eb88370056 0x19c43480030ffa 0x81c4c9848081f7) (w 0x2d41688dd30112 0xb7c05682f3042e 0xa417e830505ba 0x21fc07d828f0572))) (q (q (w 0x224c1b386ad069e 0x1ff4201817501da 0x19c43482a70006 0xbcc16c836a81f7) (w 0xe2c0d882930946 0xa4201817501f6 0x3ee15380030ffa 0x3c607885170951)) (q (w 0x1ff4201817501d9 0x3ea076c2a70006 0x3b4449803d188a 0x19c43487d7054e) (w 0xf6033886901c2 0x2c3a033c2d30401 0x6cc15740e182da 0x3ee179801a81db)))) (q (q (q (w 0x7620bac2f30945 0xcda0d9c2d30752 0x2e3401f41d9856e 0xf4414889b044a) (w 0x7de227814c807f 0xc9201fc1c7007e 0x80632c84b915e6 0x81e1cb820f0bc9)) (q (w 0x12640b4816d028d 0x2e041638058828f 0xcc2bb85510162 0xe8c0e388290b7a) (w 0x15bc11381bc8163 0x51c21984490162 0x224048808f00fa 0x1a3436081a10336))) (q (q (w 0x16f43dd80290746 0x226c21181c71052 0x22403e40b18be2 0x624407873d0342) (w 0x2c44388361072e 0x43c014889b040e 0xfc42d81c7049e 0x226a01fc029007a)) (q (w 0xa40e386fb049e 0xfe01f830f007a 0xff41e783fb0341 0x9441fe80b48163) (w 0xc0c0bf87be828f 0xadc18141bd856e 0x29a42f2885e840f 0x36c1b98d268497)))))) (q (q (q (q (q (w 0x164432855101b2 0x31ac2b983250592 0x108c2808a4f0012 0x1ebc42f8193056e) (w 0x92c112822718e2 0x1a3412a8bed1216 0x1a0c0e3803d0b7a 0x92e67388568327)) (q (w 0x2162153c2b7002d 0x92c1538ce71216 0x2162125c9f3015a 0x293c48580ad054e) (w 0x92c112885f10ae 0x64e0e3803d0326 0x1544004828900bd 0xb2415b830303b2))) (q (q (w 0x108c01988590aee 0x71c534885f0792 0xce2de82550746 0x217c1cc86c1026d) (w 0x8942b782270f5e 0x212019c68d0066 0x2ef432d833b1822 0x21642bb84c10d5a)) (q (w 0x108c5c680ad054e 0x314c3d7885f10ae 0x29202fc1c70b7a 0x1b0432f853702da) (w 0x8041928a6d01be 0x89c3d7885f0a02 0x17c11285710ade 0xa40a481930066)))) (q (q (q (w 0xce0e3803d0b7a 0xa2402c82eb001d 0xc0c1538351028e 0x71c1bd8251056e) (w 0x2432007c0ad0592 0x17e4f9800f132a 0x3c0a3848101a9 0x1152052c1c706f6)) (q (w 0xec425080fd052a 0x1304199833b010a 0xafc50f87670ef6 0x108c28085770cb6) (w 0x3562de868d0746 0x29406a83c91111 0x192a052c03d04aa 0x51c24083e104e2))) (q (q (w 0x3e0e3837b001e 0x111405080db17e9 0x7c22987b70922 0x9e413984a1079a) (w 0x13040b983330676 0x1ce43bd87470336 0x155c15f82ed0ece 0x29242bb865b0caa)) (q (w 0x5242118501171a 0x17cc08785bd0052 0x1ab43318244803f 0x21d444482b917aa) (w 0x17cc052800f003e 0x52401e805f0be2 0x3a34019810f038e 0x71c1278033021e))))) (q (q (q (q (w 0x8c200fc03f0052 0x155c0dc82cf0e62 0x15e42b98c6b004e 0x140421185bb1b1a) (w 0x333c0d28092804f 0x582019c7a71046 0x37045ea83a70cc6 0x3c11e88250572)) (q (w 0x17cc1018033021e 0x14040e380270be2 0xf441685bb0846 0x3e00f87a7007e) (w 0x7e1f981c70bc1 0x1302007c029001e 0x1cda019c221066a 0x93c416405f8846))) (q (q (w 0xcc01481c700be 0x52401f800f00c6 0x7540a3400f807a 0x141bd82b70606) (w 0x1fbc07b803c8067 0x3fc1cc403f801e 0x1eec2118a4901f2 0x18e2de87ef0a0a)) (q (w 0x19242f889f30751 0xb4405a82df06d6 0xd3401981d103c2 0x18e0e380631136) (w 0x55c28180db0731 0x1eec03080330386 0x18c11387ef0a0a 0xdf41b6826480c7)))) (q (q (q (w 0xb1c00480171142 0xcf444281b1055a 0x2d416f825106d6 0xd3401981d103c2) (w 0x1eec28280631136 0xfc42d81c70fde 0x145200bc00f007a 0xbc28a40338226)) (q (w 0x87406b81a101d6 0x51c168808907c2 0xdec15b830307fa 0xcec042402f800a) (w 0x1fb4204840b07c6 0x78405a830b04a2 0x1fa401781c303a2 0x5c001879f18a6))) (q (q (w 0xf4173800f007a 0xbe03d87e4802f 0x3ea007c00f002e 0x6c42454017815e) (w 0x18e16f82f4807f 0x185406e848718e9 0xb2405683a90642 0x2961d4829080f7)) (q (w 0x6946678143004d 0x5341ce85bb0846 0x128a057c7bb0052 0x85c06ac08103e6) (w 0x6d40d882df1702 0x17541a680990c92 0x2bc3f782c31136 0x2be4b1828f10b6)))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,60480052191273),(1,532505),(2,102265320046633),(3,10738679948),(4,1153058959533990014),(7,125357211844734),(8,1153050712592744550),(9,135805055344684),(11,1153032016197001342),(12,128657491853475),(13,1153043563887837337),(15,110511657263230),(16,56628808704041),(17,463903200232415267),(18,15638241382),(19,3984951623618755100678),(20,1319065),(21,100616656592982),(22,7084238822330750910504),(23,105564391800872),(24,864791196093284397),(25,6678451021395375833153),(26,6752319071829623316532),(27,15301861441),(30,1867876),(31,936861435589394476),(32,69276346867742),(33,77379665075966267167678609),(34,102816082649132),(38,13423403111),(39,1076488965479981159),(40,14362927207),(41,15369789542),(43,3800277001905436303366),(44,1153058958258192486),(46,31435318265738588806365201),(47,57181383237677),(49,140752387956862),(50,572012681973112838),(51,1044941228234227814),(52,1581217),(54,972888031169290373),(55,74054122907307612324757548),(57,31435871735624143573663766),(58,77378816525725682053136487),(60,756688309946753156),(61,5192861424482152359915770394492973),(62,900812294115631236),(63,122601385418777),(64,140752388227217),(65,32947139532957243425308678),(66,454888853145255942),(67,864790644257194028),(68,9731940396),(69,1153052361860161737),(70,2576168110584544539650347950653458),(71,9463439404),(72,13758472236),(73,14647169687227289714694),(74,83571407069208),(75,606655606429074011847774240870),(76,1153051260469190700),(78,869287647552905260),(80,38085074455482147243491334),(81,1004359347591594057),(82,9076870065234717753446),(83,12148048025),(84,193),(85,3244155),(86,16040050790),(87,633883335195045247097212764204),(88,6899884012271907618860),(89,8449514108801690968217),(90,11678236816),(91,1031424931324518553),(93,171520758116787425317332887002969255690246),(94,468396903785332753),(95,311992325771710000764004409350),(97,3837319124235667644433),(98,29140413947910),(99,8560194582591139094669),(100,125906229420180),(102,10994736874783047458850),(103,756693258285949060),(104,477410699975475206),(105,1153027619761332350),(106,140752388227246),(110,1153052362329890918),(112,7969961822626344280190),(113,70126146939164004134969480),(115,974901),(116,105557411668013),(118,28713980702916877089955861),(119,4989925902353725665429275631845393),(120,7969930290830339432599),(121,105565196386349),(130,83566440849432),(131,10268876947),(132,8449433042359063699500),(133,12147925139),(134,10268876933),(135,12147957909),(136,477410700982009860),(137,12147925125),(138,6913024044),(141,59380406329385),(143,8523309111),(144,117660630319190),(145,99517145063468),(146,8707705475438841454636),(147,1153049063325278384),(148,3557138438),(149,19607857403338249288693530945308901380),(150,531454995149791251),(151,100617260548222),(153,9076770979995400216723),(155,549504032302358547),(156,110514207531161),(157,109964048924744),(158,328785315336847385),(160,972895731106373791),(162,128654740119717),(163,6899897532966125944876),(165,36876074749801035976720409),(166,1153027067991359552),(167,11879653420),(168,125905155432492),(170,17181450393),(173,1071982617677865062),(174,7379521881134630494280),(175,905316444572622988),(177,140751985549472),(178,1053962173263970393),(182,14967038078),(183,99516876365868),(186,1153035864554856574),(187,55314591999032214910992485),(188,10671579283),(189,12550660251),(190,100617260548198),(191,12550627475),(192,1153041915560198345),(193,14698373275),(194,140750441898139),(195,70729687520766035332595859),(196,99516876611628),(197,14698373267),(198,9445732883615500714137),(199,102266795630643),(200,10805797005),(202,75566645439072129009442860),(203,1783450743219552262),(204,87971266199692),(205,10738679956),(206,9445795942809598558252),(207,842270447836061740),(208,10738630796),(209,792721505079361672),(211,396364599655669791),(213,125905424130092),(214,9076870068534930620518),(215,567037293599500243083056381993),(216,15906480172),(217,8781555508725532311654),(218,15906725932),(219,3911164636328330674182),(221,9445777919614056407142),(222,56523923592980967822098476),(223,14698373298),(226,35737819275309),(227,2105470),(229,8707908152264472969260),(230,129755862540457),(231,17181450284),(232,1319071),(233,97318121750572),(235,12953329823),(236,1153056757087854718),(237,468410098931572777),(238,584362711161498060632718368812),(239,14027366532),(240,1319057),(241,1062946280089681964),(242,1425569),(243,10805780625),(244,12214247431),(245,12953329809),(246,9076843043636752203878),(248,4685752250338273230854),(250,1062946280492531756),(251,1153032018411593792),(252,463924643527991334),(253,109961363914817),(254,1062946280492335148),(255,4685941401522220113956),(256,3837377676528247447558),(258,1031424932129742981),(259,102815276974124),(260,486445391383273517),(261,8449631200742399492141),(262,6899884015571516547116),(265,12953460780),(266,2105537),(267,14967070846),(270,87971266175020),(273,891805646093008998),(276,1126035162745782367),(279,102816619503718),(281,8449509606301105332326),(282,1153051262348501168),(283,135801834078356),(284,98966247579700),(285,391843407506751513),(286,837761894030172200),(287,8707655929794820931628),(288,125905155678252),(291,7084346957107299483693),(292,117657945423937),(295,140750978547865),(297,102815814148140),(298,131400095686697),(300,12953264254),(301,8449626711988192583849),(302,3726688172997743788036),(304,2251609940123301666887350513639463),(309,11879702572),(310,1153047412648255532),(311,1031423832416788613),(312,11879456812),(314,824258248953348140),(315,1044961020786016300),(318,1099007517064077481),(319,100616656707686),(320,900820541056557159),(321,96218475946086),(322,9003042542797995417702),(323,100617059360870),(325,783718705347706983),(326,8449424030210529992807),(328,9076870068534930358374),(329,1712333),(331,1071965574308085862),(332,292764215369007110),(333,71939720388256304020308070),(334,1076429586952806473),(335,124804368728166),(336,130304007315500),(337,490951190168395849),(338,1044961022799421484),(339,1153052359041409150),(340,70126147164357730204270756),(341,1130515670078832712),(342,1053962173263904920),(346,15906676780),(347,16845856894),(348,16577388670),(349,3342442),(350,14967070879),(351,3219562),(352,16577650814),(353,55530236583961),(354,16846250110),(355,16846119038),(356,16576921702),(357,1126002723462176812),(358,129205167120428),(359,3186794),(360,11879563308),(361,17248559230),(362,1058448728246075524),(363,9076870065234516426854),(365,100067035111527),(366,16040943742),(367,16040452222),(369,792721499642830892),(370,9003042556543233237125),(374,3317866),(375,77380255538428507475165389),(376,131407411134566),(377,14966579326),(378,140753462083710),(379,32039781053926723222142992),(380,59930498072620),(381,106114751643692),(382,1153058960071049342),(383,2361390425161636904966),(384,128654337433645),(385,137451504164908),(386,1153058960070918270),(387,1031423832416747564),(388,99517144924204),(390,140753931845758),(392,1031414485225668652),(393,9261337509270549151846),(394,4501537032622733172755),(395,292766415063416838),(397,1130532163961700479),(398,137451504287891),(399,125907236102188),(401,131403519107230),(402,31435797858550563729358852),(404,1126030763625996414),(405,131402243899518),(408,105563317854232),(412,13423018073),(415,9445804936813304160414),(416,12953452704),(417,1031434277172854828),(418,9445804952204318916652),(419,6530611312989726621721),(421,69825297080375),(422,1712329),(425,842266049990410284),(426,134152566628396),(427,8707894634869057962028),(428,864780199165861952),(429,8228112617279060516928),(430,864790645130305600),(431,12953460894),(436,7084391986505630908480),(437,9445804952206936621100),(439,8744788135111842758700),(440,8560081976654650449964),(443,100065759207478),(446,105565331324982),(451,842272098378350644),(454,572004985391734809),(457,9002826343625387360300),(459,12148048020),(460,3726571088203323850756),(462,9445597744837132230720),(464,17181450416),(466,14027399313),(468,15638012006),(469,6752323575426029756460),(470,106115154387046),(471,1099007517063979172),(473,797228950245154852),(474,1153052359444013182),(475,9445719368420316938392),(478,10201587777),(479,864783494277496885),(482,16443203738),(483,102815075827859),(484,4362559543),(485,69219342069648768820912290),(487,842270998598238252),(488,87971198967852),(489,1126035159725883494),(492,12550750362),(495,5192915902912189920106097669029990),(496,1712273),(498,117660629778457),(501,968382782207369342),(502,1044947276689031270),(503,105565196902452),(505,14564270233),(508,38387748600715076633305108),(510,102816283877502),(524,108312768168068),(526,116009349562500),(527,124805442584708),(533,14564384969),(537,14564384921),(538,454917989398003716),(539,112163609419908),(545,179227241021511),(547,118210990497894),(548,14362935495),(550,16577388646),(557,1153051260469248169),(558,292760916834107398),(568,112710814679172),(573,120407396073604),(574,129203489095812),(575,140752388292816),(585,477400253406953476),(586,36876591398278578089541676),(587,3244077),(588,140752388292768),(589,463922444504809545),(590,477410699841159172),(593,140752388227232),(594,69826370822199),(596,122060287901856),(605,15637749862),(608,3837215527698396643352),(612,302093036734689081968336068629),(620,36876259154195775865536516),(631,158471136067122093701191680006),(639,109962437927015),(641,328785314934104084),(644,9076798001593970139334),(646,1031423831812808851),(648,70123933149690484916396069),(654,531478637602889778),(660,1107986125795221606),(663,61030211026988),(676,12953436321),(686,328791912607907865),(687,17181450409),(707,1062977070777794724),(708,9003074083387744747622),(719,71335183583371458252169318),(720,16040452198),(721,1031442525658071142),(722,8449433037409784758374),(724,25993897523213369436422148),(739,9003074083389892231270),(740,1581225),(742,6308945990),(754,59380406493220),(757,130307900006578),(758,1153043564760137880),(764,3557105699),(772,4501271295502485340164),(774,48383075459097),(776,434195),(781,11678261401),(809,12953501750),(834,100617462030438),(872,819744746271850540),(873,5906014213),(879,62870636635070971071570060),(894,549471593689333786),(904,55528894341161),(912,125906229436460),(916,1107986125795041427),(919,137451504328874),(922,1040449),(926,6752323570481449033864),(939,3252551),(943,89070240825351),(952,4686022498755065725022),(954,118209782366361),(956,9224480025179728445543),(965,334876401246324254943303312956332473655364),(966,756693807639068712),(974,1031433178601300070),(982,4990062090267444351976442084081686),(991,810737003167514676),(998,75566940622974765004636292),(1000,11879653534),(1031,864780198695960640),(1038,824256599484973158),(1045,819744202422255670),(1048,1107988324952621206),(1058,51682885427225),(1113,16577421466),(1114,125909316288644),(1118,1648386740300103743),(1151,900820541996081253),(1157,884795),(1159,1841990940500213764),(1163,3691421716),(1164,9076798003793328914582),(1165,3959857188),(1167,1787947744971767812),(1171,486445391383207977),(1174,3959857172),(1176,55528894382121),(1177,77379443674465396205240374),(1183,549504032302317589),(1195,837758600931737658),(1201,97318120980524),(1209,5839028244),(1211,15369412771),(1221,30240126828564),(1250,486445941139071012),(1257,1062977070777671843),(1261,69822948237334),(1265,69826908110910),(1270,1040492),(1273,59380540940324),(1280,69218087537911223741988928),(1291,3557064729),(1300,328785314464317460),(1304,3837138964855463813125),(1317,69822948237350),(1319,59380540940361),(1326,35737148137504),(1329,752158315597078536),(1332,3691421732),(1337,29139205824520),(1340,6778478637),(1358,1099004218328064201),(1362,531473140380385302),(1364,463918595274367001),(1367,30240126902313),(1372,1107986125593895081),(1386,905319193217540233),(1396,972865490711117847),(1401,468429893160738821),(1406,43828246911458822951649286),(1418,118209782366367),(1419,14362542169),(1420,3557105669),(1423,8449410519962276364451),(1426,3557179417),(1432,3959857177),(1433,1112518865702125732),(1457,73753035317191153793925252),(1461,137451504312474),(1464,35738289020969),(1472,1053962173263904832),(1473,1053962173263806516),(1476,463926291654434857),(1478,56631627423780),(1480,134152700993700),(1486,29140078370836),(1489,609121814252091692985545334792),(1491,810733155279609988),(1493,135252481073302),(1497,572024230804463647),(1500,3062402729309374701572),(1514,134152700993684),(1518,968374536876777616),(1526,486445941138989091),(1535,135252212621478),(1537,531457195313979417),(1542,125906363785260),(1548,1053962173263970376),(1549,328785314866995220),(1564,117655663738887),(1565,4686022466316049661978),(1568,31435318265738591692202009),(1569,102266796204086),(1591,531476438982516806),(1594,1067481769849749549),(1597,549504032302391315),(1606,1098978926540390548),(1608,486445941139087396),(1621,3557064709),(1622,876589),(1630,13423386765),(1658,876645),(1671,864791745782644800),(1692,135252481073318),(1693,1112518865903722660),(1711,463901001746030614),(1718,56631627194409),(1734,59380406493204),(1735,1941631),(1742,3837377679275214446597),(1743,38387195193896963911598121),(1744,1053962173935091798),(1751,56631627194404),(1760,118209782390937),(1777,135252212621462),(1785,9999671349),(1792,396339309344661509),(1798,328789163828871193),(1813,56631157776457),(1833,57177826205703),(1837,3691421721),(1850,105785363075771796050657302),(1862,12147916837),(1864,531481937547378695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480832 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x134206bc37b028d 0x21c18440db81f2 0x3c01e80af01bf 0x3ae0568344815f) (w 0x88a057c1c7015d 0x1a3401640f784fe 0x97c096402d8d16 0x12ec2a884350f16)) (q (w 0x36345278573046e 0x8ac116885b021e 0x108c28085e5041e 0xa3c01687bb0b76) (w 0x2bc0a6803d0bee 0xa5a016c871001e 0x16ec05f829d04fe 0xf43dd889b0892))) (q (q (w 0x7dc07dc4f709a6 0x3c0e3802d0056 0xb0415b8304805b 0x5c19f40fd82da) (w 0x4b61a680ad01ff 0x36342b9822d04b9 0x108c2dd85f70bca 0xd3423f41438f76)) (q (w 0x5b40a6c42b028f 0x784195833e82c3 0xd3403f85ed03a2 0x50c44d81611142) (w 0x2bc01687ef10e2 0x1fe0e3803d001e 0x5860e882f30bd9 0xb7c056807518e9)))) (q (q (q (w 0x1f4419f845b05ba 0x228407d834d02c2 0x1fc01680af001e 0x50c0a6889a80eb) (w 0x2bc01e807502da 0x2ae2016c02d0fde 0x71c01640758572 0x2241d286de805b)) (q (w 0xff41e781d3016a 0x48c053407f8052 0x1b0c04980aa814f 0x29a2049c6111922) (w 0x2be43d80838106 0x13dc05f808310e9 0x17c404c80eb015e 0x7a43088cf50126))) (q (q (w 0x22403881a28107 0x2d2038c14f0052 0x66204cc3fd079e 0x43404780b502f6) (w 0x264338838703b2 0x20c42b83c910b2 0x1c605380710052 0x93c15580591831)) (q (w 0x16ec07581b50362 0x16601480710b5e 0xc32038c029003d 0x2fc0ae408385e6) (w 0x13dc04985f101d6 0x23fc11140938056 0x1c422480930b5e 0x1a2c05380351872))))) (q (q (q (q (w 0x16602c802b09ee 0x29a43088cf5036d 0x7ec2f8802680e3 0x784044815f03c6) (w 0xc5c0a787ed01ae 0x1c43f48123051e 0x9e001879f0fd6 0x33d4068821b0925)) (q (w 0x1e7c3f486110da6 0x182c0bb40718006 0x17541a683b90c92 0xeac13a80bf03f6) (w 0x13dc0a7807106f2 0x92401382b90d16 0x71c00180590f3e 0x5b40148498804f))) (q (q (w 0xb401381c70866 0x1fb202cc03d001e 0x1fac18b81c701fa 0x24e001879f051e) (w 0x29e27981470671 0x1d405a83e101a9 0x29c0388379162a 0x5b402c8093038e)) (q (w 0xb4007803d004e 0xcfc02880ac804f 0x5e1a680170272 0x3fa02cc7c30251) (w 0x17940568059069a 0x17dc018822b0412 0x16ec02f4071838e 0x17346d7844280bf)))) (q (q (q (w 0xe5c0508757041e 0x43c0e28cf5092e 0xc45f88750f86 0x71c038801700be) (w 0x1dc0e3807a802f 0x82402c827f07e6 0x3c00b805f0bee 0x3da02cc03d005a)) (q (w 0x71c127844902ba 0xd41bc80750c36 0xf400b805f00b2 0x4b200bc02d001e) (w 0x29e44444059838e 0x17c0e380fd028e 0x5c219816d007a 0x8640664017804e))) (q (q (w 0x110c05c8daf05d2 0x1d1c2e6845d010a 0xbb43ab80a1034e 0x71424b8cf50532) (w 0x17c2fb879f0fd6 0x9fc1dc40718006 0x58405a407b8572 0x71c03d80510086)) (q (w 0x2c5c038837900ea 0x17c0fd87e90492 0x9c001800f020a 0x3e0168017007a) (w 0x5b421581c7028d 0x5c02f81fb001e 0x3e016803d004e 0xbf200bc3170fd9)))))) (q (q (q (q (q (w 0x9e16482c505e2 0xb4c20982550769 0x1f92016c00f00d2 0x3c169802d02aa) (w 0x3c16981ce805b 0x17e12c800e8087 0x2b2038c7110fc9 0xd7c17982f51ada)) (q (w 0xa1a03ac2d3082a 0x2ffc03a85491ada 0x1fac15c80710fd2 0x3c01e805f0fca) (w 0x22fa016c043005a 0xb5c12f813d0476 0x6cc17e84490ce6 0x95449389c50592))) (q (q (w 0x8842de85f705a6 0xb5c12f813c80bf 0xbf422488750ce6 0x249c16480ad0366) (w 0xbcc0b6835f00be 0x3c11085f705a6 0x249c056405f807a 0xb4c02f807185ea)) (q (w 0x17e01e800f0bee 0x191c63a851302c5 0xa1c2a480b507c2 0xea4339844905ae) (w 0x9c03380ad07a6 0xbcc0b6835f124e 0x3c2fb814905a6 0x10c02f82b9007a)))) (q (q (q (w 0x3c1698071005a 0x9e01e80430bee 0x146c0b688451065 0x16b42d7806680bf) (w 0x104c31c84a280cf 0x17c17a82df0a92 0x324202fc00f05a6 0x19e179835f00ce)) (q (w 0x19c17a89f30159 0x209406988230456 0x10c2fb802700be 0xb400782d3007a) (w 0x3c169855e804f 0x2e9c0d0400f804e 0x4dc0954027843a 0xb62a982691712))) (q (q (w 0x4f2021c1e70131 0x2c202fc0611746 0x42c01940438086 0x19e0878bd48067) (w 0x23c04c83811055 0x1c610381e30112 0xc203ac11902f9 0x44c23e4035806a)) (q (w 0x6441ec407b8216 0x66c04781bc810b 0x5ec1af40938342 0x17dc4f6800e8143) (w 0x19a404b40a7807a 0xa0c3d640978746 0x12dc14f880f0b42 0x4d40988ad509ee))))) (q (q (q (q (w 0x378c0b888a10232 0x43c014806d0eea 0x1b6226837907e6 0x2be4388dc11141) (w 0xda2027c327009d 0x2c60d0819b011e 0x278a05cc6d11055 0x2fe34383f70c1e)) (q (w 0x232066c66b0781 0x276c1a584a5023a 0xd02046c38d1806 0x34605380690426) (w 0x20a2046c6870119 0xdc06880a701be 0xd6405840d3801e 0xdf4288898a81ab))) (q (q (w 0x33416540d790b6 0x46406b838104f6 0x1754539815300aa 0xb0c032889b110a) (w 0x79419885050202 0x258c17181c30052 0x20a43dd80a7007a 0x34c01b80d110b6)) (q (w 0x44c1cf4055801e 0x1ac404640cd82de 0x3441988037110a 0x3e428140d3801e) (w 0xea40e540d78732 0xfe417b40df869a 0x1a1c13184c9017a 0x1ac4282803d0b7a)))) (q (q (q (w 0xc942b88493001e 0x17cc06f855318f6 0x221435880a70be2 0x35c44d81e50616) (w 0x14143438d9d0386 0x1543dd83310b7a 0x3440078037007a 0x15447468574817b)) (q (w 0xa1c2d080a481bf 0x16c0cb40a5889a 0x133c48f83f902b2 0x2942a9857318f6) (w 0x226c05e8bed01be 0x70c0f2830b01ae 0x216c04386b11b3a 0x221405387bb00ca))) (q (q (w 0x16f419885050d0e 0x34c438803d00aa 0x14068800f006e 0x2140fe405b80aa) (w 0x79402d826b008a 0x2dac42d4065814e 0xab408d81830d7a 0x1942f881b1036a)) (q (w 0x15401e805b014e 0x196068800f006e 0x367410080db0649 0x2c2042c5bd0a0a) (w 0xecc106408786ba 0x21c1bd8189024a 0x15c450b885b017b 0x19402d80a70be2))))))) (q (q (q (q (q (q (w 0x1eec19885bd010a 0x3c02a803701a2 0x24401f40d3807a 0xc0c35e86bb055a) (w 0x34c08d885b010e 0x1084211889b069a 0xcc402d8065010a 0x1eec01e8055014e)) (q (w 0xfe007803701a2 0x15bc2b88c7b0649 0x98461d405b844e 0x29c0078a4b094a) (w 0x1f439e880e80cb 0x21c41cb806d0312 0x1aa4147803700ca 0xf42f9800f00aa))) (q (q (w 0x684044808f01a2 0x43c053819b02e6 0x5aa032c03f0052 0x226c1f9834d01e2) (w 0xa40cd8065171a 0x22140ff803f021e 0x16f400780d1006e 0x16f402d803d00aa)) (q (w 0x1aa434380550f76 0xdc442885b007a 0x134202dc0d1001e 0x15c41008325062a) (w 0x2f42de82270ade 0x15401487bb0b7a 0xf42f886a90d0e 0x216c02d803f014e)))) (q (q (q (w 0x196068800f006e 0xf0c05380970725 0x154c579802c80db 0x226c45080af00da) (w 0x16c032850109ee 0x16f4147885b021e 0xfc0a480370f76 0x3c34380550d52)) (q (w 0x24c2016c0d1007a 0xb41128cab0222 0xdc06887bb0be6 0x27b4007803d00aa) (w 0x67c17d400f801e 0x7ac29480b4805b 0x3a01bc44d03ae 0x174c007403d8ad6))) (q (q (w 0x156216800e807f 0x3a02dc681001d 0x17440074065849a 0x21615a800e80db) (w 0x3a043c2a5001d 0x159400740898ac6 0x25e2c3800e811f 0x3a053c585001d)) (q (w 0x180400740af8afe 0x346218800e817b 0x3a069c5cf001d 0x95c00740d78486) (w 0x37e2c1800e81b7 0x3a075c5fb001d 0x9dc00740f19666 0x3e6606800e81ef))))) (q (q (q (q (w 0x3a07dc03d05f1 0x25dc00740ff953a 0x46e69d800e8223 0x3a08ecb63001d) (w 0x280400741238622 0x4ae4e9800e824b 0x3a096c2a9001d 0x22c0074137863e)) (q (w 0x4f6136800e8117 0x3a0a1c03d0929 0xd0c00741478416 0x54e58f800e829b) (w 0x3a012c025001d 0x171c00741558b46 0x14e029800e82b3 0x3a0afc589001d))) (q (q (w 0x81400741618f3a 0x5be137800e82c7 0x3a0b8c2e5001d 0x143400741778b4a) (w 0x60e13e800e82fb 0x14ba008c011001d 0x56c007403d807a 0x626146800e82b7)) (q (w 0x3a0c8c2ef001d 0x2dc00740b38166 0x64e1b7800e816f 0x3a0cbc285001d) (w 0x96c007419b8482 0x68e11a800e833f 0x3a009c013001d 0x1c8400741a586ae)))) (q (q (q (w 0x6c6183800e834f 0x3a0d5c1ab001d 0x424007415182a2 0x38e071800e8213) (w 0x3a093c127001d 0xebc00740c98192 0x6d6119800e8367 0x3a0d7c1af001d)) (q (w 0x22d400741b78796 0x6e62e08c40801f 0x78a0afc1ab02bd 0x4a20dec0f7197a) (w 0x22c1f641cb83d2 0x73e1d480ad05a6 0x31ba0bcc1790381 0x2b40d6843d0452))) (q (q (w 0x39e07382c900a6 0xaca0d6cd8f0399 0xd3409c814f0b3e 0x2540d5808500ee) (w 0x12ec42d80310006 0x1bc042815e812b 0xdf43dd8365018a 0xd4c06a406f877a)) (q (w 0x1cd4037802901e6 0x3cc0f8406f812a 0x1eec037888507ea 0x6b404a873510e2) (w 0x2c943cf80c480df 0x35603781ce812b 0x1fc3348171070d 0xc3f483c910b2)))))) (q (q (q (q (q (w 0x14c42d803110ae 0x111c0db850880ff 0x57e164805302da 0x12ec72d80e70ff1) (w 0x2c5c03f837d056e 0xd9404a820702be 0x25602c807f06fa 0x2c943f7879f002d)) (q (w 0x1640c7837d051e 0x1bc06a807f012a 0x32f415081a4802f 0xb8c0e9817b000e) (w 0x1eec1b280c480b3 0xc439a806f90e2 0x1fe00b85c9029a 0xf7a04ac23910b5))) (q (q (w 0xb2402980ad038e 0x71c0c88312818b 0x3143318053015a 0x12ec00b807f018b) (w 0x1fe01682e2802f 0x2a41f78735077d 0x1072073c01701ab 0x53633a84bf0606)) (q (w 0x40e212810312e5 0x70c014855d0661 0x940e780c482bf 0x71c04280dc82e3) (w 0x9406240dd815a 0xf4408387be82f7 0xf2442c82070126 0x216c01880950052)))) (q (q (q (w 0x24e073885702e2 0x5ea083c0e702e1 0x7c08240dd81ba 0xa40bd83bf0006) (w 0x3741df8003020a 0x5c0738093020e 0x24e04281bc802f 0xd3404580110535)) (q (w 0x2b401281c7018a 0x1cd4438408b80a6 0xe840a283d8815b 0x8541a68011030a) (w 0x31608583c68023 0xd7206ec7351051 0xef4073c3970222 0x1cd408f8884820f))) (q (q (w 0x43c02d839f06f6 0x41e00b80a9020e 0xd74407837f0735 0x203a0a2c05b077a) (w 0x22140b8c735018a 0x5140148735023e 0x2a408380d701b6 0x194c0564017802e)) (q (w 0x42c0d84017802e 0xcc07340ad86fe 0x16c0d38355072e 0x39e019835c81b7) (w 0x6fa00bc0170115 0x54404b41078702 0xb545c1414581a2 0x154068872f02fe))))) (q (q (q (q (w 0x56404b8663078a 0x4600881070752 0x442f580bd1705 0x39d2008c1070702) (w 0x11c025809f0efe 0x17d409482bf0ee2 0x12e354868713da 0x13cc10a834d0375)) (q (w 0xef4008807f0096 0x208a008c3a900d2 0xeb4008809f800a 0x2cc441340d180d2) (w 0x3440acc0050fca 0x1a400b83ad0022 0xec0bf81168023 0xb40d0800703c6))) (q (q (w 0x64c1668b830122 0xbfa003c10700d2 0x182c02e86cd0632 0x14c0f68291087a) (w 0x55c0128bb304be 0x52c12f881d0232 0x1aa42e08061000e 0x1ebc3f4882310be)) (q (w 0xe041de8687089a 0x1fa003c22f0672 0x1c03483bd0096 0x2ecc17f40078672) (w 0x1a1c706805f0182 0x1a41d6809e805b 0x12c04e403b800e 0x1c01d833902b2)))) (q (q (q (w 0x1e00b80690022 0x10f41f280751549 0x141413f816102aa 0x1a1c49688850702) (w 0xef442d83310202 0x6bc4144011802e 0xac2008c3bd0022 0x1640d581d10646)) (q (w 0xee13f815b0976 0x4641968a631061 0x1840af8a2905c6 0x226c01d88290b82) (w 0x4a449688850022 0x216c19887bb0202 0xef400b844d000e 0x1dc0bb40078116))) (q (q (w 0x5c00380d5036a 0x461c08042800f 0xf62003c0070115 0x34e420683010142) (w 0x1ec23d87cd0636 0xe6c088810b0226 0x16c22680f9006e 0x4ac0b8403786f2)) (q (w 0xea44f685f1000a 0x2940f2805b032e 0xdc34280dd00a6 0x37c107802c8077) (w 0x6e44f184210632 0x7b4148843d0c16 0x94043814b04be 0xde402d844d00a6)))))))) (q (q (q (q (q (q (q (w 0x4ec2e086a90d0e 0x141434280dd0076 0xef401b83310f76 0x16c0338007002e) (w 0x1e0458017000e 0x3fa00bc32f09dd 0x1062012c6730cc6 0x34c0958097028a)) (q (w 0x107a01bc1a7010a 0x16c33d808f019a 0x1e9c094403b815a 0x14e02a848a8097) (w 0x1560d5806d0125 0x166047819b015d 0x11c02480730f85 0x28c17a4047800e))) (q (q (w 0x12600381f90cb2 0xaac60c80890329 0x224162819480bb 0x2d402e80491b42) (w 0x2141b583e10526 0xbd410b816d05e6 0x1c13480010c16 0x10cc1f5818c80bb)) (q (w 0x46c339830480bf 0x396c1be4061815e 0x1a60548331012a 0xb8c0fa804503c9) (w 0x11604281ab029e 0x164407813f1755 0x1a9404280d3028a 0x99c1a340598152)))) (q (q (q (w 0x306c0af82ff05c6 0x1eec09481010a06 0xb8a039c0a9000e 0x198c16882cb03ca) (w 0x10ac02c814d0282 0x1cc09d80d3028a 0xe0404286a501de 0x11401785b700d2)) (q (w 0x404282892d110a 0x25419887bb0252 0x16600380a9077a 0x1e406780c7004d) (w 0xd34069814508c6 0x30c0394027810a 0x9c09d8503087e 0x48402889730842))) (q (q (w 0x11401785b700b2 0x404094892d110a 0xef428280950f76 0x9e05480070662) (w 0x6fa022c03b010d 0x21c4046888506f6 0x2a4032805b1722 0xdec073839e80b3)) (q (w 0x47c05e88850256 0x2e4402c8871055a 0x1941de86a90662 0x9c036805b0306) (w 0x2a406d40598152 0x940a383da80d3 0x1aec1eb402581fe 0x62c0bf80251702))))) (q (q (q (q (w 0x96054837900b6 0x32b424981c31c01 0x22140118073800a 0x141409280d9004a) (w 0x1a402b837d06f2 0x16401787bb0662 0x2a40038027077a 0x39c6c7812a8047)) (q (w 0x2a401380d30046 0x5fc459802c8047 0x1cc05483790f76 0xe5c092820f01b2) (w 0x1eec02b837d06f2 0x52c13182670a0a 0x1a42db80230276 0xef419886a9004e))) (q (q (w 0x1c0548059005e 0x197c07285a8804b 0x30c5dc843f0b1e 0x28a400b82ff1462) (w 0x9407a85031836 0x4ec0a5826704c6 0x1aa4282868f0046 0x9c03480570b6e)) (q (w 0x16401787bb0662 0x5e0548007077a 0x114210860d10b5 0x1fbc282806d026e) (w 0xbcc16840238152 0x34c1a681a3033a 0x17b2012c1c7010a 0x140c1ad81c301fa)))) (q (q (q (w 0x24b444280250276 0x1a40e3885b0202 0x5c3f780231052 0x5d2011c0a9000e) (w 0x71c1a487d103ca 0x6040f285ec804f 0x3ac15682df042e 0x9c32581270c92)) (q (w 0x2a400b81c7069a 0x245c5988932804f 0x404013813b06b6 0x5c0e387ef10b6) (w 0x182016c0070152 0xbe032805b002e 0xb7c31681e5076d 0x482022c017038e))) (q (q (w 0xca400488711552 0x2f415682c7008a 0x9c09d835b005e 0x1b4016805b0306) (w 0x1c00b81c70fde 0x85c040402d8152 0xbc0298b80805f 0xb7416f82470196)) (q (w 0x34c0e381a30c82 0x792017c0a9069a 0x85c19484a305be 0x2f407582ad058e) (w 0x5c0e3834d005e 0xb14194402f8152 0x2464156404585ba 0x17b41f0829317ba)))))) (q (q (q (q (q (w 0x18c0f280450946 0xbc09d804d06b6 0x20a402b88710572 0x1fbc01187bb005a) (w 0x1c0548017038e 0x19402d8b908047 0xae415b8778805b 0x5c012402f800e)) (q (w 0x1560a7805480a7 0x1fb4000802f06ed 0x1aac36184d9007a 0x1543f285f9093a) (w 0x5c02983390da6 0xc04a81050f3e 0xbe05480070046 0x9a029c0a901b6))) (q (q (w 0x23c0194027807e 0x1fb41bd839f025a 0x9c016837d0792 0x8c001805b00da) (w 0x9e054802f00ca 0x1002002c3c30009 0x72445e809b0002 0x1d741678727002e)) (q (w 0x6a465682ed0f2e 0x29740e1800516e2 0xc01387e500a6 0x524001c0070046) (w 0x216c01a8822800b 0x209200bc0a90006 0x16dc0ed4023847a 0x10fc0a14027800e)))) (q (q (q (w 0x122016c00710f6 0xbe003826904aa 0x413481c50175 0x16dc20381a91ca6) (w 0xaca000c007066a 0x6ac035803903ba 0x13a019c003000e 0x32f421b823f08ea)) (q (w 0x13942544039800e 0x38c028861b02d2 0xe403b83f30272 0x77c09e8645038e) (w 0x53c09b80330832 0xc042806d0356 0xd946cf4033800e 0x20a4438889b1142))) (q (q (w 0x1c21983f310b6 0x2c201cc0030152 0x21c401088850052 0x1c00180a91052) (w 0x1260198735007f 0x29c12a866305f9 0x1e3420c882b01e2 0x512027c1c7001e)) (q (w 0x21c2029c08501a6 0x2a40e3882900ba 0xc01483d080ab 0x219415b800880af) (w 0x217c1e4802f10b2 0x172004c255038e 0x15c027402f838e 0x12601980850092))))) (q (q (q (q (w 0x5444158a690f7d 0x2ba2024c049041e 0x21c401c8d5f0052 0x1c001885b1052) (w 0x190201cc7350152 0x954027c34d01a6 0x214414887100aa 0x209a02ac0a9038e)) (q (w 0x20943d38317040e 0x13c017405580aa 0xbe0e3808504aa 0xd9c356893f1259) (w 0xbc42b81150172 0x124006803900aa 0x3600386890066 0x4dc05b83710831))) (q (q (w 0xce001806d029e 0x8340b986fd1109 0x4d412f851b0382 0xb442ca86cb0bbe) (w 0xb8c08a803d01f6 0x66c34486a913da 0xe600380030152 0x38ac21f80ed1549)) (q (w 0x221402f892d1142 0x13444d804306b6 0xe40e3839d049e 0x343c0f781090c36) (w 0x20a42db8057101e 0xcc1d1868910b6 0x2a40038005001a 0x2ac30440498006)))) (q (q (q (w 0x17e4038891f12ae 0x20c0b282d10da6 0x21407b80a701a6 0x1d7c23d800f0746) (w 0x1e3420c847d08e2 0x13e30881c70066 0xe3c4ab83630085 0x1cd4027820f1236)) (q (w 0xc024800d0f7e 0x1c413880988087 0x13e1d180850702 0x156001843301c1) (w 0x216402bc6ad0285 0x20c402cc0070d12 0x146c08c80630516 0x2194715843f154a))) (q (q (w 0xa04344885f0a02 0x13402a82b9038e 0x209a02ec003000e 0x20cc21f801100ae) (w 0x1541408689105a 0x460018007009a 0x222425b83670a39 0x15e0038689117e)) (q (w 0x1b0c26c82a3111d 0x243c48f82bb0156 0x13c74880570bf2 0xa043448611022a) (w 0x4402bc003000e 0x13439a805500ba 0x10c00e815100a6 0x1c024800d0066))))))) (q (q (q (q (q (q (w 0x97c08a8594803b 0x94c15381530c16 0x10e00383830336 0x2194012843f10bd) (w 0x10c02c843d00aa 0x71c34488230b6e 0x15a021c0070e6a 0x4402a80579632)) (q (w 0x1cd40218025009a 0xcc024801d0336 0x142006c007001a 0xfcc09c847f02da) (w 0xc00381c7069a 0x763af81288023 0xc2013c0270095 0x2a400680318396))) (q (q (w 0x12e05480e88093 0x14605480f30019 0x4640b3806b0039 0x146c0318aa50c36) (w 0x13dc0ae849b087e 0xac05b8011096e 0x1cd40e38689006a 0x7605480070006)) (q (w 0x219200fc01f0005 0x13442f80551c56 0x32b40d48041003e 0xcd420581c316e2) (w 0x5e0038735002e 0x124028801d004e 0xb6c0fa400d801a 0x2140d5814f0562)))) (q (q (q (w 0x37cc006401d800e 0x7e054885b10e2 0x2a44388df310b5 0x3405b8358806b) (w 0x1060548003003e 0x2a4014803906b1 0xe54107804f0006 0x3d449688850702)) (q (w 0x2e7400385b70152 0x216c00f80411052 0x7e054800d01ea 0xba00ec06d0039) (w 0x7c42b88230e6a 0x43405c401d803a 0x3d448b839106ce 0xc4006801d0006))) (q (q (w 0x1cd402e401d8152 0x7c02187bf00a6 0x209a01cc01d0066 0xe54107804f00ae) (w 0x1cd4019839106ce 0x1cd4012804d00aa 0x7c00680f50072 0x4a2006c007003a)) (q (w 0x4427b8281008e 0x9c00180070056 0x7400680170e6a 0x4c1dd400d803e) (w 0x53c01482e28023 0x61c05a40138006 0x4a00bc3e10526 0x4e054885b00de))))) (q (q (q (q (w 0x4c41c2804b0021 0xc42d800d0026 0xd401f40118152 0x2abc008800d002a) (w 0x44414885b10e2 0x146c0bc40118152 0xf417186cb05a2 0x1a2435489ed0052)) (q (w 0x128a009c0070006 0xd640228063002e 0x9444d835b0052 0x4c400a8013038e) (w 0x1c0548003070a 0x3442d80110096 0x77c09e40118152 0x244114013826e))) (q (q (w 0xadc18e400990ae 0x56412823d0712 0xc21982c10265 0x17e4355849c802f) (w 0x21d443d802d0206 0x13fc3448015005e 0x71c009800903d2 0x9402680170016)) (q (w 0x1c00680110e6a 0x4ba004c0a90062 0x2409883850e6a 0x26001800d0022) (w 0x1a005c0a91135 0x2a4438400d8b6e 0x4e05488288023 0x228200ac0a91109)))) (q (q (q (w 0x5ac00140178152 0x7e05487ba803b 0x1a012c1310005 0x13fc00340278d12) (w 0xb6054880e8057 0x1a017c0a90249 0x370400140319c56 0xd639480028067)) (q (w 0xa01cc1630005 0xfcc001403d82de 0x1060be8002807f 0x10e0018189000d) (w 0xa022c0b30005 0x84003401b8036 0x11e39e80028043 0xa014c0290005))) (q (q (w 0x142604049821e 0x12e1278002800b 0x1a026c3d10005 0x19c0014007817e) (w 0x48c0e8804c8007 0xdc0538cbd0832 0xec05680c9010a 0x240d3804900b6)) (q (w 0x6415e801a806f 0x18f420c83490fa2 0x2bc06f8045033e 0x6cc021800f023a) (w 0x16c020806500da 0x314017400f8012 0xa4004804906f6 0x6401080148033)))))) (q (q (q (w 0x1c57e80308037 0xfc005807d195a 0xd4023801d0572 0x35c00b802d004a) (w 0x4401c8c8d0066 0xa400c80150036 0xdc02d801f0026 0x1e0048049001e)) (q (w 0x2e014804b0055 0xdec01e80c50f19 0xa400480490192 0x4e19a80048023) (w 0x1cd40e3800b0022 0x83c003800f006e 0xdec024805b073e 0x3c011400b8012))) (q (q (w 0x29c65e8198801f 0xf342a8804b02e6 0x17c41708c7b06ea 0x21bc621890b0926) (w 0x84410f8cad0002 0xcd452e80051ca6 0x16c013800f001a 0x71c01480090092)) (q (w 0x1c01b800b0e6a 0x3c00680128003 0x2c0038001041e 0x2402d8003006e) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h30 h33 h42 h46 h56 h58 h60 h62 h64 h92 h94 h95 h106 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u46 (R u42 Z2335 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2341 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2346 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2348 42) 46) 62)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480832 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3959,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z833 u145 145),Z1579,(R u120 Z2791 120)⟩,⟨⟨(R (R (R Z269 u5 5) u14 14) u38 38),Z4045,(R (R (R Z269 u5 5) u14 14) u38 38),(R (R (R Z269 u5 5) u14 14) u38 38)⟩,Z954,(R u101 (R Z1904 u69 69) 101),(R u121 Z2981 121)⟩,⟨(R u42 Z456 42),(R Z1124 u94 94),(R u60 (R u42 Z2237 42) 60),Z3352⟩,⟨Z632,(R u121 Z1274 121),Z2590,Z3753⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3980,(R u1 Z38 1),(R u1 Z38 1)⟩,Z877,Z1712,Z2843⟩,⟨⟨(R u7 Z315 7),Z4071,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z994 u28 28) u148 148),(R (R (R Z2035 u38 38) u48 48) u56 56),(R u121 Z3039 121)⟩,⟨Z499,(R u71 Z1161 71),(R (R Z2406 u45 45) u48 48),Z3445⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z1340 u92 92) u94 94),Z2641,Z3896⟩⟩,⟨⟨⟨Z87,Z4001,Z87,Z87⟩,Z897,(R Z1787 u33 33),(R u120 Z2906 120)⟩,⟨⟨(R u7 Z342 7),(R Z4107 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1046 u5 5),(R u121 Z2109 121),(R u62 (R u46 Z3166 46) 62)⟩,⟨Z538,Z1209,Z2478,Z3517⟩,⟨(R Z754 u95 95),(R Z1393 u95 95),(R u60 Z2667 60),Z3914⟩⟩,⟨⟨⟨Z161,Z4023,Z161,Z161⟩,Z919,Z1866,(R u121 Z2930 121)⟩,⟨⟨(R u1 Z396 1),Z4142,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1083,(R Z2194 u171 171),(R Z3263 u95 95)⟩,⟨Z577,Z1229,(R u121 Z2516 121),Z3632⟩,⟨Z799,Z1555,(R u37 Z2712 37),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3963 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z849 65),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2804 u126 126)⟩,⟨⟨Z287,Z4053,Z287,Z287⟩,Z964,(R u101 Z1938 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z469,(R Z1128 u94 94),Z2254,Z3384⟩,⟨Z641,(R u121 Z1280 121),Z2594,Z3773⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3984,(R u1 Z44 1),(R u1 Z44 1)⟩,Z881,(R u42 Z1732 42),(R u120 Z2886 120)⟩,⟨⟨(R u71 Z321 71),Z4078,(R u71 Z321 71),(R u71 Z321 71)⟩,Z999,(R u120 Z2051 120),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z514,(R u71 Z1174 71),Z2414,Z3470⟩,⟨(R u7 Z713 7),Z1358,Z2645,Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4006,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z903,Z1813,(R u120 Z2910 120)⟩,⟨⟨(R u71 Z362 71),Z4116,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1051,(R u42 Z2126 42),Z3231⟩,⟨Z546,(R u120 Z1215 120),(R Z2484 u110 110),Z3525⟩,⟨(R (R Z780 u14 14) u48 48),(R (R Z1470 u30 30) u157 157),(R u120 Z2679 120),Z3918⟩⟩,⟨⟨⟨Z180,Z4028,Z180,Z180⟩,Z926,Z1870,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z415 65),(R Z4152 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1100 u30 30) u150 150),Z2218,(R u120 Z3310 120)⟩,⟨Z594,(R u57 Z1244 57),(R u121 Z2529 121),Z3645⟩,⟨Z803,Z1559,(R u101 Z2734 101),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3968 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,Z865,(R (R (R Z1655 u92 92) u94 94) u95 95),(R Z2829 u56 56)⟩,⟨⟨Z293,(R Z4058 u48 48),Z293,Z293⟩,Z971,(R u37 (R u7 Z1971 7) 37),(R u57 Z3011 57)⟩,⟨Z480,(R u7 Z1137 7),(R (R Z2270 u106 106) u124 124),Z3390⟩,⟨Z680,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2613,Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3989,(R u65 Z64 65),(R u65 Z64 65)⟩,Z885,Z1754,(R u120 Z2890 120)⟩,⟨⟨(R u71 Z331 71),Z4088,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1018 u92 92),(R u120 Z2056 120),(R u57 Z3118 57)⟩,⟨Z522,Z1184,Z2421,Z3488⟩,⟨(R u7 Z722 7),(R (R Z1365 u28 28) u155 155),Z2650,Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4011,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z907,Z1822,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z366 71),Z4120,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1058,(R (R (R u42 Z2141 42) u58 58) u170 170),(R (R Z3235 u64 64) u191 191)⟩,⟨Z557,(R u120 Z1221 120),Z2488,Z3550⟩,⟨Z788,Z1493,(R u120 Z2686 120),Z3924⟩⟩,⟨⟨⟨Z184,Z4035,Z184,Z184⟩,Z940,(R u101 Z1890 101),(R u121 Z2938 121)⟩,⟨(R u65 Z424 65),Z1105,Z2222,Z3320⟩,⟨(R Z598 u92 92),(R u57 Z1251 57),Z2560,Z3663⟩,⟨(R u1 Z814 1),Z1564,Z2753,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3973 u14 14) u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,Z871,(R u101 (R u65 Z1692 65) 101),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z304 7),Z4066,(R u7 Z304 7),(R u7 Z304 7)⟩,Z983,(R u101 (R u71 Z1997 71) 101),(R u57 Z3015 57)⟩,⟨Z493,(R u7 Z1146 7),(R Z2325 u110 110),Z3427⟩,⟨(R Z700 u110 110),(R (R Z1336 u92 92) u94 94),(R Z2619 u179 179),Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3994,(R u65 Z68 65),(R u65 Z68 65)⟩,Z891,(R Z1762 u106 106),(R u120 Z2895 120)⟩,⟨⟨(R u7 Z336 7),Z4102,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1022 u92 92),(R u57 (R u42 Z2074 42) 57),(R u121 Z3144 121)⟩,⟨Z529,Z1196,Z2432,Z3500⟩,⟨(R u71 Z736 71),(R (R Z1389 u92 92) u95 95),Z2657,Z3908⟩⟩,⟨⟨⟨Z157,Z4018,Z157,Z157⟩,Z913,(R Z1843 u164 164),(R u57 Z2926 57)⟩,⟨⟨Z387,Z4130,Z387,Z387⟩,(R Z1074 u69 69),Z2185,(R Z3259 u95 95)⟩,⟨(R (R Z572 u28 28) u140 140),Z1225,(R u57 Z2499 57),Z3608⟩,⟨Z795,(R (R Z1497 u94 94) u95 95),Z2700,Z3928⟩⟩,⟨⟨⟨Z188,Z4040,Z188,Z188⟩,Z947,(R u101 Z1896 101),(R u121 Z2942 121)⟩,⟨(R u42 Z444 42),Z1112,(R u42 Z2227 42),Z3325⟩,⟨Z626,(R u121 Z1265 121),(R (R Z2567 u58 58) u178 178),Z3689⟩,⟨(R u1 Z823 1),Z1569,(R (R Z2776 u38 38) u56 56),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3960 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z840 65),Z1606,(R u120 Z2792 120)⟩,⟨⟨Z284,Z4049,Z284,Z284⟩,Z956,(R u101 Z1932 101),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨(R u42 Z460 42),Z1125,(R u42 Z2238 42),Z3372⟩,⟨Z635,(R u121 Z1276 121),Z2591,Z3754⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3981,(R u1 Z39 1),(R u1 Z39 1)⟩,Z878,(R u42 Z1726 42),Z2847⟩,⟨⟨(R u7 Z316 7),(R Z4072 u48 48),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z995 u28 28) u148 148),Z2048,(R u121 Z3040 121)⟩,⟨Z503,(R u71 Z1165 71),Z2409,Z3446⟩,⟨Z705,Z1341,Z2642,(R Z3897 u14 14)⟩⟩,⟨⟨⟨Z88,Z4002,Z88,Z88⟩,Z899,(R Z1788 u33 33),(R u120 Z2907 120)⟩,⟨⟨(R u7 Z343 7),Z4108,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1047 u5 5),(R Z2112 u106 106),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z540,Z1210,Z2480,Z3519⟩,⟨Z758,Z1447,(R u120 Z2674 120),Z3915⟩⟩,⟨⟨⟨Z162,Z4024,Z162,Z162⟩,Z921,Z1867,(R u121 Z2931 121)⟩,⟨⟨(R u1 Z398 1),Z4146,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1089,(R Z2195 u171 171),(R u120 Z3298 120)⟩,⟨Z581,Z1235,(R u121 Z2519 121),Z3635⟩,⟨Z800,Z1556,(R u37 Z2716 37),(R Z3939 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3964 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z856 65),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2806⟩,⟨⟨Z288,Z4054,Z288,Z288⟩,Z966,(R Z1957 u110 110),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z472,Z1129,Z2256,Z3385⟩,⟨Z644,Z1288,Z2606,Z3810⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3986,(R u1 Z45 1),(R u1 Z45 1)⟩,Z882,(R (R Z1735 u33 33) u38 38),(R u120 Z2887 120)⟩,⟨⟨(R u71 Z322 71),Z4080,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1000,(R u120 Z2053 120),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z515,(R Z1177 u95 95),Z2415,Z3471⟩,⟨(R u7 Z714 7),(R (R Z1362 u28 28) u155 155),Z2646,Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4007,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z904,Z1814,(R u120 Z2911 120)⟩,⟨⟨(R u71 Z363 71),Z4117,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1053,(R u46 (R u42 Z2128 42) 46),(R (R Z3232 u64 64) u191 191)⟩,⟨Z547,(R u120 Z1217 120),(R Z2485 u110 110),Z3545⟩,⟨(R (R Z782 u14 14) u48 48),(R (R Z1471 u30 30) u157 157),(R u120 Z2680 120),Z3919⟩⟩,⟨⟨⟨Z181,Z4029,Z181,Z181⟩,Z932,(R u37 Z1880 37),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z418 65),Z4153,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1101 u30 30) u150 150),Z2219,Z3317⟩,⟨(R Z595 u92 92),(R u57 Z1245 57),Z2541,Z3649⟩,⟨Z804,Z1560,(R u101 Z2736 101),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3969 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,Z866,(R (R Z1656 u94 94) u95 95),(R Z2830 u56 56)⟩,⟨⟨(R Z295 u69 69),Z4059,(R Z295 u69 69),(R Z295 u69 69)⟩,Z973,(R u37 (R u7 Z1973 7) 37),(R u57 Z3012 57)⟩,⟨Z483,(R u7 Z1139 7),(R (R Z2273 u106 106) u124 124),Z3417⟩,⟨Z683,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2615 u179 179),Z3821⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3991,(R u65 Z65 65),(R u65 Z65 65)⟩,Z887,Z1757,(R u120 Z2892 120)⟩,⟨⟨(R u71 Z332 71),(R Z4090 u48 48),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1019,(R u120 Z2057 120),(R u57 Z3123 57)⟩,⟨Z523,Z1187,Z2424,Z3491⟩,⟨(R u7 Z723 7),(R (R Z1366 u28 28) u155 155),Z2651,Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4012,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z908,(R Z1839 u164 164),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z368 71),Z4121,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1060,Z2170,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R Z569 u28 28) u140 140),Z1222,(R u57 Z2490 57),Z3551⟩,⟨Z790,(R (R Z1494 u94 94) u95 95),Z2689,(R Z3925 u48 48)⟩⟩,⟨⟨⟨Z185,Z4037,Z185,Z185⟩,Z943,(R u101 Z1891 101),(R u121 Z2939 121)⟩,⟨Z436,Z1106,Z2223,Z3321⟩,⟨Z599,(R u57 Z1253 57),(R (R Z2562 u58 58) u178 178),Z3665⟩,⟨(R u1 Z817 1),Z1565,(R u62 Z2758 62),Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3974 u14 14),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z873,(R u101 (R u65 Z1698 65) 101),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z305 7),Z4067,(R u7 Z305 7),(R u7 Z305 7)⟩,Z989,(R u101 (R u71 Z1999 71) 101),(R u121 Z3036 121)⟩,⟨Z494,(R u7 Z1148 7),Z2382,Z3430⟩,⟨(R (R Z701 u94 94) u110 110),(R (R Z1337 u92 92) u94 94),(R Z2620 u179 179),Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3998,(R u65 Z69 65),(R u65 Z69 65)⟩,Z892,(R Z1763 u106 106),(R u120 Z2896 120)⟩,⟨⟨(R u7 Z339 7),Z4103,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1023,(R u57 Z2080 57),(R u121 Z3149 121)⟩,⟨Z531,Z1199,Z2433,Z3501⟩,⟨(R u71 Z740 71),(R (R Z1390 u92 92) u95 95),(R u60 Z2661 60),Z3909⟩⟩,⟨⟨⟨Z158,Z4019,Z158,Z158⟩,Z914,(R Z1844 u164 164),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z389 1),Z4131,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1075 u69 69),Z2188,(R Z3260 u95 95)⟩,⟨Z573,(R u120 Z1226 120),(R u57 Z2503 57),Z3610⟩,⟨Z796,(R Z1498 u94 94),(R u37 Z2703 37),Z3929⟩⟩,⟨⟨⟨Z189,Z4042,Z189,Z189⟩,Z948,(R u101 Z1898 101),(R u121 Z2943 121)⟩,⟨(R u42 Z450 42),Z1114,(R u60 Z2231 60),Z3327⟩,⟨Z628,(R u121 Z1268 121),Z2586,Z3690⟩,⟨(R u1 Z825 1),Z1571,(R u120 Z2780 120),(R Z3953 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3961 u14 14),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u65 Z843 65),Z1614,(R u120 Z2795 120)⟩,⟨⟨Z285,Z4050,Z285,Z285⟩,Z958,(R u101 Z1934 101),Z2999⟩,⟨(R Z461 u14 14),(R Z1126 u94 94),(R u60 (R u42 Z2239 42) 60),Z3380⟩,⟨Z637,(R u121 Z1277 121),Z2592,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3982,(R u1 Z41 1),(R u1 Z41 1)⟩,Z879,(R u42 Z1727 42),Z2850⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4073,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z996 u28 28) u148 148),(R u120 Z2049 120),(R u121 Z3041 121)⟩,⟨Z509,(R u71 Z1167 71),Z2411,Z3449⟩,⟨(R u7 Z707 7),Z1353,Z2643,(R Z3898 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4004,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z901,(R Z1791 u33 33),(R u120 Z2908 120)⟩,⟨⟨(R u7 Z344 7),Z4109,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1049 u5 5),(R u46 (R u42 Z2122 42) 46),Z3211⟩,⟨Z541,(R u120 Z1212 120),(R Z2482 u110 110),Z3522⟩,⟨Z764,(R (R Z1468 u30 30) u157 157),Z2676,Z3916⟩⟩,⟨⟨⟨Z164,Z4026,Z164,Z164⟩,Z922,Z1868,(R u121 Z2932 121)⟩,⟨⟨(R u1 Z401 1),(R Z4147 u48 48),(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R Z1097 u30 30) u150 150),Z2214,(R u120 Z3299 120)⟩,⟨Z587,(R u57 Z1239 57),(R u121 Z2523 121),Z3641⟩,⟨Z801,Z1557,(R u37 Z2719 37),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3965 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,Z859,(R (R (R Z1653 u92 92) u94 94) u95 95),Z2817⟩,⟨⟨Z289,Z4055,Z289,Z289⟩,Z969,Z1958,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z477,(R u7 Z1132 7),Z2258,Z3386⟩,⟨(R Z647 u69 69),Z1296,Z2607,Z3811⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3987,(R u65 Z62 65),(R u65 Z62 65)⟩,Z883,Z1750,(R u120 Z2888 120)⟩,⟨⟨(R u71 Z328 71),Z4083,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1006,(R u120 Z2054 120),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z519,Z1182,Z2418,Z3472⟩,⟨(R u7 Z716 7),(R (R Z1363 u28 28) u155 155),Z2647,Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4009,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z905,Z1817,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z364 71),(R Z4118 u48 48),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1054,(R u46 (R u42 Z2130 42) 46),(R (R Z3233 u64 64) u191 191)⟩,⟨Z548,Z1219,Z2486,Z3546⟩,⟨Z785,(R (R Z1472 u30 30) u157 157),Z2683,Z3920⟩⟩,⟨⟨⟨Z182,Z4033,Z182,Z182⟩,Z935,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u45 45),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z421 65),Z4157,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1102 u30 30) u150 150),Z2220,Z3318⟩,⟨(R Z596 u92 92),(R u57 Z1248 57),Z2547,Z3651⟩,⟨Z805,Z1562,(R u101 Z2742 101),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3970 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,Z868,(R (R Z1657 u92 92) u95 95),(R u120 Z2833 120)⟩,⟨⟨(R Z296 u69 69),Z4060,(R Z296 u69 69),(R Z296 u69 69)⟩,Z976,(R u37 (R u7 Z1974 7) 37),(R u57 Z3013 57)⟩,⟨(R Z488 u106 106),(R u7 Z1143 7),(R (R Z2275 u106 106) u124 124),Z3424⟩,⟨Z689,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2616 u179 179),Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3992 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,Z889,(R Z1759 u106 106),(R u120 Z2893 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4092,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1020 u92 92),Z2064,(R u121 Z3142 121)⟩,⟨Z525,Z1193,Z2427,Z3495⟩,⟨(R u7 Z725 7),Z1381,(R u60 Z2655 60),Z3906⟩⟩,⟨⟨⟨Z141,Z4016,Z141,Z141⟩,Z909,(R Z1840 u164 164),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z370 71),Z4122,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1067,Z2175,Z3251⟩,⟨(R (R Z570 u28 28) u140 140),(R u120 Z1223 120),(R u57 Z2493 57),Z3555⟩,⟨Z791,(R (R Z1495 u94 94) u95 95),(R u120 Z2692 120),(R Z3926 u48 48)⟩⟩,⟨⟨⟨Z186,Z4038,Z186,Z186⟩,Z944,(R u101 Z1892 101),(R u121 Z2940 121)⟩,⟨Z440,Z1108,(R u42 Z2225 42),Z3322⟩,⟨(R (R (R Z621 u5 5) u14 14) u45 45),(R u57 Z1254 57),(R (R Z2563 u58 58) u178 178),Z3668⟩,⟨(R u1 Z819 1),Z1566,(R u62 Z2762 62),Z3949⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3975 u14 14),Z35,Z35⟩,Z875,(R u101 (R u65 Z1703 65) 101),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z306 7),Z4068,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z991 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),(R u121 Z3037 121)⟩,⟨Z496,(R u7 Z1149 7),Z2401,Z3441⟩,⟨(R (R Z702 u94 94) u110 110),(R Z1338 u92 92),Z2630,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3999,(R u65 Z70 65),(R u65 Z70 65)⟩,Z894,Z1765,(R u120 Z2900 120)⟩,⟨⟨(R u7 Z340 7),Z4104,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1025,(R u121 Z2102 121),(R u121 Z3150 121)⟩,⟨Z532,(R Z1205 u56 56),Z2434,Z3505⟩,⟨(R u71 Z742 71),(R Z1391 u92 92),(R u60 Z2662 60),Z3910⟩⟩,⟨⟨⟨Z159,Z4021,Z159,Z159⟩,Z915,Z1845,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z392 1),(R Z4140 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1076,(R Z2191 u171 171),(R Z3261 u95 95)⟩,⟨Z574,(R u120 Z1227 120),(R u57 Z2506 57),Z3611⟩,⟨Z797,(R Z1499 u95 95),(R u37 Z2706 37),Z3930⟩⟩,⟨⟨⟨Z190,(R Z4043 u48 48),Z190,Z190⟩,Z950,(R u101 Z1899 101),(R u121 Z2944 121)⟩,⟨Z454,Z1118,Z2232,Z3328⟩,⟨Z629,(R u121 Z1270 121),Z2588,Z3691⟩,⟨(R u1 Z827 1),Z1572,(R u120 Z2783 120),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z3962 u14 14),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u65 Z845 65),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2798⟩,⟨⟨Z286,Z4052,Z286,Z286⟩,Z961,(R u101 Z1937 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z467,(R Z1127 u94 94),(R u60 Z2243 60),Z3382⟩,⟨Z638,(R u121 Z1279 121),Z2593,Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3983,(R u1 Z43 1),(R u1 Z43 1)⟩,Z880,Z1728,Z2858⟩,⟨⟨(R u71 Z320 71),Z4074,(R u71 Z320 71),(R u71 Z320 71)⟩,Z997,Z2050,Z3105⟩,⟨Z512,(R u71 Z1171 71),Z2412,Z3469⟩,⟨(R u7 Z710 7),Z1355,Z2644,Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4005,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z902,Z1799,(R u120 Z2909 120)⟩,⟨⟨(R u71 Z361 71),Z4113,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1050,(R u46 (R u42 Z2124 42) 46),Z3227⟩,⟨Z545,Z1213,(R Z2483 u110 110),Z3524⟩,⟨Z775,(R (R Z1469 u30 30) u157 157),Z2677,Z3917⟩⟩,⟨⟨⟨Z179,(R Z4027 u48 48),Z179,Z179⟩,Z924,Z1869,(R u121 Z2933 121)⟩,⟨⟨(R Z410 u137 137),(R Z4148 u48 48),(R Z410 u137 137),(R Z410 u137 137)⟩,(R (R Z1098 u30 30) u150 150),Z2217,Z3300⟩,⟨(R Z593 u92 92),(R u57 Z1242 57),(R u121 Z2525 121),Z3644⟩,⟨Z802,Z1558,(R Z2722 u181 181),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3967 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,Z864,(R (R (R Z1654 u92 92) u94 94) u95 95),Z2824⟩,⟨⟨Z290,Z4057,Z290,Z290⟩,Z970,(R u37 (R u7 Z1962 7) 37),(R u57 Z3010 57)⟩,⟨Z478,(R u7 Z1135 7),Z2267,Z3388⟩,⟨(R Z651 u69 69),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2610,Z3816⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3988,(R u65 Z63 65),(R u65 Z63 65)⟩,Z884,Z1751,(R u120 Z2889 120)⟩,⟨⟨(R u71 Z330 71),Z4084,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1017 u92 92),Z2055,(R u57 Z3116 57)⟩,⟨Z520,Z1183,Z2420,Z3475⟩,⟨(R u7 Z719 7),(R (R Z1364 u28 28) u155 155),(R u60 Z2649 60),Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4010 u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z906,Z1818,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z365 71),(R Z4119 u48 48),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1056,(R u46 (R u42 Z2135 42) 46),(R (R Z3234 u64 64) u191 191)⟩,⟨Z551,Z1220,(R Z2487 u110 110),Z3548⟩,⟨Z787,(R Z1473 u157 157),(R u120 Z2685 120),Z3923⟩⟩,⟨⟨⟨Z183,Z4034,Z183,Z183⟩,Z938,(R u101 Z1889 101),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z422 65),Z4161,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1103,Z2221,Z3319⟩,⟨(R Z597 u92 92),(R u57 Z1250 57),Z2548,Z3661⟩,⟨Z811,Z1563,Z2748,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3972 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,Z869,(R (R Z1658 u92 92) u94 94),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z303 7),Z4064,(R u7 Z303 7),(R u7 Z303 7)⟩,Z982,(R u101 (R u71 Z1988 71) 101),(R u57 Z3014 57)⟩,⟨(R Z490 u106 106),(R u7 Z1145 7),(R u101 Z2317 101),Z3425⟩,⟨(R Z699 u94 94),(R (R Z1335 u92 92) u94 94),(R Z2618 u179 179),Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3993,(R u65 Z67 65),(R u65 Z67 65)⟩,Z890,(R Z1760 u106 106),(R u120 Z2894 120)⟩,⟨⟨Z334,Z4094,Z334,Z334⟩,(R Z1021 u92 92),(R u57 (R u42 Z2067 42) 57),(R u121 Z3143 121)⟩,⟨Z526,Z1194,Z2430,Z3496⟩,⟨(R u71 Z733 71),(R (R Z1388 u92 92) u95 95),(R u60 Z2656 60),Z3907⟩⟩,⟨⟨⟨Z155,Z4017,Z155,Z155⟩,Z910,(R Z1842 u164 164),(R u57 Z2925 57)⟩,⟨⟨Z386,Z4123,Z386,Z386⟩,(R Z1072 u69 69),Z2183,Z3258⟩,⟨(R (R Z571 u28 28) u140 140),(R u120 Z1224 120),(R u57 Z2497 57),Z3560⟩,⟨Z794,(R (R Z1496 u94 94) u95 95),(R Z2697 u124 124),Z3927⟩⟩,⟨⟨⟨Z187,Z4039,Z187,Z187⟩,Z945,(R u101 Z1895 101),(R u121 Z2941 121)⟩,⟨Z443,Z1109,(R u60 (R u42 Z2226 42) 60),Z3323⟩,⟨(R (R (R Z623 u5 5) u14 14) u45 45),Z1256,(R (R Z2565 u58 58) u178 178),Z3670⟩,⟨(R u1 Z821 1),Z1568,(R u62 Z2771 62),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3979 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,Z876,(R u101 (R u65 Z1704 65) 101),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z311 7),Z4069,(R u7 Z311 7),(R u7 Z311 7)⟩,(R (R Z992 u28 28) u148 148),Z2011,(R u121 Z3038 121)⟩,⟨Z497,(R u71 Z1158 71),(R (R Z2404 u45 45) u48 48),Z3443⟩,⟨(R (R Z703 u94 94) u110 110),(R Z1339 u94 94),Z2639,Z3895⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4000,(R u65 Z71 65),(R u65 Z71 65)⟩,Z895,Z1773,(R u120 Z2903 120)⟩,⟨⟨(R u7 Z341 7),Z4106,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1028,(R u121 Z2106 121),(R Z3155 u126 126)⟩,⟨Z535,(R Z1206 u56 56),Z2471,Z3506⟩,⟨(R u71 Z746 71),(R (R Z1392 u92 92) u95 95),Z2663,Z3912⟩⟩,⟨⟨⟨Z160,Z4022,Z160,Z160⟩,Z917,Z1865,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u1 Z395 1),Z4141,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1080,(R Z2193 u171 171),(R Z3262 u95 95)⟩,⟨Z576,(R u120 Z1228 120),(R Z2511 u33 33),Z3613⟩,⟨Z798,Z1554,(R u37 Z2710 37),Z3937⟩⟩,⟨⟨⟨Z247,Z4044,Z247,Z247⟩,Z952,(R u101 Z1901 101),(R u121 Z2945 121)⟩,⟨(R u42 Z455 42),(R Z1123 u94 94),(R u60 Z2233 60),Z3351⟩,⟨Z631,(R u121 Z1271 121),Z2589,Z3752⟩,⟨(R u1 Z830 1),Z1577,Z2786,Z3955⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
