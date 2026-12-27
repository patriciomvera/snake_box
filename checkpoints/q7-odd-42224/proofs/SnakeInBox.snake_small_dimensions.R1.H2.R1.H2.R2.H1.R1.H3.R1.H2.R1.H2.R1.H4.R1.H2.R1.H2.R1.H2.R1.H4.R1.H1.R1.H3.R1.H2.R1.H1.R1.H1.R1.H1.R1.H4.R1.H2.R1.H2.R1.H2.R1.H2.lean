import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2294911 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 170428463464470) (lf 7449747505) (lf 11543273516)) (node (lf 117108525703317) (lf 97926090784102505085681668) (lf 3375385) (lf 123159530176596)) (node (lf 35736342749209) (lf 6107619411) (lf 3473749) (lf 35736342749209)) (node (lf 8560118005452542083208) (lf 123709890863261) (lf 12080701492) (lf 8560118005452542083208))) (node (node (lf 22541666230281) (lf 12752216218) (lf 1007675) (lf 116560312827956)) (node (lf 18143619768341) (lf 1477220814650114056) (lf 3457321) (lf 18143619768341)) (node (lf 106113677893777) (lf 120960574849172) (lf 3514795) (lf 106113677893777)) (node (lf 792728653582860428) (lf 53332690051153) (lf 2031623) (lf 792728653582860428))) (node (node (lf 1187975) (lf 1564735) (lf 140203706269886) (lf 139650460008506)) (node (lf 10404369013426501156891) (lf 1679437) (lf 3522871) (lf 10404369013426501156891)) (node (lf 24741763391493) (lf 136904298930391) (lf 3441009) (lf 24741763391493)) (node (lf 3288719401) (lf 15705358498) (lf 139648178307096) (lf 3288719401))) (node (node (lf 11879456909) (lf 1144019321196232862) (lf 3449251) (lf 13893173320)) (node (lf 4228128799) (lf 778319) (lf 3408201) (lf 4228128799)) (node (lf 6912548903) (lf 122060556427418) (lf 3506557) (lf 6912548903)) (node (lf 434227) (lf 128108541313192) (lf 94569274638376) (lf 434227)))) (node (node (node (lf 4630814725) (lf 106115288703129) (lf 24696717360) (lf 116559775957036)) (node (lf 116560313385109) (lf 1630279) (lf 3490073) (lf 16644751446)) (node (lf 53330676293661) (lf 51132995625029) (lf 3408215) (lf 53330676293661)) (node (lf 58827026571307) (lf 69825498701915) (lf 12886007872) (lf 58827026571307))) (node (node (lf 79791760533807327459983364) (lf 483381) (lf 1007709) (lf 16644472884)) (node (lf 10330320810210796666888) (lf 7969930299079227113608) (lf 3522861) (lf 10330320810210796666888)) (node (lf 8265006124671624741008) (lf 1540278906820018198) (lf 3424613) (lf 8265006124671624741008)) (node (lf 4228259887) (lf 1585320401457348688) (lf 92369177608216) (lf 4228259887))) (node (node (lf 1302663) (lf 4228341807) (lf 16711950529) (lf 13893107776)) (node (lf 119859250970779) (lf 14027432133) (lf 3408193) (lf 119859250970779)) (node (lf 2751766533) (lf 123709622493385) (lf 3359091) (lf 2751766533)) (node (lf 35737416572945) (lf 23891312676) (lf 102265050841116) (lf 35737416572945))) (node (node (lf 7674638256168252833928) (lf 12953575609) (lf 3178761) (lf 16644636744)) (node (lf 4228112407) (lf 1827023) (lf 3539273) (lf 4228112407)) (node (lf 127005338443943) (lf 6241869909) (lf 3408255) (lf 127005338443943)) (node (lf 417811) (lf 1925291) (lf 11274838056) (lf 417811)))) (node (node (node (lf 319495) (lf 136901614280857) (lf 203417839091762) (lf 16644407340)) (node (lf 2080579607) (lf 98531217821735768159698950) (lf 3178785) (lf 16644882534)) (node (lf 53330676293649) (lf 1531274456545771588) (lf 3539287) (lf 53330676293649)) (node (lf 102816082665643) (lf 69825364451415) (lf 1695751) (lf 102816082665643))) (node (node (lf 900803498022609030) (lf 4362510365) (lf 69827243663423) (lf 109963645616186)) (node (lf 1261025489527668744) (lf 12175328519692063703106) (lf 3391797) (lf 1261025489527668744)) (node (lf 11476967587) (lf 999917878962077846) (lf 3359079) (lf 11476967587)) (node (lf 12819243183) (lf 1585320401323032608) (lf 105563317338136) (lf 12819243183))) (node (node (lf 1695919) (lf 8523341855) (lf 3195139) (lf 126456722931776)) (node (lf 121506572230805) (lf 15906480325) (lf 3522881) (lf 121506572230805)) (node (lf 95119098552483) (lf 136903762026649) (lf 3449251) (lf 95119098552483)) (node (lf 91880723694654925561987088) (lf 61029808136231) (lf 10469629980) (lf 91880723694654925561987088))) (node (node (lf 46730922074131) (lf 680003) (lf 3162383) (lf 14362992726)) (node (lf 10805829783) (lf 6510223433) (lf 3342667) (lf 10805829783)) (node (lf 22542605918217) (lf 6510321741) (lf 3539327) (lf 22542605918217)) (node (lf 12349513892) (lf 8523735147) (lf 116559507521576) (lf 12349513892)))) (node (node (node (lf 1368199) (lf 864792845361676440) (lf 136904768684216) (lf 12080144436)) (node (lf 118208171548823) (lf 1646665) (lf 3309863) (lf 118208171548823)) (node (lf 106113677910173) (lf 120960776315076) (lf 3408225) (lf 106113677910173)) (node (lf 1417261) (lf 140202699579551) (lf 14362001415) (lf 1417261))) (node (node (lf 112161729937549) (lf 434221) (lf 1720444884831944766) (lf 117660227125306)) (node (lf 7969822186296669536392) (lf 1794255) (lf 3408183) (lf 7969822186296669536392)) (node (lf 1351717) (lf 119311441764553) (lf 3539303) (lf 1351717)) (node (lf 16040452267) (lf 8302034753247350751392) (lf 116558433779736) (lf 16040452267))) (node (node (lf 5436088337) (lf 140200551866543) (lf 3285391) (lf 1695811)) (node (lf 990879889489084556) (lf 15906480269) (lf 3211591) (lf 990879889489084556)) (node (lf 94569275629730) (lf 6241869851) (lf 3391869) (lf 94569275629730)) (node (lf 97318390276241) (lf 1071984270166769830) (lf 123155772080156) (lf 97318390276241))) (node (node (lf 46730922074117) (lf 46734143692805) (lf 3326223) (lf 2031823)) (node (lf 14966579355) (lf 1008921229322190992) (lf 3342673) (lf 14966579355)) (node (lf 1333088032240467976) (lf 105180088500219139439820828) (lf 11275395112) (lf 1333088032240467976)) (node (lf 4228276263) (lf 8523735087) (lf 139649252048936) (lf 4228276263))))) (node (node (node (node (lf 1335431) (lf 170427658059798) (lf 24696963152) (lf 109962706092076)) (node (lf 117110136316053) (lf 117111747322053) (lf 3408153) (lf 126458065109076)) (node (lf 53328528793625) (lf 5839151123) (lf 3490133) (lf 53328528793625)) (node (lf 8560118009301034123400) (lf 121510330736797) (lf 12482723847) (lf 8560118009301034123400))) (node (node (lf 40133852274697) (lf 12550750362) (lf 8523833451) (lf 117659824472116)) (node (lf 13745439023113) (lf 1477224663142154248) (lf 3506473) (lf 13745439023113)) (node (lf 123705863938193) (lf 1761367) (lf 3539297) (lf 123705863938193)) (node (lf 1062946280693907620) (lf 53332690051105) (lf 2031751) (lf 1062946280693907620))) (node (node (lf 1302673) (lf 4362592303) (lf 17114800353) (lf 12885450816)) (node (lf 102815008792731) (lf 5436448837) (lf 3326269) (lf 102815008792731)) (node (lf 3020234789) (lf 136903762043081) (lf 3457393) (lf 3020234789)) (node (lf 26941055115281) (lf 2916420) (lf 92369446043676) (lf 26941055115281))) (node (node (lf 11879456905) (lf 1581121) (lf 3482023) (lf 116561655005256)) (node (lf 6375612447) (lf 909391) (lf 3424585) (lf 6375612447)) (node (lf 6912598055) (lf 1810525) (lf 3539325) (lf 6912598055)) (node (lf 3557187603) (lf 1630370142700265514) (lf 98967321215016) (lf 3557187603)))) (node (node (node (lf 1105927) (lf 136902151184565) (lf 1007699) (lf 117659287601196)) (node (lf 1237015) (lf 56630687899719) (lf 3522841) (lf 126458870415456)) (node (lf 35736342700049) (lf 51132995624981) (lf 3424599) (lf 35736342700049)) (node (lf 58826892337187) (lf 69825498701911) (lf 1105987) (lf 58826892337187))) (node (node (lf 79791760605864921497911300) (lf 483373) (lf 25502367836) (lf 139650057355316)) (node (lf 1261025489527685140) (lf 8560262138234951729288) (lf 3178801) (lf 1261025489527685140)) (node (lf 1335331) (lf 1540282755446259734) (lf 3457381) (lf 1335331)) (node (lf 4228243495) (lf 1585320401457348640) (lf 94568200896536) (lf 4228243495))) (node (node (lf 1433735) (lf 4228341791) (lf 17047683264) (lf 116561118134336)) (node (lf 1286173) (lf 14832771277) (lf 3440961) (lf 1286173)) (node (lf 3557138469) (lf 136904298930389) (lf 3391859) (lf 3557138469)) (node (lf 4362477609) (lf 23891312676) (lf 105563585773596) (lf 4362477609))) (node (node (lf 82814444134824463330082835) (lf 869299194036617376) (lf 3227913) (lf 14227767375)) (node (lf 6375858207) (lf 1958095) (lf 3195211) (lf 6375858207)) (node (lf 783718705347707014) (lf 53332555767885) (lf 3441023) (lf 783718705347707014)) (node (lf 1482805) (lf 15906717900) (lf 109962437656616) (lf 1482805)))) (node (node (node (lf 581639) (lf 136902151184553) (lf 16712016089) (lf 139649520484396)) (node (lf 5838675991) (lf 127008023060679) (lf 3244321) (lf 17047683198)) (node (lf 87045020344130017658339344) (lf 1531274456545771540) (lf 3277149) (lf 87045020344130017658339344)) (node (lf 102815948431523) (lf 69825364418591) (lf 1105999) (lf 102815948431523))) (node (node (lf 900812294115631238) (lf 532533) (lf 69826438225983) (lf 12482895930)) (node (lf 88520954929301) (lf 1695949) (lf 3473717) (lf 88520954929301)) (node (lf 1351843) (lf 122060287959190) (lf 3408231) (lf 1351843)) (node (lf 16040468655) (lf 15101321437) (lf 109961363914776) (lf 16040468655))) (node (node (lf 927837191354318982) (lf 106115691405487) (lf 3219847) (lf 16644571200)) (node (lf 88521223348365) (lf 13758931085) (lf 3547567) (lf 88521223348365)) (node (lf 99517145063587) (lf 136904298930377) (lf 3187075) (lf 99517145063587)) (node (lf 97318524526761) (lf 196819964190790) (lf 13892812828) (lf 97318524526761))) (node (node (lf 46732801122323) (lf 1613893) (lf 3211535) (lf 15034081376)) (node (lf 12819112095) (lf 53331750363153) (lf 3178833) (lf 12819112095)) (node (lf 26940786663433) (lf 6510321693) (lf 10201653272) (lf 26940786663433)) (node (lf 12349513876) (lf 7449960495) (lf 123156577386536) (lf 12349513876)))) (node (node (node (lf 1630343) (lf 1116998273120665752) (lf 1040507) (lf 109963242962996)) (node (lf 86871620378758) (lf 44535120437257) (lf 3375401) (lf 86871620378758)) (node (lf 123705863954589) (lf 990910679573102740) (lf 3440993) (lf 123705863954589)) (node (lf 26941055131685) (lf 8265145767599913156766) (lf 14362402902) (lf 26941055131685))) (node (node (lf 253969) (lf 434205) (lf 1720444884026638398) (lf 123157785346106)) (node (lf 7969822190145161576584) (lf 1925327) (lf 3424567) (lf 7969822190145161576584)) (node (lf 24741763391523) (lf 136903762043093) (lf 3359083) (lf 24741763391523)) (node (lf 8781505959783715651750) (lf 1925351) (lf 123155503644696) (lf 8781505959783715651750))) (node (node (lf 5436219409) (lf 140200551866527) (lf 3326211) (lf 14227767363)) (node (lf 990878240020267148) (lf 1695823) (lf 3227975) (lf 990878240020267148)) (node (lf 1368103) (lf 14967087323) (lf 3416479) (lf 1368103)) (node (lf 106114751766673) (lf 136904835915977) (lf 126454307012636) (lf 106114751766673))) (node (node (lf 46732801155093) (lf 4899512325) (lf 3358995) (lf 17046683727)) (node (lf 14966579351) (lf 5839167571) (lf 3375445) (lf 14966579351)) (node (lf 1333091880732508168) (lf 123709890977949) (lf 11543085063) (lf 1333091880732508168)) (node (lf 4228177943) (lf 1144045712696983758) (lf 98967589650476) (lf 4228177943))))) (node (node (node (node (lf 1327238) (lf 170428463366166) (lf 24696963120) (lf 11543371820)) (node (lf 117110136348821) (lf 13691846853) (lf 3424537) (lf 16644735060)) (node (lf 35736342732825) (lf 6107586579) (lf 3539285) (lf 35736342732825)) (node (lf 8560118009301034107016) (lf 1008927827197264028) (lf 12483354682) (lf 8560118009301034107016))) (node (node (lf 40134926016521) (lf 4362559541) (lf 8523833435) (lf 123157382692916)) (node (lf 18143619768329) (lf 1477224663142137864) (lf 3522857) (lf 18143619768329)) (node (lf 123708011454617) (lf 1540282755446358086) (lf 3375461) (lf 123708011454617)) (node (lf 1062946280693907596) (lf 53332689952801) (lf 17046757502) (lf 1062946280693907596))) (node (node (lf 1433745) (lf 4362592287) (lf 17114800321) (lf 109964048269376)) (node (lf 120409073885339) (lf 6241787981) (lf 3350935) (lf 120409073885339)) (node (lf 29139809902597) (lf 119311441666201) (lf 3482023) (lf 29139809902597)) (node (lf 3288703017) (lf 2916388) (lf 94568469331996) (lf 3288703017))) (node (node (lf 11879587985) (lf 4362592289) (lf 3514795) (lf 117661166649416)) (node (lf 2080595991) (lf 1712335) (lf 3457353) (lf 2080595991)) (node (lf 88859811084653856798556166) (lf 53332555817045) (lf 3359103) (lf 88859811084653856798556166)) (node (lf 483379) (lf 1958123) (lf 102265856147496) (lf 483379)))) (node (node (node (lf 73735) (lf 101716973658265) (lf 1007667) (lf 123156845821996)) (node (lf 17044108140563) (lf 98530627489893313900199942) (lf 3195163) (lf 16644833376)) (node (lf 53328528744465) (lf 46734814781461) (lf 3473751) (lf 53328528744465)) (node (lf 10994736881380318601250) (lf 53332690001951) (lf 13422362631) (lf 10994736881380318601250))) (node (node (lf 110511187435657) (lf 483357) (lf 2089087) (lf 105565599039546)) (node (lf 1261021641035644936) (lf 8560262142083443769480) (lf 3244337) (lf 1261021641035644936)) (node (lf 2617548835) (lf 12617996332616565440534) (lf 3506533) (lf 2617548835)) (node (lf 7449468967) (lf 12986944728738600452128) (lf 98966247473176) (lf 7449468967))) (node (node (lf 1433759) (lf 8523341883) (lf 17047486656) (lf 117660629778496)) (node (lf 88521223397525) (lf 15906513101) (lf 3473729) (lf 88521223397525)) (node (lf 3557072901) (lf 136903762026697) (lf 3539315) (lf 3557072901)) (node (lf 3288670225) (lf 23891312676) (lf 10469531676) (lf 3288670225))) (node (node (lf 1220629) (lf 565315) (lf 3326217) (lf 14228774996)) (node (lf 86441664369572614550798358) (lf 1712209) (lf 3244363) (lf 86441664369572614550798358)) (node (lf 1384489) (lf 6510321749) (lf 3473791) (lf 1384489)) (node (lf 1387137825643986964) (lf 1957999) (lf 11274936360) (lf 1387137825643986964)))) (node (node (node (lf 1122439) (lf 136902151184537) (lf 16712016057) (lf 102266661453876)) (node (lf 5838659603) (lf 963883583378350214) (lf 3326241) (lf 5838659603)) (node (lf 87046200935750735069642768) (lf 1531270608053633044) (lf 3318163) (lf 87046200935750735069642768)) (node (lf 129205167038635) (lf 123710025195735) (lf 1695879) (lf 129205167038635))) (node (node (lf 9887797112474236461060) (lf 532525) (lf 1720444884832075870) (lf 13893058618)) (node (lf 101715094446217) (lf 1794253) (lf 3522869) (lf 101715094446217)) (node (lf 11476983971) (lf 118761685827734) (lf 3424615) (lf 11476983971)) (node (lf 11745452199) (lf 15101321425) (lf 10201194520) (lf 11745452199))) (node (node (lf 1187857) (lf 106115691405471) (lf 3227907) (lf 139650862661696)) (node (lf 8117288054694580748428) (lf 15906611405) (lf 3178821) (lf 8117288054694580748428)) (node (lf 99517413499043) (lf 136904298930329) (lf 3219847) (lf 99517413499043)) (node (lf 106114751783085) (lf 196819964190758) (lf 116558702215196) (lf 106114751783085))) (node (node (lf 46731190542357) (lf 5167980613) (lf 3244303) (lf 15436734566)) (node (lf 10671579287) (lf 6510223377) (lf 3211601) (lf 10671579287)) (node (lf 26940786647049) (lf 6241820749) (lf 10469212167) (lf 26940786647049)) (node (lf 101167217803412) (lf 8523735143) (lf 126455112319016) (lf 101167217803412)))) (node (node (node (lf 1122313) (lf 104466155389082) (lf 1007723) (lf 12080242740)) (node (lf 117658348609670) (lf 1477224663142154308) (lf 3408169) (lf 117658348609670)) (node (lf 106113677910169) (lf 120960776315028) (lf 3473761) (lf 106113677910169)) (node (lf 11068262641749675245580) (lf 9371954918371161129118) (lf 15033491552) (lf 11068262641749675245580))) (node (node (lf 385055) (lf 368669) (lf 17114718399) (lf 126456320278586)) (node (lf 7969822190145161560200) (lf 1925339) (lf 3473719) (lf 7969822190145161560200)) (node (lf 2751766563) (lf 119311441764505) (lf 3375473) (lf 2751766563)) (node (lf 1450033) (lf 1892515) (lf 126454038577176) (lf 1450033))) (node (node (lf 9731940489) (lf 864796144299262110) (lf 3350935) (lf 2031683)) (node (lf 990879889489035404) (lf 663631) (lf 3342663) (lf 990879889489035404)) (node (lf 2751782947) (lf 14832853147) (lf 3441021) (lf 2751782947)) (node (lf 864788446912544912) (lf 136904835915945) (lf 16644276252) (lf 864788446912544912))) (node (node (lf 46732801187861) (lf 5704884293) (lf 3424531) (lf 17047347326)) (node (lf 1318945) (lf 6107603027) (lf 3391829) (lf 1318945)) (node (lf 1333091880732491784) (lf 121510733455517) (lf 11543830572) (lf 1333091880732491784)) (node (lf 1396149972701069334) (lf 1076488969238724782) (lf 102266124582956) (lf 1396149972701069334))))) (node (node (node (node (lf 2483101701) (lf 106115288703145) (lf 202317522141232) (lf 13892943916)) (node (lf 116558702772373) (lf 14228750533) (lf 3473689) (lf 139652204838996)) (node (lf 53328528777241) (lf 1744981) (lf 3359063) (lf 53328528777241)) (node (lf 1400875) (lf 1826911) (lf 12885426183) (lf 1400875))) (node (node (lf 40134926082057) (lf 532539) (lf 8523833403) (lf 126455917625396)) (node (lf 18143619751945) (lf 8560262142083443769540) (lf 3326251) (lf 18143619751945)) (node (lf 8265006124671624773776) (lf 1540282755446358038) (lf 3391845) (lf 8265006124671624773776)) (node (lf 1062944631225090188) (lf 53332555735073) (lf 85772107743256) (lf 1062944631225090188))) (node (node (lf 1695889) (lf 8523358271) (lf 17114603713) (lf 12885549120)) (node (lf 119857371906203) (lf 6241755205) (lf 3375425) (lf 119857371906203)) (node (lf 3557105701) (lf 136903762043033) (lf 3539313) (lf 3557105701)) (node (lf 3288702993) (lf 23891312676) (lf 98966515908636) (lf 3288702993))) (node (node (lf 14027202705) (lf 1441187619047604256) (lf 3547567) (lf 126457259802696)) (node (lf 6375596059) (lf 1695943) (lf 3490121) (lf 6375596059)) (node (lf 127004935774371) (lf 6510321755) (lf 3383707) (lf 127004935774371)) (node (lf 417827) (lf 16040943787) (lf 105564391079976) (lf 417827)))) (node (node (node (lf 188423) (lf 136901614280873) (lf 679987) (lf 126455380754476)) (node (lf 1677910035) (lf 98531217785703672605851654) (lf 3522847) (lf 139653010145376)) (node (lf 53330676293657) (lf 51132995510293) (lf 3490135) (lf 53330676293657)) (node (lf 96218878664867) (lf 69825498701855) (lf 13422878792) (lf 96218878664867))) (node (node (lf 110512261243017) (lf 4362510381) (lf 69827243663455) (lf 12482797626)) (node (lf 1261025489527685128) (lf 8560262142083443753096) (lf 3375413) (lf 1261025489527685128)) (node (lf 11208532131) (lf 122060287959238) (lf 3539301) (lf 11208532131)) (node (lf 7449600047) (lf 1585320401457250336) (lf 102264782405656) (lf 7449600047))) (node (node (lf 1695903) (lf 8523341871) (lf 3162371) (lf 123158187999296)) (node (lf 86322065875085) (lf 14832738501) (lf 3506497) (lf 86322065875085)) (node (lf 88253503491431971867082756) (lf 119311307448473) (lf 3252619) (lf 88253503491431971867082756)) (node (lf 4362477585) (lf 1892455) (lf 109961632350236) (lf 4362477585))) (node (node (lf 29138736029715) (lf 581699) (lf 3326221) (lf 14362001487)) (node (lf 10805829787) (lf 6510223437) (lf 3260747) (lf 10805829787)) (node (lf 26940786663461) (lf 53332555767837) (lf 3506559) (lf 26940786663461)) (node (lf 101167217803412) (lf 7449960551) (lf 13892911144) (lf 101167217803412)))) (node (node (node (lf 1237127) (lf 136901614182553) (lf 16711884985) (lf 105565196386356)) (node (lf 5838725143) (lf 1035941177416278150) (lf 3326245) (lf 5838725143)) (node (lf 87046201075363972919820304) (lf 1531274456545656852) (lf 3375457) (lf 87046201075363972919820304)) (node (lf 1053937981860438178) (lf 140202699612375) (lf 14228185172) (lf 1053937981860438178))) (node (node (lf 112711552966797) (lf 532509) (lf 1720444884832075838) (lf 116560715481146)) (node (lf 7969822190145161576596) (lf 1925325) (lf 3359031) (lf 7969822190145161576596)) (node (lf 1400995) (lf 122060220711062) (lf 3457383) (lf 1400995)) (node (lf 12819226795) (lf 15101321377) (lf 13892780056) (lf 12819226795))) (node (node (lf 2214731785) (lf 140200686117051) (lf 3252619) (lf 13422362691)) (node (lf 990879889489084564) (lf 14832738445) (lf 3227973) (lf 990879889489084564)) (node (lf 99517413531813) (lf 136903761928345) (lf 3375485) (lf 99517413531813)) (node (lf 106114751766697) (lf 196819494158374) (lf 117658213859356) (lf 106114751766697))) (node (node (lf 29138736029701) (lf 5704851525) (lf 3293455) (lf 2031695)) (node (lf 12819095707) (lf 101553310987325458780586000) (lf 3244369) (lf 12819095707)) (node (lf 1333091880732508196) (lf 6241820701) (lf 10470088732) (lf 1333091880732508196)) (node (lf 12148048020) (lf 7449927727) (lf 16644374568) (lf 12148048020)))) (node (node (node (lf 22541666164741) (lf 12752216234) (lf 1007707) (lf 13893009460)) (node (lf 1253401) (lf 12101424440460528091144) (lf 3424553) (lf 1253401)) (node (lf 106113677893785) (lf 118761551593620) (lf 3490145) (lf 106113677893785)) (node (lf 95119232770189) (lf 1843297) (lf 15436144742) (lf 95119232770189))) (node (node (lf 9961593105864873607174) (lf 11658630516849915559964) (lf 17114587327) (lf 16644522042)) (node (lf 1269787) (lf 128657491869900) (lf 3506487) (lf 1269787)) (node (lf 3557072931) (lf 123709622509769) (lf 3408241) (lf 3557072931)) (node (lf 35737416622121) (lf 1925283) (lf 16644243480) (lf 35737416622121))) (node (node (lf 10805715085) (lf 1144019871287591070) (lf 3416479) (lf 13422420040)) (node (lf 2214846487) (lf 647239) (lf 3375433) (lf 2214846487)) (node (lf 3154452519) (lf 14967070875) (lf 3473789) (lf 3154452519)) (node (lf 864788446912512144) (lf 136904835670185) (lf 139648446742556) (lf 864788446912512144))) (node (node (lf 99516339658901) (lf 5704818693) (lf 3490067) (lf 117661971955796)) (node (lf 18144022470681) (lf 5704933395) (lf 3424597) (lf 18144022470681)) (node (lf 8560118009301034123428) (lf 123709890928797) (lf 12080021511) (lf 8560118009301034123428)) (node (lf 170428463464486) (lf 1144045712696787118) (lf 105564659515436) (lf 170428463464486))))))
set_option maxRecDepth 524288 in
private def p2294911 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb7c147428d85be0a32148c26f05210a3e137828e851b09bc14644c3898a130a253c4c5094d125e2628496892b131424a446f898a11ba236c4c508d900fe28a803e89a7153c26d425b8aaa096a000c555000103b626980ec894b134c25244a989a612a223ec55108f9138e2a884e288f7156c23d44778a4211da287c5210a1d139e29084e689cb15142a1448f8a8a14da23fc54509c90f8e2b383e280d7159c03544118a9a104223dc54b08210f8e29d83e281db123c076406b88f601aa23ec47d00d511de23f806a807f11dc01f447588ea00fa3bbc00f0eed03be02780ee8057003401547b386860b22092c215024905960088164850309b41404029801a00a2148c01305210a3e009828e851b004c14642f785ba0bda0d9c2eb036500ce00a80328063005401842f985ca0be204ec0170139026e00b809a87fb0bac1fe416b803205aa1cec2e907390fee17583fa87ff0bac1ff439b85d20e6a3a5c0d10e951b4600b86d08f630bec049832688a7057c2294451852618e2000c45100011ebe201840907e207343744719856a0af41f5406580ca1c622a4c5670a911eb62c4813300091eae1c3832e8f530b5416b81a48aa704e41e2449184ae087a1c8c39307221ba2229c453007d0c36186831088e30e1c1f6844084c3098401f4113807e044c130c4710aa61242022c045008609823d3c23b045217223d2c3f507a91e8e19886708f4307843a8479f8c7619041c586388da7159c369430d861a0f223cec2fb06251e6e17582e707b11e662cf8004859f0b3c16582a68f2f09043a847958032006c1ec479382960f123c8c2fb06511e3e17884088f1b005c00d83368f17022c1c383328f1305440c981a08f0f106c21c444f8aa6113c00044d78a9e135a3c2c093015911ae2a7846a8ec30d5c1ef802f055d142e1d5846188c2142a278c34106650ac627882b08d8b051c0be44b180f60db405886c509611d3e3a7876107890bce17982a28f0701b405847818a360ec23bfc48b07891df638e83c28ef70db4189477988160c4a3bbc091011e115a3bac1470e3d13f613b83c2896312c427e877383da103c1894771870e0cda3b7c09304010876061821c8edb076c0ea805289570744255803e8e47122c1e1471b820e0ec2295c42b09171c8c29544898e361222242c5510909119e233848a88e711cc01f4527810a07ca064c0f90191128601b81a688c7118c25044f3807e13cc2a9847088bf117c293449f8aa2127a370c6e107611dae0be86ad84ce1ab424f476985e2043c15282670d5a138a3b3c2f1076113b627682b08ecb02c43b1c6c509f91d86389849c8ebf09dc1e6475d821e02aa3adc277062d144e01380b089df01ec18a4141828205f222cc51305621164277475982be09240ff475782c20f5a3aac52109111d4e17882a28ea305840ff45278a4e0f123a7c16102ed1d360b081788a0f159c283474b86ba031a3a4c5770e8f0ef400241b380ca06cc029474585ea10223a1c22106be11023a0c3f50d2d1cfe17d83268e7b103421c473b828e18a227fc55109fd1ce611b85c28e6f064c10f473587ea100a275c293066d096e27582b084b308d4306425584b2096c02942538326088a0dbc25304a903ce1c5843881df03bc110822301e606da0e9c1d300a51cce03f81f28d370f7c34d4731830604bc0c246ed86da0ec2298c6ed0a611cbe1a8808101711cb60c981a28e570efc15f41b7836e014a394c15503ed1c9e0aa81f08e4b0a1c15442c985260cd2155c2ab05911c8e2a2855e8e430d3420c42ab855a0aac14182f88e3f07840f64125824a0d5405d425584aa014a38ec52b0a8a140238dc5210ac11c660d880f300a51c5e17282e705591c5629f87138ab6149a388c15303e11c3e1e6852708be14fc204470d841a1c2e1ab870987be1062383c35708310b2615682ab05920a1a230c4610a351c1610a84188e070bec18a448d8aaa1232380c5a300091b7636e84fc8dff1604002457d8afa001237ec5970cda014a37dc589000914a62a885288df3161400246f78d021a1c2218684868b0d5c1a286888deb12dc24d46f3859e0a12378c0050ddf04cc0f846ed8ace14f2375c3f707de1ba601f82b108e6155427546e784e60c7a372c34b0dc70dfc18e46e1899e147e290851e8dbf0d4420c45598ab21b762ad85188db71adc29f46d98aca14f229ac5510a691b5e04181f28983119c26045658ace159236ac5350aa215aa369c53107a91b4607a809a8d9f0e2c1d546cd870e10d2365c56b0977154425d46c98ad61b1e2a8850a896b119c25a46c58ab6120a2a4c549082100ae01f802b08e2154c23446c3810a07da360c363085511e626e845d807e117423c46bf86e60eaa35ec4bd08c614dc1ea46bb86261ae603681f28a070d1c332446588ca140a35bc55b0ab11ad60a18161078a0f5429286b38ace14c2358c4c7096f159c25b46af82660f02356c5510995115e000803f08a2155423944558002115c22a46ab8a8a14aa268c46709a11aa619b808b04011a9e2ad84fc8d4b01b40fb46a380020ac422a854f09d9116e000845d08b51a862ad84b0895711c42a984aa8d3f055c0f8469d82a6001234dc20f08311a66318863704ee0c42229c47308a611440ae80008d2f05841ea469581260ca20b1c16307ee0f5204bc097071a0914193840f0401) (q (ReplayFast.packedGroup 6 0xf7420c40b7823e020405b429f868e0d541a886390c7621ac31b405d8b5e017410a82110383215c316405d8b5e22ec31d805d0c720d1c20c877d02da0a642c1862f0c661efc31684450c820f8420d82f1079e10ac2ab855d0abe15842b284e30a52139428f8409080606f40e681c107e222e41c787d9052209d40bac29f02ea0f3245cc787075a0904427c0fd04d51b6e20d842b0db61cd23bec36d109e18da02ec8bb00ba111445c405d8c760a640b683230efa0bc4320879f089a106c02e477d86aa0d4431d863705f61df245dc44911731efc31648b7889218ea45ac4450f3d22ce24783d6913f227c1d4486b86da21aa3bec27705320c1c1b6877d0d3122c638183170c720db41a0863a915f110c32048ad87be1c82455c3f907e21ba2454c2fb00f61dea453c3dd07be18f4318887b85e20a2c43d48a585e21cd2451c3dd07b11c261a1870891430bc427e86ed0a3e14b202ec05d0ab310ac2ac83a880bb0d8c1b9836d0b9218dc040811f017a037402e8032913f1184192484f86c60dcc18e80810b910d6e15a835b109d2276108870691370d8c224863b107a0db41b986390c6e172419d8085063922662228640912f0ef437c489585e20eba449c335065e03ec04d489187ea0f4a443c4bf0976143c2b588868dbb1b7418844258846109223fc47f0539109621286e8911f0e2c3ec829104ea0a72446c42508691f2617a87c89117024c444c76f081e0c9a443c327081603ca442c40f1035220e17884068ec71d8c3ae488185e2102443fc53f0e2613f243ec10f04cd21ee1fa87350a6314c41e9487983e2185243bc0ad09061a843ba48758d4e1422277c27709dd21ce23284be90e30f0c38ec71d062121be29784a50fa913be03d84ee90db0c4c3b180aa90d70bec183869890d3104c18c4867866a18e235ec16107ea1af4101486582c61dda431c10701551ac63a886b104cd218636587de90bf1fdc41e485d82a61be223fc47f0a39216e0e587d48de71bcc18e48598d660f5a42bc233044e18523dfc2270f7d215619d832e836b083c34f4135836a04d241cc76f10721ec209ac135032d1e16013878489df051c27747b98eaa147c3dc40f181e2026a429c0810639214624784bc909f0a1418c484d881a10da425c143038a1d3a424c1e703d20002423c42b083a107c158450b8a161ec2422c2f1004e09dc1e187ed0549210e21a86d90805210620d83db0c7a10ac2ab855d0abe1acc29484e502df05bc1e2478185e21e04289483f890a146a3dfc233046a18543df85fc907b0e2c21a4315862a20ee3b180ac9073143c25f483785ea043437646eb8812101417a82ef0dd520d61b682fb07161dec19380a10755109e12681e5084e1b2c3b7483386da0bc421582a509c615723f2c1550df505be1fa840502de0f52125c1e5049a1d4436587e48493092c12484748147057405182029027204c40d475983ca1d62418c5750b9a1ba2417c1fb02f51ffe12d88130ffe1ba2416c27f105705241e44829844e08a430b482782c205ea22cc103012202ba1bcc45906f120961ba842a90470b7417083a8904309c41368310903f0b741718402903b154c0fb4141803e050209dc13b02ba05da40dc1ff0f6a08020bec01f029205f240cc17d025a05ea40bc09103ca092c10041ad880a10240d684f389e60bda0e1c1c302f9205601a819c902709441278472902305740f38203014605ea407c147078904f609e83c4901b032c04347e388121f8c17a8472901705dc003817a87e7000422a847307e613b2404c2dd05c6101a162c2c505860c5a403c2dd05c20eba163c313058e0c52402c27104da0c52401c1c90216099a130c0e101c610e208bc261022d200617182e108691f8e204840505de1f8a3ffc3f9086d1ff60a683c88ff7090421b47f987ea10d21b2c2fd06ca0c4a026c04d0086077a3fbc6d908091fd61de870089df0f24297852d096a11940f6840f09dd1fce32482be8fe3003c00680ac8fdf1d5428f83430f731ee405547ed8e2613823f5c4830d4e1d6a082c10f020a17623e3c1cb021e1f1c13347e9864e1f9e28384808e2b1c542024427884e03ca3f2c4270fbd1f1e267851f0996138c24287c68e1f0714178870e8fc70fc412d47e186860f6c20c47df87ea10da3eec47509a60a3a3edc48709ca10223ecc389071e1ba23ebc021021a02c23eac02702f901ae17f808f00d51f4e17f83128fa3129427447cf82be0fe40ff86cb086d1da601381cb0ed11f36393855a8f97121c23f82a08f930bbc37447c7821e0c3a3e2c13903e10c3e01382f10a260a9418783b08f87043c0e582668d4b04e435247c18aca10da3dfc7270df11ef6393854c8f771c9c38047b98f160eaa3a9c0270ea51ed60af87b48f6f13ec28b8317076209cc17682ae8f6b05743bb46b587ea1ad23c0c4850f0111e6204849f0a810a4616f8479052110fe0a183c481eb082c0f9409d81ea02720edc43f077107560ea81db043b06dc10e805286bb0d741114597828e170a2bbc1e10401159e0c88193098a014a077c04901dd156e2ce80048aab15cc00245518b2e00122a7c59b000915362bb80048a97169400245458af200122a1c58f000914ee2ca82be8a6f164c00245218016001228ac01b0009136e2c58004852b0b9c14a429785ce0a5a262c59500090a4616f8290851f) (ReplayFast.packedGroup 6 0x1743188161014218e41e78585052e027c44940a181260a2c0508329081e080c42883d6814322cc286409b82da22f402e809f04c60284318809b0c6e0d340e58419043218d4251831d063e0a0c11b85c906fa0afc0fb83bb02721d3c31e409b8b0618cc04d824504860ed422e84dd0c5e017405082470c82110c31d810f08e60abc1d9836d0146024c101816102ba0a3c462879110ea1e72051c1cb0b0618cc04d824504860ed422e84dd0c5e017445e80a10c62091c32084430c76043c23982af07660db431c828d06860cb434a801d01461d743db808b03f61acc16483d70c79028e05188c4865b0db40878483090a1adc28d832d07611a561a1805d015e022c0fd82c90c7a20bc29c83d6876b017404d82470c82110c31d810f0392008441b882f0a450ece02e809b048e1904221863b048a090c2c1862f0c6612fc28f8837021e0db425f851f076212e435b845d065b0bbc42342af881e079c42488c5003e1d943bd409b865a18dc04d8289014218c402e81cb07661904221863b10fa0abc26383430a0e18e417d869487670cb431b809b05120284318805d0b0618bc319841b076615c431e8293076a18e22b8c7df08a31b543a043b58836024c3c882050a221424363815f09a21adc2b58803104a10dc3c383f107210ece20d832d0c6e026c050863100ba160c3178633097212dc25d86b7098e15ac4128803086e1e1c3ef83f107f218f41c88450855f072c196863701360a240508631117a01743178633021e0db443e84c70992132c26784b70a0e1a9c24f851f106e1bb417683b300f2221434a83110c7209cc14982af0c7a007441343b3865a18dc02e810f06da21f426484cf0d4e1ee43ce8638865b028431888bd04c601740b6809f069a106410c832d0c82110c31d810f0396099c264871309461c0c18f432d80ba0ecc45e80a10c620d340b6809f04c6106410c842d065a23043cf43b388360ecc04d80a10c620d34149863d0666022c0fc432d8836026c14480a10c62017421c85710ade1304287832d0c720a4c1da863c865b024c3b7840f06590ece1c3816d00ba027c131809b014218c41a688bd083208641da863d052618e436586410d4a0ecc251831c8d970174049809b0512110c31d81cb065621f42688510876b026c02e828902c20ed432084430c76072c43e8859098d0ed60b0809b0512106c21c88b30ad9026e050863100ba027c36586390686026c320876906b20ed23b4c5690f561e1a1dac6370136190420d86cb0c7222f402e80a10c620d0c389832f070e10e42b7851f073218ec1da8755854e1c0e13983c28733043c381409b8d9618e402e80a10c620d0c221863b021e072c13384cf0a3e026c31b87ab0e05026e02e809f0686215419a839901351c0e1b683aa8d97017436586410e0612dc26384430f8618ea381c05d012622f42c1862f0c661dbc102815b02c2057c31e83d907da072c202854709a21294401826702fa040442484728d97017420d809308c607e60b081f90fbd1a9620d842d00ba024c191863b0f3e13c607985710ade130428788888143072c05044e7821e03cc05784670ae1128e04288be891b1f2c05743598676224a0fcc6cb0409028605082470c82017422188c30c750286050863700ba009c0fc83590676110c31d810f0ed221f413984cb063e12143c1435982da017404f8263117a009c3df82190532161431c8295012603041ac815b02c2151c31e83d907da10120fcc05d004e19040fc816108c7225c31e4359804e119c25280ad0d4a216a0fcc05d02f6030424d849f0116024c2b284cb0c721e1c43e838709e218ea050c05d004e22f4317863301421f1c31d84430c82106c1ac817b0182126c24e84a3093e12dc2b286a70eaa139c26581ff086e07e440181e707f21dda1acc41b00ba009c0ad81610c7a0c3c1f683d9051209dc15087ed07850c3e3fb843684f315a438983c2818305ec37a82048143017401385830c5e18cc1218247048a190440c8523014211cc41b87d8814318cc317858300ba009c40c85230a0a13a41238641018205ec24d84a3096e1d540fc884904f2080c02e80a1061e1f6213cc05d0a26043c3ec41f980ba01e413c80ad054222c4381808b0512219a060c48d0c6618bc2c1805d004e2064282824502ba07ec0fc88c5015a1204243846310b603040a4800081830bfc035831306b20ddc0604819848a090c23384a5105e05ec40c810b03f611cc05688c580e201e400048c38396009c08782f10812151c417c467094a20bc05748c18dc622fe11b85c88dc7021437148bd882a1efa3ecc4430c751c1e3ef83f50fed0176383862d00ba18c42d787d9113a215a45cc1470e9d1f66383862d0fb217940e5805d0c6216bc1ed863d0e9e051c30a82110f7d1c1e44c87d90bca0174318841b0e0e0f6c31e816107ea21041ea85330a6a1c4c2b583c5028e226c30a47078b5e085402e87070c611f6602e86310b5e0f7c10b8706853f217430a405d8b5e017414f85e4853b0f0c3f6829c853f0a7c3ec877d888a18b214fc641053e085c3df862d1172106c3be842a9173157c27288b88efb085c3df862d0efa22da0bfc15b027205fa14fc299053e0d4431b83550c760db4320841b117713fc2ae842a9173106445c83dd0c7922e622488a50c7521ae1ee83f50c791f6610b87be87c3))) (q (q (ReplayFast.packedGroup 6 0x1e142d847698ed2099a3cfc5e30466179a3c1c0030eca019401b871501ba0e0c395477d8c4a08cc327477783c21dba3b4c10f046616b23b2c0370ebf064c3aec13303411cfe30d82330c8900de38a80368e6303dc029471783961d3a01bc0370e551b760aa86c285e71c5406882f30e55097e0d8825e865b078436e875084bf075412f40d18326128c196831901a2088a196c193050a0b4409984a085e70a0c1c1831881b71844221861281af0b8c23980010396202a012c02505e5017e37980ad065a11ca01cc0d701b6017c01c4715818a094a387c0710fa51c1e1fa87148e0709dc36d46f9887206bc21a46f3821a0084057413f8d4e1adc09f46eb818a088229ac16107ae14e429a84c10ad61b9639e87508d5b1ab40bd46dd898214ba0d6c01103590abe01082ae8db7050c387406b80e201aa36ac8010ffd1b3640f87ae853f0b7414f41ad901206b2157c2f5055d1b2e40486ea87e70b8c1f9405b900e016a26ac26d09a91aee17188aa8d730b743e444538022114a138c27111090e46170839085571c5c15540a984da02a2352c5d1106101ae0f4806a8523004c14840ef808603ba34cc0850aa11a5603f8554852f006c14b463f8a4a0f2231cc09310c518ce0aa854a81430584050463184f61ff2317c61b10f6188a30ac2fb012621b22fec4cb04cd16163fa86908b070bc420d842b0ab215742af8561071e138c272851f08060ec41f883f9021a223a298c41b06e20d9c45588428a03005c00d8334852b006c14a44dd856e0a12230c4610655135613a827b0d4512c620d8434895b14c420144a38de60c7a244c22d0b95118e1fa885e881f106c383440182a6153a1e5c1f102a615f21dac52907950ece168828686cb0e2c45488750e7d0d3e13581bb0079074620d838b03a220f4200855883a307442b44341883610ac1fa86d30aad0a7e3e4840107c50916087851283c702041a7831a806700cc05d41c186ee1e720c2c5d3057d053636e83a88147028c101413f8ef210aa08cc14703c601bc0f640eb85e20ea2071c0310c7d02a622784d50501016e0d483b10756016c0758474813704fc22a405d828e0f3201ec1210232014a01dc713087d00c604d85e5038200ec04d85e500620f741ef84130c7a18c4122809b0bca017404f8585089218ec0a682f10c721b6c01e836d0c6d00c6018801d0136179405480e30bfa054437c40e38136179411c829e8153026c2f280ff0c5a06140eb85fd047221e2022c33b083100ee04d85e50c8203fc3be403181361794122809b0bca00c40eb85fd042608e430a885d03e100c644c858500ba027c04d85e50892084c0188637007a18e407180930c76160c317863308360e2c3528241049e09ac07e80af0902121428385650a360c9c41e83af06020fc43e44031889218ec04d85e5042600ec02e836d088a190420d803104d603f4054861500f601120e8c6b7085502a602e81d1008b02c4244842a80631114320809b0bca084c12086a5015218e402280310e621be2018c09b0bca017404f8709006102a620d809b0bca21ac187403b8152026c2f280ff0c5a112431d836d088a190420d88bb037a026c2f280ff0c5a0d0430a84490c7602a401d805d00f6026c2f282130b0618bc319836d11521dec1b283170eb618e4205827d0c620d0c22286410856155c2b085650a3e1ee441b80fd11561fec13543418136179407f862d042602a40e883410c721124384863b0c620db43ad80a90136179407f862d04260d0431c87090c62140435581f102721d7a1a0c0a90136179407f862d03a20174049883b03a20bec3bd88b683a3026c2f282130d7102a631b80a903a10cb603b806f00010746196863a8153026c2f2805d013e16141a080a90c5a00f4222805d0c72024c1cf81bd0c821e7c20d86a5048209ac07e80af090212142b2851b107a10041d7414d8136179420c8445114e190201ec33b007902a61a087be8077026c2f281c1065a18ec01d80e30c720d0c318833b0c6e01740488103015e121428d836d0ecd00ee02e832d0c76040c07186390122026c2f280a90c6e0db401d80af0c2a120c34d86a70c621a6413b840b106502a604d85e500ba027c2c2803d915a10641ee829706b100ee02e832d0c76040c048803b007a026c2c1862f00f60db425880a90f7e08e40a6813f0906074435384ad06260bfc22a4341813617940e0c213041e0702196c09b0bca1124122c62d01ff1efc107885681c7038c207805d0122091407f863a848b040c1c687e9015d03fe071840f00ba024407f80af0902141c1938393115d03fe02e8101089218b2071c05d01220914240832d015a02bc036810301fe038c31d85c910721b9431b432d80ba024407080ae848b017425b876f048a094444c862c855f04340e687db015d026e04d8462814705c4056409b813618b402e816101460abc1a9834d068618ec31b863905f60db4049832d0c2a082c35d84fb0a0e22d4193432d81260784454887304050abe04d862d055e18542228641065a028c20d8161013618b41fa884107aa14d42b5889a865b026c316820b08310abe15781e1013618b4222864108360fd40b086bd07aa022c29a83330ad61b32157c1e102c2017431c80930406090e25c8713101d028e02e81610c62028431c80a306760d0431b88450c7507ee10581f08147) (ReplayFast.packedGroup 6 0x1ae02f82bb036a013e09a821e808f0aec15983eb044e08cc11a82370c6a187c30385d300be055c2ca804f008e07dc2b3822300cf033c0d3405f8bde19e4054861f00d6017c12080a90c3e08a4071823901ae181a02fc05f0cea05b404683db08261054054861f03c2032c02380670aee02d404585b7023e00ca033c0a90486187a02fc0a90c3e019c32484450cfa106c02f88610f41017e0a7853d0936019c32480a90c3e111433e83f502c2078435e82410c92111433e80cd0ce602a430f82e705d2022c0a885b700be024c3d14151819a19cc0658215023e09ac0de817b1106007433083570175053e0338649088a19f41fa841b02c2033433980a90c3e078417382e9096e15941848203107a022c3388331068e017c2db40678152019a097c77f08550336054861f089201aa065c0a90c3e0acc15c82bb04760612054c0a90c92032c11a8606819702a432481cb008e05b402881df0b2a013c15d82b307d6089c07180cd082a023433a874f0272032a054c12f0152181a097c16d025e19d404683db0cc21124339820b05720aec159823d0e060614293866c825f111433e83f502c202a430381c5080a1b4c29e411590fa131c25b8507111502a605481fa81bf09dc45d831080bf0944127805f004e19841a1834d0ce219b4049836480bf078432c859105b6037c0498147022a057402f845f0905037e17382e90ce221541a180df0cd904860368876822b080c37a817881bf13bc33040b58ede02d433840d78e6e1312066c7270989032e2b381a2817f058410240b585ce0ba435440a982aa1312046c0510f360ef40b5408986da14ac27e406b84661922034c0630989019e119861e80c7081c388404d808a1c8414a403d841e1c4201bc3bd001100b607480aa80531c1c1e24009889e0adc0688003032600dc00481d509221e240d281a10f520b3409c815507f600f412081b7024201a406e806d011200b4014804d0c4e18ac1fa83c508361f04292404d8eea12bc25984b70d561e841e6868304ee199a01ec193006e000c0ea81a102aa04bc22781a5059a1ea4068834f0376087401e806901ba02d404440298bf217c42f1841b078a0784292852f0a52152425a855d08560c2c38f4009889e000c0c980370e6e1d7c032800902a2074c0d380c3087100260018737006e113c014875f00ca03442f885e70ebe06c40de82410582064c0cc812b0bea077c0338133034e0b5406e82330bc601fc0f885a9043600242648267021e110c2f940098bd217b438986b7078a0f0c27e80090bd6053c39884970be60db4423402982da113c16080d10006064c01b812b0196018c0aa81a1034e06f402682d5059a07dc0f8821f044601b4066807f0482097c12a80bf0436015401485b10c96191c321865102c21d3c0a484430c9e0db409f84b90a6621941024029848200a41e2852f0a521344252854104ce05dc046887d00d502363a785bc80d7216c08081ac805300a42de868300d61c4c1e182770cce1cc4345836d027d01ae12084c910fa110c3454029829209040b08029098e132426584cd096e1c4c35b849f09ca1d4410283c302f6202420481e9001e0a6c054402982c2099c01484b90a6612743a882050d2e0f5c0b181e9001e037c13780d68053099c0b08713078609b401484b70d661d44102869702c607a400780df05c6115a014c713078609b435b826702c2126c29e817b10121014204800d05360fbc1fb8115097e13040ed80a900520e9c035842906f20c142084029801a10ac423840b08da117423b808d005102a613680a908b601ac42341db84da10340f4842b00d602a208ac1610ea208140f4871680c7000c0c9803705e60dd40fe81cb028e018c3158247081d018e0018193006e0bcc0fe8375028e05840688621089e04e40d382cd05aa0ecc0b681a1009a087c111806504aa0374031806d011218a408a877d06da076c30d835705520a241eb813f0a650bce17981cb04660fca179c2f30659113e38a872a87e71d3c3134375827206840ea81470c2d0c2625b87a085ef12dc10241fd828e189a0edc6210396110c4408624822b1d2c044835503b501ae1b68375039601ac292852f0a5212dc252854102f6202c20481fd05ed01ae1b6836906ea072c41683090d5a05ec24d849f096e15041028409080a003c06f82f707e613e4035849502290c2600683090a8e102417b84f709ea07f42358455109212fc01482ff011e11da184c00d09a2130413383c3061207f417b84090a7a150423e844f08d200a4052820488fb07a4035847d0052037c2358493022907f600684f709ea11ac22a88490052023c0fe473b80f60db421585630aba12d427f87728e630d4c0ed443985aa0362179c2410e6d094e359856511221fe414487aa83b31e2c21c40d1877a034439b41d380061e240ec81d281a300dc0c9875d04a6000c0c980d10dba075439d82f284a700dc001878903b206c439882528e771cec2fb471781be035a179c6530d221c5c2fb40d181a20d34179432d8ca2185c196880e8beb17e420785f481a31cfc1a580d08e7f1cfc1a880d08ecb072c2f1473f8e6e000c3b2825301ee06c402981d9032607540de82410ed21b743c1806d0f0a1cfc3be47858c9e1e14326476986760bca39fc769099a13943c7873e8f0b1cfc17884090a8e1344233879f0ed2)) (q (ReplayFast.packedGroup 6 0x4c00883d687830fa409b83c081cf159425b83f902be103a072c565096e039c072873d040111ee424847a839f1c442a641118222073a23cc24f0f9d0ace00982b285a70b4c142445d846e087213cc2790fbd083610687330d3e1712225c2270b5d10e611a822709dd10be047863c874f10b4006826308950dd611b82350b8e17ec21780fe801b003442b800d0bd1040608085b6801b0034162c20f046a0f2a0bec4f704dd042e260808b017d023e00485da801f11e4362400d8bde106c0e585eb0872091c11a82270062106c11b81cb061e0fc41fc817d001a20942158369011e099c080810b0d4a15c40078374811f131c26484b70e2607a41d381cb08360c3c1fc800d08560da441283f1011e13b2006c1cb0b220e7c2b1855d0abe134425284ff0a5213941338409020200340bd8011014e07a613683c282fb072c300857b014e2094215836909da0ac404782670202042c22e408f898e132425b8713105a04f422a808f03d20802053c5570ac612dc26884a504ce05f4080810b097a11ca006c00d014e0b1427944398a5608cc11a8227046e00c421c85f58b8e171410887bc8bdf08dc11a822706f200c2279c021004e13ca2f5c8010db220222f4c26f046613e22f2c24d0bad174e11b85da8917122c2f945b7821611ca2ccc5d90b2b0ae412c4591885a098c2264577846a08dc3df837907971a7c1e54571806e136a2b3c6c90e7902c603c80b089eb08dc2d382350f7e07cc27a85aa8a5708dc2d38235044e16ac01880370aa913e611b84f7885e171a27ac0370d2913be2f2823706f1133611380e2898b1e443f380ac897f12142fe437986f2170a0e7c1cf05ea1b841334429807a06d42be40f7885203da25ec849103512ee34a85a685cf0b9c1de85bc8967083c0f943d58466053a1b5c1ab07a90c5e1b58316895f08dc2ec40b1803e02c224dc2b90bb1125e39b854c862f09f418b44958c6607c2249c4930c25011e023861289271cdc2a544918f221364147448b807a156a175c2370b8e0bac42b4305860a175a197c20d065d11f611a861088ef08d42e2446d8c461c2430d446b8b9e1c242eb4165870e0532096c12d02c911a6388855088530b8c170843a85cf091c173842888b710ac245805c81d70e2c07541d9896e15940ec85768447089c01840c7843e031c11143b381060eca198c4b706621e2c05f409b846e026c2ee445783d2114a0a7c23b029e172a228c2110b121bc207bc6bb084a10da039c0730fa5031e07b80c685cf0b9c2b8840d0ea110e60ea843885cf12ec2b584bd091e058417387de889f0f6c44e44398bf610be01b86fe8853091c1fa84510875003e007800d002203020eac07f0765053e0a781d4881f21340ff43fb82aa1cb2174c2e901c5026e11a8611044e026a1f9c227053618da1e6c60f0e521e621e4c72700090ece10881f2874f003c008820486f3065c2f0414f829e035a1bac41b104a1aea1b2c5ff0fca07da1a7c1550e010cde13b8602866312dc2b286e4865f0cbc0178308865f020c05c81f5002e1a72196c12701750c3600a80b886171f3430643098106128a182c5db10f6173a180c1510b8d0bce305887b0c050bae37f803704dd002630780090f310aee15d862685d30234308415382a61542173c42f07a90b9611b85de85b709dc38e83c8858317741a885d4857f1a241a8867e80fb0dbc03e879c85770ef437f42b9806e156a159c2df0fb90a8600780130f22166214dc0370aa10a461ce833684df08cc11a85fa84bf09dc38986a7061a1d6a12ac6d70d09093601b854e84871c44380421d8c2202342ee41fd808200120efc1cb1105076e1ee83df052d07560f58829046618b2035c06b0d15074e3ca874683770a0c0bb40d18bba038c0688610836f140400241b185220a82068c0d10e0102d61b680b4835b01b40d1c2730345069622484450d1d033606680e283470d8c18d414b8296051c2f04197806e1512023c54b006f011c01b4009808e0022068c04701a10616023876c82ef011c15f4065808e01920b5c04704a9059e02381b680a7011c0294151808e00dc002414f808e00dc37d41358472184a06bc233047217fa067c23b0466172a066c0470bbe00dc2a540cb84e60c6a05ac8bb0ef502a61ee83db0bd5026e071808d808e00dc380406b877a156a034c3dd042e1b7a02fc38b110d014643f8402808f19e4023864900be0144224867280bf011c046864880a3014402f82e705ca106c1fa80690ce221ec41e86610ad20f7c389806b0cda0d343aa406b883601441fa80690ce220f42b7851f0a1e15a4353887b0cc2017c17282fb06da20d418885b704e61d82034c2e705d20cbc17382e910aa19b420d834301121982028c05f008e192410986590b220b9c16d82e90cea0f7422284190cfa112433980510ce221541a383430cda16dc330836d0b050146023864900be084c17583dd05ce112433984450cfa106c20c88a302b619642c882db07160144215837106da0d9c3368351069a01a42db86610c3e024c17881e10406210c25c83f10e2611ec2768631078a0c0c04d405180be011c324821305d60b9c222867d089219cc1c5841b1146059c32c859100a20aec2ab85610aca147c3c3883d0df20904128824d07e218d4035821f0c3e065c0f081d70a9209ac18080fd0d720eba046c4450cf9) (ReplayFast.packedGroup 6 0xa0c0f1402b86be0322003c09300f6078427d8505096e141c25a84670eee080c3c881ed015a02ac01681ab0146001c02b802b007e0a2c24c812c81e30d1c19a40b3816603c20dac1bb063d06c62c4817184661602068c31905060342096c171025906a60b081a88047008c08680ae835310442608202833f10c42a44165833e05920cbc6dd0df506461b6841b07160bec02f850b0f620944127810d0a1211cc353877b00f211ea0bec03d0df504ce391842a826310742154097812e0f3c1318211088607540f88139026604c4002854d0ab6005c00a804100920dbc09380bb068e0d5c2a7858f05f60b6a099c21103e2075406382bd0d5d025e04b85b9042207c40998550812f02340e5800902c2196c33586f7021e05f41208267098e132c25b86b3093e202c04b417d879e08d4304821f04421cdc0c880db088203e40fe86fc82f70e2c195416580ea18e20afc0090d0e011c2e040e9862213ec25b81ff0406090407484410d7205920a9c33b063104a63598740822310d421d81a908490406084836f037e1d9a07fc0170619026e1328112811b133404d808d032e1ce204dc2330135029e1cb817d014d02fe19d81008137026c05f80fe820b0dcc3b34101841e030612a8044817f026c04681b509f10236046823708ed023623e826f008e08d42f0820f03e2149c0a940478012023402382270c81011e046800905ca02340048235008d02c611b83d6811b023417340a7872e0cca04bc1cb02c21ac405f817b03ce0084432408d844e038c0af80c1014e08dc04680970bb217342e881010bad025e082808d006e0444087836d039621f426384c90996133c25b85070d4e121428f88210162201c04b854e82230ae4082c235011a096430586010c0a0406087836d0126072c088850b037221f41c680710201029e11380e3014e026a060c15f044e038c04d82c5046a08dc1bc80c1046e023404f81b10bb217342e8810506da072c088887d098e132c25b86b3090a04a405885db103602fc0f38864836303040d88343011a00dc15c810f06da072c088887d098e132426584cf096e1a9c242851f01621bb4403827105da0c443bd827300da07cc20a8515054d06c611a808d013e09643008605021e0db40e5811110fa131c26484cb096e1acc3538485093e04a4058860f04e202fc3bd881110c9057e221809a818306c4060410180f2131c22982f681830b1411a8237011a0de40e581010b9a15d42e885d70182173a080c379036e072c0468037049a148426d85370a86030617d8093004e030408a815f02ba04044628277062906de0e5808d0c1615ec30086030c0a0bec0498027018204540af815d066e04044628314836308d411b8443014e06dc24d81b1011a1f1c2e741b1864600dc0d841bf84be14620dbc08d04b21f1c30141b18a860db4087808d004e06dc13b806d03ee04e412f876b0906127427081c9037e11643a681b083731d8c3ce41b786da09120cfc4830d4e065603a81c0812f024c3b78097040a1bcc22b412987b60d0c149833501161b44102822102b610f41ec40dd880e11c41d7408f83ee023c0f940db87ce06e41fe40c385fa0c4a016c0e10059023617384cd046a09040048493011a090411b81d2811b0904110821f03f206440ca873701861bac06d8235046e09940db808d03ee067c1a781f3073e098c04f8005008214ec09480dd0a2a105420b82cf108a150a046c1b7013e1b441b6806d011a086c12386150a9d091e03682470a8609163f58244848f1ecc1fe421b80da0db42208387073204fc28c41f98482087c11a81370af9074e11a84970b89036e1208235046e002424980db043a1cdc221855a81b7036c30641b786f210a410e417388362002085c21b03e503461df81768143189c1498622811f055c10d40098012026a02fc09300bd00261198009011e103c1a6869b06e9017e1c5805e801b04cc3cc400981420024006823310ae08dc0db400d84c6003416840098142103c1138235046e038c1bc808f01a2027c1ac829305120d0c08580850d860c7c09c8273048e0024198863e8217176c12385350eae0e1c29c810b0665028617381d301a2106c1138235046e038c0508247012605cc2cc41d3887207e4047841b0396091c18783ed07b6074a0fcc08f081e0d3420d80d1044e08d411b80e3085e139c123809303f20de202fc05f0ede159c44542d187aa18820bec6d106c1023e047809a82e70e2c278408f8466023a08ac4bf015d023e11380e3011e08dc0be80a7846e08d42bb820f06f1023e11380e3046e08d420780d1011e0cec2808301085a098c226833b08361b8c12385750b9a17142e881cb061e0fe4053842b06c60c6416982850a9a0b440aa8193034d023e11b817d046e08d420d808f014212f42ca838b048e024c1f4805f022a05cc10244bd8b9e176401383e881431794305408f846e08d41a584e7097a028404786e30e91139e37185d6836f09bc2e3833b006e06da180c30104dd12f637185ce881f00341f9c2350c1208dc1f985d487d3091c04984e6874f00dc34c40d181a20b9a06ac2d301a9032e03680ca85cf17a442b429b8c120a6c2ea425583b6224a068c3a704aa0b9c3428235044e08dc06842e78422083c2d482e70aa909561f484f5074e09521f4c4f503d608d411b87330be90f5e11385c88027)))) (q (q (q (ReplayFast.packedGroup 6 0x65206ec06b01ba1a3c004864f0416122c35a830a81bb01ac222864f017617cc425860d0c9e156c36e84ae818b00ec24e40bb82da023205cc1f9043d02be19c81be811306ec4494065832600dc06340538e6e001200cc019002e03bc135400380060542028c0030791012e00181dc8093000c0c2404180060192016c00302d5006e00181b28033000c0b340178006014a00ac38f04c20eaa002c0030009002e1b6827700a2102c09940038006168c057816d002a155404686fb00160064074400b8b46104c00540158b46002c20980af0b46085c001800b07be150c06e855b009601240208015002e02ec07e80190a96053404488a10df9006600180af0b46002c1ef8543003203742ad801b002e21ec062400b8032000c06e855b0b46006c00b80b9029a152c005802d0a8621ec078402d801600b406e804105f2168c00d801506ae0ab2005c003017205342a5841b0016037c2a1400b800602bc2d180b9042615540a6854b01ba156c02580490082162c2c9800b020222b42a781910df9037e00180dd0ab600641fa801b002e0bc443d854f0ee2210a05cc0af02da000c05c4019815e05b400185a30096006c00c81b703820f941ff814d01731bec092808d0aa902be06e85a30082006c00a8003017202bc2a1834d01be060c15540df8006045406e855b0172037c2a7838b0a8a05841fa84b10ada123c3d241158006168c057854301ba15142a584450df604540e58415030622e43a787c50dfd02be05c80030532037c2a785a301ba156c016801b00320bc405786fb088a152c20d887b07160a142ac836310860fb4434817081bf168c00d801706760cd2057c0af0171031619a854e815f098c00180dd0ab6168c00d8237036215340ea855506b202bc2a740b9800615142d1804b0092010437e81410a86037c37d80470aaa07f42a782fb018a02e420b81f30361031600180dd0ab60db437d80470aaa01b418984ff0a3603140d8807f0a9902e62d18015002e02e410881b083fb000c37d804703fa155206fc5a30036000c00b84450a9607fc2aa80df01e303c42a740df8836000c06e855b06da0bec06f41ff80060374422855a8283010402580490dfa000c06e855b0b46162c2c9800b02821bec222854b03fe0d0c1ab854f032215520ffc02d01ba010417c801b002a1c920a0c0410096012437e80dd0b4600b400d80150006011c2aa8357028107f62d1801b002e03c20fcc3cf0781036e1e780da801b113c00641e787c200320f1c3cf060907763a3800c815302a4006406980d200320e9c4eb001907263f0800c8383228c00641bf859200320b4c169001906ee149800c83730ef400641b787ba00320c1c3db001905c61ec800c82af0f3c35741278776003207fc3cf052d02be00186fb011a072c01380ae81d311142a5405184ee0db4438402d856e168c0258003005a15e406e855b01fe1bec004854b011a15cc10b812507ba0f7c00683fd0b1e022402885508113168c0248041002a005c1a8872f0659014613b82f10b16002c1b68089053a0144206840b083e10741fb83d101d104962d182170096010400c8015030606040ee8157036104562d180410036005400182ab069a06da07fc00301ba156c01685790b46010400d80150b16164c00580ff0b3604542c783df05560d341ab85510aaa05340c885a4822b037407f859b005a15e42d180030ab60adc22285a30096006c00c85a507fe21ec451859e81ff168c22280fe8203168c020801b002a0f7c1a182aa81ff037415a80490036005c14840dd8b460374224858881bb000c2d180090886152a016c5a30006049437d80090a96037422185a300061bec07f857306ae0adc02580410036005400b82ab07b60ff419a85a307b6003415a81b90b460d5c0248041002a005c0168127082a02ea07fc5a300960124020801b002a011c37e8283069a0aa4165831881bb168c00181250df600242a581cb0036005c2c780ff004e0374020804b0092011c37e85a300060d2c19d855b015e166a06ec3350b3602bc221859c815f024c00480030a960bc408780af022a121c242824109ca146c06e40ff8006049437d80090a96168c0248041002a005c2b9810102e2110c10880bb01fe1a540934171800604940b886fa820304042c741b98362000c37d80490736168c004854b0096110404b825c8203000c2d183550ab60d442a881b10b46084400186fb03aa07c42a6813902010496092814d888a168a092c2b50b4606ec0dc859f07b6163c2248003024a15542d280490b16164c005855b073a0bc43c6859b01260e2c02f82510b060abc29841258b46169402480150006005c092855b073a0bc43c6859b071606fc1a8855104ee0bec1b6814c837f000c2d18017002a04942ad82150176047c2a6841b06e615620ddc04b056e0ffc00d801907b200340dcc5a502c21e9429987130b460f14407813903f616020dbc55106ae011c2aa41ab80da20720a0c28705f20aa2065c0cb0549044629683c4821311943bc4105821a040c35d40c58212041201fc6bb02221012006c00d007e189a051c33d063900e60628038801b003432881410146174a0a0c00d0ca208d41e6400d801a082c348412d883e0d9c21540e7838a0502064c24f01cd003600681f08147021403f8683008e16f201fc239047608a4217402d8706) (ReplayFast.packedGroup 6 0x1c243054135915a184206ec5fb001e1844222861301ba18240b6814b003a04a43018027012e117c0e6849d0d8904a61a680e881bb003c03d8190800f001c45440bd883607442314097801e17ec013816d03220bc4300814b08be120c24e84e102f20a9413d8459024601bc0338876808b003c05d85e103960644087802f826a1e3a007c611031e184402285ff088a184c20d85ab042a003c304836d005e1784005842b0c06155c2ae855f06ae1acc29484e502de03a2022c5ab04c6095400786090c22002c113860301c609bc04b800c801f16ac308800f0c2611140ad85fe801f0114308802f001217fc00783b30bf5003e0ee85e1001e00760948525101d003e10a841b06a2178406e81830c060bc40f0823b0b8a047c05b80bd011600740c084b70402090413581bd001d0606292855700ba068c215404581021714041823b0bf500be308802f07be180c0228613088a06c42ff800b0c12056e1d9826e808b067c308802f07be076c00485ff03ba0fd430182f105e60d1c20d87ab108500be30882170322067c0d485ff088a184c20d815b0c120d44022804d0c1606841c5802f07ea210c17682ac82b71114309821706da106c00583410c0610ac0ad802f0aba060429485528353184410b81910dbe182400586030e1a09ba0d0c44505e6184a0cfc611042e067c301835703cd067e30880690c12002c0c8c611031f06c40ee8613001217fa0c2c5f7040e090a0b9c1730c2505de1a285030cd105160ff885280c7018c2a6409586060254193411380b2044c1d540ad8aca067c147883d09b2108c06c4059875601641d440578156015c0564135804e072c2a384d1105e21f2066c2290476033409a4077828a01dc38f4109826204f41e1882d04fa053203dc36d00f6051c08881090e7505ce108849482d706cc18e40fd86ce03f20b3c20b08d104063ea87d10ea5010614084d7008103be0e5808c80571154015405780ae0402052c0a501dd05460528190800f0294003409b814a026a0a6c0a50d45044e052811282830294255413f814a1352099c0a50b050496052853082470294229411b814a09c208cc0a50fc5045e05282488203029408b40fd814a1ba206cc0a504b5034e05282b080d702942394067814a1ed2020c0a509d900ae05284748037201417d82c70721005e03f80bf02021bec0aa811903e202942f386fb006e18b4095864300fe16c42c3806d084204fc37d8155002e019c329801b024a00dc1df817705b20b3406c802b082e01aa00dc203077e1fca00bc6fb00fe16c400b80fd006e18b4036842106da02d4005865308560bec32285610fde193200bc0d30bce1bec01b862d02aa046c0918017031e0684020801b037204cc10284408267092c32a4067814a04cc2f386fb006e18b4095864300fe16c42c3806d00ce108409fc36d016a0bfc215813f0aba12e42418529102e1d643eb8473105a0002033c64d0466086c15e82b50df605540dc81f906c20fac03341338df600dc316842105f6179c03f85b103ca024c0d481b8824b06e40fc83bf094205da08cc1010df600f4329410180fe02fc023807f0aaa00dc22540bf8b56011c2ff40a58cee029433582e30202197c05f811906da096441185ed0a2e14742b284e502e619ec22281df0c8d02fe05f80a50cd605440a685b48203061430e80a50cd604040a8889d0b6904060a08182817f061430e80a50cd6082c10881b4814b0b8416f811902ce197c05f866f0cee09742da825f02d60cac09282dd0546009c05285ed100e0404099425d82ce19dc0c2861d01060d4425140bf8cee0cec0b3865f030a187408c82df05ba02fc04180a3063e0d8c139847f104502fe33b81850c3a16d412e80bf0bd909760b3865f004e059c32f867705be0b7409282a282cf19dc0c2861d02ce0ecc2da416782ce19bc12e825f823219dc0c2861d05c20b7c1058647021e024c230880684bb19dc1a6814101d1059e04f814102ce19da08cc67703ba06c408c41b58c8e011c2da40e1824e06d201fc81f007d026e070809a84b305040db4255873e1132126c39f0709091e1cf839c848b0e7c1cd406b877201aa08dc11b00d508ce1ca806a84370dec035420f867e01aa102c3b700d5080e1c0806a83ff0dfc0354123824601aa0fec35500d50776224806a837f111c03541b3869601aa0d8c44300d506961a4806a82cf06ec1ac4125824a01ac17082e309be138c2b2851b0962059c403419586a601aa0c2c2330c8e0614222867a830b0b8417182dd0836210a099c13302a219aa099c1b705c20b7c022866f026605ae092806b0a0e1b1c28b856b100e05cc0b3c10f0cf611143234151824a01ac023836d0c8e208c22285170cf615940b9414d88320b8416f82dd06a20d1c1aa866b0cde01ac1b682fb113d050617182df05ba12b2099c0930655049633b84430892046633d80090c8d04060808516822b03fc1ac41018d660b7c17183d281e31acc3a0804a81df07840a381190faa00040e6881281bb085436f406b81ba18ec346806b01e1037606e823b01dd03c6114862481bb176415c80dd01df1894035868c81d3060c20c40dd8472183201cc2b506fa00e2035c06b0b7608442ad81d50e4e176411e860c80d7122c06e8681008e193c03580e90d6a183410587cc81d303743408047034a193a06fc3771176)) (q (ReplayFast.packedGroup 6 0xc841a6841703ea13740ab40178362077408080e300ca195420d80170c9606cc06f842b06c6001418c804b01ee09cc120827881bf10a42f380f10aad005e0ee8065020a105c1b28655085201ac22880170b960ddc20d85e701be10ac32685570aba1acc294874109fa0224322410583ba0194183845103e6021e00b808680cb0024032830702e6057a032c0090d0e01941724101844e07742288109021a04040328104821b08b400b85ca821307741138364820b089c244410381ba0012080c15f0c9501960ff808502d5001e0328006807f00fc00340fd874e001a028c051000d03ee3dd8006806f00dc00340f98dba001a07bc737000d03be394800681db075c00340eb83320562072c1a7000d03760aa800681ab00840e140cb87f6001a060c22d01c502de11c829a8167169c04985d6808b088410f80db0e86011422040af838a1012029c053000d02b635a804a811f023c00340a3804618a204ec093118a124204cc3390111000e0018006806300c4003409586da198a046c33b01810196002819306ba093416a82d7034d00c60188065044501e604685a88063019403c803080cb00140c9835d00c901e601f8197091101ae22885b0807f082c028403987161594283883d012e10ec206840b015a0c92017c0af0da20882012c6f900b201aa011c0330c56002430b81dd004616b401f802506a200ba011c03f004600be0058620804701e43118093006618ac01f86190afe106c01784df09d2138c2b2803908ce146c01180790c46017c41e80eb049e0fc41b880fc80f30cec012402f806618ac20d803f013e002430b86190afe01e43a985e3042602540f3833b0c46017c1c5817b04a200bc28386c7021a145c2b580eb107a0dc41b386ba812b00fc14c80330c5604543174079813e00fc14c80330c560a2415d83590c5d01261b6842a807f00fc30d83430c460d3431080490b5a0654019862b0c3215fc0a8407180f201c2024c61b06ae00fa021c03b0a7d00be2308894804b010c01f80250b5a18642bf800b0c4200bc30b84450c56106c072813306e20d9c02485e30426079a024c363007e0bc430c857f004e012404a81051085025601382f1112a148c28d846709c6032c289404986c600fc1c3838b0c460e8c42a833306320a240458273091900be08780bb0bc61d940174025804a010e0ee81b1014500960128033888a0372012c03f001618841788095053218ac12a841b01ca08540f385e300660094311838b0ab20d8c1b985c7023e02dc040809d01aa0c6a012c215083600fc005862105e20094199809900860d8c215855f0ac2139428f84030f1e10cc0de884f0759010e18e8319016609cc36d8007009209aa019c03306b6091a019c043023a03ec01940a38c2e00243154095848200fc30c857f05d6185c10a844503ba18ac20d82f101ca079c2f180250c4603cc1c585690ade156442187130a1e0dc41b383f1027a025409f882b029900960058621083618642bf80250ad21adc215836306e6028c04085c6804b0bc420d84370f0e0fe41c38389071e2154144802508121b3413a837108561574271852902e900963c3838f0712106c21b83f90a7e150435b84e308560dc401280f681cb00fc14c88a50c5e0386129853c807f00fc06ec2eb0c2d02fe1c9801b118a01aa01fc0bf0426178c01f884b000e0584070862101ba1c4c1e1827301ca038c22281dd0c560d041b984f681cb1adc21086c106310376299874101b9038605f82130bc600fc0b080e106820372070c36d03b900fe01f80dd888a18aa050c36d0d4e1c4c35b870f025a042201fc0bf042a16b430d80a10426178c30c857f007e0772038c071029900fe20d809300be0e2c1278251055e0acc19585090a1a1b1c35b84e50ad610ac0968371007d028610a86230142224a05fc61b01d2111431583f50836077430d80bf0c4611b42f181610e820d04299836306da1c4c31083c304e6054a05fc83d0ada123c20c83df0e82178a031c063017d035e41a85de817f08a42e3409787122232048c1af06d501be0e38744809f0e8420140398206094401c404d86e61c6a022c0f9048900e604880e5071e03b2007c2070795001e308800f013e001c02684450bfe02fc05d80ef0c12178402785c5010a0114113860301c60d34361803902721d3c070404f8c22013422282370bfd0136003861103220954105804d0b8a013c1b685270c11013e0038611032209541058613083610ac2ae85290aa607c2026c04d001e06440838373000e184412a820b0c26155c2b086b30a3e1d9c36786030c161c240e487410bc101360c883730c26106c21540078bf6035c00785fb0322184400382130bc2013403d8608809b184400382130bc2105c2228613001e17ec04f804d009e0d64007841b0322180414481bb0c061d4c26f81d904a2051c3a984e9096a01dc252802702021c7c0bc81cd00dd013e027860a80df01bc091404f8c221114309800f0bf6064402f82510126078420d85e108f2052c1578097056605ec22f8508809b00742f04007801e17ec0c8809f0c2203742f08007026a18240268115034101360038603001e04d4304861103220bc422286130836079c0db833b009a182c1c5805f084e210c12080e307da05c4093804e826b0644003800b0c05001e308800f032215ec09a8609000e) (ReplayFast.packedGroup 6 0x8dc011804c8067016c11a8064800301ac02d800100ce00fa000c00100b608dc10680328003016c11b800080270b9c02d400180d2179c00085a90006178c00980370046042a034c06900d708d402d40698002016c1738069007e00bc02d8023000a0c740fb83210b7e069409c827303960f1c437866880d3016c033c0470b7e0014173406580760b9a019c0030dfe00cc42b400d8d6e1c4c1e1842b026209f420f8421001900061ea80a30076000411a8652800f08240034063847a001e00381f280830b0c020405b8ca6016c1ea861680b7016c002884b00950186011831c80bb08f401181f2809f093c1288467009d016e0be85e6800f01fc003401d8882007202cc1bf0039015e12b801c80ab111400e404f8fe2015a026c005011d01061368040808b001410e40018362000201dc005007500fe1f9864a800708c40038225045e000a01ec239014500ee07d82090076038c22e8652807703ec10482270ca5000e00180e28073001c11482e8806f179c02385f0804b094408c4023810a001a00cc5f70027006410880128033001400c82350bcd006637781fb01d60012009c20b00f2179a008c4450003004400e80090032008c01b841b0092155c2ae855f0d66159429484e500020fd43c9880f00261fe43ef8735080a0e3c04882f50281000600e80370022106c02485610a3e157429484ff0aae1594283800b06da00640118039007a00ec0c180a903d21634332882d027a0e2c03980150002009201ec009013e05dc1508015071601f437c8112807700dc38282548073007401b80110032008c01c8255068e1c1201cc41b00921574294800b101e02a201bc1dd003a00640118009029d005e0cd838f053d004600e801106ae0d441a381fd0cc60afc43d804a802300740048011002e192c0a2801d001211440678616802f0774008c011002e038c01b823b016d00de00c80228023095401c801d002200f4011841b007610ac2ae8529002e08ec11c80e3000e020401b85450dce017201ec21502520c2201dc36306e6214c0034039803a01a4008c3f5083600441e185250a5215942ae8541086a013c215401180760fd420d827304da00e421583410aae157c2b080110d661594272851f017a00541e984350fbe025c20186cb051a0e94269805a8077106c452853f0e261adc1e1842b04e600e61b1837306360204003401d803a03343154033806e001a017c1ff000d009e0018006803b1a4c002801d046a195200ec69304161bbc2a54019803207540034019847a0012003c0070bb9003611f84c301a5001e00c85c3003a008c00280070d6a177c11a84450b95001e00c85c3003a008c00281c5000e169c00685cf004e172c00485df007606c429f878e804f007401180070b4e00342e781dd00160ecc2ea40078032170c00e8023000a050c00385cd0aea009c2e7812901d207242ea81950bae011c05085cb0222142428c844508ca035a013c0190b86007401180050286071406287d4803b006402685c2800f001c10a8211019e008a003c01d003211142e580070431007600c85c30bbe00242e580270416007401140278bbe00242e5820b0046009c2ea85a70bbe00642e1807b001207742e540278bbe00242e5820b0046169c00c802f0b9e165c00c85c3004e07842e68575083600cc0d98039097212743ea8179039a057401e8363007e017429784b500ee029201fc0270b9a09cc13d831b00ce048201ec41b08b610ac13d8563096a029201cc6a10e261adc0f6805d035a10aa019c1e1083611e401382f108be04cc241853f06ce0dc422c86cc805f177c00485cb0416008c13480190b8600242e581dd0532169c2e68575028e1e9c019836706e200bc2eb80b300be0abc12886bb007214941e240338032170c20d80448033006410b82130b4e02ec2e540198032172c00485df0176169c01e8351007e0cbc019403f8032033a01ec0190b9600f405d85a70baa002c38585ce807b00642e580090362177a00cc1dd003211142ef4019807e173c00585d5083600642d382c100d2078c07088a48033018c01f85cf001617540e785c90b9a15d404f803d01da006404685d68033106c178832310f60e2c02f82950266210c12883ed024a070402a8169003100fe02c81290baa1c24222870b0bbe00fc2d3405987be0a6423584450bbe106c1fa8059107a06f42b4856d0e26123c1e2817f0f49016620d8462809b17742a680cf088a177c00e81b8808b051c097403f8bae15d42e68150807b08e4011402d86da106c1c580f30756016437c823d0135005e114822b000a008a003c235000b001401880510416001c3258211101a175407e84cc800f001402882110416021c018400580c200b400b8005007a021422287ad0b96001c060403d807e03bc0324005806201841d9802d002e01b4042804d088a001403585cb007a041c1b985e70f02191404186390c9a0114044408386e6120424184b70d6e08b421580e3081a06e43cb80f6809b0214036802d002e0d3401f806b0df6172c32282f1007a041c02685e7107e144a030c10300c1019601686fa80c3005c0fd8254805b00b4004800501f20b92018c0ef000900b6025803100ca020c002802d008b0cec1ac80ff014e0342016c04b002e00c40328005026e037404280b1008a031c0168719019601840724065863a))) (q (q (ReplayFast.packedGroup 5 0x7740018007034a00bc11c80610145001e000800900b6000c342803d003a19742d0822b001a001c2df81c502861ad420d829900361a2400783f907e2005c0f780110aae158c2ae8507094a13fc3d880d5027602fa00bc0930b42197420d806d0e0204ac00b401b807a000400e86b50012016c001820f0376001c449400f838a02bc0078547094a04ea006c0010012016c342803d041216fc32e85a1003a050c35a80030532003434482fb0126006c0fb80110aae158c28380c9094a1ec419480d507260aca008c093000208ac0a186b502da106c412842b06d203ac095800f07f20fc40388010801f024c057800f0a7a141c04e401b8002002402d82090b7e024c32e85a10456050c35a841b00da1c04095800f07f20fc400bc0110aae158c2ae8507094a13fc3d880d5003500460e2882508560da406c80d309b211bc253828f031a1e4426285110042007c2548814801f00040e280af061e013c2a3400d8002002402d803d0412007435a8003041e0222001c0010012016c001800d0472003a006c001015a000c000800900b600f4105801100321c44384800d02ce106c00480490aae15742b0850709fe147c41a805b080207ea001c0010012016c32e85a1002e007435a81c50472028c00385bf0132010c3448003015e017c09683f900490076000800900b6061401e40178002106c34280490b4219742c280138002157c272855d0a52155c2b286b308360fd41e287f902c610142018097002d003e051802301e9003625d84b280071574294843e80030004019800d002600d4002800f0006007401b8031020e0dcc04f806d0f0219a401c86390906121438986b708be146c0a4803a80731a1404c8688806f000c006822d01c6015c05c401d820e00142d0865d00ea002c0b280a10cd21a24241851901561afc0458387045a038c02b821f003a036c0e9400d801e00cc0018013006a00140008037001a1a1201bc013006e00d2006c00d008a038a006c26303d60db40068519106e12e400285a10cba1084024855d09fe14a4387882d027a115408b811b035602d2007c0030026003c01a4033802600cc01a400d8e2607a40064035814608ec009800300aa00e2007c00f0031004e025803d0026000c000803f0286015432e85bf087e08f40e2852f0a5212a4252855d0a8208ac09680af00de102407183ef05de015c10f80d3030e11bc0ce80e7006900fe02a81848027000c01e820900c5000e02d82370026000c02d403b825a0ec409880410785000e11a8047007e000c0518037804600c2009c05b002608d4019400180b20002019c005007616fa000c06b0066000402d83d50146) (ReplayFast.packedGroup 2 0xe0018663012a000420d80490ac2147c2ae84ff0aae159400186570b1a00f400c80070012016c105801303ce005400685b3106e1c3c0fd81f3027201b41da8317018609fc35d86d507c606240c5802a801b027c0168176800f0004003801c800708f4001400782860714014858480070004004805b0006)) (q (ReplayFast.packedGroup 1 0x8a4071823b0006009a003c00900b5000e00080ad000e0004004805b03ba000401e80070012016c105805d0006002c01e8019000e0004004816700b5) (ReplayFast.packedGroup 0 0x400480a2800300040038003000a0614025824b01c6014413480528013)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294911 : (runProg 6 (evenMask 217) (s2294911,get4 s2294911 0) p2294911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h52 h56 h58 h59 h62 h64 h66 h73 h113 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u54 := (R u62 (R u56 (R u50 Z2764 50) 56) 62)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2294911 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R u27 Z1364 27) u28 28) u59 59),(R u56 Z2869 56),Z4003⟩,⟨Z479,Z1734,Z3432,Z4133⟩,⟨Z764,(R u57 Z2076 57),Z3712,Z764⟩,⟨Z1020,Z2370,Z3904,Z1020⟩⟩,⟨⟨Z158,(R (R (R Z1496 u89 89) u94 94) u125 125),(R u62 (R u57 Z3112 57) 62),Z4025⟩,⟨Z547,(R (R Z1842 u44 44) u52 52),Z3512,Z547⟩,⟨Z798,(R (R Z2168 u105 105) u122 122),Z3763,Z798⟩,⟨(R Z1123 u94 94),Z2437,(R Z3933 u60 60),(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z319 71),Z1553,(R (R Z3263 u123 123) u125 125),Z4064⟩,⟨(R Z623 u5 5),Z1905,Z3579,(R Z623 u5 5)⟩,⟨Z876,Z2255,Z3828,Z876⟩,⟨(R u56 Z1189 56),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3959,(R u56 Z1189 56)⟩⟩,⟨⟨(R u71 Z363 71),(R Z1605 u91 91),Z3333,Z4104⟩,⟨(R u7 Z713 7),(R u37 (R u7 Z1973 7) 37),Z3653,(R u7 Z713 7)⟩,⟨(R u27 Z926 27),(R (R Z2325 u105 105) u125 125),Z3878,(R u27 Z926 27)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z2696 u114 114) u120 120),Z3980,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1432,(R (R u56 (R (R Z2885 u52 52) u54 54) 56) u64 64),Z4008⟩,⟨(R (R Z490 u66 66) u73 73),Z1765,Z3437,(R Z4144 u60 60)⟩,⟨Z774,Z2122,Z3718,Z774⟩,⟨Z1027,Z2385,Z3910,Z1027⟩⟩,⟨⟨Z163,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z3168 30) 62),(R Z4031 u60 60)⟩,⟨(R Z567 u28 28),Z1866,Z3534,(R Z567 u28 28)⟩,⟨Z809,(R (R Z2194 u44 44) u59 59),Z3778,Z809⟩,⟨(R u7 Z1137 7),(R (R Z2456 u44 44) u64 64),Z3940,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z327 71),(R u27 Z1564 27),(R u128 Z3309 128),Z4069⟩,⟨(R (R Z651 u69 69) u73 73),(R u101 Z1932 101),Z3615,(R (R Z651 u69 69) u73 73)⟩,⟨(R u50 Z880 50),Z2260,Z3833,(R u50 Z880 50)⟩,⟨Z1199,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3964,Z1199⟩⟩,⟨⟨Z386,(R u128 Z1639 128),Z3351,(R Z4111 u60 60)⟩,⟨(R u7 Z722 7),(R u101 (R u71 Z1999 71) 101),Z3660,(R u7 Z722 7)⟩,⟨Z950,(R u62 Z2335 62),Z3882,Z950⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u113 (R u101 Z2745 101) 113),Z3985,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1436,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),(R Z4014 u60 60)⟩,⟨(R u27 Z499 27),Z1791,Z3469,(R Z4159 u60 60)⟩,⟨Z778,(R (R Z2138 u44 44) u58 58),Z3724,Z778⟩,⟨Z1051,Z2394,Z3918,Z1051⟩⟩,⟨⟨(R Z189 u66 66),(R u30 Z1512 30),Z3226,Z4053⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),Z3564,(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z843 65),(R Z2218 u105 105),Z3784,(R u65 Z843 65)⟩,⟨(R u71 Z1163 71),(R (R Z2461 u44 44) u64 64),Z3945,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z332 71),(R u27 Z1572 27),Z3319,Z4074⟩,⟨Z685,(R u101 Z1937 101),Z3619,Z685⟩,⟨Z891,Z2265,Z3861,Z891⟩,⟨Z1203,Z2613,Z3969,Z1203⟩⟩,⟨⟨Z444,(R u37 (R u1 Z1677 1) 37),Z3382,Z4117⟩,⟨(R u71 Z736 71),(R u56 Z2028 56),Z3670,(R u71 Z736 71)⟩,⟨Z973,(R u62 Z2343 62),Z3886,Z973⟩,⟨(R (R (R Z1336 u89 89) u94 94) u122 122),(R u56 Z2808 56),Z3990,(R (R (R Z1336 u89 89) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1441 u91 91),(R (R Z3102 u122 122) u123 123),Z4020⟩,⟨Z526,Z1818,Z3505,Z526⟩,⟨Z787,(R (R Z2164 u105 105) u122 122),Z3759,Z787⟩,⟨Z1076,Z2427,Z3923,Z1076⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u62 (R u30 Z1518 30) 62),(R (R Z3234 u59 59) u64 64),Z4057⟩,⟨Z596,(R u101 Z1895 101),Z3574,Z596⟩,⟨Z864,Z2251,Z3792,Z864⟩,⟨(R u71 Z1171 71),Z2483,Z3951,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z343 7),Z1594,Z3324,Z4082⟩,⟨(R Z702 u94 94),(R u101 Z1941 101),Z3644,(R Z702 u94 94)⟩,⟨(R (R Z913 u66 66) u114 114),(R u37 Z2285 37),Z3874,(R (R Z913 u66 66) u114 114)⟩,⟨Z1220,(R Z2645 u123 123),Z3973,Z1220⟩⟩,⟨⟨Z455,Z1727,Z3390,(R Z4127 u60 60)⟩,⟨(R u71 Z746 71),(R Z2061 u120 120),Z3696,(R u71 Z746 71)⟩,⟨(R (R Z994 u28 28) u52 52),Z2351,Z3900,(R (R Z994 u28 28) u52 52)⟩,⟨(R u27 Z1352 27),(R u56 Z2815 56),Z3998,(R u27 Z1352 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64),Z4005⟩,⟨Z482,Z1749,Z3433,Z4135⟩,⟨Z765,(R u57 Z2080 57),Z3713,Z765⟩,⟨Z1021,Z2373,Z3907,Z1021⟩⟩,⟨⟨Z159,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u57 Z3116 57),Z4026⟩,⟨Z548,(R (R Z1843 u44 44) u52 52),Z3514,Z548⟩,⟨Z799,Z2170,Z3764,Z799⟩,⟨(R Z1124 u94 94),Z2439,(R Z3934 u60 60),(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z320 71),(R u27 Z1558 27),(R u128 Z3296 128),Z4065⟩,⟨Z628,(R u37 Z1906 37),Z3604,Z628⟩,⟨(R u50 Z877 50),Z2257,Z3829,(R u50 Z877 50)⟩,⟨Z1194,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u54 54) u58 58),Z3960,Z1194⟩⟩,⟨⟨(R u71 Z366 71),Z1606,Z3335,Z4105⟩,⟨(R u7 Z714 7),(R u37 (R u7 Z1974 7) 37),Z3654,(R u7 Z714 7)⟩,⟨(R u27 Z935 27),Z2329,Z3879,(R u27 Z935 27)⟩,⟨(R u57 Z1245 57),(R (R Z2722 u49 49) u54 54),Z3981,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨Z88,Z1433,(R u57 Z2924 57),Z4009⟩,⟨Z493,Z1773,Z3439,Z4148⟩,⟨Z775,Z2124,Z3719,Z775⟩,⟨Z1030,Z2388,Z3913,Z1030⟩⟩,⟨⟨Z164,(R u62 (R u30 Z1509 30) 62),(R (R u62 (R (R Z3179 u54 54) u58 58) 62) u64 64),Z4033⟩,⟨(R (R Z569 u28 28) u44 44),Z1868,Z3545,(R (R Z569 u28 28) u44 44)⟩,⟨Z811,(R (R Z2195 u44 44) u59 59),Z3780,Z811⟩,⟨(R u7 Z1146 7),(R (R Z2458 u44 44) u64 64),Z3941,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z328 71),(R u27 Z1565 27),(R u128 (R (R Z3312 u120 120) u126 126) 128),Z4070⟩,⟨Z652,(R u101 Z1933 101),Z3616,Z652⟩,⟨(R u50 Z882 50),Z2261,Z3835,(R u50 Z882 50)⟩,⟨(R u56 Z1200 56),(R (R (R u50 (R Z2566 u49 49) 50) u54 54) u58 58),Z3965,(R u56 Z1200 56)⟩⟩,⟨⟨Z410,(R Z1653 u94 94),Z3353,Z4114⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z2000 71) 101),Z3663,(R u7 Z725 7)⟩,⟨(R Z964 u91 91),Z2340,Z3883,(R Z964 u91 91)⟩,⟨Z1288,(R (R (R Z2800 u114 114) u120 120) u126 126),Z3987,Z1288⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1438,(R u128 Z3095 128),Z4016⟩,⟨(R u27 Z503 27),Z1799,Z3471,(R Z4166 u60 60)⟩,⟨Z779,(R (R Z2140 u44 44) u58 58),Z3746,Z779⟩,⟨Z1054,Z2401,Z3919,Z1054⟩⟩,⟨⟨(R Z190 u66 66),(R u62 (R u30 Z1513 30) 62),Z3231,Z4054⟩,⟨Z573,(R u101 Z1889 101),Z3568,Z573⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z2219 u105 105) u123 123),Z3786,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u71 Z1165 71),(R u128 Z2464 128),Z3948,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1581,Z3320,(R Z4076 u60 60)⟩,⟨Z689,(R u101 Z1938 101),Z3620,Z689⟩,⟨Z892,Z2266,Z3866,Z892⟩,⟨Z1209,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3970,Z1209⟩⟩,⟨⟨Z450,Z1712,Z3384,Z4119⟩,⟨(R u71 Z739 71),Z2029,Z3689,(R u71 Z739 71)⟩,⟨Z976,(R u62 Z2345 62),Z3896,Z976⟩,⟨(R (R (R Z1337 u89 89) u94 94) u122 122),(R u56 Z2810 56),Z3992,(R (R (R Z1337 u89 89) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1445 u91 91),(R u62 (R u57 Z3106 57) 62),Z4022⟩,⟨(R (R Z540 u73 73) u91 91),Z1831,Z3508,(R (R Z540 u73 73) u91 91)⟩,⟨Z788,(R Z2165 u105 105),Z3760,Z788⟩,⟨Z1077,Z2430,Z3924,Z1077⟩⟩,⟨⟨(R u7 Z304 7),(R u62 (R u30 Z1519 30) 62),(R (R Z3236 u59 59) u64 64),Z4058⟩,⟨Z597,(R u101 Z1896 101),Z3575,Z597⟩,⟨Z865,Z2252,Z3801,Z865⟩,⟨Z1177,(R u121 (R u113 Z2525 113) 121),Z3953,Z1177⟩⟩,⟨⟨(R u7 Z344 7),Z1595,Z3327,Z4085⟩,⟨(R Z703 u94 94),Z1958,Z3645,(R Z703 u94 94)⟩,⟨Z917,(R u101 Z2304 101),Z3875,Z917⟩,⟨Z1222,Z2681,Z3975,Z1222⟩⟩,⟨⟨Z456,(R u50 Z1728 50),Z3401,Z4130⟩,⟨(R u71 Z749 71),(R u57 Z2067 57),Z3707,(R u71 Z749 71)⟩,⟨(R (R Z995 u28 28) u52 52),Z2359,Z3901,(R (R Z995 u28 28) u52 52)⟩,⟨(R u27 Z1358 27),(R Z2853 u120 120),Z3999,(R u27 Z1358 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64),Z4006⟩,⟨Z485,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3434,(R Z4137 u60 60)⟩,⟨Z770,(R u57 Z2083 57),Z3715,Z770⟩,⟨Z1022,(R Z2379 u126 126),Z3908,Z1022⟩⟩,⟨⟨Z160,(R u30 Z1501 30),(R u57 Z3117 57),Z4027⟩,⟨Z551,(R (R Z1844 u44 44) u52 52),Z3515,Z551⟩,⟨Z803,(R (R Z2191 u44 44) u59 59),Z3775,Z803⟩,⟨(R Z1126 u94 94),Z2444,Z3938,(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 Z321 71),(R u27 Z1559 27),(R u128 Z3297 128),Z4067⟩,⟨Z635,(R u37 Z1907 37),Z3613,Z635⟩,⟨Z878,Z2258,Z3830,Z878⟩,⟨(R u56 Z1195 56),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u54 54) u58 58),Z3961,(R u56 Z1195 56)⟩⟩,⟨⟨(R u71 Z368 71),(R u30 Z1609 30),Z3337,Z4106⟩,⟨(R u7 Z716 7),(R u101 (R u71 Z1988 71) 101),Z3656,(R u7 Z716 7)⟩,⟨Z940,Z2330,Z3880,Z940⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u113 (R u101 Z2738 101) 113),Z3983,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1434,(R u57 Z2925 57),Z4010⟩,⟨Z494,Z1787,Z3443,(R Z4150 u60 60)⟩,⟨Z776,Z2126,Z3721,Z776⟩,⟨(R Z1049 u5 5),Z2389,Z3915,(R Z1049 u5 5)⟩⟩,⟨⟨Z185,(R u62 (R u30 Z1510 30) 62),Z3211,Z4050⟩,⟨(R (R Z570 u28 28) u44 44),Z1869,Z3547,(R (R Z570 u28 28) u44 44)⟩,⟨(R u1 Z814 1),(R Z2196 u59 59),Z3782,(R u1 Z814 1)⟩,⟨(R u7 Z1148 7),(R Z2459 u64 64),Z3942,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z330 71),(R u27 Z1566 27),(R u128 (R (R Z3314 u120 120) u126 126) 128),Z4071⟩,⟨Z679,(R u101 Z1934 101),Z3617,Z679⟩,⟨(R u50 Z884 50),Z2263,Z3841,(R u50 Z884 50)⟩,⟨(R u56 Z1201 56),(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3966,(R u56 Z1201 56)⟩⟩,⟨⟨Z440,(R u37 (R u1 Z1666 1) 37),Z3359,Z4115⟩,⟨Z728,Z2011,Z3665,Z728⟩,⟨Z970,(R u62 Z2341 62),Z3884,Z970⟩,⟨(R (R Z1312 u28 28) u58 58),Z2806,Z3988,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1439,(R u128 Z3096 128),Z4018⟩,⟨(R u27 Z509 27),(R Z1813 u97 97),Z3475,(R u27 Z509 27)⟩,⟨Z780,(R (R Z2141 u44 44) u58 58),Z3756,Z780⟩,⟨Z1058,Z2409,Z3920,Z1058⟩⟩,⟨⟨(R Z269 u5 5),(R u62 (R u30 Z1515 30) 62),(R (R Z3232 u59 59) u64 64),Z4055⟩,⟨Z586,(R u101 Z1891 101),Z3570,Z586⟩,⟨(R u65 Z849 65),(R (R Z2220 u105 105) u123 123),Z3787,(R u65 Z849 65)⟩,⟨(R u71 Z1167 71),(R u128 Z2469 128),Z3949,(R u71 Z1167 71)⟩⟩,⟨⟨Z334,Z1582,Z3321,Z4078⟩,⟨Z700,(R u101 Z1939 101),Z3632,Z700⟩,⟨Z895,Z2268,Z3868,Z895⟩,⟨Z1210,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3971,Z1210⟩⟩,⟨⟨Z453,(R u50 Z1724 50),Z3385,Z4123⟩,⟨(R u71 Z742 71),(R u56 Z2031 56),Z3690,(R u71 Z742 71)⟩,⟨Z982,(R u62 Z2346 62),Z3897,Z982⟩,⟨(R (R Z1338 u89 89) u122 122),(R u56 Z2811 56),Z3994,(R (R Z1338 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1494 u89 89) u94 94),(R u62 (R u57 Z3110 57) 62),Z4023⟩,⟨(R (R Z545 u73 73) u91 91),(R (R Z1839 u44 44) u52 52),Z3509,(R (R Z545 u73 73) u91 91)⟩,⟨Z790,(R (R Z2166 u105 105) u122 122),Z3761,Z790⟩,⟨(R Z1099 u54 54),Z2432,Z3926,(R Z1099 u54 54)⟩⟩,⟨⟨(R u7 Z314 7),(R u62 (R u30 Z1520 30) 62),(R u128 Z3246 128),Z4060⟩,⟨Z598,(R u101 Z1901 101),Z3577,Z598⟩,⟨(R u50 Z868 50),Z2253,Z3826,(R u50 Z868 50)⟩,⟨Z1182,(R u121 (R u113 Z2529 113) 121),Z3955,Z1182⟩⟩,⟨⟨(R u71 Z361 71),(R Z1600 u91 91),Z3328,(R Z4097 u60 60)⟩,⟨(R Z704 u94 94),(R u37 (R u7 Z1962 7) 37),Z3651,(R Z704 u94 94)⟩,⟨(R u27 Z919 27),(R u101 Z2311 101),Z3876,(R u27 Z919 27)⟩,⟨(R Z1232 u120 120),Z2682,(R Z3977 u60 60),(R Z1232 u120 120)⟩⟩,⟨⟨Z459,(R u50 Z1729 50),Z3405,Z4131⟩,⟨Z758,(R u57 Z2070 57),Z3708,Z758⟩,⟨(R (R Z996 u28 28) u52 52),Z2362,Z3902,(R (R Z996 u28 28) u52 52)⟩,⟨(R (R u27 Z1362 27) u28 28),(R Z2855 u120 120),Z4001,(R (R u27 Z1362 27) u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1431,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4007⟩,⟨(R (R Z488 u66 66) u73 73),(R (R (R Z1763 u66 66) u97 97) u114 114),Z3436,Z4139⟩,⟨Z771,Z2117,Z3716,Z771⟩,⟨Z1023,Z2382,Z3909,Z1023⟩⟩,⟨⟨Z161,(R u62 (R u30 Z1504 30) 62),(R u57 Z3118 57),Z4029⟩,⟨Z557,Z1865,Z3525,Z557⟩,⟨Z808,(R (R Z2193 u44 44) u59 59),Z3776,Z808⟩,⟨(R Z1127 u94 94),Z2450,Z3939,(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 Z322 71),(R u27 Z1560 27),(R u128 Z3300 128),Z4068⟩,⟨(R (R Z647 u69 69) u73 73),(R u37 Z1910 37),Z3614,(R (R Z647 u69 69) u73 73)⟩,⟨(R u50 Z879 50),Z2259,Z3832,(R u50 Z879 50)⟩,⟨(R u56 Z1198 56),(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u54 54),Z3962,(R u56 Z1198 56)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1631 u28 28) u64 64),Z3339,Z4109⟩,⟨(R u7 Z720 7),(R u101 (R u71 Z1997 71) 101),Z3658,(R u7 Z720 7)⟩,⟨Z947,(R u62 Z2332 62),Z3881,Z947⟩,⟨(R u57 (R u27 Z1250 27) 57),(R u101 Z2742 101),Z3984,(R u57 (R u27 Z1250 27) 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1435,(R u57 Z2928 57),Z4012⟩,⟨(R u27 Z496 27),Z1788,Z3467,Z4152⟩,⟨Z777,Z2135,Z3722,Z777⟩,⟨Z1050,Z2392,Z3916,Z1050⟩⟩,⟨⟨Z187,(R u30 Z1511 30),Z3225,Z4051⟩,⟨(R (R Z571 u28 28) u44 44),Z1870,Z3563,(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z840 65),(R (R Z2217 u105 105) u123 123),Z3783,(R u65 Z840 65)⟩,⟨(R u7 Z1149 7),(R (R Z2460 u44 44) u64 64),Z3944,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z331 71),(R u27 Z1571 27),Z3317,Z4072⟩,⟨Z683,(R u101 Z1936 101),Z3618,Z683⟩,⟨Z885,Z2264,Z3854,Z885⟩,⟨(R u56 Z1202 56),Z2594,Z3968,(R u56 Z1202 56)⟩⟩,⟨⟨Z443,(R u37 (R u1 Z1672 1) 37),Z3380,Z4116⟩,⟨(R u71 Z733 71),(R u56 Z2025 56),Z3666,(R u71 Z733 71)⟩,⟨Z971,Z2342,Z3885,Z971⟩,⟨(R (R Z1335 u89 89) u94 94),(R u56 Z2807 56),Z3989,(R (R Z1335 u89 89) u94 94)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1440,(R u128 Z3097 128),Z4019⟩,⟨(R u27 Z512 27),(R Z1814 u97 97),Z3496,(R u27 Z512 27)⟩,⟨Z782,(R (R Z2143 u44 44) u58 58),Z3758,Z782⟩,⟨(R Z1072 u69 69),Z2420,Z3922,(R Z1072 u69 69)⟩⟩,⟨⟨Z293,(R u62 (R u30 Z1516 30) 62),(R (R Z3233 u59 59) u64 64),Z4056⟩,⟨Z595,(R u101 Z1892 101),Z3572,Z595⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z2222 u105 105) u123 123),Z3789,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u71 Z1169 71),(R u128 Z2471 128),Z3950,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1583,Z3322,Z4079⟩,⟨(R Z701 u94 94),(R u101 Z1940 101),Z3635,(R Z701 u94 94)⟩,⟨Z901,Z2269,Z3873,Z901⟩,⟨Z1219,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3972,Z1219⟩⟩,⟨⟨Z454,(R u50 Z1726 50),Z3388,(R Z4126 u60 60)⟩,⟨(R u71 Z745 71),Z2033,Z3691,(R u71 Z745 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R u62 Z2348 62),Z3898,(R (R Z992 u28 28) u52 52)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),(R u56 Z2813 56),(R Z3996 u60 60),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨Z155,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u62 (R u57 Z3111 57) 62),Z4024⟩,⟨Z546,(R Z1841 u52 52),Z3510,Z546⟩,⟨Z796,(R (R Z2167 u105 105) u122 122),Z3762,Z796⟩,⟨Z1108,Z2435,Z3930,Z1108⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u30 Z1521 30),(R u128 Z3247 128),(R Z4062 u60 60)⟩,⟨Z599,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3578,Z599⟩,⟨(R u50 Z873 50),Z2254,Z3827,(R u50 Z873 50)⟩,⟨Z1187,(R u121 (R u113 Z2532 113) 121),(R Z3957 u60 60),Z1187⟩⟩,⟨⟨(R u71 Z362 71),(R Z1604 u91 91),Z3331,Z4103⟩,⟨(R u7 Z710 7),(R u37 (R u7 Z1971 7) 37),Z3652,(R u7 Z710 7)⟩,⟨(R u27 Z922 27),(R u101 Z2317 101),Z3877,(R u27 Z922 27)⟩,⟨(R Z1233 u120 120),Z2693,Z3979,(R Z1233 u120 120)⟩⟩,⟨⟨Z478,(R u50 Z1732 50),Z3408,Z4132⟩,⟨Z759,(R u57 Z2074 57),Z3710,Z759⟩,⟨Z1018,Z2368,Z3903,Z1018⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2856 u120 120),Z4002,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2294911 ok2294911)
