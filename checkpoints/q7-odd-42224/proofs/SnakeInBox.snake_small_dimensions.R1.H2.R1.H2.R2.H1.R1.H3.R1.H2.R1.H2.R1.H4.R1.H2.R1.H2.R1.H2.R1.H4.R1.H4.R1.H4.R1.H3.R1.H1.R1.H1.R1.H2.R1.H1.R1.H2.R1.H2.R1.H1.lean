import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2486091 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10846928735012479320070) (lf 6241755205) (lf 62129722662957)) (node (node (lf 2214731789) (lf 16107044871) (lf 2214731789) (lf 2214731789)) (lf 1450033) (lf 1540278906820018198) (lf 9445818463007429755056)) (node (node (lf 118209782210711) (lf 13087801408) (lf 118209782210711) (lf 118209782210711)) (lf 106115557187741) (lf 121510733455517) (lf 141303956250849)) (node (node (lf 10671579287) (lf 139654083887216) (lf 10671579287) (lf 10671579287)) (lf 55531042054213) (lf 57731139018789) (lf 3359031))) (node (node (node (lf 4630814725) (lf 3424615) (lf 4630814725) (lf 4630814725)) (lf 1400875) (lf 1712335) (lf 139104396091565)) (node (node (lf 1204243) (lf 13892780056) (lf 1204243) (lf 1204243)) (lf 16174686381) (lf 136903762043081) (lf 17249018089)) (node (node (lf 7969714099905612644488) (lf 16107724912) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738356211743) (lf 53332690001951) (lf 3416479)) (node (lf 53328528744465) (lf 1630279) (lf 13208364209366475784230) (lf 3440961))) (node (node (node (lf 40133852274697) (lf 3359091) (lf 40133852274697) (lf 40133852274697)) (lf 11068532859376786292772) (lf 132506252353741) (lf 132507192090855)) (node (node (lf 46731190542357) (lf 126454307012636) (lf 46731190542357) (lf 46731190542357)) (lf 3355738132) (lf 9150593986187843141784) (lf 17249050861)) (node (node (lf 10477894764999764770828) (lf 14362992726) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 140200686117047) (lf 140202699579551) (lf 3326223)) (node (lf 123708011454609) (lf 57729796874249) (lf 15638257893) (lf 3244363))) (node (node (node (lf 95117487743109) (lf 3359103) (lf 95117487743109) (lf 95117487743109)) (lf 4228259887) (lf 102157552558725185994768402) (lf 62129856913457)) (node (node (lf 1237015) (lf 109963377180726) (lf 1237015) (lf 1237015)) (lf 2039961) (lf 51133398294557) (lf 1153061708313116862)) (node (node (lf 8117414157133615890572) (lf 131955623329876) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 175926223028256) (lf 9445746397716005191888) (lf 3178785)) (node (lf 6778298403) (lf 876635) (lf 7449976939) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (lf 12282355879) (lf 14832771277) (lf 68726792429613)) (node (node (lf 5435957257) (lf 16912449543) (lf 5435957257) (lf 5435957257)) (lf 62126769446957) (lf 122060287959238) (lf 811091)) (node (node (lf 1253401) (lf 123158187999296) (lf 1253401) (lf 1253401)) (lf 139100906021021) (lf 139103322218701) (lf 9482770504547611443392)) (node (lf 14966579351) (lf 55531042021381) (lf 13134550210374361710628) (lf 3506487))) (node (node (node (lf 11074183301) (lf 3359083) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318601250) (lf 1712209) (lf 9298240007368016167116)) (node (node (lf 5570207763) (lf 125354526933016) (lf 5570207763) (lf 5570207763)) (lf 12953460881) (lf 136904298930389) (lf 8389615675)) (node (node (lf 102815008792731) (lf 16913031292) (lf 102815008792731) (lf 102815008792731)) (lf 34638576148527) (lf 105784551419033653416149022) (lf 3178761)) (node (lf 88521357631641) (lf 98531217821735768159698950) (lf 1071984270166769830) (lf 3547567))) (node (node (node (lf 9731907717) (lf 3539315) (lf 9731907717) (lf 9731907717)) (lf 103915460059301) (lf 123709085524113) (lf 132507192058031)) (node (node (lf 1946329093) (lf 100067101294636) (lf 1946329093) (lf 1946329093)) (lf 1396149973036711974) (lf 6241869851) (lf 2089087)) (node (node (lf 88521223397517) (lf 15436734566) (lf 88521223397517) (lf 88521223397517)) (lf 105015911309471) (lf 1843297) (lf 3277079)) (node (lf 8265006124671624741008) (lf 12101532530700077023240) (lf 16712016103) (lf 3178833))) (node (node (node (lf 95118293049477) (lf 3473791) (lf 95118293049477) (lf 95118293049477)) (lf 4228243495) (lf 1531274456545771588) (lf 13577312605488510992432)) (node (node (lf 47830836387863) (lf 117659958689846) (lf 47830836387863) (lf 47830836387863)) (lf 11585104751532957909034) (lf 53332555767837) (lf 141304359002337)) (node (node (lf 4228128799) (lf 16644751446) (lf 4228128799) (lf 4228128799)) (lf 12953575585) (lf 9445746397715736690848) (lf 3227943)) (node (lf 10773348923200854310916) (lf 1794253) (lf 109412288176133265261609002) (lf 3539287)))) (node (node (node (node (lf 1597587) (lf 3342691) (lf 1597587) (lf 1597587)) (lf 1368229) (lf 13758931085) (lf 139104396091627)) (node (node (lf 10805715085) (lf 94568200896536) (lf 10805715085) (lf 10805715085)) (lf 11879702701) (lf 122060220711062) (lf 2072825)) (node (node (lf 10330320810210796666888) (lf 16644571200) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139100905906333) (lf 139103053652125) (lf 3195139)) (node (lf 35736342749213) (lf 112713432342661) (lf 1062977070777794724) (lf 3440955))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (lf 129204227498147) (lf 53331750363153) (lf 69826572574827)) (node (node (lf 10403111059) (lf 138548666662936) (lf 10403111059) (lf 10403111059)) (lf 450611) (lf 136903762026649) (lf 8255266875)) (node (node (lf 120409073885339) (lf 116561655005256) (lf 120409073885339) (lf 120409073885339)) (lf 69823216705567) (lf 123710025195735) (lf 3195149)) (node (lf 123708011454623) (lf 8486466157489704943750) (lf 1908841) (lf 3260743))) (node (node (node (lf 13490004101) (lf 3219847) (lf 13490004101) (lf 13490004101)) (lf 8707709976289488486564) (lf 8265082710607389065360) (lf 140203773485231)) (node (node (lf 86321931657363) (lf 116559775957036) (lf 86321931657363) (lf 86321931657363)) (lf 12819292311) (lf 14967087323) (lf 1720444884831944766)) (node (node (lf 121508719730843) (lf 16912449615) (lf 121508719730843) (lf 121508719730843)) (lf 140200551833775) (lf 12986944728738600452128) (lf 3490073)) (node (lf 2885984291) (lf 128107132035271) (lf 16712016101) (lf 3277139))) (node (node (node (lf 385041) (lf 11543830572) (lf 385041) (lf 385041)) (lf 16040468655) (lf 1531274456545656852) (lf 141303419347177)) (node (node (lf 47832447049751) (lf 131953610063926) (lf 47832447049751) (lf 47832447049751)) (lf 103916399583387) (lf 51132995575837) (lf 141304358969537)) (node (node (lf 6375596059) (lf 138553498501216) (lf 6375596059) (lf 6375596059)) (lf 581699) (lf 6778806307) (lf 3244331)) (node (lf 11611185285) (lf 1925315) (lf 1941613) (lf 3178845)))) (node (node (node (node (lf 2483101701) (lf 3457381) (lf 2483101701) (lf 2483101701)) (lf 1908901) (lf 663631) (lf 139104396091621)) (node (node (lf 11879587985) (lf 10201096216) (lf 11879587985) (lf 11879587985)) (lf 16174686383) (lf 119311441764505) (lf 2072789)) (node (node (lf 1261025489527668744) (lf 14228676692) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35738356244527) (lf 53332690034775) (lf 3285391)) (node (lf 53328528777241) (lf 8412670172896167502018) (lf 61029808136231) (lf 3309887))) (node (node (node (lf 1368199) (lf 3408241) (lf 1368199) (lf 1368199)) (lf 129205167022243) (lf 101553901283135817486237712) (lf 69826438324327)) (node (node (lf 46730922074131) (lf 105563585773596) (lf 46730922074131) (lf 46730922074131)) (lf 3959873587) (lf 136903761928345) (lf 208915598884972)) (node (node (lf 981886983952621714) (lf 138551887888456) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115691405495) (lf 123710025162911) (lf 3211535)) (node (lf 123705863938193) (lf 44535120453641) (lf 62129454227529) (lf 3424585))) (node (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (lf 8707709976289488437388) (lf 6107603027) (lf 9372022478413690945710)) (node (node (lf 117108525703317) (lf 102266795671606) (lf 117108525703317) (lf 117108525703317)) (lf 1499289) (lf 1810525) (lf 140203773386943)) (node (node (lf 8117288054694580748428) (lf 117661971955796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9371806279240076607646) (lf 141302345490649) (lf 3277083)) (node (lf 11476983971) (lf 8560226109437932765320) (lf 16175145161) (lf 3473749))) (node (node (node (lf 1433745) (lf 1695751) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 52232641372183) (lf 9445818464107210014896)) (node (node (lf 118207768879251) (lf 12482797626) (lf 118207768879251) (lf 118207768879251)) (lf 855787295844155546) (lf 105181121531399715726917660) (lf 141304224751857)) (node (node (lf 10805829787) (lf 16644882534) (lf 10805829787) (lf 10805829787)) (lf 1630403) (lf 106993846205060452603936802) (lf 3522861)) (node (lf 1368103) (lf 5436448837) (lf 68726792478821) (lf 3211615))))) (node (node (node (node (node (lf 1106053) (lf 3342687) (lf 1106053) (lf 1106053)) (lf 10847144907794593103878) (lf 5167947789) (lf 68727060930637)) (node (node (lf 3288473613) (lf 16107233392) (lf 3288473613) (lf 3288473613)) (lf 35737416622125) (lf 1540282755446259734) (lf 1007715)) (node (node (lf 6715326495144419672198) (lf 12885549120) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 139101174472891) (lf 139103053766813) (lf 141303956119745)) (node (node (lf 12819095707) (lf 16913465468) (lf 12819095707) (lf 12819095707)) (lf 46734143692805) (lf 59930162274341) (lf 3408183))) (node (node (node (lf 11074084997) (lf 3457383) (lf 11074084997) (lf 11074084997)) (lf 58827831861283) (lf 1695943) (lf 132507057627309)) (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 119311441666201) (lf 8523849851)) (node (node (lf 1269787) (lf 2031683) (lf 1269787) (lf 1269787)) (lf 69823350956087) (lf 69825498701855) (lf 3514795)) (node (lf 53330676293657) (lf 56630687899719) (lf 131407143297191) (lf 3473729))) (node (node (node (lf 9739988966106397196292) (lf 3391859) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11068532859376786292748) (lf 123709085556881) (lf 140203907735787)) (node (node (lf 1677893637) (lf 131951865233436) (lf 1677893637) (lf 1677893637)) (lf 3355738132) (lf 9150593986187708924056) (lf 17249050845)) (node (node (lf 10478164982626875818004) (lf 15034081376) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 140200686117039) (lf 8265145767599913156766) (lf 3178773)) (node (lf 7084274890716363292816) (lf 12101532530700077023300) (lf 136905372803303) (lf 3260747))) (node (node (node (lf 95118293082253) (lf 3383707) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 1744981) (lf 62129856716849)) (node (node (lf 30238247673875) (lf 12214460470) (lf 30238247673875) (lf 30238247673875)) (lf 136352328237208) (lf 68725718605853) (lf 140203706269886)) (node (node (lf 1302559) (lf 16644735060) (lf 1302559) (lf 1302559)) (lf 1441187619047604256) (lf 8302034753247350751392) (lf 3244321)) (node (lf 3020201989) (lf 12175328519692063703106) (lf 7315742819) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (lf 15503581351) (lf 15906513101) (lf 68726792233005)) (node (node (lf 3288604689) (lf 16912539772) (lf 3288604689) (lf 3288604689)) (lf 62126769446929) (lf 999917878962077846) (lf 811059)) (node (node (lf 18143619768341) (lf 125357211287616) (lf 18143619768341) (lf 18143619768341)) (lf 106115557073053) (lf 123709890863261) (lf 9482761497348356702400)) (node (lf 14966841503) (lf 97926090784102505085681668) (lf 13134568224772871192612) (lf 3522871))) (node (node (node (lf 13221798021) (lf 3539307) (lf 13221798021) (lf 13221798021)) (lf 102816082665643) (lf 62128917192781) (lf 9298226494919463764140)) (node (node (lf 1812127763) (lf 126454038577176) (lf 1812127763) (lf 1812127763)) (lf 16174817457) (lf 123709622493337) (lf 8523833451)) (node (node (lf 120407194837147) (lf 17046683715) (lf 120407194837147) (lf 120407194837147)) (lf 34638576148511) (lf 105785658228184424664121374) (lf 3211529)) (node (lf 106113677910173) (lf 127008023060679) (lf 127558852591782) (lf 3178821))) (node (node (node (lf 110510650499205) (lf 3252619) (lf 110510650499205) (lf 110510650499205)) (lf 130303739125925) (lf 132505178546321) (lf 140203907735727)) (node (node (lf 5704491029) (lf 105564659515436) (lf 5704491029) (lf 5704491029)) (lf 1396149973036711958) (lf 6376087579) (lf 69826438225983)) (node (node (lf 103914654638235) (lf 16107823216) (lf 103914654638235) (lf 103914654638235)) (lf 140200551866551) (lf 53332690051105) (lf 3375385)) (node (lf 8265006124671490523280) (lf 12101532530700077006856) (lf 15638257865) (lf 3211601))) (node (node (node (lf 112711552966797) (lf 3539327) (lf 112711552966797) (lf 112711552966797)) (lf 7449468967) (lf 1531274456545771540) (lf 13577312605488510795824)) (node (node (lf 47832447000599) (lf 123157516910646) (lf 47832447000599) (lf 47832447000599)) (lf 11585104751532957909018) (lf 68725987057741) (lf 141304359002305)) (node (node (lf 6375612447) (lf 138552827412566) (lf 6375612447) (lf 6375612447)) (lf 17248559265) (lf 9445746396616225063072) (lf 3309863)) (node (lf 11611185315) (lf 1925325) (lf 16040960235) (lf 3359067)))) (node (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (lf 1450151) (lf 15906611405) (lf 132507057873069)) (node (node (lf 14026940557) (lf 100065759117336) (lf 14026940557) (lf 14026940557)) (lf 106114751783085) (lf 123709622509781) (lf 2040037)) (node (node (lf 1261025489527685140) (lf 138551351017536) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1135012671898615964) (lf 9298167940976811344076) (lf 3227907)) (node (lf 35736342749209) (lf 117111478853765) (lf 1892455) (lf 3522875))) (node (node (node (lf 319495) (lf 3309935) (lf 319495) (lf 319495)) (lf 129205167038635) (lf 62127843385361) (lf 69826572574823)) (node (node (lf 84672462880915) (lf 139648178307096) (lf 84672462880915) (lf 84672462880915)) (lf 483379) (lf 136904298930377) (lf 2072701)) (node (node (lf 102815008776339) (lf 117661166649416) (lf 102815008776339) (lf 102815008776339)) (lf 69823216672815) (lf 140202833862875) (lf 3244301)) (node (lf 88521223381137) (lf 1646665) (lf 62129454243941) (lf 3342663))) (node (node (node (lf 110511187435657) (lf 3375485) (lf 110511187435657) (lf 110511187435657)) (lf 8707655931444491223180) (lf 8855378520966094717072) (lf 140203773452463)) (node (node (lf 117108257235091) (lf 131952938975276) (lf 117108257235091) (lf 117108257235091)) (lf 104465886920854) (lf 14832853147) (lf 1720444884026638398)) (node (node (lf 121506840682637) (lf 16913129596) (lf 121506840682637) (lf 121506840682637)) (lf 140200551833759) (lf 1585320401457250336) (lf 3522841)) (node (lf 6644080675) (lf 114912455614601) (lf 15638241481) (lf 3375445))) (node (node (node (lf 385055) (lf 12214255623) (lf 385055) (lf 385055)) (lf 11745452199) (lf 990910679573102740) (lf 132507057856721)) (node (node (lf 84023517438318590189256710) (lf 16644489270) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015911211163) (lf 68725718556701) (lf 141304358904033)) (node (node (lf 4228112407) (lf 139653010145376) (lf 4228112407) (lf 4228112407)) (lf 680003) (lf 7181492323) (lf 3309867)) (node (lf 15369347237) (lf 1925339) (lf 62129722712165) (lf 3277149)))) (node (node (node (node (lf 4630585349) (lf 3539301) (lf 4630585349) (lf 4630585349)) (lf 1450121) (lf 647239) (lf 132507057823949)) (node (node (lf 14027071633) (lf 13087473688) (lf 14027071633) (lf 14027071633)) (lf 132504104607919) (lf 123709622509769) (lf 1876181)) (node (node (lf 10805780631) (lf 14362001475) (lf 10805780631) (lf 10805780631)) (lf 35738356244511) (lf 69825498701915) (lf 3293443)) (node (lf 35736342732817) (lf 7822338331541218279556) (lf 13208364209916567371846) (lf 3350935))) (node (node (node (lf 1630343) (lf 3457393) (lf 1630343) (lf 1630343)) (lf 1053937981860438178) (lf 101553901350691461298487312) (lf 69826438291503)) (node (node (lf 1946329107) (lf 109961632350236) (lf 1946329107) (lf 1946329107)) (lf 3691405331) (lf 9150593986187843240136) (lf 208915598884956)) (node (node (lf 1286173) (lf 14227767375) (lf 1286173) (lf 1286173)) (lf 106115691405487) (lf 140202833862815) (lf 3244303)) (node (lf 123708011454621) (lf 57729796874309) (lf 132506789404901) (lf 3457353))) (node (node (node (lf 24740957921293) (lf 3473789) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 5704933395) (lf 1974385)) (node (node (lf 117108257235077) (lf 105565330604086) (lf 117108257235077) (lf 117108257235077)) (lf 2039991) (lf 53332555817045) (lf 140754603065566)) (node (node (lf 8117414157133615939732) (lf 123159530176596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1581121) (lf 123710025179297) (lf 3326235)) (node (lf 93469629776035) (lf 8560262138234951729288) (lf 16712016073) (lf 3490133))) (node (node (node (lf 1433759) (lf 14227767303) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 1540282755446358086) (lf 8892402629997261095088)) (node (node (lf 118208171548823) (lf 13893058618) (lf 118208171548823) (lf 118208171548823)) (lf 103366643761306) (lf 123709890978005) (lf 141304224686305)) (node (node (lf 10805829783) (lf 138553901154406) (lf 10805829783) (lf 10805829783)) (lf 1613893) (lf 1876069) (lf 3178801)) (node (lf 30239724199971) (lf 6241787981) (lf 68726792478765) (lf 3244383))))) (node (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (lf 11745419427) (lf 7315628109) (lf 68727060930605)) (node (node (lf 2214731785) (lf 2031623) (lf 2214731785) (lf 2214731785)) (lf 62126769446959) (lf 122610110881943) (lf 1007699)) (node (node (lf 7895918115861830975622) (lf 13893107776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916399599773) (lf 123709890928845) (lf 141303419248833)) (node (node (lf 14966579355) (lf 17047683198) (lf 14966579355) (lf 14966579355)) (lf 55530236715013) (lf 13134568226422340206660) (lf 3424567))) (node (node (node (lf 10000375941) (lf 3506535) (lf 10000375941) (lf 10000375941)) (lf 10994520702001000833058) (lf 1827023) (lf 130307497500845)) (node (node (lf 1812111379) (lf 117657945423896) (lf 1812111379) (lf 1812111379)) (lf 132504104607917) (lf 136903762043033) (lf 8389615723)) (node (node (lf 10404368998033204142098) (lf 2031811) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823350956079) (lf 69825364451415) (lf 3547567)) (node (lf 53330676293649) (lf 98530627489893313900199942) (lf 130857454854342) (lf 3506497))) (node (node (node (lf 9740205138888510980100) (lf 3424627) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11068532859376786243596) (lf 132505178579089) (lf 132507192090799)) (node (node (lf 46730922074117) (lf 16644276252) (lf 46730922074117) (lf 46730922074117)) (lf 294932) (lf 1794139) (lf 16980484317)) (node (node (lf 10478164982626875817996) (lf 15301640271) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 140200686117023) (lf 9371954918371161129118) (lf 3211543)) (node (lf 8265006124671624773784) (lf 12101424440460528091144) (lf 132506789404873) (lf 3293515))) (node (node (node (lf 112710479126669) (lf 3408255) (lf 112710479126669) (lf 112710479126669)) (lf 4228243499) (lf 51132995624981) (lf 62129722499121)) (node (node (lf 47830433718291) (lf 13893025846) (lf 47830433718291) (lf 47830433718291)) (lf 1531963) (lf 53332555767885) (lf 141304359002361)) (node (node (lf 2214846491) (lf 138552693194836) (lf 2214846491) (lf 2214846491)) (lf 175926222913568) (lf 9445746397716005191840) (lf 3277089)) (node (lf 6778363941) (lf 1695949) (lf 7315742763) (lf 3473751)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (lf 15503646887) (lf 14832738501) (lf 110016382146554406048989228)) (node (node (lf 5436088337) (lf 17046757502) (lf 5436088337) (lf 5436088337)) (lf 11215908654132681342992) (lf 122060287959190) (lf 679987)) (node (node (lf 18143619751945) (lf 126456722931776) (lf 18143619751945) (lf 18143619751945)) (lf 139101174472877) (lf 139103322218653) (lf 3162371)) (node (lf 8191210140627843104918) (lf 117111747322053) (lf 13134568226422339960868) (lf 3359035))) (node (node (node (lf 7231862348606289805445) (lf 3309933) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129204361732267) (lf 53331750395921) (lf 1957999)) (node (node (lf 10134659219) (lf 131951596797976) (lf 10134659219) (lf 10134659219)) (lf 16174686353) (lf 136903762026697) (lf 8523833435)) (node (node (lf 102814874558611) (lf 17047249022) (lf 102814874558611) (lf 102814874558611)) (lf 69823216705591) (lf 105785658228184424395685918) (lf 3326217)) (node (lf 123705863954589) (lf 7896134315035445444742) (lf 1071984270166769830) (lf 3211591))) (node (node (node (lf 10268778629) (lf 3449251) (lf 10268778629) (lf 10268778629)) (lf 130303739125901) (lf 132506252353681) (lf 140203773485287)) (node (node (lf 5704425477) (lf 13087637548) (lf 5704425477) (lf 5704425477)) (lf 1396146124410372118) (lf 6107586587) (lf 1720444884832075870)) (node (node (lf 121506840682651) (lf 2031695) (lf 121506840682651) (lf 121506840682651)) (lf 140200551866543) (lf 1585320401457348688) (lf 3408153)) (node (lf 1335331) (lf 114912455614661) (lf 132506789388489) (lf 3244369))) (node (node (node (lf 918828892453707908) (lf 10200743943) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449600047) (lf 1531270608053633044) (lf 13577312604388730732592)) (node (node (lf 30238650327059) (lf 125356540198966) (lf 30238650327059) (lf 30238650327059)) (lf 11585104751532957843482) (lf 68725987057693) (lf 141304358969585)) (node (node (lf 2080595991) (lf 131956428636256) (lf 2080595991) (lf 2080595991)) (lf 9445602264933595480224) (lf 6913040483) (lf 3326247)) (node (lf 15369281699) (lf 1794255) (lf 16040943787) (lf 3440987)))) (node (node (node (node (lf 873787397950718084) (lf 3391845) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368201) (lf 8707854109071898083468) (lf 130307900350637)) (node (node (lf 10805715081) (lf 102264782405656) (lf 10805715081) (lf 10805715081)) (lf 132503030849709) (lf 119311441764553) (lf 2040021)) (node (node (lf 1261021641035644936) (lf 1695811) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1564735) (lf 9298154428528259072156) (lf 3252619)) (node (lf 53330676293663) (lf 125907571875973) (lf 61029942616103) (lf 3244351))) (node (node (node (lf 581639) (lf 3342703) (lf 581639) (lf 581639)) (lf 102816082649251) (lf 62128917192721) (lf 62129856897071)) (node (node (lf 1220629) (lf 94568469331996) (lf 1220629) (lf 1220629)) (lf 417827) (lf 123709622395033) (lf 68727732019293)) (node (node (lf 120409073901723) (lf 131954818023496) (lf 120409073901723) (lf 120409073901723)) (lf 69823216672799) (lf 123710025195679) (lf 3326221)) (node (lf 123705863938201) (lf 44535120453701) (lf 57731273498697) (lf 3375433))) (node (node (node (lf 13490069641) (lf 3391869) (lf 13490069641) (lf 13490069641)) (lf 8707709976289488486540) (lf 8855446076609906966672) (lf 8855513644349823500462)) (node (node (lf 117108525670547) (lf 16644407340) (lf 117108525670547) (lf 117108525670547)) (lf 1581239) (lf 14967070875) (lf 141304358887647)) (node (node (lf 121506572181645) (lf 17046683727) (lf 121506572181645) (lf 121506572181645)) (lf 7084410014100092207262) (lf 1585320401323032608) (lf 3195163)) (node (lf 2886000675) (lf 8560262142083443769540) (lf 136905372803273) (lf 3391829))) (node (node (node (lf 9961593105864873607174) (lf 12214919222) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 1761367) (lf 141303419347153)) (node (node (lf 84023517546408279781031942) (lf 138550679928886) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 104466222637226) (lf 68725718491165) (lf 141304358904001)) (node (node (lf 6375596055) (lf 16644866148) (lf 6375596055) (lf 6375596055)) (lf 811075) (lf 6913024035) (lf 3375405)) (node (lf 15369281669) (lf 1053962173398220994) (lf 68727060930667) (lf 3342685)))) (node (node (node (node (lf 2483134469) (lf 3359079) (lf 2483134469) (lf 2483134469)) (lf 1908873) (lf 778319) (lf 132507057823917)) (node (node (lf 14027202705) (lf 109961363914776) (lf 14027202705) (lf 14027202705)) (lf 12953460909) (lf 136904298930391) (lf 138555109966036)) (node (node (lf 14563942553) (lf 15033172035) (lf 14563942553) (lf 14563942553)) (lf 69823350956091) (lf 53332690034719) (lf 3326211)) (node (lf 53330676293661) (lf 8412634141899923931268) (lf 13208364209916567371814) (lf 3375425))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (lf 1053944579064422562) (lf 123709085556937) (lf 110620845065368920025317422)) (node (node (lf 5704425491) (lf 116558702215196) (lf 5704425491) (lf 5704425491)) (lf 409636) (lf 9150593986187843240088) (lf 1711436586065690716)) (node (node (lf 51129237069845) (lf 14228774996) (lf 51129237069845) (lf 51129237069845)) (lf 106115691405471) (lf 140202699612375) (lf 3260687)) (node (lf 123705863905425) (lf 44535120437257) (lf 136904835916005) (lf 3162443))) (node (node (node (lf 9887797112474236461060) (lf 3506557) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3288719403) (lf 6107619411) (lf 62129856946257)) (node (node (lf 117108525670533) (lf 12214362166) (lf 117108525670533) (lf 117108525670533)) (lf 1581209) (lf 68725987057755) (lf 140754603065534)) (node (node (lf 8117414157133615939724) (lf 125358553464916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738356162593) (lf 141302345490641) (lf 3391773)) (node (lf 1351717) (lf 8560262142083443769480) (lf 9150666052579048063176) (lf 3539285))) (node (node (node (lf 927837191354318982) (lf 14228185172) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040583343) (lf 12617996332616565440534) (lf 9445818464107209818288)) (node (node (lf 118209782161559) (lf 116560715481146) (lf 118209782161559) (lf 118209782161559)) (lf 104466155389082) (lf 139103322218715) (lf 141304224686273)) (node (node (lf 12819112095) (lf 16644964464) (lf 12819112095) (lf 12819112095)) (lf 46734412161093) (lf 59930162520101) (lf 3244337)) (node (lf 56628540137507) (lf 7315529805) (lf 68727060930661) (lf 3277151))))) (node (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (lf 15503515811) (lf 14027432133) (lf 68726792429645)) (node (node (lf 3288473609) (lf 2031751) (lf 3288473609) (lf 3288473609)) (lf 35737416605713) (lf 119311441649815) (lf 1007667)) (node (node (lf 7896026205551422750854) (lf 116561118134336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 139100906021037) (lf 123709890928797) (lf 9482770506747171700960)) (node (node (lf 12819095703) (lf 139654889193596) (lf 12819095703) (lf 12819095703)) (lf 55531042086981) (lf 13134568226422340206628) (lf 3473719))) (node (node (node (lf 13221601413) (lf 3539303) (lf 13221601413) (lf 13221601413)) (lf 10994736874783114616866) (lf 1958095) (lf 139104127393965)) (node (node (lf 3422724115) (lf 123155503644696) (lf 3422724115) (lf 3422724115)) (lf 132503030833297) (lf 123709622493385) (lf 8389615707)) (node (node (lf 10404369013426501148690) (lf 16912449603) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 69823350956063) (lf 69825364418591) (lf 3383707)) (node (lf 87046200935750735069642768) (lf 98531217785703672605851654) (lf 130857454854310) (lf 3522881))) (node (node (node (lf 84122371432581) (lf 3506547) (lf 84122371432581) (lf 84122371432581)) (lf 97318390292645) (lf 132506252353737) (lf 140203907735783)) (node (node (lf 5704458261) (lf 139648446742556) (lf 5704458261) (lf 5704458261)) (lf 1499191) (lf 6376104027) (lf 1153060608667254972)) (node (node (lf 10478164982626875768844) (lf 15302516836) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 105015911309487) (lf 9371950412022486253726) (lf 3227927)) (node (lf 8265006124671624773776) (lf 12101532526851584983048) (lf 16175145191) (lf 3342667))) (node (node (node (lf 112711552868493) (lf 3441023) (lf 112711552868493) (lf 112711552868493)) (lf 7449468971) (lf 51132995510293) (lf 13577312605488510992464)) (node (node (lf 30238650343447) (lf 116560447045686) (lf 30238650343447) (lf 30238650343447)) (lf 11584834533905444192282) (lf 68725987057749) (lf 141304359002353)) (node (node (lf 2214846487) (lf 139652204838996) (lf 2214846487) (lf 2214846487)) (lf 12953575613) (lf 9445746397716005126304) (lf 3178789)) (node (lf 6778298373) (lf 1679555) (lf 7449960491) (lf 3490135)))) (node (node (node (node (lf 1335443) (lf 3539297) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 15906480325) (lf 132507057873125)) (node (node (lf 5436219409) (lf 85772107743256) (lf 5436219409) (lf 5436219409)) (lf 11216124826914795126800) (lf 118761685827734) (lf 1666398938913718322)) (node (node (lf 10330320810210796666888) (lf 131954281152576) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139101174472861) (lf 121510330736797) (lf 3187075)) (node (lf 1318945) (lf 125907840344261) (lf 15369543845) (lf 3391803))) (node (node (node (lf 73735) (lf 3211631) (lf 73735) (lf 73735)) (lf 102815948431523) (lf 62128917192777) (lf 62129856929895)) (node (node (lf 10403094675) (lf 16644243480) (lf 10403094675) (lf 10403094675)) (lf 132504104607889) (lf 119311307448473) (lf 8523833403)) (node (node (lf 120407060603027) (lf 13893173320) (lf 120407060603027) (lf 120407060603027)) (lf 69823216705583) (lf 105785658223678075989245982) (lf 3178765)) (node (lf 123705863954585) (lf 8486430125394151096454) (lf 130857387475110) (lf 3227975))) (node (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (lf 6936768500368374268044) (lf 8855446076609906966728) (lf 131407411994799)) (node (node (lf 83418980732527781374738436) (lf 13892943916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1396149973036613654) (lf 104576584825608357357961242) (lf 1720444884832075838)) (node (node (lf 121506572230797) (lf 2031823) (lf 121506572230797) (lf 121506572230797)) (lf 140200551866527) (lf 1585320401457348640) (lf 3424537)) (node (lf 2617548835) (lf 119310502125765) (lf 16175145189) (lf 3342673))) (node (node (node (lf 253969) (lf 10201653272) (lf 253969) (lf 253969)) (lf 12819243183) (lf 12544200348022960848916) (lf 132507192107217)) (node (node (lf 47832446984211) (lf 126456051843126) (lf 47832446984211) (lf 47832446984211)) (lf 11585104749883086422042) (lf 68725718556749) (lf 141304358969569)) (node (node (lf 4228112411) (lf 16644833376) (lf 4228112411) (lf 4228112411)) (lf 565315) (lf 7181475939) (lf 3195179)) (node (lf 125905692565667) (lf 1925327) (lf 130857723322538) (lf 3490139)))) (node (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (lf 1908903) (lf 1695823) (lf 139104127639725)) (node (node (lf 14026940553) (lf 105563317338136) (lf 14026940553) (lf 14026940553)) (lf 12953460911) (lf 136903762043093) (lf 2072805)) (node (node (lf 1261025489527685128) (lf 14227767363) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738356244535) (lf 1826911) (lf 3260675)) (node (lf 35736342732825) (lf 117111747289221) (lf 61029808365607) (lf 3277119))) (node (node (node (lf 1237127) (lf 3375473) (lf 1237127) (lf 1237127)) (lf 129205167055019) (lf 101553310987325458780586000) (lf 69826572574767)) (node (node (lf 1677893651) (lf 100066027552796) (lf 1677893651) (lf 1677893651)) (lf 417811) (lf 136904298930329) (lf 1711436586065690716)) (node (node (lf 981871590655615122) (lf 16644636744) (lf 981871590655615122) (lf 981871590655615122)) (lf 96114251522628260181950494) (lf 140202833862871) (lf 3162383)) (node (lf 106113677893777) (lf 57729796874311) (lf 62129454243913) (lf 3408201))) (node (node (node (lf 13490135177) (lf 3416479) (lf 13490135177) (lf 13490135177)) (lf 8707709974640019669132) (lf 5839167571) (lf 9372026984762365821102)) (node (node (lf 86321931657349) (lf 139649520484396) (lf 86321931657349) (lf 86321931657349)) (lf 16711688375) (lf 122060556427418) (lf 141304358756543)) (node (node (lf 6936696433977169445004) (lf 17047347326) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9371810785588483047582) (lf 123710025179345) (lf 3244315)) (node (lf 11476967587) (lf 7969930299079227113608) (lf 16712081641) (lf 3424597))) (node (node (node (lf 1302673) (lf 12886007872) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 52232641470487) (lf 9445818464107210014928)) (node (node (lf 87421443301523) (lf 139650191573046) (lf 87421443301523) (lf 87421443301523)) (lf 104466222637210) (lf 105180088500219139439820828) (lf 141304358772929)) (node (node (lf 6375858207) (lf 138553766936676) (lf 6375858207) (lf 6375858207)) (lf 1614019) (lf 7181459491) (lf 3391789)) (node (lf 125905692565637) (lf 1679437) (lf 62129722712109) (lf 3162463)))) (node (node (node (node (lf 2483200005) (lf 3408231) (lf 2483200005) (lf 2483200005)) (lf 1044931881714614408) (lf 909391) (lf 139104396091597)) (node (node (lf 7674638256168252833928) (lf 10201194520) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686289) (lf 123709622509721) (lf 17249018073)) (node (node (lf 14563877001) (lf 16107044931) (lf 14563877001) (lf 14563877001)) (lf 35738356211759) (lf 69825498701911) (lf 3350935)) (node (lf 35736342700049) (lf 8412670172895966150788) (lf 13208337187768711561254) (lf 3408193))) (node (node (node (lf 40133852209157) (lf 3539313) (lf 40133852209157) (lf 40133852209157)) (lf 1417261) (lf 132505178579145) (lf 110621361578709332567638062)) (node (node (lf 1946361877) (lf 125354795368476) (lf 1946361877) (lf 1946361877)) (lf 409620) (lf 9150562459341049888920) (lf 208915598770268)) (node (node (lf 51129505521685) (lf 14362001487) (lf 51129505521685) (lf 51129505521685)) (lf 140200686117051) (lf 140202699612319) (lf 3293455)) (node (lf 123708011454617) (lf 57729259970569) (lf 128108608659657) (lf 3195211))) (node (node (node (lf 9887797121270329483268) (lf 3539325) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719399) (lf 5839151123) (lf 62129856946225)) (node (node (lf 954846693886673028) (lf 13087719478) (lf 954846693886673028) (lf 954846693886673028)) (lf 2040001) (lf 68725718605909) (lf 140754602934462)) (node (node (lf 8117414155484147122316) (lf 126458065109076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 175926223028272) (lf 123709890961617) (lf 3522845)) (node (lf 3020202019) (lf 8560262142083443753096) (lf 1925227) (lf 3359063))) (node (node (node (lf 1187857) (lf 14362001415) (lf 1187857) (lf 1187857)) (lf 8781505959783715651750) (lf 1540282755446358038) (lf 9445818464106941382832)) (node (node (lf 118209782145171) (lf 16644522042) (lf 118209782145171) (lf 118209782145171)) (lf 106115557187757) (lf 123709890977949) (lf 141304224555201)) (node (node (lf 14966595743) (lf 138554572243056) (lf 14966595743) (lf 14966595743)) (lf 55530505183301) (lf 59930430971941) (lf 3309873)) (node (lf 56628540203047) (lf 5436448781) (lf 62129722662989) (lf 3293535))))))
set_option maxRecDepth 524288 in
private def p2486091 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b7252dc30514b52cc630e8590965f149c29289f48ec31d8403a43b58a9a0ed423d47618e6e213c3b04b2d8c3a2c3a595c21d07ad2ca611982f4964f193436e4b25884a10842b44b238d461aea39ec8310e792c8628f8ae6963f134c17b4b1d80c6055a583c6230cf9287650e8b06873f0ddc1cf4b1b8b8a191c33f4b1980aa027a58bc6430c2619f258ac3ab09112c4e0c380b2962303e42464b0f83e61642586c40d08261642585c427084616b2584c27705f92c1e33f8681082617ac1fa4b058c5a1b3a581c537091128761bb837907a90aa61548a1c86a70d441a9807c960302d415f451587d6145257fc427084219fa57ec30105ed2bee35d8af98d0a11a257bc45709012bd610586530b4d2bce070848c95e3038428b848c95df07ac103822f03b52bb6096815a95d7082c32485a695d3117428c847a95cf1a8c3684ae5909e1c340004ae389ce1afa570c25f05912b7e25c85db00ae0f7a56ec45709ce11a43edc7db101a217435f4adb8c8e169256cc49d09192b5e06582be95ab13b435d47c78f8e0f8a569c69512cd2b463488984959f0ac41664acd842a0b4a565c507094e11ca564c7810b0d2b1e22b838108da28942c24ac58b6e0e0c561859f0b3607f4317899c958715cc2ba899c95830eac2d24abf85620af255ec0e701c626a24e2c38113892aee1608ab98d1a11aa530ca6108d52ade40b8584956b1ae4518c9eb0cd9288e07582ca93230a8c149807c851b0a344c8807490331adc3c0ca3110311d4651187508ea717f435c474f909a1d3a392c7250ea51ce639c80748e4f1e043938ab38f3a0d82558c3a3155f15b42cd4aad830a04e2555c0f901652aa64f88554954f10bc2aa47c18f820f8a4edc19706c11f564ed87d4954b115c23449c58ada1612420c56d08ae11b44e287d310c62102551c3810b721632550c1a302252a560588a94941f283c2c44a9f8702285254ec38108e12a6e063846c8f871fcc38cc3e30e321f0a54cc06b04b12a5e13981d904792a560c08138935726ac3a74a93860e08cc12b49d3835e274a2dfc3ab0b7e16aa548c2890c0a2a3a51fca3f0d712a3e35483170d722a364da835e951700c401982cc93f71a1c4fd4a89834627cc35c4a87818e0b123efc8630fbd1d0e03a83370e7a20c43cb40cf8002033c386884f0e852a1629884889507063c1b04a8186460d7a4ebc9d70f1929fe14c807c809f013c1c983da8f7b176434042af855e0a6c03e470f8e1e1ef41f14a7d85960b2407781ff03fa26a253dc8510e2129e614584350cd929de1d885cb075929d617b84d50dc5072e35186b8838b071403b81ca94e7021c042836294e3061426a854494df115c23f4089878e02241e14a6d818e0afc346846c94d715b42ce4a698d5e0ba2533c6870da129960318a5a94c7192c14c867e94c321643ebc84d0fad297e19682ca94bb1a1c35d4a5b949a01f452cc12906920bda526c22b1499295e22c84df08dd29561d5849094a704b40594a518f7e0f8a527c2b9062e0baa526c34705e9292e1a6834f00f929263748a478a6e1b7a19ec33b0679291628f86d0948710f42b54a41899613242a84a3f8da227a44294a3d86860d1403e475d90ae1d7251dc2a10c421a0251cc6470db91ec641887b0946f0eac2474a358d46182435c4a338d521aea518c83d10b528be0f58291145b081410f4a2b85620b02514c015144f0ddc1bc83da867b0cf403e4a25903220f43ec4a23901a2172510c26f02fa01f23afc7250ebd287e3ea88571071287614b807c943720e440ac85710291c8640a8721107219b250cc3dd07b6101c1cf4a1789da051a50ac45708d9284e1d585aa94231d143aac8510ea91dde42b8776941f1a2423649ed93da1f52506ca0d053a0a844874a0d91960aac4694a0b83e6174c10f476f90a21dba29ac53509ad26e64dc875c9233246400a4a09888e0f72503c2e105ba2442502c87d127a01f240bc84d102d280e2ca86ce9403256c4b386ef12c527fe25c84a312d127f6155867e8b2f165c36749fb93ba0d7a4fcc9e9100927de0c2813693eb01d41f1873910a21efa4f9c9b506c927c63d2880b901a202a4f7c54f10ab21544f6c857100d27ae4d9883893bb1b3c430c9dd10c1208642688208f171c943c549e990c621824f3c5c10b4d27960c080b10205278e170889c93c3219c3c2c84d0f09277e43387e3909a1f8a4eec8630f39276e42b874c93b31a3c35d884113af218c42949d589e61aea4e9c1bd00f92746420868e939f01d40228737109e1ca23d9c06304b11d063d9871f80ea1c7c3a049cd89da153a4e5c1e5057927260ec820e938f07e410f49c588ae1a3a4e1c4a5126527060d183608e471c8c3ed49bf85660afa4dec5d70d01075e12c825503ae08f24dbc1a3136d26ee4da83609373215c3cf49b786c21aec4dac79f1367215c42a49b1889a159a40ec863103926be3ce89ad90c61e024d5c84d0f4126a600080750e22214439c471580021c4e38a8712934f20f440c49a585660af24d1c2b1057d1e9e39287a69343215c3ea499f80ee01e41aa499d80020f8c389884b0f8114561f9851493371aa435c4999889a0ab433f499780021c7c38e4995854219e24c9c075051e264639b884f0ef506b60dc81ad00f9263e32586dc87e30fc400a498d8d160b224c5c1ff0c6a16724c4c28906bd) (q (ReplayFast.packedGroup 6 0x2efe42c87d708d12ef61fc87c082eb059c0ba854e97770c6c1b0816505d52ee62b7858490770ae4073883a976f190c36d4bb58f8215c438a482d8ede1ce2306c60d07c620b25d9c19f06c91f0e3e184f682db05b41754bb189de180c35b4baf86e60dbc2344bad8f9210da5d5c04102312ea60cf871a974f10043e34ba583260d825d1c5e7044d2e86035841490770cac16547f18bfe17cc2c187c7132e116c05c846c89f31fc427c433592a6004c00480111075005631086271296004c004801100290cce19a83330e712e7e42387c0973b067c08c4b8f833a0d823f9cb8f08d610043f94b9b97120ae446e4b998dd21b9c4b64b97883210742a9440188d6100423647f38e321fcc27c4b9586e60dbc2364b9383260c6c1b04b91832605d40894b8f88b2131c2354a7b94f603d25c6c16902d61b425c5c41f083a1b325c4c37306ea1c72198c6af0a460cc21c4c46d07121c425c3c7eb10cd2e1606389be970717fc3e04ac5863a2b125c0c6330d992dfe214855296fb17cc2b7858696f703840894b7988b2136c235433186621b425bbc6e912dd276e18e89da96eb07e407082d296e700c4017811496e31e744f486d296df0c94193871a96db20543db4b6b8d5e0c745224b69815a0412414c8e500260024008882896cf115c550847f16cb1f7c3a54b63943619a25b0c0c109d211aa57ec6af14892b163578a7695871b344ef847a95570e042c44aa389b613943e34a778c661b3a528c56d0b3d284634b89749393060c0c584d6861b0c3431086c6919b002446648d38a36148c4fa43f5919e234c30f800907e926ae22d846a925b27843674929818e0afa492c6011545248621589f49233179c3b9c0010ee6089a1fac01100260fd2480c125142203ca46fc4cb0e252336009801110551d0620d874106e1226e4d58118911703845b0488389da06740a1487d860a018c1274871889a1bcc2b54863850a17d44fa4857889a1bcc340485183f20b34070821502411ece18287b290071c7c401484f86960bf2426c0d31555212e0988afc908f0ad415b87148a6b0d2c17a42a38092027a09ac13509f614d2149c2ff05260a8c42348498ade1c72099c51b0a3e1f1c38c8461132e15c438e40f781ee04cc0594847867a01f409482f8908b1afc35c84e309ea1a943e0484385620b2a41ec2b105911d9e49e822f04660024008880083d32b9438a87670f82181c0f440159106005241dc88b107520c643788309057221c415482990ea20a2406c8771019200643e89188f37223440043f590e21e6a1d8c42314ed0de601d8378807300e44e443af88460ec21d6c42307590ea621183ae86e3106c1b843a788360e9a1d2c41b07490dc61b883a8874f0dc41d343a586e20e92009c01307e9002600483f4802300441fa40159242005241dc929002920c644d80149057249400a482991be0052406c9010029200649680148f37233400a437986f200521f3c3e700290dde1bb80148edb1e6c3b6475b8f361d6a39ac79b0e691cb63cd872c87c720041f14075900201d2000c80100011ffe40087fe8e2f20c438b476990961da23a3c84b0e8d1ebe42587ae8fef2144528471190a21c42398c8510e611cde42787368f53213c3fb47798f521de23f5c84d0fd51ee642687b88fa3215c3e8478f90ae1e3a39dc80d0e751f9e40687e6904720f441d47ef907a208a3ddc83d0f7517a643185e88e7f218c39f468f908e1a3a3f6c8490d1d1fae422868e8fa3210c34745e9905217a23e2c82b0bd1133e3f684ce8e7f1fac267473b8fde133a230c7d108c10f8e3e283e280eb1cfc03a47378e6e01d238dc73b00e9000638d80008e2f1c5c000437d86fa2b1250ecaff14392af60188abc8f7f107c3df4a6586ea2b0a513c30514c928665138a18939f00bc4e74afd86722bf2587c5c1161d2d862508a36809f12bc0274a938c2e2a4a53bc37914ed297e15c8a5e840300cc10042038066080a230c37308c118fe20f863e8873106421c463d883e18f2297c41d0a5d14a620e85288a571074295438b86de0e2a022c02f0089010e0178042875300d41d443a7806a0e9a1d2c035074910de20c84368877106421d452d883a14b207ac03101e903ce01880f295d7171c5754b5f86961b8a1cdc3770735114e210845288a31084228445588421152227c421089d041601b8104820f00dc0834103806e040a4e4c273139119562138654841f00e41074545884a15121ccc37707310e761bb839c8caf109c32b4547884a151a2a1c4250a850ec61bc83b0875b0de41d64659884e19621d7c379075d29c62128a7093cb00dc4f24b4d884a10845a64b5d889201f2535c63314d52d6e29b856496b3115c075847e96af1d2439ec73d00e92d560798a7b800229ec3a24b538b8216925a8c20b04fd1c463888000969f1e3c42b8864969b158c4a14231846209425a5c5170dc51e4e3d487928f1b218c3c64a2181322882386c00103d21c34427876693a314dc223849b0ac1204609682f68e3b218c4e84295854e0a5403e4579800215e438e879b10212d2611582f4968f08bc17a4b458462076a5a1c29f00f92d060668713824a00043898756967f11242b147bf87c618f43df8851105d2cf626886de95732ae415f4b3b806e00e41694b398a6e1b8a59bc64b0cf9298653086ba966b0c145944b338c86) (ReplayFast.packedGroup 6 0xd7c1b28319034a1c6a3eaca230f161fb2393c4f30fa914562b6845707460e042cf8415985e11b2125c23305f50926393883c848f13ec2828012829b19541d484490ad215840dc8514805715b42da858680470184002802b00460924123824b05ee027c20a814d026d335e046808b0cd52fee3ef881d17f61202609c20d1825335606e882a98eb031c63a4a13841a172c5094c138b8216aa3a0c5b9085e1a8c2fe86b71826216442d885d0a461ee4411880b0cce1554318863703421d023f8c1e10fe10eb601d83ac99a70c3c28886c6994707943008ca299a31a4c4764a518b6a2942555c5b50ada2aaa667c431034a1552666c305025a057a665cc8115690e161bf838513393326348897e8d1f0d2c36e455b89021f9c34743cb870210bc1e58a9c8aaf156c2ab809e998f0c5436f4cc58d7a21643eb88171795330e0f282c29823139c60889c495f726844d98afa99830e5c0164cbf8162213a5e8c5fd17a2329265ec3a3078532ee34889649973077c38a41818c0a072a058c0b1030118ee192863b0d9d32de1cf840f0d012fce0ce84e917e532d62d98cb38bfa2f52658c0c109e61f6e3ed846a995f03042798a60970f1abc5b582b9170d32b6207839e995718b42d447818bfa1e046524ca98d262572653c343131d32962fe8ca286670ccc39c85230da1328e2b685b30b0d2fce5f9854e99431a544514c9f8d26251a64ec427084a1b6a64dc56d0b66167264cc6630bd1325e0d2835d05d2074412e89a8830306040824c958a661b7a2a3c5470ac5324e06580bf114532460ce851f191f1a8c27689ee95ab1a8c56a4c8d841a17242d34c8b93660af434386bc991327b42a64c87929e187c30888cc8b5b172c1d585ac990b09d413c81da990702bc26b42318c2608c2640c6a50bf21ae263fc46d0d1216123f8c5830fe211642364bb58ade2ed263ecac9146930ee2718c3a98f7079430482bd0d0e1ae23d5c51907690e2e57287ab07152dee1068b7b05a531e613085550a9e023c0bb871a98ef098c12f859c98eb0e042364a398dce28e2639c1e103ce211c38880bb057d31c615e868b0b1131be0f0871498db07941474c6b8c822b02634c2a11531319e24a848891ff225447f4c658a6e1bcc36d4c638c8e1b6c0c586dc98c304ac26b4c5f8bb219fa62ec1f91079218e18f83210e3e1cdc3bd886309ba13ac60e87c7051e316e35285fb0d71218e39b877b0d761afc35286a710c627d4305828e98b3068c1b24c578bfa072a47ec4e718411e063c081ca912b23f444a82db17de236262ac2b10d46288c4d187830f0a02fc4d9886703961aec57386cf098e10142f087c298a718e44fa4c5195ce218643089c0989f1ce43888c4d83c20af2625c28b10c7180c4314c498a4e2b9a623c3a3090531163ef848298870384620c3a1091d1f9607583a30fca12043468689059a1fa65ee859e8fcb1fa43f2878b0fde0b34345859e98671a3424049f98da227e42a740c58d9e278416740b981720314388492d8b5616940fc862d125a20f25b6c58516da0f0a574c6a715d230cc35d489585c2225261fc4e70d7530f626e8c3b8d4e1aea61cc4eb186f180c35f4ab58d761ae420284dd0f8128c635187830f0a26cc43386bb0a962b9a41fc66d14622ad441f84dd09d61a943d38c3586be0d945f3831f034a27d2619c9b30fc130c6290851913e930be3f787d883ef145c0fb4c2d8d061612615c0bf058930a616282bd184f030c4234c258e721c6c3888c23908e02dc15f4a3194621afa610c0c7184221643eb8ab8984329744944c1f864a0c9c4fa4c1b8bea306a60ec28510c627d460dc6a50d713066145828501d21d0a60bc6370c6227d24f7c9ef0d7527360cc89cc936f17242d643cb936e0f2a5f9cbf3100d30562fe85b91569304e35b885590aa1532557c5b30c662aba535c5b314d52ac63198ab098231e0435f4c0f8a3e14843a14c0d83960c8c4dd48fd8d2a23f2056c48f091206240568102960b27a45824c0b94ee1a0c2cd4c098cc6248435586ce97ef1e243c287e710ce2fda603c9f10aa530161d784a1075127b64f684689807115c23d4c01864a0a141b14b838be62e0a5ffc385108d1d0628f88d30e820dfc1e14bfd81c2122a5fdc6890b35248621a892097f303ac511868d08fd2fde23f868514892fd605f82be97e726842354bf193421f82391c7230f112fbe06389a297db079416247d5832e11ac3ea811297a711fc5b2811283ef2f4c36d41ef83de07dc1f84beb8fd621625f4c9af10792f9e1908be5832a0d8224bc4970911226e13c827b0db909ce06182c506ca006444d41d984e607625e0c1e705812d665118bc116b108ee06589a283b3076411d4a7f855a29fa5f1c0c1032e044c5ef874c97c30ac419182ca96071274581465d870215b41d18ac7142a1f4c3ec881d0f76166c32e83c297bf26845364bdd8fde1e1a5aec5650ad614ec5ae4bdb88ba117c4ce42398472076a5ecc0e901ca26a2583c2a7088a2c1a5ebc6f306962cca4f9c9f30d7d2f560e589eb93d619a25e9c62d0b352f464d3885b0d712f3e28f86cc979b1ae44f5866697971614344846897931c0422384b30ad52f1e17580ab0eb70ba417585e5024a1d6c3e34bc588b2137c5df86ba97871bbc24e8b5a97831f9c3c449b78f761f62195c4e7136d0ca619583290e35))) (q (ReplayFast.packedGroup 6 0x31c55047ab8c0e1f0a384c4ff0fe51a861ca83768b7b260c4b8849d12d512de36386910e1112a64bc8969126e16fc4ba44978a9e0fec2a94427863a0d82212c51f17ed108e4e28a1b0ccd00564a780151a4d10863b48b6e882f06941f7c28b06c90cd622b80cb08d500564a78423084e00541f78948802b327c19a8905002a255c21384250de21b6a00ac0150b6615b42fe833510f2105c35181cb0c661e046598853179a079440e89e9011e31dc5c08a7702ee0a321f7c5c90b490cd619a894907de16f447243ef802a0fbc47d86a90842251c2fe86b910be1e9c429878d0566245443c8417062e2a3c4d18abf17760bac1458285003e078405289a888430cd44a48423084e2d4a19ac3351a46251a1bfc3a308f50cd64a7801507de23ec35485fd0d72217c3d384a9084a109c19a89430dde1b8425b831515050cd600a83ef11f61aa42fe86b910a61e34159885f0f4e2eec42d882317a207840f385b3122a21e420b8a79066a228462c828518490cd600a85b307de23ec35485fd0d72216c4118a790ada216440b858506f6217c4df80b510a61e3415987a71776217440587df122a21e421184170842109456f892f066a10bc1bf893d0cda2f3424b84b1050a18bc4a0847313ea13643d544a987de23ec00a8957063a2b1425489b687df0fbc4ab86a10646239416d894e8d430fbc4ab86a3002a1a844db8a77129216f44728c0d049217f40fc88cf128d16f62de894e936f21ac3d383608d430fbc25445bd841a172458544a98d4223944ab86a3002a16f42fe84a9128e2c8c42989e914ee252410688cf8b822c2a2dec6a3002a108c21381cb10a627a453b8949041a26dc4a744a989b2063c4ab8015122a21e420b8603095206540d2854b09ba312c60b8b7106bd12a600a8605119e17f44a381f30be2255c3518421084a250c5a6894f1a1a17442de84a9114216444a4893d06f629dc5afcbdf10c91a864ab86a3002a253c35086b90bfa327a350c6a3002a214c42f89ad13d21e9c41e86cf15022afc4d1826b051634aa25bc421084a15a42b384b7095213644508c2112790fbe213842516be0fbc67e8361193a253c377894303461a82695c01f122a21e420b8361108620f405181671a4b073c4d44cfd91ca1e743cf89ad13662afc4d18c9d07de007c00a8c1b122a21e420b8843107a028c0e78715129e1bbc4a18ab50d4e30e43e04cf980d2057a4a9c6050d71252e67c82c48b7b16f469246f9932e17fc3e346a185c2228200accfd002a252c2108427129e1a8433d82810dda255c37c89531a562414691894705b60a8447288cf0646346a67ec94f002a252c210842719f934ae16f894e99fb175c33b43ef884a109c1f74ceb8a1a0c243634aff842e0b4a40cc49309110fb60f88cea804b07c4012825887cb0ae467e433589ce20644e2401592960fb41f28015066a0a844a785d715fe1c04376894312ae108c2128d2b12821a7c2444d2b876a1a5449e4d2981460b32693c69112a5349621184270b493486158832305910f9669083e487df0c5437143e587de0f943158d238d26253a690c691129d26d654089b503951c862dc842f0e41347e15889ca96c718045b149778d2625da5b1cca30b662d8a68ec4b3093a0eb268dc35f136a28d268cc1730225345e4ae80c7115134564d0881518fd344e43286ce9a23216434588170b0d343e4d680e117c1343625b85629a1726b44f48be11a132bc4368465784e2195a5d7cbaf017a1c42683c0c7115d2eb63878bac968f0ac44794b43860a2d0c5a34cb38c6632ca682c97512fa17f44c14c858a0e158a5a1c00d190a09bc682818316853416117830505f5340e1588a22990b08bc006830503d621f417d8c85030601f2149c26f05260d5a680c8f70dde23aa67fc98512de1bcc4be4cfd865a0b2267dc9b314bb297415f4cf98192211a3f8c0c717821fc41604cf78cfe102c33c4cf583c6211a679c13102b933c6155836c99df18443634ced84ee0be2675c06904b133a603a883299cf0cec11b82f499cb1a544794ce391ea1a444794abb93422aea10cc2190cf13386115824e99bf04c417b4cdd83ce07a266dc73d0e9203d266cc60709d61afa011ca99088a008a653c6a31902072c35d860709ba27d2613c9b3058a0af46138cca93bb27741b047618ec2069a63cc00502052e5634a8965172a031c618c2e111610cd6311861306693026098815e979f08cc30986410bdd2e564d18a6f85b623d23f9c13109ad04ce5c481328e4f1064604414d80f2053221ccb950fe50fe60608726876b139c35186bb10a627a45e787df08ae147c23d88590fae11a442e880b076a29141368a6f02e6107c018854f0a9a023438d87af074e0fe439b87c90c6610e2099c41d026530761458c1c829b00ec0a647f3883a1fca1bec36f06f91eae22e87aa972f2e5c63c438586de0e121e5c5b9079530462da8c10981f10746074c17883e305a490c41912412f6620e8c3096bb00c45ec4b2f883a2cba592cb2516b9234e20e88d287170dbc1c54bdb86e62f6a32ec5b70cb92ac62d98ab098d3188c6344bc58d4e2f124e2c5b5138931ae37a8ca695b7170c56d43f5802a0fd2602c5c518d5005630b8014861b1bf418648cd929e233207bc0d301ed178e01d8c04876300ec1d843af80760eba1d4c03b075115e62f18578985f) (q (ReplayFast.packedGroup 6 0xe0454e8ccf08d202d434284590da21b3c28b848d01f21c9c0c78745105607344a387110e2a23fc19982e904ba30ba3a2c04d03e22f1a393c3630aaa098c3934073856225d425d88d508ea0c8c6b888c5135a27a45f08d2100e6203c40388090f4e26843dc89ab03f6148c0ca833113da23fc1c08391126d07ee4428923129a042407987450e921d1c38887b103f6073c0fe871b134a0dc40d28a7311fe0d8c1c8808f126e0e041e24073935a34845f089e9056225d425d810900e60ac45c3407382ea038423a8885124625340398b5503fa333c4bc8a37126d2d5e4428923129a0ac41918b8716ae1e745f389a896af0ac45c38885129a0c8c4d689e917c234845ab879f0f4a2ae440580cd1b012d5e1af8be7050e0a0c5ab80f29b0307e44428923129a05d40398b5503fa333c2544b87817a0afa5aac07301e607ec5ab454b834a0d8c0478554897703345e0411d92c604744884073932e1c5c388874901e601cc037817506661aac551411d9b021c8415882d90646047425d8d6b129a248c4ff8d7108ae35d407780f1118a1a5c4ba839111fe1abc5c38b6b134a15c443581e70e2a1e9c3c98c2f192e109a1c8c31100ae251c6b4882b03e201a45498b5319f204c406b839100590476390810908ea128c4918885023a1a5c4ba81e103ce152c6c38d21135a1e744d18be7017a2d526c3c93712ea0e044428923129a04244d18323056202f400089970e2e1dac3a480f300e6148c5f38195040627b43d0856d08ca2a8c35587ea8a9725d40f381e1126e0e041918885124625344218783135a1e144d0879d10ce268c5f3835f06c202f40d287150e36098c369854b0d9d047625187211b020b6434b82b10476231418882c1134a02d447f89471ad220ac02681f1023a2f1a6c2c41f083a1b4a6c1c1f1043d36063908d7f95f223524d4c79d13462afc1af80cd03be0a1c14189a8993f147c19189ad0fbe27a464f8d211a8e1b4c2cc897895f31a5c492cd1f12e9152e2a58af88adf0c242b747218d2235f2300c1e50c020a2439089249afb0b644794ce1852233826b9c84703be0af2684c9ad13d234244214d4f839e03bc6a74d0b924e1a8c5c4492185ea35cc17d47bf8646342a216c9210c7a1efc41a842d0e3d2bc64d689e905962bc45734d7b833a13b46b74d79872a16426bbc78315e6210a6bac4251085327e4d687df13d2327a445c88b17c126ae05e89aa93f31f4c23449ed93f2153c34289ec9ae7060c09b4c9f907a351c64f86d29ad30c24068812d10220bec119822b1ad2055c0ad806b0a0600426b5cd6b10fd2ff6096824b00211dfe1d08bfc8e4f023c03a87270efe0a3a6b8c23b12c533e606b8cf8878f03441e34d6f93762c8a167c03100660b3a6b6c027073935ae0188425151535a60be83568adf04c42b7408d811a1d826acc08b1ab12f1e0348bc6881b01a40b08157005a134c2064d67803e073c0674d65936628ca6aec5d91ab9036e06d882a9ac71a1c15e4d6186c21e744f48a670579357e67d88649abb112c1ee4d5b82e611fa58ec1291639356604785529aaf0e4c0164d558fd61e426a9c29f00f9105622b8381082a2ac26a8c36106be022c14187609a9f007c06748bf8d2e22fa689c5730c721f446894d3d89e634f255cc9a1157112c64b484b112b12c760d48156905b002c0968b1d00f915be281815a866b13a419a42278f1a1c7417582ef0ade0c6441682269a9b028c0674d4b83e220026a4c32717c9351e28f8c029a8b189c25b4d43806200d457b887e9297252c15e4d41992e0d7a69fc1950a9d34f606586a315ae1a3453040a78d46139c35d885313d20af416280a7056a033438887150e722dbc2918ae6978f05840168511073105b60b68bc69a7706140bf81569a73078438843c781f2294a021c3c70112010a691c0090026348a69bc65306a21b8a69ac69912c52b2656486b89a6722bc1ad8a06881b103428949958b8e2652698c8d50c46184c4664d2f8c36183c4664d2d8a7a1b6a695cb5311890e461c888cc99131edc1e146a1870232222dfc5c109460eac02b85bf146e0f6c10380f90d41349e31286151199348e00888309a1b0c7c142835e92db1bb4377896c99fb035c068882a99ab18b41d8409d8cee027433c4cb38d36258a655c5051199325e0ca8c9693d727ac35c4c9f83f20e846554c9d888623322d7cc9511990ec62d783b10b4d305e06a8cd497ef185c4664b718c4e1fcc4664b538a0614444664b4d8c4e23325a1c4dd03d12c961a582d2962b15042464b0b8d721a6c682409182b6057c0bd809103912b7e18482f6948714142538a42958b20ac467c50f119d29fe3238c6494b7126c58a4a4b92d2206629b8818947b1424513c4fd1199171632385c50ced28966378cca944300dc01d848e94370d4c36f86dd0a82274e325807c936f0eac51b85ab091206240818215000a28624c8c21507b9255e0d68b24929f27145128c74929302c417b42a98a7a124200ac01505510a4e00a8292848f00541234947802a2d0a4a1c01514fd002600a8008802300540084941802a2642009c015002524f600a8a2086a700541a9492f802a292a48ac01514790a5600a8294855f00541574905802a289a47dc01513a5239600a8a5a867b005419e407d802a01f20d6c0150359233e06e839708e522860f081e890f3) (ReplayFast.packedGroup 6 0x29c615c88fe9463009c1cd49f18062336a062c25f04c603124efc9df14cd27b630e868093c303fc24641d784ee075a4dccaf716ca0452401c8030a510d8e145843515520d8a489c3651372050a396c26313250dce4f88360804701cc01188971212241c1b988fd12250dce34880231221029e39687ce8047029c01189a900e6228c4ad896506e60c8c16d88e686e71a8c49d891710f62704628879d0f3e146c4f489b30d9e072c59185e1080a1f1c3e08c2906e627840ef81e31846265a4f0c7c10c1a26ae0f081e7184607a21b9c5fd1951029e4d4802313c2029c1b989ec8ef726cc62d8a448e6f1a8c3ce879f13d226cc67d86cf0396137c27786390c1a079c522454b89e635ba291c8e5054e1eca1b9c02313522784053807311fa0dcc1918a6e872307e4147c03d043d029e03988a71162029c1918a02814f139c591885d101621643eb885f0f4e214c4f486a310da226444f8ae70d9e148c1af89ab0a96098c05387390e6e1dec1c8828e93c3008c4f0832314620b6c4754a4599f60afc26f8b9e9463008c4d489e1064628c447e8a6e946301cc501c2db112527864d4802300e627841b9807313c227b606382db134623aa4f0c89f113221b445388b10d46139c591885310be26b44f487a70d9e1b4453b862d0a4622ac64688931346166455f49a98d22008a4a5c92919ea2a1a480c61704660942393c50319e50dce0d180c706c20afc3ce879f0f421a1c34682b1056a0adc4f489a10e9e29143688a9b150e0dcc3938aa10a46008453d487984be264a011c963004601cc4b788af11fa260a3d8c20d13cd008e03988af12de258c0638b8511fe21e426c84e9118a1a5c4ba8a8703ba079446a8023096f268c479402392de068c443802311ca0c543d88361057e145c3ce89e914cd008e44388e5061229644a38811166a2b7c17a882b0262002431384b7052a008a43cc073115e25bc4b180c70346221455c879f0e9a201c6a489c106ca2a842a78323172e147c3a380f5100b0adc5c347b180c60a7c54987b316a62dc23a2c6850d5610e21b9c37306de245c54d88988e4f00c443d887910d91c863ab812680e701cc350c2e11309166600f884301461662300cbe701e21484622879c8b330d7c1b0883d0116097c69244a58d460c8c4d689e9094a210c23b8ae68b2f2d3c534407380e60b844b744b1864626b44f48d210d9e07e466a446b8d460ac456b83231a2612943ce8853157e268c23581cb1646007c05e84df09de07a453281cf0fda1e2c69044a585620c8c4d689e90e3a165c6904499864626b44f48a031a4111ae19183611aa2059c5c689e117c110b61af83611a1a022c0c8c191078d1036319881d13d2302a1dac1eb040e087a039c3b500e61a5448843b580e61a54216807305b20ed4231810911e60c8c4918885130625a46bd8b2110d61e2c2068abe876b01cc16c842d076a23cc19182b113062bc44428923129a0c8c3ce8853150235241b0869b034a28c44ba8d2104be329a1dac49908c604244798323056235ac4918983096235ec1da442d8d3201ca206cd2117c2268c0518d66878f1ce438d8c7312950e460f1833183be1c42039c331120e0b64473832300e6259448b887b02120ac46bd839112b20ed6590886b0f16268c15e82c91a9e2f821c8c2d90662239c48382b100e625944b183231276245c43d84a50d2625741c8879d10a60d7c1b08be7034a28c45708ca68723241c4b286a30f7d0cc6170839100e60b644888109076a23cc1e381fb04760c14198439185c201cc16c891111e608ec21688f30646042423a8983118a139c23582b106622c8c15e839110be077402680d7081a1e9c541446b82120f1a216c969076b0ed44c143c793060ed41e3433193061a8c27386bb11fe0cc442943c78562260c27382bd11aa07945ab4391878e251c41540738d2201ca199c7c70032265a039c96300e6244208ec1cf040501ce03987210212047418881fb9ae2231208ec323023a13a44a68923110a2354462830911fe1abc0fd89e9148a0cc208ec2b106462e1c08e8d7501e2180446a411d91aa347c5ab40738e420c8c08e82d90562253449188851ae2231403989690a3e115c6ba80ef01e2038430088d50d2e25d425d83910f3a1f4c402842d09b2139426d83330e4e23fa216c46b08d2153c05a8381031e24dc02b812087231a5c4ba84570a3e2214491894d0e420c8c16c89ad0fbe27a46908d470da21b4c57e85990d561ab413588ff085a0e44199893709b21a82300c51f110a248c4a68323135226b43ef89e9193e34846a386d30b3225e42e085cb0b8e25d449b860112f90cc635782b1064626b43c689e917c20bac19886d10156132c48041fb8f3a268c5f380bd135101ce39083231ae223144428923129a0ac408e82d915f2235434b897500e6136427284db03f61e7425d833311fe26fc23280bd0e4f1abc5da8d550e4d0cce34b8391128e35a4415804d03e2035c034802d073231a46a241fb85b226b45f080e10f7e1abc47f89471ad220ac67c8a71091901ce4ba88d508ea0c8c6b888c5110a248c4a682b1097601cc3ce87b50fa620144d5874503f61e0c199878f07221c9c47f41fb86462f840fd8d208e8b148c69f47278d5e109c6a089a486671e1443387830f1e26ac1588975097623541918d71118a2214491894d126e)))) (q (q (ReplayFast.packedGroup 6 0x60c179829304a11aae028894d110a248c539854908d611944d1468580a2195e16c88ae8ae725e431687b083030c9c1928323063a0c5435186c900a229cc2a48887124622144a688ff11e61a14457857312f208340c088d507de072c4ea85f11a0a23144f381f3060a2cd432b890504b10fbe4a688851246217c42c87a70fae24a454383ef004229b2254ca1509510fbe15a83ee83030c9c192828903022a1c42f81e303be1e9c5d98c248d0b0144330c3231af916f646284f9860a10e64a3888719be0bd4408822b046620ac0d688cd00d22d4a216c289151a06020b6c16d059510760b0841580d220aa028c69300a11036367837b16bd014634882e100a21034454438398b6252c3e040e38ef60e0c5ef4051972a038c5398701082a031c02882db083a127451089a31a7a308426c88ef116e2bac0d6856b0aca113429c807c883b29cc20a82db018e1a8c32d841d09f2268c43a88ef11d2115c5758caf18422b0c45b441d8d4610740638bed07022f7c3cf87830fc221946a1842d06462a045f083610d9e098c0738c44885b308426f86a3083a031c46e88e9191a2852028c415018e2fb42eb8a7305c21c04364835b0b260b6c028849d085a111c4d188c905421a0433f86230c261964414807900f614c42b4856109fe070a216c59307521224247851701c213e406386a3070230845e28bdf09de1e0c3a6886517c2044c5b98b8b0c761b3446e8193033e314a028c2db0b2610542eb8a730e02118c1d7842d09660142216c6a3083a10b421c84f997de238221ccc2109be031c35183810a2a2a7c4208033191a0ac446e442d9842137c351841d126621fc48d83810871031619186a315020d840628c4480a3111c1ea8a090436014465b44158d46175c53982e110da226444f842d11560b6c44982b1125a347420a442d94e60b8444f889910da1a8c2a482db11260c8c2358457114a1274684842c81c7038c27c8bef05b623c227cc2e111591056258885313462afc4e584bb03962c8c64080bd03c2137c0f440e381c60e1c206c0c705b6268c4764225970a08921c3c2e11151038e539854908c613e40848387082a2224493895112f6172416d88f50646103434186850d561ab40718939096616f44db896a8b7b0ac4191874516b1105627c82db0cc10e1e27c8a730c661084063841505b623d419182b1179a0e1c3698b5910d621a44b5878b0fde210c6218aae882b152425985bd082a24e227cc4f9186112c63df84b089f329cc2a482db05c21a8c2fe81cb10a627a45c5885f10da2264449848b86461e045ea4439991a29b2216c853134611945914225818e1a8c3198a7710d621943d389b319f60d7c112836081c70ac406383810b7231d425d87d30fb226b44d382cb0582161407181e10df1103615885c914e6103449c842d10d61e2c511888b12d510b615880c714e6152436786d10c5a18c4560896b08ae288c11d8783134210e2206c2b1018e2544493888907660e042dc8aa90d9e1b443168517081a29ac21687831aee288c4b5442d93421fc2206c5a51a3a0eb468a8d76870f1ab43558685056215b42d986330b26031c4a88927111229cc2a485170e8a16f44b5848b076610343ce87d3102620dc1608387085a17fc2c1870f09f211ba1c3c5850cd2199c1c3828b175910364d6840d0efe0b2a245c939075231d42458d0f0fa51d1615880c7144608ec3c189a10e892f3615885b312a2249c4448a7710d621a4554878b0fde24e41658a23155e12cc0708c4112d52aa61c080c710ca268440a8c7518fe1a343f84a9d83262a72535cd1d0b4919862fe86a30396214c42f885913d21e9c40b8b8b14d61b3c1af83610c6e1984145819306de031c54389a303ce07844398c2494d70c8c192832710e62374543892903ce07841f7c847184a2ea41f747818f4e0d7c1b0828b050a0642210c5b30c6617f435181cb0f022aa45e6885305160a1420c881d13d229ac3678033039e0c8c21042018ed20802653c5090c4e1b1a64fc50d06221b1a597c85310be1f7c4f487a706fe18ec36783610c72067c5974c8d8fae21644948a87039628d464082b5056e3372622c19f13252b0e0d68c44883b24fc22b841c808f011c04f492d864624b220ec41b083e10745614c7385e6055a622c4d91791308e0b587609753064c5d441d585d20754101436f86de0dd42c24c0b835a05725eac6a310a6217c4f487a70d9e2b9c1af83610c6e05ac14587608f9f04b45ab815a844b2ec426f8285032608922b9c6330d460c7419283270f9e0a2c5b78a5717aa0896625828b0e721dbc1448c1d0fee214c2b985e9044a0ad44944a57818e295c16247cf8f9e2f562778c208f9f031c3e7819f178f0d943cf827314891f3e1938325150e18cc3518b6f0e3e1f3c52b8c1f0bea306c5ea885b0b6e208c5c3c4370cd5295e06384df0d7621643eb892914ae2dc6010884696af13fc2858bfc96ab308427780c717be0e0c52247518ea2044a522c9b3183629122a5c1970a952d4e2858160884310841004b218106264a57ec5fd07021ae442c87d7102e31fa57cca350c12216440b89c4941317645044af18d72216440b89c512e90dfe22b837e95c3137c35d45158b6a145256fc691115d2aa63198cb4953b067c39c4091825a02440594a738d920d6c23180229227068c06084e91225) (q (ReplayFast.packedGroup 6 0x15f409f8657019e036e05487d081a715cc245897d044a25d40f288d508d61b241ad88af00e618f416c80d312f22f3c06d80f789f632aa06dc573115e11ac47989830d4608940ee86c906b601cc25584b10f3a214c4d1836103961aec2f8813f05262312069c573115e1b241ad807308d608940ee897503ca2354245897d05420b64479863d1306034c003822f01b603dc26c8247164608e442981f9135a20f207bc573115e1b241ad807308d612ac23980b51345036e32f839d081e094a069c5730d920d6c4578073130618f4235822512ea079446a848b12fa164c35180d309b213ec2828b23119a214c3098233160a17ba069c573115e11ac06983a90d920d6c039822503ba25d40f288d5091625f415082d90c7a12ac44384730cbe036c415839d01ee0fa4220840f04b2094c178822b109a23ec2a340db88d615cc45780d30d920d6c03984ab08e623cc245897d044a079446a82a113060774443894d110a248c0268397020e093c12983050322231406d821e820f001425582330456002447d8135150a041c09041918be219c43398c0d031e15aa06dc1f9041e092412d819b0321034e06980da891711ac34d846b0d3215cc4ba865b115e1b241ad80730a9225344428923130634140e58d7d0916217a235c57308d6260c34b849888d712642bd857312c61b241ad88af00e615244a6888512461a8c112863d05b223cc1588ad70cae26cc4d1880503961aec23280cd0fa211ac0e985788caf1e7c3c1886515020d8441e808b04be1fc231ec5730cc222ba112cabf0ae608922b7c6cb0b3512662b986c906b622bc0398963004a25f431e86fb093225e42e3897505b223cc2b781e511aa188451d89950882190446684fd0d8e0c4411d88c48adf15cc45786c906b601cc4b1802512fa15bc31ec5730d3918c651386c6893315cc4ba84991306167c47986c90ae622bc4b1802512fa0d6c03986fb157e268c0f280cb11aa23143108c9e893315cc4ba8963004a25f4364835b115e01cc2a4894d110a248c351859f11e60c8c235845712d2127c31880570bb228241d0863d0932214c55f857f039518f62b68abf03ba079446a82a1043e07e43f4883c8c6315cc364835b115e01cc2a4894d12462214235845b08b20ac43518975126e2bc457c8abf0bf212ec450459f8ae6195a2b7c6fb134a0b1447f80b5019623140da8ceb0ade321a2b9c2e100a232821dec3bd0cd913c6202875a885b00d4019859e83ab0ae44d6878d13d20f9453486cf04d6179c0ea863d0eda20d21abc4ff11990bee3038584804b009421682f3970a23fa014c20d05a5009631884f1105a10b408486c908c60d6c5398051118a031c01288d50ae612da012c50d0612221c4a3802501be20ac0348029053e0a4403e81ad0252057206fc887025a204417d8275046606b41ab815d0e4e062c0358c83119900a6184888703e201a4369824f04b208ac31381ad0df22332012c50d0612221c47280250372018c14f815d02c204b417980df005221f2318c323062a13c4416842d14e6014446288f3018e1a5c4ba802509f32fb446a40258612337c408888711ca251c27c8b29053e20ac5a6802489e310b4060882d00a22214491894d11161e743cf89e913422a1c15f880513461a1c34682b511e613c45338a770d9e25e4318869712ea31d40f38937132e284c4b48525174d13c621680c111161e7c15f82b50d161a1c4028a870eba1e9c028894d124622140cb882d05ca0c5402d88d5060e0bd417b8221024605040a1801d09e213844cb86970f8e25d431885f30f89016e19388050182065c4a5875716de016c0a0814709c2049a445c42d032e0d84193842d032e30044168051110a248c4a6836505161a5c1e3897490ff23e43578b9a90d3126c1d4482d8cb605b2342c0ff14a510b6216886910fe20b434247f191161d82342c051085a29cc2a4868510d221fc47988ff084e0d7c686808b0fe121fe43486850cb605b40288a730d920d6c47988af118a06d42868d7f061221fa445c167171a222634382ca90ff35a44a3841d99fa10720eac2b90d5e07541f248698d0a0144420c23b11e51cee22c873a905b1e743c689e9100a014447f888512461abc15989bf134a1b4417482eb019a074441647f186c223fc442894d0fe120de184830711691fc63b087f10d5e0acc3688b4f177520b60b888de8fe30d841af808b18451f3e0668bae86c706941b147b197de31523bfc2cf14f9108e26e8ae8883316dc211408d883202321bac37517691d16182882c8e4f0c143e74701860a2d5a37cc3090e4d1b4e18389008d5b01546ae46ab860a2ff232fc4111ad915ce4c482890f3a27a416282bf03ca1a1c4fd897514ee15ca254c2b7057d10e601b810100f910b61918051044b35f445741818516066c1b2416d80a2260c0b5c05112fa01440b680c7096e0144442894d0302248c0b6822512f2031c21688d50d4608340b581cb0be217f46828b0f13ce0dec31686cf10ca26845aa84a882d70144351885310be27a43d38ae70d9e0d840b5863707dd05b60c0842d00a223544a6888512461a8c53985490d9222bc34288f305622b5c4628bd503962ec459185f11a0a136426f81f30d5625e414988ff08721b3c435878b0f2605b221cc62d0cbe279c1af81f917d10a4e0da8887060a251c67e843902b6) (ReplayFast.packedGroup 6 0xa0c39e871f0ffa08942948a3e81c7186c2c840418336260c017894d110a022c02080e311aa32cc0f986a3004a05ac2e78b3106f62f7c3cf886506c20d7c3678193033e1cb2071c19b005e24dc4c1804104c611d4659808b129a221449182471842137c27780e30f3e21941b0835f15ce064c0cf828310050e0e53b863b1325098e017819b126e01044b483ad182625e4659808b0af6260c351894d110a248c012816b0b9e308426f84ef165e072c1c188d50c1a07cc2f0840d16610106017819b130624dc6598315063a23fc4a688851246022c012897d1a7a23141318c2109de031c071874d052601045ce429392962dba131c8d503e60c1429240e3818e038a12ec947060a05843938414844b182c2fd87c6818b137c22c8a60805f066c4c18885011625d4017896f018a23cc53981338646068c35182b106c22afc6068c51057e1e740f386070bf202dc09940c58336260c4ba8937129a2214491808b044a0312123c6a30656022a112c08b033600bc4b781a3130625d4351894d110a248c11280d306c231443cf851b1366309c6658c811356072a112c08b033600bc4b781a312ea260c4a6888512460424364835b062a089401184a511aa091c4628947060a151c035850f182e1a140af8161105604a40e4809503e23302123cc8f0866145c070849100520ea2112c3150116066c017896f130625d44a68885124604244b484c1192229cc4628963094a23540b6c547128e143c03588cf048d00be0cd8975130624dc4a688851246022c01780c5818a23fa07fc31d0d461e0c4d687850f1e26cc3ce886705d632040e58b2313b62b9c26587aa818b0c7435181710566034c2138b9306be067c01f8225050a079c0f08c24807f264c131825d0b2e1b3a017c5490336260c4ba86a3129a2214491808b005e23cc191846b056225a45f7896309260312017c19b12ea260c49b8887129a2214491808b005e08e4462803f12c6141c06988d5060a251c4828a4d035a305c0b040d3946a079468d885f05060e743d38ba4807f022c4918885129a260c11c88c5018e05ac27c838118422f7c26c879f15060d22017c19b12ea00bc4c1894d110a248c0458315094a235401f897900522bbc07080ff105607c406988c5060a151c634816d12c6124c46740d38116248c442894d052500fe0cd808b124622144a6898312ea129446a8315005e24dc2c983a9007e258c249848f01c203fc06988c5128e2b142a340d3884212941928327032e02fc1cb8c2a807f25d4210897d0116248c442894d094a235435183811842031c69e8af117be2f1426c84ef118a17e43a68349183e063c5d5402f8116066c4c18937129a22144918969075a12644b1803f0472231428380d312f213c446a852712fa08940f381e1005d149e10688870b8e0d242d48649035913c651a81e51a36214c141839d13d23122069c08b124622144a689690932258c01f8239118a141c443856d0b6a10844be80d311aa0c141a4818f035a13c41a381dd0a4b31a42a34349928e0c1415088870a4e151c1a4834700fa113403182a30a4a05722a3c305166a337c4664527928e0c140358c6902ba07c4292c12d105513c635183611ac227743cf85250c722054614802b0c0e1f0211cc2391855034e0f280d2807f022c4918885129a25a424c8963110e042418a84a511aa00fc4bc802901c202c414988c5060a141c59a8cdf05f2233411584b180d6302a149c197017e044c3a68035058900fe0458923110a253425288d5062a12644b1842112fa00fc46283050a0e2cd44a38cdf119a31a403581f1048f20ac06a8ccc807f0e8c2da856d032e02fc149803f048d12961928327146a079442f839d0f4e0d946148ba889330e0422b8a9b178a3232245c06318e621f206fc70101bd066e349819a88d70c8c3d84433817e1d4456a417188660acc351879d171205c2219c0bf137d05c6159831d0d461e743cf878d13d226cc1758ae7137e072c5198171099602dc278413f81d626b43ef813e879302fc4d1439d850e30a438d4397806a1e7c3a68365021e01044c9403583c2079c0f2803485e3188c34042478ada0e8c2da824700820a4a11cc1e103ce07940cb80bf06c21e7c01ac9b3057e072c6408c3b056e07a2017c6a30bfa16e411c81cb10a6217c42c89e90f4e1ee440b8d850d9e1b441af836f0c6e198c2938c25006a00bc1e4429382320afc3a5868d0fbe20742b7847a848f2dbc42382be84730a2c2198c14844b17f42dc81cb1a220af20eac6030f85066e34a80508323197c239413f9866288a09ac51f18a1014604586c906b6008c028854910f624ec48b896512ba1a8c16d88e706460ac43d88959093a03164d18abf139602dc06181e10e2a04d43df879d06c2064c08580c4826b17f44da8c0d050a2ea2083c4410c462e82069c60918f9022e235869908d61a6c069857313061a8c245897d044a0774457894d110a248c4ba81e511aa015c2ec82a1043e0b640fc88f3064634841248783135a1e144d9879d10ce072c35d8c8115022b9c3678b8d0c0e022c263826313e9034e235869b0ae6260c351848b044a22bc364835b00e611ac25584630a922534442892312ea034c47f831d0b3e23cc08389ad13d2075452f8ae7094a038428b848d12d1041e159831d03c2079c351879d10a626fc1b081cb0d76))) (q (ReplayFast.packedGroup 6 0xd244a181ad10ae019443882e30bae12fa1c1c3150de6291c36f851710a61f7c6a1838317de21d43a1807f06910e7669388d4872f06b428589b087271d34550438d97a225d21c1c41b180624fa1a4c6f30dbe1b7429d89d2868f306c09a832793ea30745d94325910e01f408480e101622da41fc88c5035a142c191c06502b10c7625f82e392862c62167c4d513ed076e27781da8223099413687c70e1e1c6439a87c90ffa0a4c29587750eee1f7c41c847b0cd619a41db811080bb099413684570c0a214c42f885910b61f7c3bc87d71046090c120866b0cd200741ff805d0e5e1cc43d487cb04c604445e28a15076e14ac085847c8527090c120801d00b907662f681d8822301c41368b86803711b4131833700de05cc088801b008a0efc1de426380e209b43358669077610da0cdc923123a066c495423992de2ce44b4420599fe291c4b441cb91e6072c47441db8c161afa0e5c96d148d066e48d81798dde291a0b8c6a709be1cea0a3c52f092d04d62778c3682671a9c570410796e22a1a07fc3750b11038e10281da81bf104451840d38116024606681e30589022e6b9871480b70e3c0714051906e33bc363862107ea337c45a404b85920b2c0ff81fd1579008e345858a802f005c34c80170d2e008a012c10906b60b8a011c05112c600944be80170046022c364835b13521bec2238a87008325d40f288d50bb228ea01fc6fb0c420c1c5948ca70d8e2c7c466402f81822fca00bc05b0d36022c028802f12de068c02d846313062534442892312ea04cc06988f311aa005c01f813506c235ec628896902e2231428b88ff091a0b440b6403f802e01440458923110a25344c180d311aa016c017896f062a0c7416788ff02da231200bc0510116248c442894d1306034c46a805b005e25bc0d186a3004604241ad849512d2147c09a8c91008227bc46288ff09b2251c1828397182e00fc1c6806b1056057c0b080170252072403f804b16de00b442381dd057900fe028802f12de260c64888c50a3e022c0d186a302120d6c4f7804109b2024447f402f805e1a6c02d402f8a92016c23180511306253444289230046022c364835b12ea034c46a802f11e60c8c15883c904c6231401f88ff02e203fc1b0835f172634840cf8878807f221c4a38305182e2b2c1c980df06ed00be028808b124622144a689751306034c46a802300b6129c351802f0472231401a88ff02e20acc1b0835f1726067c01f808b00a225340b8835f06c2248c44280d3050a2a743b7819a806b141c443816d128e0d1c60b81ad04b900be028808b124622144a689751306034c46a802300b6129c18a831d064e0c9447f816d118a065c05f802f06ca30ac01a879e805f01440458923110a253406988d5118a00bc4be82a10046176422380bf032e23fc35181090d920d6c4c9807f0106041c42f886b1646072c26c85f10cf618b436685170ac6070c0bd817900f600a432c823305f9041e3af82c5057e051c0a081e7056e138c423872081a71294069405b80a2260c08389630116016c0b5cbef11e5016e04582f300a2016c045854b118a00944be888702d623540f9861d0a4505ae04580c700a22534442892302d61e7c4d98cfb1296316c26f84ef0f8105ae0458051124622144a686a305260d841af816b0326067c1418a570e350a4e0638c2109de0a4c3cf89a10ef62a1c0108a1485270d841af8193033e0a0c4a5871a80b70144012897d063a23fc02d88c5052623540f982a10c3a0e5c1828a988527022c0638051129a22144918293033e0a1c1b282c50f3e078c67d84ef0ef50a4e0458051129a2214491829280b7022c0638325064e0c7401286a300a225344428923032e2754279885f0f4e1d7c1b2814700b62c82083c05112c629cc028897512c6260c04580c7096e014408389690116031c5f6802512fa008c2238a1312f20e742a588c507060d24206c9bf11fd0e0e04580c7004a01444a6888512461cdc162434980a2235404586a3129a22141b0835f031e064c0cf8349070613646af439d80a2248c4a68885011600944be80c717da235415080230bb21a8c3648315063a0c9c19288ff073a23141cb8305166a01ac31182550cf608ac32c439d818e065c4ea84f310be1e9c3af8365073a0f1a083c0510116031c5f688d5124625344428549004a25f4351845708d634f461080c511e6231426c8c8d15360dec08382f3110e151c1a4834703590e5e0288315063a151c47f40518d2a0142167c325064e068c1cb40518d221a4c028422581d60892131c2b106461a8c2fe875304c63034429885f032626b468587a7057a0b3c2cc89a2844b147c112439d8106051a093c12702810e5e05f84ed15aa33ec42f879f0ebe0d941e38083142d066e15986a30ea6214c3c689e903360af2131c6a31716251443289b30ea5066e53486cf03c22e8a017c6a30ea6217c3d3819704720d94600832705160f1a011c02f0d2e008a020c31d0081008e017819b0d920d6c34c80228337066c045802f04c623fc5c28d3484c7066c4ba802f04c634d2195cc1704b9098e045819b005e00944be86fb150e07740f288d5054218841838ca70da618c2112c4251446277c5fc419b8d2200ba020c86116d500be0cd804111e600bc1128cb2848f279426b422597de022a0b5c6a306560d841af8193033e) (q (ReplayFast.packedGroup 6 0x22ec31683d907b61b8c36e855d097900fe32d86e700a100be443847508c600a45928979075e085410b8209042600bc184830703b2213c26a8185059e01f42a18005062625f432a83eb00da155c34b8a1912ea197449b402f8a6a00fc2f686548037248c0378bef018e115c0cd8111002e006c3a6874f13421e844948b85142a0d9408382610f2a0cda00dc2f300de031c08980e501c22fbc4798923129a044422b847504f60c5400b82e5164a085c10982f106120c1c46288d5005e25f44948289056a09cc1b2871715ca1e7c3d187970e521f244d08ab9104610045b084e1003617dc4ce402f910e1b9c36f86dd0a2e0764017884f12de13541a48313990e215a178cb25041200a429a82f7024600fc4be82a7118a0c4c59486550dc61b7453a818505e10c4e46a81d90512244c5bb86dc854f14d4592820914b2337c15381d90dc61b74178c6e90a8500fe17b85350dce1b7c36e84d5030a076401f854280df09ec18a806f149225a2037c06f034625ba037c06f12d10a9e17a823305ee04a40148b2516761954108821300fa1b7436087b280df0bc45f78885002e09ec063894d124623cc153874b0e9a1d3c4d08ab90f4220244028a8712522e145bc84e509d20d94343868b0d1a0ad447f88c504c22a6c1848021020e14d44ce877d0f2a088419b806f02ee1a5c2a9897518da17cc64c42a79246253444280c70866044c08c82a704c2021c40289f0854f09cc40282a712510bc618a827b149225ba151c2d3042e084c340427b84f62fbc15142a7856a29ea151c05d14dd09ee02e898284e317b413b865480bb005c02e898505b6005c02e820d97de23da062c40b0545017602e80c503970b6c0e54201888a0a9c17841c38d5227ba0b8c2c7062a23fc3a18b2500fe2cec09bc89b00f9017606282db00b9044623a8d4316ca2dca02ec0c7026e115c0cd8c2109e613bc26f8475063a152406282c7062a005c0848923110a253446283bf064e098418c83f911fe05c401480b105ee0c1446a860500ba306c0884171802e03142a4831d026e115c61084df09de13cc063819b110a248c4a683bf058e0c9c18c88ff0386096c32d865502e1070e13088c5129a248c18a85df166a23543028110833705dc1fa417192f204dc23a83af110a248c18e894d077e221c22b865b018e031416386b3062a1b8c36e85170a7615742ac83f5064e096c136826100fa052c49b805507ba0f5c2d885d306f6341450a8a1f0cd1052e5aa87e106fd04de09b82db018904de18a8549047218b44b48537110e2534442801703360c74062820d126e126c50989e112f2070c1f986510bda08040b88163063623fc17a884f029604da100c887018e031418a8261063223fc17a884f029623140cb84f306ca054667d879e8297052c0948151167e01f20b8cb850a920314163801711fe1d0c19b884f033e0a2c3ca879902460d943d787ff0f4a0e9429681710401070e29b831d041a24dc24d80c51426278421289790c5a221c4a688850cb60b1c359831506b604244668655098a2a1412d807900f609ec13b82710742080418d88ff05ea213c09884d303860c4c2b183d107a628bc6c18a288403005c1a3882112522e1434582b5066e16841008794868f1e8442c8346884b0c7432d80c5062a0fa41f5843d0caa096c03c807b04ee109418d88ff05ea213c09b81510296158a212c3e9018e03142128137109e1032212c887110a031c1638017137e23fc19b88e50f2a252c46a4327802e2e143a1420d8a6e253444280c716aa30841df879f0e9a20e426c84f3118a10cc10684250c9a23343f988ff0d520c641f78326884b308427988c5110a25345aa88390c5a196c18a89790b6e109412d82610632195433488ff166a181446a4425818e2d543a68433077e03141638017084908360638433184213cc46284df09b218b429b88870cb6031435983e907d6109c329820d035a10dc130831911fe2c9421c84430ac6121c6098d0512ea16e43344437876e0fbc60d442787d6031c219865b018a0b1c00b865504b6109a219c1691a31109e4a68885084b26fc3a1431d818a0c7416d897c88432a7c5f8837e863b031418a8c2109b213cc16d86f30dba190c32586df0a76291c64a84630212221c46688c5069206b42208065063a21c220dc4b30d590ffe099899c818b2e1406283bd97de23f447541cb91fa25ba062c3bd0396152418a801717de23cc47188dd10e6340406381790dbe1b7447485170c5a115c61080c509de0efc1fa874304ca0ffc3e084150ea6334220ac0c710b21f5c494810714290ffe60d85f510a617a4345892887f3308427780c7178d0fd60b4817317a50efe61084ef018e067c1458bc6864f306c0638c21018a13bc19341cb83960ef63438928876f248c442894d119a0fdc4fa4383928626f20e5c549062a005c2318109070609a418f88f311e221d40e580c71a020d2422b8a610dba325465784d90c86191c45b882911de06e45e488e10a2a23b430d83b68707152418a83bb0de61b7c28b8383064205a40b981cb018e115c5e9438387060eee5f788f087070c54084801708c60e0c4ea86bb0d7213642f883b717de21d21dbc6f30dba190c36f853b192a0d244a183b710ae175c46643b78de61b7c29d834912860edc42b85d711890ede22086f30dba192c36f853b148e) (ReplayFast.packedGroup 6 0xe8c0708bfb102504061a5896f11aa18244b18923129a221c09d86c908ea124c29b8a47040a08e4088848d00ba18b4080830716c6063c4bc85631a6e193464e807c84e71f043538ab4808b068c13981a3050e0a0c02281a30d0e1a3435c885310be1f7c3d38361181e356c3a14045857e0af406180b703be2d746128ae50a421ca402282cf0d710116429885f10ba1f7c392880b0906045c2a983b900890c2615986a90d722a24429885f050e0a0c3c687a7177626fc4d28739018602dc198430793e60d943cf87a31366208c35c8c1b0cd61a9c1fd87c285a7006c69a42cf8d4e316c35c86bf0d0e13ac167427393e62a2413984eb09ba1a1c35282cf8f820afc05b808a84f7073c386421585621e9c392878b06ca2afc08b82cd050207741c84213803632ca106c0250036082434a801b11a20ac44e58ca884131a5447341cb86c226bc421414d83ce31ba0a5c53f18c104de104835105a5046657f820081ff139426d846701fd04462998708820b01f40d6829f091502e624683cf092101064a3881105ea0bdc1f3822b0252354c1f6403f825a1c0440886ab069a12c201bc53d091900be02481f1005900864c28bef05b623da00dc01b002e261416d8017041a006e010801b05b609ea00dc01b006e008413d82f1018e260c4b4802f059e25bc179879d0f3e1e840d1834b103a268455c874f0232044c5438335142a136401e80e103ca20dc1bd803e805f00dc020897d0042260c13d82f1072e1ba44b48457110e031c64a86df0a2e14ec0178979164e0c9c51e88cd005201b64b4810901c202c45b48bd3031e065c19188c4805f1b7436f896908ae031c084856d0b6602e44098b85194623fc46a802f060e2522020c02104f60b6c01b802104f60bc406384630212260c4b486e7008225bc25e8b8511fe0d2c51c83af12f2221c36f86dd0a2e192c3218b670842038449b8aff05a6085435683dd00fa10fc29f88cc808300844c1827b008200dc4b48021130609ec178806d12f102e636f86dd0a2e18b409b406d910e0c740638397055a1b9c64a86df190e145c1b98421126d008647e802103960e22010c02105b6008437786930172031c01b83bb029a17f4184845717de32c46108875116e136408288e10966176c4ab8af500da18b44df86dd069a23fa082c5fd0b722b1c3418afc80db00dc1dd830917de2374063811111c6041461084ef0d2605342fe83af0426052c2b685b3194a12cc2ed858503ce0dec52283d5107210a43334021817200dc4918969004201b205cc0b9077904de3ef881d08fe2dd42ce40b981720b6c05c86930de600dc0a683250692115c5f7887506ae191c2e18c630b4e266409b435790ea1bcc06383af042626fc47f834f125e113443a83830be2253c20d88e0869300dc18443258de6031c36f86dd0a2e191c1d7821306122fbc210887511c2106c1a4430997de23a20a6cbef11d902e635980c7006e118c0b5869d01720d2c20640b9910e0c74226807700f225a422b86f3192a1b7432188cd064a186c1514037806e053400d80c705e20d5c167879f0f421e8c4d0874f104624a4543880517de1a3415a81e719c631d41848691110a248c4be896f153602e40d185830b021cac08c8a7900890b3e1c98691059d0e4e4e0897086af053413d8309072e2922184c2db13050bc6178869114210bc64bb898284f72fbc671418780fa24bc4c74037829a061c0a68983004a00dc020c397147100de443814d1306031c01b865b05e2009450d869712ea09ec2258041058909ee063896f08c6042426183a9126e123c1c080e117be0e4a01bc037030f1a445ca40378a6e29fc18486f3148e061c01b8c650c9601f40708bb713060d5c34b8a3d118a25d410b893707022f8a0a6c3bd077e1acc231853704f61a4c0bc8b030dde127456c818700761b6c13e807d029a296c16880c71346237443988e311da23c447081050bfa0e042dc8c2d15f909ee13d83bf877e0ef60e583bc877f118c08486f30a6e29fc6328a470c960c240c383bf006e01f43498b03093a11341d485690baa24f404a82d107be215c081840f000a0e7a1dfc0c7134623cc1cbc34b05e5041600d881b102e1e9c42c810486af221c0d6839706ae26c21c4cbef11d505460a8836086e7112c3de4347938a24da193c07d06a6194c36e431d86a60d22189cbd7069616ba184c49110d21232037c4410c8e171c67b86e10cee24f403742f18dce1b944be42cf938225ba153c2b1056623620bec17d06a909ee00d894d124622144be802118420d841af84df09de064c14283ef183901b6491801b06c201b41af42178de62742010c0c70f3e33ec2778a870f421d3c5ef8b7300422534522897c80db031c0888193129a25f4142806d082a2ea20a5c3a90036005c2a48b0317de237443988e311c223bc47888e9018e2d540a58c210f3e1d345c884df09de0d7c2958c1d082a1fea109cbef11dd07661b98aa6817302e41c4419b8c36173433b410793761ae2082c36106be064c036406f8826159a036c1350266307202ec8d5051233fa00dc01b002e017456889868037006c348827a80a3201c2a7401b82d6006c0d18197018e01bc13d8315118a25bc37486df0dba14ec179847502120c244088105005d00fe23a8463021200a45928aff075e07e401f82a71186230445f865d1936))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6015802500ba01444c1897d0036258c491894d110a08fc08481ad06c223fc3cf87a106961d744d9874f0dba1b7c60d806d042e071446280bf185630ec15f8151056a0adc27a8213133a17b400e884f02460502036c34b0036258c0368537118a25bc058c0bf09da0542028c01b12c601440c781a312de065c462850700b225a44a68885022223fc18c8ba913061aa418a8c9506ba067c0c9897d1246221c36e86df0c5a145c29d89bf016a030c05b810b0e2a04640588b270bda17ac328897900fa018c14f81e904a627ac0f985b312e902c64b188c512de044447f86a90a0e248c4a68885119a0edc1fb806b08ba056423f8123152a1f8c2678029039225e202cc49316b5014607b831513061b7c28b820d118a02fc028896f137e0162028c0bf09da33ec0284059821223fc10b88c5017e0c5436e862d0dbe25f400d8963110e14ec0b8816f00fa0a7c10e8b270bda17ac4bc884f01622c940fc82110d36094c4ba8059193605043af8826843b325446280bf12fa248c4a68885119a084c1fb874d0eba26cc0a082bf058a306c61d801d173d085e1158cbf026d05c605f8923129a2214084817104c20d94615879f0eba26cc67d82bf183630ec15a84f5056e049e38c899d0eb200740934213918a02fc36e8b7b0ca905c647f82c7129a221c44286c90e8605c403f80b100fa08ac427420d862a1b7c28b86dd0c5a03dc4b4898312fa006c4b18923129a22140e288ff0d520acc18c831b137e02d406180b7041a25bc4f784eb09ba084c20b8435180d084e39c89f502321c42106c98311fe1aa436f86dd12fa221c29d816d0dbe14ec64a89630a0e152447f813b0dba2334035820d00f206e432a8159152a00a2106c9830d5218b44be8923129a221c442807d064e0a4413b897903d20c1c35c828b10a61ce4388857502321c7422e83b683d317c468281f304a5072615986a90e3e1ce43fa871109ee15d422e84c9134a1fb40e8879305dd071644388e5060a01e403b8cdf040a150a07bc98312fa0b1c07b88c5017e0c544a688850d921b7c523851712de13b467d89bf0f3e201c20b83650aa20a1433287430d7e05bc42f875f110503de4c1801b12c60c544be888706b6042436e86df148e14f42a0806d11fe1aa418c831b137e02d406180b701ee05b659385ed0bd619444bc807d00c60a7c12981dd03e60e3207bc8ff0566248c4a68887110a2334287806b01ee01fc39c87110d36083208cc6a9183617d42bb82230bd2214a07bc07d0392056454a813680db221c472816d166a01e424280290ca901764c180f70212006c01580250232065c05f805d12462534442823f035a054447f84ed069601b44b740f793060c54084801b0056009408c8197017e017436f89bf0a2e23fc036896f09da33ec40389cc80db1b7436f85170c86006c4b1888701ee0c7429d8313089a188c151806d00cf1a3415f405d82760a84443835b00ba25bc0e284ed02a20c5436e86df1436190c29e88cd00ce1114100821d013d046601580250036258c491894d110a08fc08488c5008223fc109811912de068c10b81ac8233141c150888702320c740dc844d13622c5c36c8533160e23320d6c2b30d520d843ce879f0f1a26cc17482eb137e269451986b903a2179405284c9018607a208ccc950082221c36e86df063a06b4321853b119a2da408c421780560094462804111fe0c6c18c831505661aa432d801b12c6248c4a68887110a08fc36e86df0c86192c28b89bf016a02dc0d6896f13de136426e84eb042e01f403f89930e7a27d462c8a890eb217943ce81250f1a0bba10bc53f030a05fc466806b02b106b636e864b05420c7428381ad089a32540318159013e2a5456642138056009402088ff05661aa4491894d110a08fc00d805d12de068c10983610f3a1e7c3c689b305d20bac4df89a514661ae40e885e5014a030c5a1404186960102109c02b004a0c5402088ff06360c64159801b12c6248c4a68887110a286c03f89bf01861a6c612820d989a25d2020c887060a151c3118040840b221c0d681118a0e251c1954101918a141c12e88ff0d520bac092806f899a132c23f402b80560b6c088402b8056235400d8963118a02fc34d8bed12e9017623a896300ba040403783a8822300ac088801b040a0f2410442058d2a22f2088c8d511e6084c492406f8c8e221c29b8d2d176e01bc46641018a6e085c5db80f680bb292c4b1404586c21e743cf89ad1366222435c402b841a0b6c00d89630d32235410682c70d92260c109897500560794304801b12c6248c4a6888509b2141c2878501191625bc466879f100e068c18485df18b20d844e586bf050e0a0c3a1816f02ee1a1c345868d10a6216439f8551102e30a45de858a8057083446a8983042625d43048923129a221416386c900560c24022896903460794304801b12c6248c4a68885139631ec162805d0d160ad442f885910ba02d4061828705061e9c3928817101630941b0858b0b0e05cc0bb837b08e6125408b8553078224da015c8d503ca00ac032c9a511fd00ae4c188d503ca182400d896312462534442810112d200ac02ec1e50c1231ec614885f0f4e1de41b2835f048209945d4402b869625bc46a88870d920a0402e82890dba25f431686470c960c741898979035a11340328a43013e24dc56685b50056) (q (ReplayFast.packedGroup 6 0xba413386ce806f0fa41f9862a806b173c4f6402f883e33a431f402b863e0a0c1af401d803a1a44014c01d0d2a00a416d801c805300a405a801b12ca245c43d893b003a00ac11f810911ce00d44ac80eb1926030c05b82b1117a00bc47f86a9062e340c3c187890f1e1f9c55f82e905d6074401b819300de1c4a01bc317035900be364801b128e0c14017818f0346256c50080370e4e0d341a78801000607c4082402f860a251c00d896512b203ac48b887b0d9200ec3768a010396258418a831f102220040f8806919c200bc502812905f2057c0ab823309b205fc37186550b920854407885f0aaa153c60d843508562f62017c06903e2006c1828965053e1ecc43e802f007e17c4119840f026218a40af85d109b2085442f86be8077006c4ac80eb0076072a01bc0370dbd00ee1828947062a331c408880100d200dc01d8d3b0a8500ee59e8c08806f251c1828811100207c40348ce1192a14ec01f8a04806b006c473802912ca245c43d893b003a00ac11f82b1006a23fc18b81ad031e068c085895b05962f0c3c184d91ac900d600d8109016a324c45e8035006e068c4ad40378036042405a88e7192622f415880c3122e24ec4a3803512b600ec01b8315069a0d3c4e081cb049228143ce80e103f201fc14f89ad14a6012c55f880112be077402485c9043d00de18289471022200403480410d3e00da020c9e5020605ec0ab4037928e0c14408880103e201a46708037007e2c54502403f80d207c401f403b8036042405a8c93117a00d44ad80b7018611d448b887b12761b2401d8961008227040e582490f3e1e9407389b310162afc60d81cf0e221c543fc8ab50d4e051c4ce4041860a251c18a8cc7102214f42a0880103e201a46708a05007f0a7c3d9802f10fa103c3b3403b860a251c2eb82a10076072c12480e103f2294c400800303e201a4634821f19c2093c0248767125e281459e814a80770c144a38315198e204436e853d0a822004321864b140a08040044035860a251c581853702f200ec384834d069e041401f8d4a8053007416d801b1346239a00ec01b12c61a6400e40258c4e2fda00ec02912462534442802b047e0d6c4c18025003a00d44b7870b034606b447f80410162231201ac01d130600ac014801b12c61b242a48cff006a063c0cb8193033e231408888ff0d5226fc05a810b021a0164028896880b322144a689230036258c462811111fe26fc05b80c3016a0acc354854901ee0bac02c8a3318361ae426481d480b3231408888ff05661aa41748923110a214c3ef8101134a1d5c0e8871480a3141c40c84930a6e1a6c1d08473190a25d41bd8429079a1d4c49b88590f720f1201ac0290de600744c1802b004a006c4b18923129a221411f81ad06c223fc3cf834b136601444c182bf0d0e2c2a00ec983005600a400d89631246253444286c9003a063c0cb819303460d74462896f19fe044437988ff0d520c645d48a9d0eaa26fc05a80c3016e1c5401a89830d52258c4b48b0b0566214c3c6806d134900d62838819092614dc34d8473190a25d421483cd182a24da00ec98312462534442803512de016405f84ed19f61e7c1b2801d10be297200ec261017e1d7c16282bf142e220c15a801d010605bc612405980520d6c01a870b12de0c544c1802b004a006c4b188c5008223fc35482b306320c6c02c8969137e030c05b805d057a25bc491894d110a1a6c512897480bb196c4c1802b129a221411f885310be21743d3872510160d944c98087011e356408b85550a2e146423b84eb0dc61c743238a6512f10166015802500520d6c01a870b118a010447f831b0632260c354896f058e006c4b18923129a22143648475137e030c05b80590d3625d4665871503c2269202cc0b70cb62534442823f10be21743d3872510160d944c98087022e023c07a8d590aaa1d1c26387fb0a5d00d64c1802b005200941638923129a221411f86c90a921bcc67f8035017e01744b4805910be306c61d80e500be0d94615879f0f4233ec3a782bf09ea043c15a82b70665017e442894d1246260c11f805910be306c61d80e5017e26fc02f817717ea1a345e940e5817e26fc07280e900be0d94615879f0eba33ec15f84f5056a049a02cc0bf137e1e9c02c8c1906c9017e142828b0e85017601a80bf137e23fc00d89630d92124c29b848d01c20b1c00d8963047e0b9434d8983110a2534491805910be02fc4ba87530d0e0afa02cc0bf0f4e1c943af8365058a0afc087828505160ad415b80190e862b940b7872f0286050427a805e806b260c00d8963124625344428109118a016406180b7006a25a402e88ff0d520c6418d8b0b0566214c42f878d0f4e0d9415e828b0e7230943aa806d83a6074438e82ef08ba049201ac8c50a920c544c1896312462534442847509261a6c11c803512ea341431688ff060e0acc18c831b0516313a02cc059081a017610b820480b3124c01a840c80a302d405f85bc80530b4c012801b12c6248c4a68887110a00ac4c1805d12fa0144036818f032e064c0cf81a3118a25bc283811100b223fc4b486a9056626fc05a80f705d6048c0ac806306a600a207bc9bf01860acc35487910f1a1e7442989a506be1ae41428c4b184a11740e987ea805323fc354897d110e325436e86df0a7605b4466806b02b22a5401481370ca9) (ReplayFast.packedGroup 6 0x34e40280d289eb022c08944f187760e1424442078baa081a277c643176e0efc26644e9877a0cd21e0c335043a0fea0d8c1b1078208ba271c5d914c5138603f804a88130fdc204822e86370c6c5f244df85421ef2267c1730599075e0eb8254899b0a5433e44cb8362070403e44c98bb219e2263c3c507b9130e1e7867c8983176410344bd80aa087a15bc14d0afa0adc38e80a9057d05460e8815085230eec1d78bb684e70a441394137852204da083c291020d0436148810c822f0a4408b40198522006202ec29100b9044e1488112896b0a445c140ff852203fa259c2911339012e148804a89630a443c043c785220f1a255c29113250dd61488374844f0a4411344a985221d82146c2910519129e1488c2e894b0a44665449f8522325a24ec2911545126e148874089330a4460e4497852220fa249c2911869123e148886286530a4419443e385220f8a245c2910e31121e14887f6890b0a4438f448385221cf223ec2910e7111ee14887c088ef0a4438d446d8522312a235c29110890df6148837c88cf0a443bf44559a0e258a228c3b907e111061bb8440889f0eec1f2848880df139c037444d879a07041174449879e0c1a223c20518cd110e1fb809b07e911061d886c6840f0f14340417b840e05ea21ec3dd07b6101c004443987ea0fc40bf81c100fa0abc0f4867e886f0f4c0df83f084c70984131411d8d520472171c07705c50cee251833a833710fc0cd42718dea09c2219c5cf1659109e2a48706884b1524261441f8a9212f20e3c549038d106e2a48512882b152438544118a921142205c54908a910062a4844e87ff15242a243fb8a92150a117c569045d0fe62b3822e87ef159411743f58ac208ba1f8c56b045d06f60de822e8383070411741af835e08ba0d8c1b1045d0fbe298822e87db13fc11743eb89fa08ba1f4c4fb045d06fe0df822e87cf124c11743e5893e08ba1ebc49b045d0f4e25a822e87a3157c11743cf889a08ba1e6c449045d0f16223822e878314e411743bf8a7608ba1dec533045d0eee29b822e8773110411743b78a0a08ba1dac50b045d0ec6284822e875f1bcc11743ab8a0e08ba0dac1b5045d06e60dc822e87531434117439f8e0a08ba1cbc4ab045d0e4e37d822e87231ba4117438d8e0608ba1c4c6f7045d0e1624e822e837706ec11743838dde08ba1bbc6ff045d0dce253822e82f708140bd4291852225321abc4b3045d0a4614886b305c20b7c44f8903002e00a44aa429f81d6120a148c69112a104de09b860c82cb0a7c148807c812f024c04b8253152e087a02fc2ff00bd041e3548a8f023a041c0b2805c86a70afc15e80bb02990d46119861504ad0cf6635807c845f25bc117833d05c2229a117c22f12dd0d260b986dc867b005c00e897286770814087433582e61b6a107c495041d0cce0e286fd055618440e886788317196c5cc8173038a027636e86db0cf202740c5830904de0c4c1aa433185f60bda11ac07f00f908be16f8908830f0b7c170890f115a005c00e898081c708d4071400f801e08bc4a389208007000c0c3432f80060e0a171c00305c50b4e00182d283df000c0f7432b8006250a193c00312810c9600183768647000c514431d80060fc218cc00312790c4e00183528613000c49743078006245214ac00305290abe00182ae85f7000c19e407d800601f200ac00300290ba627986be84e3192c1a186e0824f164c13840e781ce049a172c3b5024d0b4e2df8126859f279c09342cd932a049a162c5c5024d0b061d88126856b2f3c09342a394aa049a134caef024d09762d681268483164c2f142399582049a111cc05024d08766318126842f2b6c093421595d6049a109cb51024d084658d8126841f28dc093420b8416049a106c5a3024d081e1038126840b0eac09341e98c92049a0edc653024d0756326812683a3190409341c98c9e049a0e2c5c7024d06b62e081268347172c09340398b2600e20cfc5930ca9065e2c9820e8327169c093417b8b56049a0bcc5a5024d05ce323812682e3164c1d7416f8b2617720b6c593075105662dd8126801b170c093400b802e00743cd40038006223400b815910ed000e443800d0006002c0ac880d003a0b84437415985be221a0a8c60f0ced030e14e836c815f030c5e04085815e02120a5c6a912a5051e2798ab8820b1abc082403b8d5e00ea0a0c4e7146504de0a687c0824f049c48682df12f1049e4bc869512be006c45582e112f1049635384dd0d6d047617589d70d71046607d8120816f02dc2544117900a0ffa08ac0e51221044e62d81db02661f02039c489150a14f403941118ba635e2042c4d5155901d60138411073d006607580c705621f4c3ee89ad0fbe1c9468182cd15ee0b0408a8113086609a400c8085139e01d41d1876b0239043e07c848e821b117c22e8bdb070a0bea085c2cd059205cc079403b8076007c53482eb0d9e179c0e880a50ee5041601d801f065a297c1f28a690d9e028c0e7891882032cac1ea40f7803600744b38695130903d615e8d630d162b22074c2750bdd039e323868e81cb281c34a82db112e241c5f788da8163145c601408795f63222037c6050d7d01b635285f90d6d017e19d8b4880bb0a2c142876080b319a433686350119014615989ca809306741b24041803a22ba01fc01712ce006c459403b865e))) (q (ReplayFast.packedGroup 6 0x81c1cd800b0d5213144cd8a6310a601f43c68b8902c614fc4d289bf0dbe0784649801d0ae20c54451855d05d502e637684ce812b1a4434a809509720b7c02a80e5094212b403b85d501121bb405c829504221a0412085f107b20dec00e809881730b7c07280890d2a025425c820702060e6c02a84a1095a175437681e50c1202e404c89cb06f6269415883d9112a14140b880e6840f22c400d896482071bb403b8103065d046e45881411145040e02a809505be039425084ad0dda022425c85d50d2a17c430c80b91162228c04c84e706f61afc1ec8853074205c43ef8c030a2e0cd205cc2df003a039204cc8b115ba228a04ac0550dda025436f83150112175403b86930d22040c34a82df01ca0f741ef817101722e5407082d101320a0414a835f0f3a1e7c4d689b3108631ec476409987be01dc34082c5195a046c63c40958dda1a4c2ea8695055a025404c820707be19fc340853d195a103c3218008855b17543498695055a0154162c525013d040e0b9823904220b141e080370529022616f86ed011217541ab83c514c613c408183bb077a081c1f882ad1439081e04a809907ba05c410841038dda0b7c0448357078a175453184f100ee0b843498695066a1b7c1178319012a081c1ee83df195a05c405c800505a2040a278c07d077e05f411744c3913a006c4984217898617ba044c2df01ca00744f1821705be039400e808905c23282261c22d00f9022616f80e5003a05b404482e109e22292044c4630cb60b7c07286ed01120b84202c693073502262b685b50112130c5554089803a079c021c5b5070215b41d1850903ee154420287b50112010c1e1457185c221b2290c4570a41146e3498d168017004c005450591b6239c00d8892873714144ae40ff96fa163450785890bfe03fc2b8839a80170044004800b1061142622b856d070207dc4fc45058a12242a17fc2ff0a351336266851a89df141428d44df89de146a267c4df0a35075e0eb851a86a3133c28d42e586a2146a007c00f0a3505960b2851a812f025c28d42cd85ca146a134c2690a350ad615a851a847f0b3428d40c38186146a02fc05f0a3500de11f80368aef2d1428d4035806a146a012c0250a3510ce219851a8497092c28d441d883a146a2b9c9470a3508c6118851a83df07bc28d4327864e146a186c30d0a350a5614a851a8adf2a4c28d456b9416146a2b4ca2f0a35018e031851a80c3018428d422d845a146a126c24d0a3508ce119851a8acf185c28d45658c2a146a034c0690a350c46188851a853b0a7428d425784ae146a129c2530a35095612a851a80d701ac28d45638c4a146a2b0c6270a350946128851a84b3096428d455f8c26146a270c6230a3511a6310851a83e307c428d41eb83d6146a150c2a10a350c2e185851a860b0c1428d4187830e25f21fec31509c20bea0cfc3e507ed030613e819e80db03044d1402f8746115c27383810b6a11a43e987d90fae1f7c40e87bb134e21641bf80890786271403683fd005d157605e8b40845708ac28d426b84d609b441e424f849e146a027c33b040a015c0d1817b009e0c8a2acc11308a1155e253828508ed154e1f783f68aa315b44e284c383ee204a13ac6110c8617bc5db86dd04ea0efc03e832b0985153e1d783bb0dc1152e38881948a93175c00b86810dda22ca2a3c61d0a35014e225805307bd14de1e28536886f10dc268822e886f0f1421b454587d613e61d888cc85ff0bfc0dd83ed026213e40ae43798026002400883788a8703ac06389b88a13006c45444ad87661424256853b914a006c4ac41f383e6146a29cc3c5075e0fd229bc113045d14d6598851a83ef0e8c3ef881d03ee0dfa296c56d08ae1f52152c2a50a35085e3768173042e14b436d453385fe146a277c61309dd07fe68681ff0f3909be276826e88770d3417a426f833a27ca100c2010a35029e13786dc808710ec05380428a3b1c540788476832b06540d2847c88b7136c234439b88d2116c22c84b2805f15b42168a510b3609ac469863f005e20bc28e848686730f141cd4225862a0ce411288f28a631434479418589aa06141fd44c98cb62834264410d8d1204320ffc81d135a262c0ff831f13190f1e19082ca83031e9c25881811a1a0c841e3452f848e1232296c3bb0759041608289a48a5704d460d81168a5307e41d684750215149e35286a708f50aee15d8d28851b19a414686668a4b01d41ef4523873e1302146c08f051909c637a827109960fe20bdc1a302f5148600c8c748a37235416f85210a36232a290c89105c2235228fc6bf0562217c3d38d0d17ce105c55f8805097634e423e451b802e007446b42e388960b8a28cc5f90c0e04da28ac2d90a2722bc28989108a1b0b64457850d0a27005c00e89848a1b0b5448844c78bb2131a285c3bd07d60fe2263c05707a6131a176cbbf02810b9e173868705d900ee4d2803b137d14264ff89c3126d06be5c780bb029a2e5a089c1bd035e01f2069c9b301a6044a283c9a50636077c38a83138506129a0bec6db0dbe0c4c184827d02f90f361e6822e85070a1c14184768a0b0c14068881106120d341a781b30e8913fe0fc85b10c5a16540c944fd86e60f141f844fb873e33c222fc45f01de11fa139c0f50bf220544d982bd18e22ffc139439b87720e6a27cc063066113de4d088151795) (q (ReplayFast.packedGroup 6 0x26c42588f2814f0b7400e408b872e156200ec01d0042000c14a401f803a00840018295003e029c045809a81d3191407440a787260ea41878cee8117007c34c800312c6032c05388ff060618441c98ce709961b1c26c86b305e21a64001896312460d6c28688f30666281c04584fb05622b7c49b84bb07020ff43918470814f1a64001896305ba2e1456f408b8556130200fc3930006321c46683b10882334c34b830d0606026c4ba88ff03ca0acc00f81bf08a20e5c4b180cb0585007e001839307621a5c4ba8441060623fc159830d03ca334c04d8adf017e0b0a00ec003003e00741de8c86803b022c00e839304e2112436f408b803e000c1f58c86803f007416e801d0d320e4c09a801f0996022c13880a7077e0abc291408b826a0e4c00e801f0996142c045800309f104d600e83cf060e0e4c36f83bf0679029e001827107e20eec25f401f85362cda00ec3930006007c0a5813507620ee422880a702262b7c00e8910814f192c053867c826b022c00188cd003e0e4c09a4043877a010a0a5c01f0726000c6438135877a0fac021c3f7088605f200fc08b000604d41de801f0c3e233200fc0030d32007c56f814b0036258a00fc18b026a0eec00189690d660bc400183930d32258c09a83d30212145c32d893708420dfc3f088150086007c555413581160e4c001813507720f3c1e886df0db6192c03e818309ae233209ac1350297000c4884135826a0e4c04580030296006c56f81bd07f2142c27c414b800634d209ac08b000615141c9817d07f1022e1c9827480e301c4040c8ad000622ba038c8b10c0a0a2444c886d01a61e7c41c835f06ca05a409a885f0ef20244402808b0e6601c4137841708ee09941368293085619aa038c13510be024444c886d100a022c3e6876310b21f5c3bc828901a61e7c1af836502d220e4302846300e2069c23b84f319260994033846f0486100c1314071826a217c048889910da201404587710ef20a24069879f06ca20e4302846300e2335c0408245048607940ef85e7073608a44df869308a904d6144886d1132034c3cf835f06ca05a43028463002e306c35f814b026a04cc174848b09ce1d943cb81a700e20cdc68f8405115d031e06384570fb50ab60b281f1049d0aa60e28192852b005c488422385f60be2072c4e9004101ce25180570bb2088c10280e500e610f2135c0cb17d909860da809a82ef05dc14642418006061a06cc0d9013500864c2802115a50876185809a8043008435088b284370fac2a9421583da28b2108c5730135081e25180e483d32f9c23b41bb8d2a14320bdc3ab0135058e0dd809a823714cc17b410384d619a412f82611079039e0a6803e81cb068c02b817b06760c8a05cc1e90456084a04ec6b11091026e46282e105be223c45c801d002e231a04cc5fd09ce147a04bc57319fa2bb420e409587e20fe41f784be81270e7c1f383e907de0fdc265848902da0852017c321063e0ac44e584aa80070b8400182df005e0392011c381018e008c63a868d1985008e0f286090fb2269c0118cc28113014447f403f894a3364293402f8d2a00fa006c0f1078d002e15986a909ce2762001c2e1012a00340b682df01ca02243488695040e130c376801d10da226445184e7100a00bc0018bb7012e1b7c18a834f06120d2c1958505134602d464980cd111e024c2a485f118221afc1cd88530c3626b4005884301c20aa2049c2b1088a026c049800b02620aa40ab80e1060a0b2c3c189b309e9025e3768003176e1a5416f80e5003a228c34880950986022410384e7100a226443685d7001a23fc35482b3028226fc429885f10ba03343c687a710160c6c4d281dd0a0e0a8404c85490852025c2aa8411093e101c2538433029a0e6a04cc5f10a8e30441cd400385be039400e802f0d221a5410380891146139c28b854100060cac47f814110ba202c2a68429013a1522017c69511462264006865b05be03940448691040e0254261853b0d2600bc1cd40038132190c04e82df01ca1bb429e85410016000c222832e813b1a4416f80e5003a1a54451800d0112081c04a84c30be23044202409985be03943488695040e022400e88a3012a130c37685d7001a1a3c04e85050be2268c608851a801b0b7c07280890d221a5410386ed02e6003404e821d066a17c428b801d0656228c33f84e70852215435f4095812a1a4405c409585c2025421f844b05be039437688950612026205cc2b305c20b7c34a80e5040e1aa40448095087e112c3768099062a00742b888991146046c429885f137e1e343d380cd017a0d7c1b0849f1349026659986dd0dbe002c325853f00f9025617080b905be0394348809911fe02542ea869501121bb410386a9003a298c4368899114601f461f8163137e217c06680bd0f4e022c1894099817202542ea869505be0394376830900062ccc1a486df031214fc2a0817105c2002c04c86810c36103c1cd83d905be272c1588acd0a090266376809506120d2400186df0a8205c417082df01ca2ccc29f800b0d2a14ec34885d50172022400e809904360f6204cc20706f60e3c04c8609073502e604a85d50d2a0b7c07286ed0172157c2a384e101ce0c2400183490dbe14fc2a0800b001205c425c8cad07a9039e17088ff05660b7c34880b909c2151c2af85f10d2a02542ea80e50dda) (ReplayFast.packedGroup 6 0x9c6183801483630a442f74191830e25d42dc893682cf05e404483ac81d305cc136830a818f1a544c1409182f60f9c0b181910209022608383188047000c01181f512ea097c01bcd1f0a61008e0448003018e0a5401b8091004625d2063c33b09a2022400180c711e60e0c488831304e2059c47f40c780060fa44b1823b0675024600181f507d20d6419d4037803a000c4c1839f0be2136432d83c5006e07d42e6869b09a2134c048896308aa02044df80c711fe25a41eb80e9089a06c426582fb055e2c2433f4037803a000c4c183c5073e17c426c865b05d2134c1f480370122258c22a8081137e031c47f89690a660f5c07481b109960da4676834085d3000c20988cd0bd60de2011c00307d2008c4b142d185d20b4403e43798bb20f141cf89fc81cb051c072837887070aac189437986f205e21acc963041f08ec2984189841e0624223430f861e1b1a1abc4a302e10d4e031815c80ab0f6c1ea8055081505de319885310b620744f4882313162e040bb8a7686470fec18c418983120c8a1a8c69502d10d3e316830a849704b4125434d836601f204fc063013d0d2e01d8852869301ac12c40c1863203041894345860e01f20c6c12903190d0e0be812905ed0d061958c5e838f0a4c1854157852601f209dc13b038d026e0ab809a82bb057404d415f82be026a0adc15b01350c46188809a837306e404d433f8752026a19ec3b501350cee1f6809a835306a404d41ab8356026a031c0630135054e0a9809a82ab055404d406980d2026a06bc0d70135037606e809a836f06dc04d41b38366026a180c30101350c3e187809a81a3034404d40d581aa026a035c06b01350cde287809a866b144404d41318262026a0a7c14f013504ae095809a825304a404d41498292026a097c12f013504b6096809a86671b24213432f8d920d62191c6c907fd0086371802086331b6c01043138dbe0082185c6dd00410c263708020860f0efc010430587120082181c383004107560ea802085ff14fc01042f3869a0082178c34f00410ba61a2802085a30d0c01042cb8a7a0082164c5410041076e0ed8020858b0cfc01042ab8682008214dc6d700410a4e32580208523190c010417382e6008213dc6d9004109d636a802084e30d2c010426d8dea0082135c6e70041099e375802084cb1bc40104225844a0a5203bc2b900ed098e1e9853682b3116422d415182b2054201ac2a10069097e0018d3080b7173402d41f5800634ba088c1f50221091616f81688487000c664416982d2241a0b3c3e9137e032c0b440ab856203dc0ef89890f3a1e7c4d680d3059635344d1405d856203dc18b86a901561e7402e83611776059c3c88785059502ae3548317056226b43c68243059602ac527424380ee2a4413d422984ce2462099cbe7026630e460d8499092507a668681e883f724dc001893483ef2214001888083a32d2c01041bf877a00820dec9230006247a0dac16900362b7a0d3c3910041067e23c8370819311544df40bb819202ec259403b93d21e34159803a812302241e983c5037e10da019c091100a32e415e4031806200cc567887280ef0c5c164406180ee059403081f104b105ae0b5802083172a2c164825f0329060e01c825282fb0c1404d416b845610ea0b4c0f711460b844b140f7802e03da0b0c2330bdd051e1d78020826b1aa41598b8882272fac35c41078776008202ec6a90f3a214c1b0835f0d76266c02e84dd08d9013e257804e820b058404d40fd81360c2c0ad40e987ae0fbc11740b18196051a053c5030135025e280809a80870ac408289be8083074411f40298d662214491857b052a2444021802112fa3414014808b11fe347c020408b85620c5c4cd81070962217a020c911052a0084021897d00821acc2bd8d0505622214491808b10be1afc26c809701360d4c2354097860a06d404b408b856222144918181057e026c05a83050ae606d4277809710560fb41da806900122c7411982ac8087022400182950042010c053808b05220f941dd88cd077208bc1fa81130826192c33e83190a9d022e00185310006029c07e81710116131c49b408b81fa010c00180e9119a0ee44b480a7052a008404483a30b6a347c270808b00f6192c266408b822613842b683b900060224150867d0c5a166c41287e7026a022c1fc80b112c504d61db83b503f503f6021800301d2233414a80210112347c270835081d30224001829500422ccc5db83bf01fa23cc68f84df0abe0f3c074807c81fb000c28a404380060a540108911077a010c07e88af0036258c1f483730a7103f61e28003052a008404483bd07a6138c29b404380060a5401080890046258c05383970085029e001851280870fa402140898006196c1cf829519fd008e00189370702118c05387b5004602d422a80cb013606d41f680fd12d202241fc842905ba0a5401084e90b6a32f2044c3ed077a1354010815b052a0c2c180808881fb0fbc0cf40238fa6000c49b8381003a260c4df8a9f11fe25a407e88af0046006c488847105fe13cc04d40fd87de000c1f2848d01fa12da053c003014e22bc09a802102970b7414a4135800624dc05388af09d205b42da856d089e07dc4b440a78006007e286816a803b000c34c80a715be258c179801f07d6007405380030d321154186869712ea07944b1826b1456)))) (q (q (ReplayFast.packedGroup 6 0x14c40fb81bd042205f407681dd026e09640508069105503b661e8487056209cc3cf8783100e124c04c836101b3333c24740cf848214c40fb81bd01ea07740f381e1009e1afc429885f10ba26b43d3880b1346028e023819d035e09ba027c1e103ce07741208531010213b40278853135a011c4d1404f89da036426c899b11fe05f41574047848214c40fb81bd0102061c15080cf01420aec05181f910860c5c47f821102fa20ac034804d04b2087c1ac816b0ce6011a000c2410a620ac40fb81bd0102061c150804f0002022e2bf82bc800316c4273853105621afc429885f10b226b43d387d7102e2f9c55f8805097607740f0858100021c5c552876b0e92042c07981f91086087c18f8057068e080a027c4e7048214c415881f7037a02040c382a1009e07ec02b85d90116181c076885310b226b43eb8abf100a12ec0ee81e10b061c5c10f8aa50e9207e408540ed848214c40fb81bd022d02661ae818a80e707ec120818712d20e94039859b18ee18fa045c4e701ea1afc0ee81e703c2214c42e821f135a202c0fc8805107a0534388831f032a2e5c4f9404f89ce0e044028bc5009e17e43038137157d013e35f8cc510b21a0c55b4045822a005417f8045115e0d44457886d11320264501404585fe01142d985b9022a00542fe804f09da1afc42f808b02d21a542988923110a0602045c23b06cd013e2fe865b011605a434a85311246221420a8937009e03b447f8271157d03b61828337012e23340dc81d505e20c8a045c5fd15c6217c3d38417100a0b842988923110a2afc0a681e8808b0bfc00a811506f2011404585fd09da1afc42c881706de217c42989ad03760d9c0188180808b0bfc08a801506f2022c17f8115002a0de40dd811505fe00541bc80450bfa03d40f081e708c603b447f899b10a626b409a8031044d03b606c82ff022a00542fe80f503ba084434a8923126e015c18284d90d7e214c42f89ad0f4e105c16c80a1105601a46ab404585fe00542fe80f503c2079c231804511fe266c4298135044e1a544424045802a084434a8531110a248c21783b305fe17f407a81e103ba196c24b8281050a0a2c022885310be26b43d381e913461da40a682bb014207e4101882b02de013410f404585160a142fe8125187200fc640848f090e12640a6819501da011218dc31b029a155a1bcc5fd02d22b8c42d882314f2216440b836f10be1e9c42989ad01ea201416c886d115e05340f48a0285b30b64018814d03d20d9e170853086ab03ac623430582fa036415741459482051216ac1d502c10abe1ac82ae84e3079c0f0822785661aa44cd885310be1e343d38bbb082e0afc06780a9014a089a09ec131119901b60ed830a80a30b7456f82d505be23cc036896280530c1409e827100a1005600a80290d320b7456f82d505be23cc181cbef12c50ae628b896911e6258c5a38b58802b0054044802883830a74117408985be260a042c06306a602140824015811200a400a813d860a0c4a044c029002a0b7c16282d1060604f44b48531058a23fc15c86a905a2070418a836701121e0c1e48bef13461e3c4b180b505d605ec1a7c12302b504f647f82df0a620f24182803707ce05ec2214037970a258a00ac2ff00520b7c01b801481fb00dc17f405182c60c041b6401580520c0c02882df0a620c1c00a8305079208ba028c029058a23fc07e805105fd03f601482d103820b1447f83150606041c28b82ff027a0b7c49188850a62022407582b90f061e243f3845f08fe117407e89a50bfa1462181c02905b70b7c699413d85be25a207ec6a90f1e26cc4df82eb0d7a02d4091813d09b203f2117c163043a0db20dcc1d50615022618a82c514e2288a014c0890d3200a2045c695115d00a604482ff0d2a00a2044c0890d221434479808b034f347c17f408b811204540b4801b15be1a4416c8841003a069c188833f0d8e159c2b08691119a06fc26b813102560c6418980c103b60d52044c11505fe0d3c1c98169003622bc16d816900360e0c04085fd115e0e14181886d1132041c449808b047623fc1bc80890372110c1c8862d045e0cec19e84c30852348c20c81d487270e4c17f434f869e0c0c014c50d00510d3e1c9834f05b614321a7c53b069e05a208bc117157d0d3e00d889310da22641c1834f01010e4e16c839282d705f40b540298052260a1c9c39305c2260a1c9c2e1005300a4479439183720f321c7c30b058209e41aa4379820e02241bc831287131a640b4423f82e608fa08bc1e103ce320408b4387860633fa063c699018d098e148808880f701ec131438395be22c2174c17d11fd05ae0b582e900f90abe174816b055e04121bcc27d05e201f21a7cabf03ce07842fe82b1100a0534295885310be216c4d687a710460034686847705160d941af8cd7062a0d3a0e3c2f3038d098e183826286b306cc0d4807d02fa05aa0d0c43503420bbe1778a410e250d260db81ab02d601f202ecabf00ba03344df42ff92ea0bfc07b838685ff0b7c485423d8ac20d220aec13106a6057417d824d05f1001e003823d055908c6162830a845b0bfc26a832706a60b441b64155854a08c41288259045a054c0aa814f00c601a403e836d16260c72187c33f061d0d0e19b806b02090cc6198812900f90d060db807c85d30bc41a142af80c601f2074c2d101d1) (q (ReplayFast.packedGroup 6 0x1a44286869112c60054457800101020a7422a89230cb6027410e82ff19c62d1c025812700ea05b449b84250cba25a424482cb04f600941b686c702a60952025c21d061608c418c831505a20da403f8063010a136436284bb04b2012c0ee8abb0f0501d60008081043a0a7422a865b002a049c51581dd04a208f41278567004a018c03a80c108160b2c0b8841f0201000e04e821d06b609040c38a0d000611a41868d2b02aa0a4410c409d84ca099c4c14099862a0da41a782ea8007260c001897e811f06dc074408185fe079400082df157e14c2038c26d058a0c040e3836d062605fc1a040478a621154515404582ae0c2a01fc2090a61003618a81d0800f0f7c1ab83d8800b00342334001800a00fc0d38000800b00040d385310d2a00040d38531022a03dc0b482e100e1000600a8001000a01143598243000e14c2022c187054209ac23486b304860c443638335014e23342868291008e19e433e830b0bb2267c20840058002001401fc6910a61001e11d8388800b0ac4002800115ae0e22002c001022a001c002869903690016000869905fe16cc0008311022a00540b481ff000a1a4449188851a56020401f88ff062e011404e81fd12d20284070808f00d62334165848d0922128c0b6408f811e04140af818f0352048c1b081650f3a09543c6822105cd00fe1088073007d02066958885124616cc0ff83110be21584466808111fe0c5c02281fd013224dc04e896913fe0b2c57980a1862e268c0e580cd017a152a04ec04503fa0c5c2d981ff0562115c25d8805014a1c4404e81951565026621780990c5e1062040c2110101001600a82ff0b6607fc18885df0ace1a444918885008e23fc18b804503f207f404c893700ae028c36380cf11fe0c5c44289230bbe0fcc0398005063a0284052896913fe03e4588812104ea05fc0d98216814b0ac405284bb132e1272002c00500d204140af81a90271028e00a83110ace1a4417f8923110a011c47f8317008a07f40fc85b303fe136405289690d8602ec05180cf83d615da05dc06903e2095c12c85ed02ca0b2418c40a5856212ec40283630e2a1c4423b819501e2072a051c31d09b2221449182b1014212ec1b187150e2207a423b81950f4a072c4058174813316cc0ff8805157e079c4cb8711093a06540ec404786220844023808b84960c72023c06903e215ba01fc311055d001e0008699000d00b616582a2800f000408a81b502d200041888115002a0bfc3488923110a011c47f8007008a07e40458d2b0d8e00b40d1819303b609d401f806300d601f446680838256135a01fc8ff03ae05940d4808f020900b6442892305fe196c49b8191007e00b41f085f3010611944df408b85fe00544918885008a07e42ef81d50582097401f4045862e092403b81a5135a1e7455f8805063500fe44289230cb60bfc49b8191100a00b426d84e508f6053455f402d900a0c5c158803f06c601143d3831b157d001e08a80010d22011c47f8317110a248c0b48311058e005432d82ff0be215842b380251a561314003847508ae00b4047808b126e0644041408f816a26fa045c1a300ae159c6958025008e0c44047816501160b34415812f071e056c0ed834c811f06a4095815a8117068c02b8165059a20ac097815b02be135c0d9824d053609d4109807c81070ac425d8317070200fc40284e506ea161455f881303c20274259402d81ae01a402681f1020a00b40c781a9073209240b281a3138d001e26288ff0cb6005417f89690596135c097812b000e081c0c88082800f035c003408392d20c5c4428923040e20ac49b81cd085e00fc27289bf0702033405e87110f5a0dd41b88b6c800f01a402681f1055a001c0168a9704ee09741cc4047862208440238d2b01030abc039c0d701a220aa027c1b3035201f2024c4a30231011e2b382d48003045407b80011862260a022c3810fba206c0ac84b5029a0b0c06680fe807f10bc1c084f706c61e7c3c187b7100e07a442183c30a9a1ebc0cf4001822a005417f8045000100be031816a8003090429882b1000205a4017808b048214c401f804f157d00fe120853103ee06f435f885310be21744d687a710162afc4d181dd03ce0784051402f800205a41208531056207dc0de8081019e17e4303802f09b213b426e86b5060a121c47f8317007e1e7c3c1849301320d8201fc78f157e268c52780a5026d00be000816901b2033c30385f9048214c40fb81bd010200fc429885f10ba26b43d3875f10162afc4d181dd03ce0784023819d00922e3c05d802f011e020a01fc18703f6176402b86070bf217c40b482410a620ac40fb81bd054228cc61e86bb007e23fc1f186830f5e20cc07682bd03ba078409b821f017607e467d879f0f06207c2498acf01de01ca076c305066e025c466829102c1036606786070bf2090429882b103ee06f406c84ed09ba1ad423d80db01da214c15b8abe81b7181c2fc82b104e6268c2be80db026d03b6243879f0f06124c04c8361091e0c5c03f816b11fd036606786070bf2090429881f7037a061c15080d910a6217c42e89ad0f4e1d7c4058abf134607740f381e1008e06740248b8f017600bc21880838106051206cc6070bf214c40fb81bd187a03b406c8cfb04e6078405d40d9987a1e7c403849301b22e3a076ca3311fe30f430385f90be2) (ReplayFast.packedGroup 6 0x1a6c00040158af6000600f81bb0002005c01f40018002010400a83c905b500560008041002a248c00b8695122d00560258015007a143200ac01f018e007c672801500020bfc00c82db003e0d6c01280310482061c0fb803b043a08440168045035606dc01b807d05f6097c115813105f10116152821d001e01142af823304aa018c0a7822280630bfc2b685b3008e00c45ee842c808f000417f85b30bfa15b4351801900a1009616d8019003e005400082ff004a09040c381f7008e00ee47f832d134a00ec05b885301cd011e152821d056a09a40168047008b003c1a180971199009600f869505fe17f400c8001110a011400c829d002a196c000833304d200b402a81b70049015616d8019043a0054000800f06da0154112896880ab221400a800105fe136404b849b031224da01bc21d035606dc19382fb00fa08ac01b825480971a6435980170095011e0d581b700fa0bec05c401d842201cc007401788c6007a00ac0150006011c0008017022a0b7c00e4025843a017c198401d803a1acc00a869c801f04140ad8069025a04c4007882a803b000400b8115003a14c416b8ce2803b000400b811505be00640008015002e045415882c7070601540b1821d05fe260c00e8377067e0c3c06180250ac20c540ae89c911fe0cbc357807904fa09e4030806712d214b4160406787ae086a030c453012901560008017022a0b7c107404381de147200ac001002a1a540a5401580020054020c017022900560208373002a006400082ff05be22bc49188850a62031c2fe83c902f6058c021804591fe266c196834a808714cc108802d020a11cc0ad8069025a0c92020c04100021a5414a404185ba000400b80c700820452016c0d5005901060dd8019053a005400082ff18ae214c40e804105be14cc29888af126e268c1e480b502f6058c08283430122056c0318969026204a417d807d156201144664041935a00c44f4878d0002006415388ff10fe0afc021803b0a62224c18a838d017e08ba00ac24100020a5416e818700da0904298850d115e0ac40208bf50029010615888af03ee0e7c00c80010d4607ec02a81c500c201044b483c902f607040b183151a061e0c3c7806711fe0ad417d8353040204f2033c9bf016a0262020c1c5073e00641f380670126097c02088cc80ab22bc1cf816d00e225a403083c900a901c617f85b50ada0ac400086a3003203ac1d187e50ab607f41e481c1062a340c09f878710261fbc057859b0c720432030c01900c101561f3805480db061c120801d1305019e1cf83b7077210e2030c3c904390156056809080a305dc3a9401f8002005c08a82df12c6011c00f88ae809732ec4b140478002005c5034045852e082c11b81c904fd00f601e8000803303f434a8018807b005c02240198002005c00c803d008b0b7c08a403d85fe04240f280468033000400b82db022900561cf816302f613f2001c24512c5000601e80030102000400a82ff003202fc0cc84ed009617f435f885f0ebe050c09189bf0089012e120850d017e090425b404591fe0b1408d403782920be2016c0dd105500660408001007a0bfc00180190bfa00dc016804b11fe011404082110002087414e82df05ee05ac17a812d0262018c119882b119a0314030404b85fe000c15980150bfa266c15e81e1016e02bc42e880b10b6208c42981350f1a26b43548001010200dc018804b031e06ac0db836b00fa096c388835b05be14c441d847d086a0144146822905dd01462d9806c8097000c17f85fd1336214c4d6803105fe000c00a85fd133602dc15982bd03c202bc42981350e220afc05a885d1016216c411878d135a1aa40008081006e0874084835b053a0b7c1b68531019220ec1a1804b02060a3423e82290341012e17f8003021200542fe800105be0324040829d133602dc15982bd03c202bc42981350e221eb40a681dd0fbe26b401b865b0b6216cc2dc8191074e012c03f84bd06523172025c40b0096008428b829f12d2097424a82051321012e13a81db03aa01f44668097010500de10e8315058a0aac168836911fe0a9c031811d02462c0404d40198102000410e803d05fe000c1ad80150482061c298850d04da0a9403888ff003200dc061818f035606dc03e82930612145c04781c309ba13ac47e86a9056207dc0de856d009607ec02880f51336044c0f381e110a6019c05487170fbe0d5423040518be2036c33e880716fd012e35483b3099217c407a899b0226079c0f0885900ce02a4259838b102e2ee201bc2a500e223fc136821d05a20da403180370096025c19b88cd04be0a4410c82588097018c08280b5096d0066152807111fe09b410e8019006e09b410e82d106d2018c17181fb0b6a08fc0b9825f012e08b418c4045843a0d2201ec2db0001000e063800301120002001c00100a2000a016c2d70a19006606181ab036e0112001c001013a020410e801505fe000c32d808905ba012c34888850a6214344b188af08aa0a7400c8937084a14844b4802d09b20cd469583cb080206e401e82d106d2027a016c6c7004a0b2c29740198d22143445781a300320c2c18c8239062a0ae200cc1a30a1a115445789630a6222140ea8d2b0d8e1584012802d12d2107c00c8a1506f6011c02a81dd074208341478542805b0b2c123802c80970004040800305ba))) (q (q (ReplayFast.packedGroup 6 0x6405f8007059200dc035816504b1004606082b1003e248c44280b90f3e105c5f38d0d0025003e0058025003e260c044800d11fe084400a8041001d00360608071003e248c4428a33137e269418b885300d226b441e806d00f601d2003c00b119a0b2c05f4001803e260c060801f12fa23cc4918885005a268c05a8069008a01b40008969011600340038011017207343cf87110e2a2f9c015819505060d92006c0c10016022c00f897d1346011403480710562248c4428937009a180400680b90f3e207c3f08807005612046678043090a024403d883513b20184352863e801b01c402882a1001a0dec0be80af11fd0046060801f12d2022c47989a3008a248c442800701721e7c3c1802b0022077455f40118182007c4798be700ae0ac449188850022087c1408365034a004e01984768023030400581f90072028c03b829304f223fc010818505f9001e02b80710062022402882a1008e0dec01c80af05d20942000c475005a007c4be88f31246221400081cd000e24dc00e89a3013e0a840068069008a01d40be8064800f000400f88f30562248c442801101721e0c05484750126015c0098299065601240034013807e023c10f8049012d0046005803f00b611d4049805700620a84023856903f200e412981b100260b2c24680e101022b3c03e87830162018a000c00b08ea007c01380570126000441580790132004403380b30592077401e89a500a623fc05d812c804f11d400f88f300aa24dc00e8031011201441508017015a0c9412980a1007201bc10f40018016015c02f803b010a000416586750cde0c62008c00b00b611d4049805701320b24165832b010a004410f8039036100760608071003e268c034809f0562248c44280b90f3e1e0c4038be70056333c241847d0e921c4403d802e802f00c402882a1004d003600b800c8037007400d400f802e003a024c04f003501061ac801a802b01cc00d40078092006a000c01b000e0002002c0050001002e00580408007005400140b18162000a060c00b022902fe0608000817b098400d40bb801604ea019c033000502e60698002816f04cc001405380a6006a057c2ed0005021e0438002815b005c06f40ab87ca006a054c23b0005029e0058414814b0f4c00d40a3832e000201cc03900010286087801a805f00bc0854059805e0164000408d805e023204fc80500050276000837f0005026e01784a881332c4400d409790a2006a04ac00306fa0002049c9ff003502462ba80008117115c001408181f6006a03dc1fd000101e607c801a80e3139c001406f823e006a02bc057003501b605e800280d3033400140678242006a030c5a1000101560b68000809b0e8c000404b8b6e0002022c0cb000500260be806900e2002201ac01700a20ce401a40238036051c03d80450656008c2604045803600040a383c507a6131c1fa810702e1009e00d8001011201340138183043d00be084801b8016007c289401982fa084402280bb0115000e00b8002801b02240c3802d0095002e00f82dd115e14c400b83028003007c286802911e6005c4b1823b0002005c4b180191222006c4578261001a260c02a802f12fa23cc4918885002a23fc03388cd067a0074302828901a62afc3cf883903c602ac0158365062a0c84254806100fe002c66b401d82fa0072033c055003224444c188f3000200bc4be801712c62214491801511fe003400d81d500ce0a240698abf0f3e078c055802b06ca0c5419084a90042018403f834480cf015404082d4801b005c4b188f30476000400b89630032244402a81bf0676260c017897d11e6248c4428015001a23fa00cc2dd003101760df833b07ed006647988af0792005c22a8055000200642064055852a005c4b188f305ba2fbc457402f82e607140a3802f078a015403c80e4809700c4025402f82e6051c0b3400d8262135a005c62d00b9000601489830126244400b896300360a5427388f3124622141588001126e201400580d30f3e1e0c4038be7005600bc667897d090605cc0e280910e9214a40bc400b802e258c049891111e6268c06680cb016a201414a801712c6006c45789831246221403380610112013c00788ff028226944298075135a073c03b400191e6024c488801712c6006c4578983052a002c006800112d1003600b89631246221406987e10f061e7c0d1802f001a25f2017c4e7134600ac5f3806f157e105c42c81df08fa1f5c3e7400d82e602440bc81f9074220f40068c028017024c488829511e6068c158801712c6006c4578983124622140308001011225a422b8ad71346201402780b5019a003c47f800b134a074c03a400f82fa003c03684d3005e026a036c06d0835024e4c1801712c623f4699409182e60aa2030c1db00c1012e02580df04b101861058060805b00b40c3405d80fa0c1c010400185a6000200ac01500b9016e02d8000811f0854000408983e60002042c1f50001020e0f7800081030e74000407982a2000203ac0150e1901c6172800080db2c340004067835a0002030c2cf0001017e0888000806b00d4000405583360002028c4330001012e29a8000808f15ac00040458aca000201fc1ed000100f62c7800080770e5400040378ac60002018c547000100b62e7800080531a5c00040258ba6000200fc693000100661628028802f) (ReplayFast.packedGroup 3 0x2b3c02b80a501c2019c00a80e300fa0c1c0c64007817a08440be801b06760cf4466824b0106002441540058016007c4be8001070e23cc0168007003e260c05480c10016007c442892301721e7c3f0878312fa008c49b8387056200344b4809d0a2e268c0348005062e003c47f400581820014143835e801f002c49183130016030418a82f105e608d4002400d801602f44be83870156041c131805d08122332003c0170069000600f88f30002007c4c180130022196c0538885015201c4007800d126e23fc025842f000e027c4b4804d0846025404340138182007c4918885104e207c3d389b3016d001e005817d0112)) (q (ReplayFast.packedGroup 1 0x23cc49188851306000400280a9017a000c47f80070512181405c8abf0f3e1e0c41c81dd1a1a26241b283150642023404d80590cd601fc02584ff126e) (ReplayFast.packedGroup 0 0x1f0a1a00a4060800b003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486091 : (runProg 6 (evenMask 217) (s2486091,get4 s2486091 0) p2486091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h58 h59 h60 h64 h84 h92 h122 h154
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u154 := negOk (f:=f) (i:=154) (fun eq => h154 ((endpointIff z 25 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2486091 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3756,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z938 u20 20),(R u37 Z1910 37),Z2766⟩,⟨⟨(R u7 Z336 7),Z3931,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1182,(R (R Z2194 u44 44) u59 59),Z2911⟩,⟨⟨Z538,Z4066,Z538,Z538⟩,Z1529,Z2362,Z3307⟩,⟨⟨(R u71 Z742 71),Z4164,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1726,Z2557,Z3572⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3787,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1023,(R u101 (R u71 Z1988 71) 101),Z2794⟩,⟨⟨Z387,Z3950,Z387,Z387⟩,(R u84 Z1221 84),Z2257,(R u92 Z3096 92)⟩,⟨⟨Z594,Z4096,Z594,Z594⟩,Z1559,Z2389,Z3331⟩,⟨Z776,Z1765,(R Z2620 u59 59),Z3616⟩⟩,⟨⟨⟨Z159,Z3833,Z159,Z159⟩,(R Z1098 u30 30),Z2051,Z2833⟩,⟨⟨Z453,Z3975,Z453,Z453⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2274,(R u122 Z3195 122)⟩,⟨⟨(R Z673 u30 30),Z4117,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1586,Z2427,Z3390⟩,⟨Z804,Z1837,(R u84 Z2677 84),Z3665⟩⟩,⟨⟨⟨Z285,Z3880,Z285,Z285⟩,(R u7 Z1137 7),Z2086,Z2866⟩,⟨⟨Z493,Z4038,Z493,Z493⟩,(R u92 (R u84 Z1440 84) 92),Z2336,(R Z3262 u123 123)⟩,⟨⟨Z704,Z4136,Z704,Z704⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2482,Z3469⟩,⟨(R u26 Z873 26),(R u37 Z1885 37),(R u37 Z2703 37),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z948 84),(R u101 Z1933 101),Z2771⟩,⟨⟨(R u7 Z341 7),Z3935,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1197,(R (R Z2217 u105 105) u123 123),(R u57 Z2926 57)⟩,⟨⟨Z546,Z4072,Z546,Z546⟩,Z1536,Z2369,Z3315⟩,⟨(R u71 Z749 71),Z1732,(R Z2565 u58 58),Z3578⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3801,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1049 u5 5),Z2011,Z2800⟩,⟨⟨(R u1 Z396 1),Z3954,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u84 Z1225 84),Z2261,(R u57 Z3112 57)⟩,⟨⟨Z628,Z4100,Z628,Z628⟩,Z1564,Z2404,Z3351⟩,⟨Z785,Z1791,(R Z2643 u113 113),Z3620⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3841,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1107,Z2055,Z2839⟩,⟨⟨(R u26 Z457 26),Z4000,(R u26 Z457 26),(R u26 Z457 26)⟩,(R (R Z1363 u28 28) u59 59),(R u37 Z2285 37),Z3211⟩,⟨⟨Z680,Z4123,Z680,Z680⟩,Z1591,Z2435,Z3427⟩,⟨Z809,(R Z1843 u44 44),(R u84 Z2682 84),Z3689⟩⟩,⟨⟨⟨Z290,Z3884,Z290,Z290⟩,(R u7 Z1146 7),(R (R Z2138 u44 44) u58 58),(R Z2881 u64 64)⟩,⟨⟨Z500,Z4042,Z500,Z500⟩,(R Z1469 u30 30),Z2342,Z3293⟩,⟨⟨(R u7 Z713 7),(R Z4144 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u92 Z1638 92),Z2486,Z3501⟩,⟨(R Z887 u20 20),(R u101 Z1891 101),Z2722,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3774,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 (R u84 Z998 84) 92),(R u101 Z1938 101),Z2781⟩,⟨⟨(R u71 Z362 71),Z3941,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1209 84),(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R Z568 u44 44),(R Z4076 u60 60),(R Z568 u44 44),(R Z568 u44 44)⟩,Z1546,Z2375,Z3319⟩,⟨Z761,Z1751,(R Z2590 u113 113),Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1056,Z2029,Z2808⟩,⟨⟨(R u65 Z424 65),Z3958,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 (R u26 Z1239 26) 57),Z2265,(R u57 Z3123 57)⟩,⟨⟨Z635,Z4105,Z635,Z635⟩,Z1569,Z2409,Z3373⟩,⟨Z794,Z1817,Z2647,Z3647⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3868,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1124,Z2059,Z2847⟩,⟨⟨Z467,Z4008,Z467,Z467⟩,(R u92 Z1373 92),(R u101 Z2304 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z688,Z4128,Z688,Z688⟩,Z1597,(R Z2459 u64 64),Z3437⟩,⟨(R u1 Z817 1),Z1850,(R u84 Z2688 84),Z3703⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3902,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1165 71),(R (R Z2143 u44 44) u58 58),Z2896⟩,⟨⟨Z512,Z4046,Z512,Z512⟩,Z1481,Z2347,Z3297⟩,⟨⟨(R u7 Z720 7),Z4151,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2497 57),Z3521⟩,⟨(R u84 Z902 84),(R u101 Z1899 101),Z2753,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3780,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 (R u84 Z1011 84) 92),(R u37 (R u7 Z1962 7) 37),Z2790⟩,⟨⟨(R u71 Z368 71),Z3946,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1215 84),Z2253,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4086,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1555,Z2383,Z3324⟩,⟨Z771,Z1759,Z2613,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3827,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1067,Z2034,Z2817⟩,⟨⟨Z444,Z3965,Z444,Z444⟩,(R u57 Z1248 57),Z2269,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z651 u69 69),Z4112,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1580,Z2415,Z3384⟩,⟨Z799,Z1825,Z2659,Z3654⟩⟩,⟨⟨⟨Z247,Z3876,Z247,Z247⟩,Z1128,(R u57 Z2070 57),Z2858⟩,⟨⟨Z479,Z4034,Z479,Z479⟩,(R u92 (R u84 Z1428 84) 92),Z2329,Z3257⟩,⟨⟨Z700,Z4132,Z700,Z700⟩,Z1605,Z2467,Z3446⟩,⟨(R u65 Z849 65),Z1867,(R u84 Z2692 84),Z3712⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3918,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),Z2188,Z2907⟩,⟨⟨Z523,Z4051,Z523,Z523⟩,(R Z1497 u125 125),Z2353,Z3301⟩,⟨⟨(R u71 Z733 71),(R Z4159 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u101 (R u65 Z1698 65) 101),Z2511,Z3534⟩,⟨Z917,(R u37 Z1906 37),Z2758,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3757,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z940 u20 20),(R u37 Z1912 37),Z2767⟩,⟨⟨(R u7 Z337 7),Z3932,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1184,(R (R Z2195 u44 44) u59 59),(R u57 Z2923 57)⟩,⟨⟨Z540,Z4068,Z540,Z540⟩,Z1530,Z2365,Z3309⟩,⟨⟨(R u71 Z745 71),(R Z4165 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1727,Z2560,Z3574⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1041,(R u101 (R u71 Z1997 71) 101),Z2795⟩,⟨⟨(R u1 Z389 1),Z3951,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1222,Z2258,(R u57 Z3106 57)⟩,⟨⟨Z599,(R Z4097 u60 60),Z599,Z599⟩,Z1560,Z2392,Z3337⟩,⟨Z777,Z1773,Z2639,Z3617⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3835,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1100 u30 30),Z2052,Z2834⟩,⟨⟨(R u26 Z454 26),Z3976,(R u26 Z454 26),(R u26 Z454 26)⟩,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2275,(R u122 Z3196 122)⟩,⟨⟨(R Z675 u30 30),Z4119,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1588,Z2430,Z3412⟩,⟨Z805,(R Z1839 u44 44),Z2678,Z3666⟩⟩,⟨⟨⟨Z287,Z3881,Z287,Z287⟩,(R u7 Z1139 7),Z2117,Z2869⟩,⟨⟨Z496,Z4039,Z496,Z496⟩,(R u92 (R Z1443 u90 90) 92),Z2339,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z705,(R Z4137 u60 60),Z705,Z705⟩,(R (R Z1631 u28 28) u64 64),Z2483,Z3471⟩,⟨(R u26 Z881 26),(R u37 (R Z1888 u5 5) 37),(R u37 Z2706 37),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z950 84),(R u101 Z1934 101),Z2773⟩,⟨⟨(R u7 Z342 7),Z3936,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1202,(R Z2218 u105 105),(R u57 Z2927 57)⟩,⟨⟨Z547,Z4073,Z547,Z547⟩,Z1540,Z2370,Z3316⟩,⟨(R u71 Z751 71),Z1734,(R Z2566 u58 58),Z3579⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3809,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1051,Z2025,Z2804⟩,⟨⟨(R u1 Z398 1),Z3955,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1226 84),Z2262,(R u57 Z3116 57)⟩,⟨⟨Z629,Z4101,Z629,Z629⟩,Z1565,Z2406,Z3352⟩,⟨Z787,Z1799,(R (R Z2644 u113 113) u123 123),Z3632⟩⟩,⟨⟨⟨Z180,Z3854,Z180,Z180⟩,Z1109,Z2056,Z2841⟩,⟨⟨(R u26 Z459 26),Z4002,(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R Z1364 u28 28) u59 59),(R u37 Z2291 37),Z3231⟩,⟨⟨Z681,Z4125,Z681,Z681⟩,Z1592,Z2439,Z3432⟩,⟨Z810,(R Z1844 u44 44),(R u84 Z2683 84),Z3690⟩⟩,⟨⟨⟨Z293,Z3886,Z293,Z293⟩,(R u7 Z1148 7),(R (R Z2140 u44 44) u58 58),(R Z2883 u64 64)⟩,⟨⟨Z503,Z4043,Z503,Z503⟩,(R Z1470 u30 30),Z2343,Z3294⟩,⟨⟨(R u7 Z714 7),Z4145,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u92 Z1651 92),Z2487,Z3505⟩,⟨(R u84 Z891 84),(R u101 Z1892 101),(R u101 Z2729 101),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u92 (R u84 Z1001 84) 92),(R u101 Z1939 101),Z2783⟩,⟨⟨(R u71 Z364 71),Z3943,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1210,Z2250,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4077,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R Z1552 u90 90),Z2376,Z3321⟩,⟨Z764,Z1753,Z2594,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1058,Z2030,Z2811⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3959,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u57 (R u26 Z1242 26) 57),Z2266,Z3158⟩,⟨⟨Z637,Z4106,Z637,Z637⟩,Z1571,Z2411,Z3375⟩,⟨Z795,Z1818,Z2648,Z3651⟩⟩,⟨⟨⟨Z185,Z3873,Z185,Z185⟩,Z1125,Z2060,Z2850⟩,⟨⟨Z470,Z4013,Z470,Z470⟩,(R (R Z1393 u89 89) u123 123),(R u101 Z2311 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z693,Z4129,Z693,Z693⟩,Z1598,(R (R Z2460 u44 44) u64 64),Z3439⟩,⟨(R u1 Z821 1),Z1851,(R u84 Z2689 84),Z3707⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3905,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1167 71),(R Z2165 u105 105),Z2897⟩,⟨⟨Z515,(R Z4047 u60 60),Z515,Z515⟩,Z1487,Z2348,Z3298⟩,⟨⟨(R u7 Z722 7),Z4152,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2499 57),Z3524⟩,⟨(R u84 Z903 84),(R u101 Z1901 101),Z2754,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3783,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 (R u84 Z1013 84) 92),(R u37 (R u7 Z1971 7) 37),Z2791⟩,⟨⟨(R u71 Z369 71),Z3947,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1217,Z2254,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u92 Z578 92),Z4087,(R u92 Z578 92),(R u92 Z578 92)⟩,Z1556,Z2385,Z3325⟩,⟨Z772,Z1760,(R Z2615 u59 59),Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3829,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1072 u69 69),Z2035,Z2824⟩,⟨⟨(R u26 Z446 26),Z3968,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u57 Z1251 57),Z2270,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z652,Z4114,Z652,Z652⟩,Z1581,Z2418,Z3385⟩,⟨Z800,Z1830,Z2674,Z3656⟩⟩,⟨⟨⟨Z261,Z3877,Z261,Z261⟩,Z1129,(R u57 Z2074 57),Z2859⟩,⟨⟨Z481,Z4035,Z481,Z481⟩,(R u92 (R u84 Z1429 84) 92),Z2330,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z701,Z4133,Z701,Z701⟩,Z1606,Z2468,Z3449⟩,⟨(R (R Z859 u89 89) u113 113),Z1868,(R u84 Z2693 84),Z3713⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3921,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1174 71),(R (R Z2191 u44 44) u59 59),Z2908⟩,⟨⟨Z526,Z4055,Z526,Z526⟩,(R (R Z1498 u89 89) u125 125),Z2356,Z3304⟩,⟨⟨(R u71 Z736 71),Z4160,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1712,Z2541,Z3545⟩,⟨Z928,(R u37 Z1907 37),Z2762,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z944 84),(R u37 Z1913 37),Z2768⟩,⟨⟨(R u7 Z339 7),(R Z3933 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1191,Z2203,(R u57 Z2924 57)⟩,⟨⟨Z541,Z4069,Z541,Z541⟩,Z1534,Z2366,Z3310⟩,⟨⟨(R u71 Z746 71),(R Z4166 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1728,(R Z2562 u58 58),Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3791,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1044 u5 5),(R u101 (R u71 Z1999 71) 101),Z2798⟩,⟨⟨(R u1 Z392 1),Z3952,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1223,Z2259,(R u57 Z3110 57)⟩,⟨⟨(R Z621 u5 5),(R Z4098 u60 60),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1562,Z2394,Z3339⟩,⟨Z778,Z1787,(R (R Z2641 u113 113) u123 123),Z3618⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3837,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1102 u30 30),Z2053,Z2836⟩,⟨⟨Z455,(R Z3977 u60 60),Z455,Z455⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2276,(R u122 Z3201 122)⟩,⟨⟨(R Z676 u30 30),Z4120,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1589,Z2432,Z3424⟩,⟨Z807,(R Z1840 u44 44),Z2679,Z3668⟩⟩,⟨⟨⟨Z288,Z3882,Z288,Z288⟩,(R u7 Z1143 7),Z2124,Z2875⟩,⟨⟨Z497,Z4040,Z497,Z497⟩,Z1447,Z2340,Z3291⟩,⟨⟨(R u7 Z707 7),Z4138,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2484,Z3472⟩,⟨(R u26 Z882 26),(R u101 Z1889 101),(R u37 Z2710 37),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z952 84),(R u101 Z1936 101),Z2776⟩,⟨⟨(R u7 Z343 7),Z3938,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1203 u20 20),(R (R Z2219 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨⟨Z557,Z4074,Z557,Z557⟩,Z1541,Z2371,Z3317⟩,⟨Z754,Z1749,(R Z2567 u58 58),Z3589⟩⟩,⟨⟨⟨Z87,Z3816,Z87,Z87⟩,Z1053,Z2026,Z2806⟩,⟨⟨(R u65 Z415 65),Z3956,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1227 84),Z2263,(R u57 Z3117 57)⟩,⟨⟨Z631,Z4102,Z631,Z631⟩,Z1566,Z2407,Z3359⟩,⟨Z788,Z1813,(R Z2645 u123 123),Z3644⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3861,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1112,Z2057,Z2843⟩,⟨⟨(R u26 Z460 26),Z4004,(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2294 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z682,(R Z4126 u60 60),Z682,Z682⟩,Z1594,(R (R Z2456 u44 44) u64 64),Z3433⟩,⟨Z811,Z1845,Z2685,Z3691⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3895,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1149 7),(R (R Z2141 u44 44) u58 58),(R Z2885 u64 64)⟩,⟨⟨Z505,Z4044,Z505,Z505⟩,(R Z1471 u30 30),Z2345,Z3295⟩,⟨⟨(R u7 Z716 7),Z4149,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1656,(R u57 Z2490 57),Z3506⟩,⟨(R u84 Z894 84),(R u101 Z1895 101),(R u101 Z2742 101),Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3776,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 (R u84 Z1004 84) 92),Z1957,Z2786⟩,⟨⟨(R u71 Z365 71),Z3944,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1212,Z2251,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4082,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1553,Z2380,Z3322⟩,⟨Z768,Z1754,Z2601,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1060,Z2031,Z2813⟩,⟨⟨Z440,Z3961,Z440,Z440⟩,(R u57 (R u26 Z1244 26) 57),Z2267,Z3166⟩,⟨⟨Z641,Z4110,Z641,Z641⟩,Z1572,Z2412,Z3380⟩,⟨Z797,Z1819,Z2650,Z3652⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3874,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1126,Z2061,Z2855⟩,⟨⟨Z473,(R Z4014 u60 60),Z473,Z473⟩,(R u92 (R u84 Z1425 84) 92),(R u101 Z2317 101),Z3245⟩,⟨⟨Z696,Z4130,Z696,Z696⟩,Z1600,(R (R Z2461 u44 44) u64 64),Z3443⟩,⟨(R u1 Z823 1),Z1865,Z2690,Z3708⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3906,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1169 71),Z2170,Z2899⟩,⟨⟨Z519,Z4048,Z519,Z519⟩,(R (R Z1495 u89 89) u125 125),Z2349,Z3299⟩,⟨⟨(R u7 Z723 7),(R Z4155 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2503 57),Z3527⟩,⟨(R u84 Z906 84),(R u101 (R Z1904 u69 69) 101),Z2755,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3784,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u92 (R u84 Z1016 84) 92),(R u37 (R u7 Z1973 7) 37),Z2792⟩,⟨⟨(R u71 Z370 71),Z3948,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1219 84),Z2255,(R u122 (R Z2998 u90 90) 122)⟩,⟨⟨(R u92 Z591 92),Z4089,(R u92 Z591 92),(R u92 Z591 92)⟩,Z1557,Z2386,Z3327⟩,⟨Z774,Z1761,(R Z2616 u59 59),Z3614⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,(R Z1075 u69 69),Z2048,Z2829⟩,⟨⟨(R u26 Z450 26),Z3971,(R u26 Z450 26),(R u26 Z450 26)⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2272,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z659,Z4115,Z659,Z659⟩,Z1582,Z2420,Z3386⟩,⟨Z802,Z1831,Z2675,Z3661⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3878,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1132 7),(R u57 Z2076 57),Z2862⟩,⟨⟨Z484,Z4036,Z484,Z484⟩,(R u92 (R u84 Z1437 84) 92),Z2332,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z702,Z4134,Z702,Z702⟩,Z1614,Z2469,Z3452⟩,⟨Z864,Z1869,Z2694,Z3715⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3922,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1175 71),(R Z2192 u44 44),Z2909⟩,⟨⟨Z529,Z4056,Z529,Z529⟩,(R (R Z1499 u89 89) u125 125),Z2358,Z3305⟩,⟨⟨(R u71 Z739 71),(R Z4162 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1723,Z2548,Z3547⟩,⟨Z932,(R u37 Z1908 37),Z2764,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z947 84),(R u101 Z1932 101),Z2770⟩,⟨⟨(R u7 Z340 7),(R Z3934 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1196,Z2205,(R u57 Z2925 57)⟩,⟨⟨Z545,Z4070,Z545,Z545⟩,Z1535,Z2368,Z3311⟩,⟨⟨(R u71 Z748 71),Z4167,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1729,(R Z2563 u58 58),Z3577⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3792,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1046 u5 5),(R u101 (R u71 Z2000 71) 101),Z2799⟩,⟨⟨(R u1 Z395 1),Z3953,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1224,Z2260,(R u57 Z3111 57)⟩,⟨⟨(R Z625 u5 5),Z4099,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1563,Z2401,Z3341⟩,⟨Z780,Z1788,(R (R Z2642 u113 113) u123 123),Z3619⟩⟩,⟨⟨⟨Z178,Z3840,Z178,Z178⟩,Z1103,Z2054,Z2837⟩,⟨⟨(R u26 Z456 26),Z3979,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1341,(R u37 Z2278 37),(R Z3208 u125 125)⟩,⟨⟨(R Z678 u30 30),Z4121,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1590,Z2434,Z3425⟩,⟨Z808,(R Z1842 u44 44),(R u84 Z2680 84),Z3670⟩⟩,⟨⟨⟨Z289,Z3883,Z289,Z289⟩,(R u7 Z1145 7),Z2135,(R Z2880 u64 64)⟩,⟨⟨Z499,Z4041,Z499,Z499⟩,(R Z1468 u30 30),Z2341,Z3292⟩,⟨⟨(R u7 Z710 7),Z4139,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u92 Z1633 92),Z2485,Z3488⟩,⟨(R u26 Z884 26),(R u101 Z1890 101),(R u37 Z2716 37),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3764,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,(R u101 Z1937 101),Z2780⟩,⟨⟨(R u7 Z344 7),Z3939,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1205 u20 20),(R (R Z2220 u105 105) u123 123),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z567 u28 28),Z4075,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1542,Z2373,Z3318⟩,⟨Z758,Z1750,(R u122 Z2587 122),Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3820,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1054,Z2028,Z2807⟩,⟨⟨(R u65 Z418 65),(R Z3957 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1228,Z2264,(R u57 Z3118 57)⟩,⟨⟨Z632,Z4104,Z632,Z632⟩,Z1568,Z2408,Z3372⟩,⟨Z791,Z1814,(R (R Z2646 u113 113) u123 123),Z3645⟩⟩,⟨⟨⟨Z182,Z3866,Z182,Z182⟩,Z1123,Z2058,Z2845⟩,⟨⟨Z462,Z4007,Z462,Z462⟩,(R (R Z1366 u28 28) u59 59),Z2299,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z687,(R Z4127 u60 60),Z687,Z687⟩,Z1595,(R (R Z2458 u44 44) u64 64),Z3434⟩,⟨(R u1 Z814 1),Z1846,(R u84 Z2686 84),Z3696⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3896,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1163 71),(R Z2142 u58 58),Z2888⟩,⟨⟨Z509,Z4045,Z509,Z509⟩,(R Z1472 u30 30),Z2346,Z3296⟩,⟨⟨(R u7 Z719 7),(R Z4150 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2493 57),Z3519⟩,⟨Z897,(R u101 Z1896 101),(R (R Z2748 u113 113) u125 125),Z3739⟩⟩⟩,⟨⟨⟨⟨Z35,Z3778,Z35,Z35⟩,(R u92 (R u84 Z1005 84) 92),Z1958,Z2788⟩,⟨⟨(R u71 Z367 71),Z3945,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1213 84),Z2252,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4085,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1554,Z2382,Z3323⟩,⟨Z770,Z1756,Z2607,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3826,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1064,Z2033,Z2815⟩,⟨⟨(R u26 Z443 26),Z3963,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u57 (R u26 Z1245 26) 57),Z2268,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z647 u69 69),(R Z4111 u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1579,Z2414,Z3382⟩,⟨Z798,Z1824,Z2653,Z3653⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3875,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1127,(R u57 Z2067 57),Z2856⟩,⟨⟨Z477,Z4016,Z477,Z477⟩,(R u92 Z1427 92),(R (R Z2325 u105 105) u125 125),Z3247⟩,⟨⟨Z699,Z4131,Z699,Z699⟩,Z1604,Z2466,Z3445⟩,⟨(R u65 Z843 65),Z1866,(R u84 Z2691 84),Z3710⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3910,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),Z2183,Z2906⟩,⟨⟨Z520,Z4049,Z520,Z520⟩,(R (R Z1496 u89 89) u125 125),Z2351,Z3300⟩,⟨⟨(R u7 Z725 7),Z4156,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2506 57),Z3528⟩,⟨Z909,Z1905,Z2757,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3786,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z1019 84),(R u37 (R u7 Z1974 7) 37),Z2793⟩,⟨⟨Z386,Z3949,Z386,Z386⟩,(R u84 Z1220 84),Z2256,(R u122 Z3090 122)⟩,⟨⟨(R u92 Z592 92),Z4095,(R u92 Z592 92),(R u92 Z592 92)⟩,Z1558,Z2388,Z3328⟩,⟨Z775,Z1763,(R Z2618 u59 59),Z3615⟩⟩,⟨⟨⟨Z156,Z3832,Z156,Z156⟩,Z1076,Z2049,Z2830⟩,⟨⟨(R u26 Z452 26),Z3974,(R u26 Z452 26),(R u26 Z452 26)⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2273,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z665,Z4116,Z665,Z665⟩,Z1583,Z2424,Z3388⟩,⟨Z803,Z1834,Z2676,Z3663⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3879,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1135 7),(R u57 Z2080 57),Z2863⟩,⟨⟨(R Z490 u90 90),Z4037,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u92 (R u84 Z1438 84) 92),Z2335,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z703,Z4135,Z703,Z703⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2472,Z3458⟩,⟨(R u26 Z869 26),Z1870,Z2700,Z3716⟩⟩,⟨⟨⟨Z334,Z3923,Z334,Z334⟩,Z1177,(R (R Z2193 u44 44) u59 59),Z2910⟩,⟨⟨Z535,(R Z4062 u60 60),Z535,Z535⟩,Z1528,Z2359,Z3306⟩,⟨⟨(R u71 Z740 71),Z4163,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1724,Z2554,Z3550⟩,⟨Z935,(R u37 Z1909 37),Z2765,Z3755⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486091 ok2486091)
