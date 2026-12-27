import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2483665 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 7449485359) (lf 1585320401323032608) (lf 3359035)) (node (lf 46732801122323) (lf 139100905971869) (lf 16175145189) (lf 3342703)) (node (lf 837756402579759250) (lf 62128917192781) (lf 1974385) (lf 837756402579759250)) (node (lf 55528357404677) (lf 122060556427418) (lf 141304359002353) (lf 55528357404677))) (node (node (lf 13221798021) (lf 62125695672337) (lf 7181492323) (lf 3162443)) (node (lf 117110136316053) (lf 140200551833759) (lf 68726792478821) (lf 3473785)) (node (lf 8117414157133615939732) (lf 12470404365078758055954) (lf 9445818464106941382832) (lf 8117414157133615939732)) (node (lf 125906229436549) (lf 123709890978005) (lf 3227907) (lf 125906229436549))) (node (node (lf 95118293082253) (lf 1532051) (lf 129757741613220) (lf 3424599)) (node (lf 118208171548823) (lf 125358017388676) (lf 139104396091621) (lf 3473791)) (node (lf 14966841503) (lf 1761367) (lf 8389615675) (lf 14966841503)) (node (lf 127554490237064) (lf 8265136760400524181660) (lf 3244303) (lf 127554490237064))) (node (node (lf 10805715081) (lf 8120623157) (lf 66527500755045) (lf 3391845)) (node (lf 88520954929289) (lf 1679437) (lf 69826572574767) (lf 1736788)) (node (lf 1008894837821505688) (lf 136903762043033) (lf 140754468831420) (lf 1008894837821505688)) (node (lf 59926403915789) (lf 140202833862875) (lf 3359011) (lf 59926403915789)))) (node (node (node (lf 4630585349) (lf 7449600047) (lf 123710025179297) (lf 3326271)) (node (lf 46732801187861) (lf 1135011022429847708) (lf 1925227) (lf 3457393)) (node (lf 51129505521691) (lf 7583965201) (lf 13577312605488510992432) (lf 51129505521691)) (node (lf 11611185315) (lf 53332555816989) (lf 141304358904033) (lf 11611185315))) (node (node (lf 1677795333) (lf 11879686289) (lf 59930162520101) (lf 3342667)) (node (lf 117110136283269) (lf 5704884293) (lf 62129722662957) (lf 3219847)) (node (lf 6375612447) (lf 1531274456545771588) (lf 811091) (lf 6375612447)) (node (lf 1324087980348203042) (lf 121510733455517) (lf 3326211) (lf 1324087980348203042))) (node (node (lf 918820095555379332) (lf 12685058197) (lf 13208364209916567371846) (lf 3359067)) (node (lf 819742003801809042) (lf 1753287) (lf 139104396091565) (lf 102264782405656)) (node (lf 53328528793625) (lf 1540282755446259734) (lf 8255266875) (lf 53328528793625)) (node (lf 32438747504683) (lf 9298167940976408625308) (lf 3522835) (lf 32438747504683))) (node (node (lf 14027202705) (lf 1414197357364863018) (lf 8121032807) (lf 3539301)) (node (lf 720660063086346376) (lf 100344827939109294114897932) (lf 13503584176538450182190) (lf 1884262)) (node (lf 2617548835) (lf 136904298930329) (lf 2089087) (lf 2617548835)) (node (lf 103915728511147) (lf 140202699612375) (lf 3309863) (lf 103915728511147)))) (node (node (node (lf 10000343173) (lf 11745452199) (lf 9445746397716005191888) (lf 3342661)) (node (lf 99516071190675) (lf 69823216705567) (lf 109412288176133265261609002) (lf 3391859)) (node (lf 10478164982626875818004) (lf 131956429430988) (lf 13577312604388730732592) (lf 10478164982626875818004)) (node (lf 11611185285) (lf 68725987057749) (lf 141303956250849) (lf 11611185285))) (node (node (lf 10268778629) (lf 1499317) (lf 13134568226422340206628) (lf 3375445)) (node (lf 47830836387863) (lf 55531042086981) (lf 68726792429613) (lf 3441021)) (node (lf 6375858207) (lf 121510599237829) (lf 141303956185305) (lf 6375858207)) (node (lf 12282355879) (lf 123709890928797) (lf 3482023) (lf 12282355879))) (node (node (lf 1433745) (lf 3691307031) (lf 128108608413863) (lf 3375457)) (node (lf 18143619768329) (lf 1477237857080344584) (lf 8855504637150434525356) (lf 1409068)) (node (lf 10625473221738958618640) (lf 122060287959190) (lf 208915598884972) (lf 10625473221738958618640)) (node (lf 129205167038635) (lf 69825498701911) (lf 3277079) (lf 129205167038635))) (node (node (lf 10109185061857406386195) (lf 12550758555) (lf 8121098345) (lf 3457383)) (node (lf 972865490711117960) (lf 15906480325) (lf 140203907735783) (lf 2080894)) (node (lf 11476967587) (lf 1794139) (lf 1720444884026638398) (lf 11476967587)) (node (lf 8707709976289488486564) (lf 1008928926708973726) (lf 3178801) (lf 8707709976289488486564)))) (node (node (node (lf 11074117765) (lf 16040452263) (lf 9445746396616225063072) (lf 3408201)) (node (lf 99516339658901) (lf 140200551866551) (lf 1941613) (lf 3375481)) (node (lf 121508719730837) (lf 6107603027) (lf 132507057660081) (lf 121508719730837)) (node (lf 15369281669) (lf 68725987057693) (lf 1157564758855909600) (lf 15369281669))) (node (node (lf 24740957921293) (lf 1532087) (lf 130307766132933) (lf 3490133)) (node (lf 10256777031044749778962) (lf 125907840311429) (lf 132507057873069) (lf 3359103)) (node (lf 14966595743) (lf 120960776315028) (lf 140754200363224) (lf 14966595743)) (node (lf 11879637129) (lf 139103053717709) (lf 3211529) (lf 11879637129))) (node (node (lf 5435957257) (lf 12282290327) (lf 1071984270166769830) (lf 3490145)) (node (lf 1677893641) (lf 1794253) (lf 62129856929895) (lf 1490998)) (node (lf 88521223381137) (lf 136903762043093) (lf 141304224653501) (lf 88521223381137)) (node (lf 1417261) (lf 69825364418591) (lf 3277083) (lf 1417261))) (node (node (lf 1220629) (lf 139100906021037) (lf 136905372803303) (lf 3211631)) (node (lf 32437539397651) (lf 15906480269) (lf 140203773452463) (lf 32437539397651)) (node (lf 1351717) (lf 104576584825608357357961242) (lf 140754603065534) (lf 1351717)) (node (lf 1433647) (lf 1585320401457348688) (lf 3506485) (lf 1433647))))) (node (node (node (node (lf 1335429) (lf 7449468971) (lf 123710025212121) (lf 3440955)) (node (lf 46731190542357) (lf 139100905906333) (lf 16712016101) (lf 3375473)) (node (lf 981886983952621714) (lf 53331750395921) (lf 62129856946257) (lf 981886983952621714)) (node (lf 55528894275589) (lf 1810525) (lf 141304359002337) (lf 55528894275589))) (node (node (lf 7231862348606289805445) (lf 1369121227842879504) (lf 6913024035) (lf 3195211)) (node (lf 99516339626117) (lf 860289795624386718) (lf 59930565189677) (lf 3506553)) (node (lf 8117414155484147122316) (lf 1744981) (lf 9445818463007429755056) (lf 8117414155484147122316)) (node (lf 1368103) (lf 139103322218715) (lf 3252619) (lf 1368103))) (node (node (lf 112711552868493) (lf 1482805) (lf 1062977070777794724) (lf 3473751)) (node (lf 118209782161559) (lf 1630279) (lf 132507057823949) (lf 3506559)) (node (lf 1318945) (lf 1540282755446358086) (lf 8523833451) (lf 1318945)) (node (lf 127555161342088) (lf 9298167940976811344028) (lf 3260687) (lf 127555161342088))) (node (node (lf 11879456905) (lf 8120623129) (lf 7047274597) (lf 3424613)) (node (lf 119307817394327) (lf 6241787981) (lf 69826438324327) (lf 1753174)) (node (lf 1008894837821505680) (lf 136904298930389) (lf 140754468700348) (lf 1008894837821505680)) (node (lf 11068532859376786292748) (lf 123710025195679) (lf 3178789) (lf 11068532859376786292748)))) (node (node (node (lf 2483200005) (lf 11879702699) (lf 123709890961617) (lf 3350935)) (node (lf 46732801122309) (lf 1564735) (lf 7449976939) (lf 3482023)) (node (lf 15944730714125) (lf 62128917192721) (lf 111225344864161882050265136) (lf 15944730714125)) (node (lf 12148056227) (lf 68725718605909) (lf 141304224751857) (lf 12148056227))) (node (node (lf 1677860873) (lf 16174686381) (lf 57731139018789) (lf 3440973)) (node (lf 7822230220957683957892) (lf 6778626117) (lf 68727060930637) (lf 3375485)) (node (lf 6375596059) (lf 1531274456545771540) (lf 203417839222866) (lf 6375596059)) (node (lf 1324114368627269666) (lf 139103053766813) (lf 3350935) (lf 1324114368627269666))) (node (node (lf 918828892453707908) (lf 103366241058964) (lf 13208364209916567371814) (lf 3277151)) (node (lf 963870386419851410) (lf 1884359) (lf 139104127590605) (lf 1245208)) (node (lf 53328528777241) (lf 122610110881943) (lf 8255135803) (lf 53328528777241)) (node (lf 32438613270563) (lf 1826911) (lf 3195157) (lf 32438613270563))) (node (node (lf 7674638256168252833928) (lf 1414197357364863002) (lf 66528037642341) (lf 3359079)) (node (lf 972865490711134356) (lf 15906513101) (lf 132507192090855) (lf 1966192)) (node (lf 2885984291) (lf 1117015867454570708) (lf 1720444884832075870) (lf 2885984291)) (node (lf 103915728511117) (lf 122610245099679) (lf 3326247) (lf 103915728511117)))) (node (node (node (lf 11074084997) (lf 12819226795) (lf 9445746397716005191840) (lf 3227975)) (node (lf 117108257235091) (lf 11732412989545260630046) (lf 16040960235) (lf 3424627)) (node (lf 10478164980977407000588) (lf 123159329734800) (lf 132507192107217) (lf 10478164980977407000588)) (node (lf 15369347237) (lf 53332555767837) (lf 1157564759124410608) (lf 15369347237))) (node (node (lf 10268844169) (lf 1532085) (lf 13134550210374361710628) (lf 3391829)) (node (lf 47832447000599) (lf 46734412128261) (lf 59930162339885) (lf 3473789)) (node (lf 10805829787) (lf 121510599237781) (lf 17181909224) (lf 10805829787)) (node (lf 15503581351) (lf 139103322218701) (lf 3490053) (lf 15503581351))) (node (node (lf 1433759) (lf 1396149973036613654) (lf 130857454854342) (lf 3408225)) (node (lf 2214797335) (lf 1477237857751449608) (lf 9298240007368015970476) (lf 100067638165556)) (node (lf 88521357631641) (lf 118761685827734) (lf 208915598884956) (lf 88521357631641)) (node (lf 837765199746654370) (lf 53332690001951) (lf 3490073) (lf 837765199746654370))) (node (node (lf 10134659219) (lf 103916399665309) (lf 132506789404901) (lf 3506535)) (node (lf 1269787) (lf 13758931085) (lf 132507192058031) (lf 131956697071716)) (node (lf 1351843) (lf 6376104027) (lf 141304358887615) (lf 1351843)) (node (lf 8707655931444491223180) (lf 1144037465621479582) (lf 3375413) (lf 8707655931444491223180)))) (node (node (node (lf 13221601413) (lf 16040583343) (lf 6913040483) (lf 3424585)) (node (lf 117108525703317) (lf 140200551866543) (lf 62129722712165) (lf 3408249)) (node (lf 121508719730829) (lf 5704933395) (lf 9445818464107210014928) (lf 121508719730829)) (node (lf 99517413499013) (lf 68725718556749) (lf 3162371) (lf 99517413499013))) (node (node (lf 24740957888517) (lf 1499299) (lf 129757943210180) (lf 3539285)) (node (lf 100615582834835) (lf 125908377182341) (lf 139104127639781) (lf 3383707)) (node (lf 12819095707) (lf 118761551593620) (lf 8523849851) (lf 12819095707)) (node (lf 15637815463) (lf 139103053717661) (lf 3293449) (lf 15637815463))) (node (node (lf 5436088337) (lf 105015642742935) (lf 130857387475110) (lf 3514795)) (node (lf 2214797321) (lf 1925325) (lf 69826572574827) (lf 136351656640566)) (node (lf 123705863938201) (lf 119311441764505) (lf 141304224522429) (lf 123705863938201)) (node (lf 26941055131685) (lf 12913288357932669026334) (lf 3326235) (lf 26941055131685))) (node (node (lf 15944596496403) (lf 139100906021021) (lf 16175145191) (lf 3244399)) (node (lf 50031738724379) (lf 1712209) (lf 1080995317913796782) (lf 50031738724379)) (node (lf 55528357404707) (lf 14967087323) (lf 140754602934462) (lf 55528357404707)) (node (lf 3288719403) (lf 12986944728738600452128) (lf 3522869) (lf 3288719403))))) (node (node (node (node (lf 10872832132) (lf 4228243495) (lf 123710025212113) (lf 3522875)) (node (lf 46732801155093) (lf 851282596235411612) (lf 16712081641) (lf 3408241)) (node (lf 1286173) (lf 7584096337) (lf 62129856913489) (lf 1286173)) (node (lf 10773132750418740527108) (lf 53332555817045) (lf 141304358969585) (lf 10773132750418740527108))) (node (node (lf 1122313) (lf 11879702701) (lf 13060772241828668530722) (lf 3244363)) (node (lf 117108525670533) (lf 1144019321196232862) (lf 68727060930661) (lf 3539321)) (node (lf 8117414157133615890572) (lf 46734814781461) (lf 1007715) (lf 8117414157133615890572)) (node (lf 56628540137507) (lf 123709890977949) (lf 3285391) (lf 56628540137507))) (node (node (lf 95118293049477) (lf 3557072917) (lf 1892455) (lf 3490135)) (node (lf 118209782145171) (lf 6912925767) (lf 132507057823917) (lf 3539327)) (node (lf 18144022470681) (lf 1540282755446358038) (lf 8523833435) (lf 18144022470681)) (node (lf 127555161325704) (lf 9298167940976811278492) (lf 3293455) (lf 127555161325704))) (node (node (lf 11879587985) (lf 8120606745) (lf 66528037642343) (lf 3457381)) (node (lf 119307280507017) (lf 6241755205) (lf 13503521126143666995246) (lf 1835104)) (node (lf 1008894837687255184) (lf 123709622493337) (lf 139104060407996) (lf 1008894837687255184)) (node (lf 11068532857727317475340) (lf 140202833862871) (lf 3211559) (lf 11068532857727317475340)))) (node (node (node (lf 4630814725) (lf 11879702695) (lf 141302345474257) (lf 3547567)) (node (lf 83418980732527781374738436) (lf 69823216705591) (lf 7449960547) (lf 3506545)) (node (lf 51129237020685) (lf 132506252353741) (lf 13577312605488510795824) (lf 51129237020685)) (node (lf 15369281699) (lf 51133398294557) (lf 141304224751841) (lf 15369281699))) (node (node (lf 1188963496839159812) (lf 16174686353) (lf 59930162274341) (lf 3457357)) (node (lf 1237015) (lf 6778691653) (lf 68727060930605) (lf 3391869)) (node (lf 4228112407) (lf 1531270608053633044) (lf 2039929) (lf 4228112407)) (node (lf 12282290339) (lf 123709890928845) (lf 3416479) (lf 12282290339))) (node (node (lf 148437157003280) (lf 1499191) (lf 13208337187768711561254) (lf 3318163)) (node (lf 1253401) (lf 5436399685) (lf 139104127590573) (lf 136349643374616)) (node (lf 53328528777233) (lf 119311441649815) (lf 2072701) (lf 53328528777233)) (node (lf 58827831877675) (lf 53332690034775) (lf 3227925) (lf 58827831877675))) (node (node (lf 1543675923) (lf 1414197357163397146) (lf 7584161893) (lf 3408231)) (node (lf 972861642219094152) (lf 14027432077) (lf 140203907735787) (lf 2031736)) (node (lf 10699552938607316860963) (lf 1008925627905638552) (lf 1720444884832075838) (lf 10699552938607316860963)) (node (lf 130304812916909) (lf 140202699612319) (lf 3244331) (lf 130304812916909)))) (node (node (node (lf 13221568645) (lf 16040452267) (lf 9445746397716005126304) (lf 3342663)) (node (lf 117108525670547) (lf 11732696719070564040734) (lf 16040943787) (lf 3506547)) (node (lf 10478164982626875768844) (lf 131955422757008) (lf 132507192107185) (lf 10478164982626875768844)) (node (lf 12148056197) (lf 68725987057741) (lf 1157564759124410592) (lf 12148056197))) (node (node (lf 83572548509828) (lf 1482915) (lf 13134568224772871192612) (lf 3424597)) (node (lf 47832446984211) (lf 11953940565911115702276) (lf 132507057873125) (lf 3506557)) (node (lf 10805829783) (lf 121510330671253) (lf 17181909208) (lf 10805829783)) (node (lf 15503646887) (lf 123709890863261) (lf 3514795) (lf 15503646887))) (node (node (lf 11678236816) (lf 12819292327) (lf 130857454854310) (lf 3440993)) (node (lf 1677910025) (lf 1477237857751433224) (lf 9298226494919463764140) (lf 1474612)) (node (lf 123705863954589) (lf 122060220711062) (lf 1711436586065690716) (lf 123705863954589)) (node (lf 1053937981860438178) (lf 69825498701855) (lf 3195163) (lf 1053937981860438178))) (node (node (lf 1220755) (lf 139100906021045) (lf 136904835916005) (lf 3391851)) (node (lf 17044376608787) (lf 15906611405) (lf 140203773485287) (lf 17044376608787)) (node (lf 11476983971) (lf 8255152219) (lf 141304358756543) (lf 11476983971)) (node (lf 8707709976289488486540) (lf 1144036915530088606) (lf 3424565) (lf 8707709976289488486540)))) (node (node (node (lf 11074183301) (lf 1450033) (lf 7181475939) (lf 3457353)) (node (lf 99516071190661) (lf 140200551866527) (lf 68727060930667) (lf 3424633)) (node (lf 6936696433977169445004) (lf 6107619411) (lf 9445818464107210014896) (lf 6936696433977169445004)) (node (lf 125906229502117) (lf 51132995575837) (lf 3187075) (lf 125906229502117))) (node (node (lf 42334217805837) (lf 1499283) (lf 129757943210148) (lf 3359063)) (node (lf 118207768879251) (lf 125358554316997) (lf 130307900350637) (lf 3408255)) (node (lf 14966579355) (lf 120960574849172) (lf 8389615723) (lf 14966579355)) (node (lf 96768164659336) (lf 139103053652125) (lf 3162383) (lf 96768164659336))) (node (node (lf 5436219409) (lf 104465886920854) (lf 1908841) (lf 3228003)) (node (lf 10330320810210796666888) (lf 1925339) (lf 69826572574823) (lf 1523770)) (node (lf 123705863938193) (lf 136904298930391) (lf 139104127525053) (lf 123705863938193)) (node (lf 59926403964965) (lf 12913288357382577635358) (lf 3522845) (lf 59926403964965))) (node (node (lf 46730922074131) (lf 103915996946589) (lf 16712016103) (lf 3285391)) (node (lf 10404368998033204142098) (lf 6510223437) (lf 1144046262788374702) (lf 10404368998033204142098)) (node (lf 55528894275619) (lf 14832853147) (lf 140203706269886) (lf 55528894275619)) (node (lf 3288719399) (lf 1585320401457348640) (lf 3359031) (lf 3288719399))))) (node (node (node (node (lf 1089541) (lf 7449468967) (lf 123710025212065) (lf 3277119)) (node (lf 46731190509573) (lf 1135011022429913244) (lf 1117024664621465828) (lf 3441009)) (node (lf 18143888236565) (lf 6510223377) (lf 13577312605488510992464) (lf 18143888236565)) (node (lf 10773348923200854310916) (lf 68725987057755) (lf 141304358969569) (lf 10773348923200854310916))) (node (node (lf 1140924421) (lf 16174686383) (lf 1876069) (lf 3260747)) (node (lf 117110136348821) (lf 1613893) (lf 62129722662989) (lf 3187075)) (node (lf 4228128799) (lf 51132995510293) (lf 1007699) (lf 4228128799)) (node (lf 56628540203047) (lf 139103053766869) (lf 3293443) (lf 56628540203047))) (node (node (lf 112711552966797) (lf 169328347742228) (lf 61029942616103) (lf 3539287)) (node (lf 118209782210711) (lf 179227241136199) (lf 139104396091597) (lf 100065759117336)) (node (lf 53328528793629) (lf 1540278906820018198) (lf 8523833403) (lf 53328528793629)) (node (lf 1400875) (lf 9298154428528259072156) (lf 3326223) (lf 1400875))) (node (node (lf 14027071633) (lf 171527438237720) (lf 7584161895) (lf 3506533)) (node (lf 119307817394325) (lf 7315628109) (lf 13503584177088541573166) (lf 1867876)) (node (lf 1335331) (lf 136903762026649) (lf 1153060608667254972) (lf 1335331)) (node (lf 11068532859376786243596) (lf 140202833862815) (lf 3227943) (lf 11068532859376786243596)))) (node (node (node (lf 78582687194285503361908741) (lf 12819243183) (lf 141302345474209) (lf 3227973)) (node (lf 86321931657363) (lf 69823216705583) (lf 7449960491) (lf 3359091)) (node (lf 10477894764999764770828) (lf 132506252353681) (lf 13577312605488242360368) (lf 10477894764999764770828)) (node (lf 125905692565667) (lf 53332555767885) (lf 141304224686305) (lf 125905692565667))) (node (node (lf 9731907717) (lf 1080961229026328720) (lf 13134568226422340206660) (lf 3195219)) (node (lf 47830433718291) (lf 6778560517) (lf 68726792429645) (lf 3416479)) (node (lf 6375596055) (lf 1531274456545656852) (lf 25233924200) (lf 6375596055)) (node (lf 15503515811) (lf 139103322218709) (lf 3449251) (lf 15503515811))) (node (node (lf 1302673) (lf 4228309015) (lf 13208364209916567142438) (lf 3342687)) (node (lf 1677910037) (lf 1477237857751449668) (lf 139104127393965) (lf 1277980)) (node (lf 53328528744465) (lf 122060287959238) (lf 1711436586065690716) (lf 53328528744465)) (node (lf 10994736874783114616866) (lf 69825498701915) (lf 3211543) (lf 10994736874783114616866))) (node (node (lf 5570256915) (lf 105016045559963) (lf 8121032805) (lf 3424615)) (node (lf 972865490711134344) (lf 14832738501) (lf 132507192090799) (lf 2064508)) (node (lf 11208532131) (lf 1117012018962530456) (lf 1720444884831944766) (lf 11208532131)) (node (lf 6936768500368374268044) (lf 140202699579551) (lf 3522861) (lf 6936768500368374268044)))) (node (node (node (lf 10000375941) (lf 12819226791) (lf 9445746397715736690848) (lf 3375433)) (node (lf 86321931657349) (lf 105015911309471) (lf 130857723322538) (lf 3252619)) (node (lf 121508719763613) (lf 5839167571) (lf 141303419347121) (lf 121508719763613)) (node (lf 15369412773) (lf 53332555702301) (lf 1157564759124345056) (lf 15369412773))) (node (node (lf 1155085) (lf 1482899) (lf 13134568226422339960868) (lf 3473749)) (node (lf 10256632915856673923090) (lf 125908377247941) (lf 139104396091627) (lf 3539325)) (node (lf 12819112095) (lf 120960776315076) (lf 16712007896) (lf 12819112095)) (node (lf 1035927981531652258) (lf 139103322218653) (lf 3547567) (lf 1035927981531652258))) (node (node (lf 3288473609) (lf 12819292311) (lf 127558852591782) (lf 3473761)) (node (lf 2214797333) (lf 181426532859980) (lf 1957999) (lf 136351522422836)) (node (lf 123705863954585) (lf 123709622509781) (lf 208915598770268) (lf 123705863954585)) (node (lf 1053944579064422562) (lf 69825364451415) (lf 3244315) (lf 1053944579064422562))) (node (node (lf 1237139) (lf 103916399599773) (lf 15638257893) (lf 3441003)) (node (lf 32437673631771) (lf 14832738445) (lf 140203773485231) (lf 32437673631771)) (node (lf 1368227) (lf 8255168603) (lf 140754603065566) (lf 1368227)) (node (lf 8707709976289488437388) (lf 1843297) (lf 3473717) (lf 8707709976289488437388)))) (node (node (node (lf 13221666949) (lf 62125695688749) (lf 6778806307) (lf 3490121)) (node (lf 117108257235077) (lf 140200551833775) (lf 62129722712109) (lf 3449251)) (node (lf 8117288054694580748428) (lf 5839151123) (lf 9445818464107209818288) (lf 8117288054694580748428)) (node (lf 125905692565637) (lf 68725718556701) (lf 3195139) (lf 125905692565637))) (node (node (lf 95117487743109) (lf 1532067) (lf 127558718357668) (lf 3408215)) (node (lf 100615985504407) (lf 116561924366468) (lf 139104127639725) (lf 3441023)) (node (lf 14966579351) (lf 990910679573102740) (lf 8389615707) (lf 14966579351)) (node (lf 127555161342116) (lf 9298167940976811344076) (lf 3211535) (lf 127555161342116))) (node (node (lf 10805715085) (lf 3691421721) (lf 62129454243941) (lf 3375461)) (node (lf 84122774184073) (lf 15705260236) (lf 62129856897071) (lf 139650460008506)) (node (lf 123705863905425) (lf 123709622509721) (lf 140754468831452) (lf 123705863905425)) (node (lf 26941055082509) (lf 123710025195735) (lf 3178785) (lf 26941055082509))) (node (node (lf 46731190509587) (lf 139100905971885) (lf 136905372803301) (lf 3309935)) (node (lf 120407194837147) (lf 7583965261) (lf 1144045712696983726) (lf 120407194837147)) (node (lf 55528894341157) (lf 14967070875) (lf 141304359002361) (lf 55528894341157)) (node (lf 4228259887) (lf 1585320401457250336) (lf 3309881) (lf 4228259887))))))
set_option maxRecDepth 524288 in
private def p2483665 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x177a41ec4c5106f064c22146df8de216542b684d70a3919f61c1877b074a1b7a2e1c67d0b8520261e888088d8f098413286c6904f06440e2482589da12e428f43a58a76154a192c0450f190bde29483250865012e05e835080331dd41c1801904ca1bc4365853b0aa61ab4357869b0d561aec35c852f08ba11a423786e90dce06d4025425b862e0caa025c81108aa0a2c26b856c8033209c1328775106e1b2c0ec8383104a0064203815f1079006641d83830c7a102c201883d045a20bc17b857b0aee13b416f83a50096005c00c80e904b606f241ec8390af520ee018879690730a7c15080548c7b03c40778079015a030c05f86e3062e0cac31886bb0c7a0d141e58417061e015414f857a906f0e0c2c486cb0dd612b42ab86ad0d5e1a6c297845d08d6119437386e9036a20442b98454906b1f1c34c47058e0a1dea417c03300d50f1e16d83c6905b11a437444b5890212d421e482784ca0e0c191854d0786209c41686cb0eea2036417880d0d3a1a7c358877b106708e436e482f845a089c3d6882e901b1204419829f0542203402a8097011e00cc0b7800490672044374883188d214ba417c22d044e015415081b9817e09740dc8797012e03a2416c3830dce12c42ab882b8d5a1abc34d882988de14ba413c383104b1bac411c4ad0aae208635686af0d36207e238852e903b1194297481b8d3a1a6c34f86af0d6218cc40cc5530a4e0ca2330c317068d16b62d68660902f00540de48158aae204e2d686ac87930c1428843c387920b641e1481188ee06d412e845701860b220b2c1650aa5075624a81d4901f066421e480d85420a7c02a822d02b200cc074825b0385202e18e83cd0685202629d856e8c1f1a5c307480788d614ba3b1c7c70c2d19063b186408ecb1d943564539890a14e2402c3990aa518a631482d690070e9c1c04801860e0b4a3ffc02502f206f23fec317055a0cb43b9842e8ff70e4419547f98a4e0caa3fbc197087d1c9615687248feb0cac31c865b0d6a154a3f9c5550f4a0caa3f8c35d0a691fbe2a8873f0a2117c6162844c8447088c2f8804c8fdb1994217477982961002332c7790cc91fae25285508fd30d8c29a47e7858a106c224413d867a0a9c1684103827a040a023c4cf008d1ed629787030f691f962c587148fc70c1420046258c4a0b5a14ec69b05391d763ae87d48fc30c5c1944725883610ba347c41b062e0cb439286310d761a3a3efc0c306a51f76156846d086d1f6e04487d68ebf1d7c21947d9855a1d823ebc3930fab0ab4197462786c214d22d2c3690a6903ce07981c704d9084616b85a50c4d011e02381f682eb08440ba81d68ba7196c2e947d38f7e06643e8c1c1087a10fc1788015057d1cae0ab872a8f9f030c07580ef00221e5a3e6c477037d198633086ad0f9710c429285508f930e9c19e47c78d7618f23e2c46b094a14bc38285508f8704e43e0c06500a91efe0cc82bb087d1ef61ef834e8f77089c02a47b9836a115a310c09f067516762ce862105ad1ede26e83d10ae11ed620d84308f671aa42cf47b186161442391c53b0aa1123612387230aa1059634f86b082c3058402781648917122c246842e8f5f0c5c1a2405985a2016416747ad82a601523d5c41b08951ea62a382688f4f056c37247a58d621e8e34f86348f431374283479f8c460b5a3cec57f0ac50a7622e852e85370a6c14e80548f371b9c26086ea8f330a34378479784761cca3cac09b07760ce23c9c3d10add1e4639d86aa82df070c0b781c48f1f0e44200474b8e9619aa3c6c241047e00123c5c4cd08791e26260843c8f0f12641c1855e8f0b08ac0e245af8b5e1a74297478385e20bbc2af47818a7612c42a8477f8e3611323bec39f0ef715042a947798d161aca3bbc5b10dcd1dd613086d88b63106c230843285f310cc0f8c5b10cc901260f781f105f201222dac6390a5e16d435147738cca1a2c31b47718cc216b62d6876f8d3614ba3b6c74107f51dae107813700a916c612385b10bed16de2db85dc8e071c0c33047698d0a1d9e35786608ecb16b432984008ec716bc32a4761862e0cb22eac6a90ba91d7e294832c8ebb10043a0c7410c651d6e368822b0dd51d661c9832e8eaf1c3434d45398b1614e2331c69f0cc5160e2c186e48eab16bc31a832e8ea7120c29947518ad61d3e39d86508e9b0d6429a474b8d761a0a3a4c28d0add16fe02682d70b7e1aa43114747854e0cea32cc65b0cb11d161b385368e870ff435687418d5e194a39fc71f0d091cf639d86828cdf1a7c337473b8d761ae239cc69f0d7d1cde34f869c8e6b11dc22a4733847a0012398c6bf0d3e19021dac3b5074a0b7a397c5b70bf51cb604983388e57057c02a47298d1e14aa30ac0070001171e30a85ab809a16ac2e34727854e0cb20cec4c5033a10f2392c3170a551c8e2fa86b08e4316d431c471f8d5e1ab238ec3670a691c6e32f87198d7619aa2fec6bb0bf91c5e000804d0b3e1aa42df4715890a14ca389c0010b47168c2d047118d161992387c29905091c3635786328e17013c02882a28e13000416b85a10d2e18921e3c2dd078d17d62d785f48b5300042d585a88e0f15042a847058d5a1c0e357869a8e0308ac28e45f18b7a1a9c2f846ff82ba055402a46fd88f606d40e146fb81660d1a37cc1a709be112a37bc389079a0ff237ac52f0dd9) (q (ReplayFast.packedGroup 6 0x15b22fdc41b089917be26485668bdb0f3c1ea85be82db072c211816c8bd70c6c19545e78afe1bc22f0c4a90fb9177618085be8bb7162c23c85328baf07340b245cd8b1a1b922e5c1c90e2d171e2e382c68b9311d42e2c43f087a170e17882be8b830bd4178833c8b7700bc035448d8a8212322d9c60b0c11169e30585ea8b47182c2ed404d8c9a0132000c64d0001168632685ba861f1a5c187459f8d2e179a2cdc6970b99165634b861285d31aa417445938d521e7a0adc6a902b514ae35485ca80e3183403845058c1a17ba1e1c69f078512f634f861a876b1abc1da43218d5e0c82007c65b001d124632d86448857196c30f42978d160a5a214c68b0d1110963458670881b1a2c30e42ed8d760bb20b6c6bb02d90f1e34a852a87871a4c29543b58d2214aa1bcc67709210c8633a8490861f197421242ed8c920de2174c62f06410b5e31582e8852f18b4174416d8bc205b2038c5c900e101362e2804c850f1704026400f8b66003a000c5a70001075610a81d483eb1a7434d869f0d5e1ac431981eb8ff2154a090c1210a5d06e62e1804c830f00043d985ce82d711dc21f415b8b3e000209dc02f0379048626e869d0e7215b2079c60d0c09012635d8600801b03cc3ba81d9001a046c13286cb0eb6089439582390dca1b742a08048823701943b5400d81e61dd40ec800d02361b3c1cf840c82370034079877504ca1b2c112822903720152024c3910aa61ab4357869b02350036079877503b20a2c00686cf073e02240ad86dd0a821dec35586b70d7618343ad82290c021ae42fd883904d609a412386f101f205ac2b684e109b60122006c0f3041e1dd400c852d0a9a003437282650d9608ac114883900aa164c0a0813b082a0c54176811f012e1e5a006c15b0dba1504079820f0516076400c83910ef61aac35686b70d621aec357860d0d3e08a4300869b0bf618d402a82690276003403c811f03d604820adc0f3041e1dd414b81ce81e7010441f86dd0eea03cc0c381430a8215343d3815b02b2054c1c880550ef61aac35686bb0d5e1ae4329869b080207d417d852d051620e410d86f10b2a15b4143852e81e720fc36e877501e6061e367839f01121dec35b860d0bf6091c0bc8187102503ce41f86dd0a821dd400c82d70a5e1a6434e86bb0d3e1804358855109321e5c0c88045012e047c07981f285af061c0c98840830f11740df81b5105900361c882470ff60cbc297816b063610ac0068001030e166c35385e2853b206c29742878a0a117429086ea83af1a6c41841d18d761ca20e7c22900a9071e07e80010b46175a0b2c2d709ca188c3548678806f1cec34c4019803200dc36840ef806203ba08ac69d0a76059201bc03700830994365403780820e0c3ba803700321d6c11c86dd0a820ed2020c775008200dc2a683230786099436581150e5606c412e879701c206440de41158eea01042a68323078e090c11c823b0f2e0a1c0c88031037a06c412c81d701d2005c0f74037806e083c14580410d9e02243ba80190eb608a441c80550de20a5c29d86dd0cfa1aac35b86bb0c1a180435c85fb04d209ac2b6824701f21384247816b0093073c2f686970f2e168430a403780821b3c044854d06460f0c1c18243107e1b7414382650d9601240a1872b04261dec35b860d0bba17ec08a8247006e05e40f74049907e1b742a0854d0082090c143828b0d9e02243ba80190706074441c86f10ef61aac35b86bb0c1a180435c85fb04d209ac2b68247038e05ac247820301f205e40e780490bda001c38941d1907e1b742a0838300a2013c01982a503a21bac3e2877b0dce1ab40c986af053a07120e8c54d064601041e1877500661504367808907060c3c37e85890c7a1ba4201835f0dc615dc2348317058a135c19587f30c6218e424c86bb0cb6148c33585f90902112412384290dcd01063ba8019070601040e8840d84721b742a082650d960ed43ad41d180821b7c3ba801907060a2c10786ff04ca1b2c3ad8229107208e437886dd0a7607443c8877a876b1c1408d40418eea1b7c13286cb008208e436e83830ef61ab4357869b03eb210c297411b903a1f14408404182b60e0c145880d0dd6010413b811b02321b742a0877b0d561aec35c81d10de220e441d882f081603c20e8c56d09ae137437481b508b60b241af87ce80830a2c0ad83b5070608e436e85410ef61aac35d860104d2071c0e886f11072010441781f5081a1014249857683a3203437583b504721b742a0828b03a212f43e286e6901b0a2c1da838309722034378853b03a209dc08d85530dba1aac35d860104d2071c0f981910f2d074629d838303a21b743bd86ab0d76180413481c703ea01143cb480d8b12209441c47cd9026153a36fc77507061b7c41f86dd0a821dec35686af0d360994365881d0dd21f34112822900aa054c05f8797012e00c407447cd836a1f1437381930f991b7e3ba801907061bac406883f0dba1dec35586ad04ca1aec35786cb0d721a6c3ad852f0dbe0a2c421c46908de204637488110dcd1b7e22e86f10a7614b42a686df098a210623786e6907f08e43ba480d8dd61dd41c182390dba1dec35686af0d360994365880d10521b9a412c30f1049177e18c8708864b0f641eb85be83a30ed40e8832503e916f617b8328859b0fe4166834282a301340a885bd0d4e) (ReplayFast.packedGroup 6 0xa9c21f418b83160654348476582960e643b248a5832e1ba437381790e72150446786dc80c706fc031822e8ae7129422f88cb0e4912362c386e5118615a447288d7060a15cc16486e30f721ba411c86d50dba150424686e7094a1ce40bc87ee891b150424687ef10b7126421e47ef88ce1fbc2a8821d0d62071425e802510d912362a0817903261b442568551091a1ac406c84bd10d91ce625287391191004e0df8013038515ce36a85370b0e1b941ac86e1114a1ba40da88af0ae6216c12e48a58ad223941c888d7060a0214452865307f218641a0846711e2052406d814f05aa0a9c15686e704721b742a088b70fea05e418c844307ba126432587ef0e5608040dc48a587221c3438f87d5065e229447786e691e3119c1c883050f1e21c432986e70e1a1c7c19788a511df0a9c24c84ad088623b60c986d091d708a40178826916f02141c888b691d306640e248e78466154c2a086dc91cb1bc446686ee91c7062c0ca8004906308dc35780a3814620c23fdc3d10ff51b7e367824b046e08d436f48e1851a184a46fc3830726237633a8562906306541254789832e1e223fdc31711ba035c06988310ff523761c883fd0ca2194c3e3870d0f5e033c12d48db8e421ac445248d98dd6162c37748d78de223562c286ea91a7164437548b7916e091a418c8310f5d234614684fc919f08cc46148cd8afe14ca465c3910cc9232625288c78836117c218424f87a21f1c39d87af049e1e4a462c1770d21230e45d86d891830e640a58742917f0a3412948bd8836117c22548bb8daa097c36548b9837217642df80fd0a9209aa45bc5f90bea1c8435881ea916b08ec0024063837e018c0e048b388fa22c60da82c908ad201629d8804915f06d423e8454831b06640c68004915b0ab4236850f0d0a1c343b3875e915706d43a0c47d08ad19be3a083f88c170b141e8866f0a4a14a430548a9898e229e25b82de914b1fe42a748a38a7a12842a848a1865a14a4217468b885a1a2c18c832c8d2b0c141fc441d883a1a5244fc3830acd0e261c483cf07f104d6078813501d9227610081fd0895226e239819c9133002415a40ff81fe0e023b2c7650aad225e1ac8536912b0d6419c4035838606fc009803491271294391474f8ade1d3c1fe489186b21f3c1a98073027e0ce41bd83f2911f026c19f488d86ce21a2445c5850a6522263e386608c3f10bc30f82ce8c7f18fc2a947ed8aae14a43f648878b0a1c52442c5870b49220e1ca88818956155a173c5530aa20b9c1c3862490ff1c34194473f8a76153c39f87a08ec71d8c1a4463f8e3e18fa1e6c3d3079a16fa43ec2a70679127624e853d0aa1138627084db0b7d21ee3b182d08e871d0c2a9487990ee0cf4008c011003a070243bc0150042070243ac30508ce1e8235dc1a3089d1ab635d82d48d531294156846d0d5203643564873894a11b43f74871894a0c14392878f0cb2199a05bc06d016d21be07480ad0cc121b623382c505a521ae32c82cd06511f9e26e87e690d3120c29b46658cca155a23fc47f087d219e050833a90cb0a9c217481b8722155a064c81b069101ce1a9834f027e01cc06448638c021494224484b8c1a212c21d486188fa14da42fc30507fd216e1a684568e831d0419446498a86216a2cac5950936192242ec4dd0c0215c42a185ec90b715142df45c787a217b42e382ab059d216635e86c30d821d9c215842908660b54287885782f2009410e81bc90ab14a42244853874e0ce2428c5450ad5177618585dc909f0874287484d8a5210d2425c021057d212623e8532908f0f2c2bb4845874e158a3a5c74b089119be22486730cde124435f83430a4e1cc2421c08302960e4c3ae483b87260c5c195834310631c3431f482f8b1a14d2416c42f104b1dcc19443f582720fd240dc4910ce5195e2bf8534833f103432b418f831e067c002480d867608dc11a880c902312043c4480d857600123f9c3c30d611f3e1ac834e8f7708b43dd47b3855a106c16287fd0ec218c431b8719081a112428182ce8f3f0cdc19c876b803e0b0203bc07701951d5618e831f0e111cf639e85068ea31c8c39f85088e731c4435985508e630f442b5472b8aa21cfc28342a9865e18e415485be8e5310bc29483288d4f0c641c586a70aa51c161e583428b8718342e1843e8dff1d441fc46df81460012354c3910d52153a35dc40d0c6d1ae611b86af846a00120a2c30b029e1e3a088c0f7028a0442356c391060a153c16a84bd0d61197607d865c8d531d5435846a78d621e8c194469f86360cb234ec31b07691a5e20e842e8d2b189420f87128d270a342b64691846e0012345c4a7093610b431485a9063601f419646898982157a33ec2df098e1baa33bc14d080119d614086ce8b07160c37846718de21604375466b899a159232ec319070a0f3c176465b824e04a42b746358a8e0f5431a464d8a8e0a3c270856c8337066c1254649894e1892322c4dd0ad518f624d841d086118e618c8385065518d6148856e8c67135c2bc462f8502158a316c0f904d918ae372835d0dc5031e06383528c47135c229461f8ece186230ec49309f5186e15682d48c2b1da428440c7818e0fcc1a746138a8e1e4a306c475087913f62a386008433114c22b821909f9182e2b587310685182615684328c0b0c1c17e85ec85870b0c167460189ba))) (q (q (ReplayFast.packedGroup 6 0x28c0a588430dc2225c37183d101ae0ffa051c6cf0cea028a129c2ad060a11b425e87a30cc60b5416780d9058e228431c8594816711f429b86f10dd608cc36e85470a9a1fac2cb86ab06ba17f437182c90db202cc14682530346115a183c6d9005e1bc42a386e9083601f437584dd059611b414686010d7a1b0438f84250fce22f437181a30fd61bbc2c685cd11220c1437082ad10b1035e32886550e7612f406b413d8d72230a06bc46d060a1b642a3828d09fa193431a86130ada15bc37486e309b611f444b85c70dc200ac30d40d3835e115203ec02f090a1c542c585910d96034c46186f10dde1b9409e86e101ae01f437340d7890a065c28b83fb090a11fc21e84c3057d01f61c8853b0aa61ad432c86b10f461aac02482ad0faa1a9c06b808300fa1d0c20086cf07aa0bf418388310d9e09f413986dd0db21b4414687a9039222e209ec53b112e1b8c1e888c10d9e029c0c58237049609f413982350dba00143df86e70a761b64368828d0f021e443c940d38d961c542c8858b005e18cc37286e30de21bbc16487fb07a21b8411d813d047a001405286cf0732034c455863f0dd117ee23185fa827b08ec39986cb005e1bc438a858b0dde164437286330dc61fec37084850f7e1b2c2428633059200bc37887150b161bbc2c886e50dc61fec37088ab0dd20f44373813d0706034c31fc53b07a20b1431f834881a714ec0698742827b1b8c43c81a3036a1ba4162846308361134339842b09220d2406a813c8c67121444b86e10e2a162c377802f0de2121436587150b2208c437283910a761b542a98085116e1ac40bc87a30faa1a4419740c5818a0d52304c463083618222f8c30707fd174e32083488aab118c20d85f085cf228c173453190b61c8a28bc1c50a2e10f21fdc015087d0de618382d486db0aac157870886c719b4339870d09221d84067866081bb007c15f4073855a1552017c02f110e1baa017c0730ea61b9c01780730a6a14cc22e86cb01ba0d741ac8161894a1b8437283910d520ab429285271059037601780730a6a03741b184a50a66117442486cb0dd21b94371841b058a0c14298874b0aa2135c293857702c21c1206ec6cb00e62124299845d005e129437186e10dd21c943d982c50cbe033c44440c989b207341bc402f80e61d4c37380730a6a14cc22e88490d961d4c377802f11860fec37186e90db20b1405980c90dca0d8c37082ad0f66198406c887a81931ba4162841b0a020fdc182836d0ba61db4064857b0aee135c10d844909f619b433984930ece1584374827f0cea1b440a580dc81930f2c1f880c9028218ca3b6c2d905ba0e9c2b1855f04fe1342356c27f0ac1174e16280cf01b2174a1fdc5350a661174280835d06b205a41e586e10dca237c18283fb01b2036c3b687d487f70c14156833305aa035c25e865507f50cce15683050d5a1f520b4c57b0aee086c199402f80e62124365802f046205a2199c4fb05b60b74249855f0ac20a041e041698a6a14cc22e86e90dc6106c1ae83590dca1b8418282ad02d20b5406c80db0666126439286690cce1cbc39087d70faa0e0c2b186d50d9e091c0bf875d85061b42199c3050abe0e0c3ae4169855a0c1430c84bd0e1a1d9c32a842f0932157c1c187d501ae1002017c0730a6a14cc22e88490d960d04374841b058a00bc1e588470fde1b941b683050666157c24c816106920d0c42b86170c32187c38c876705560abc224844d118e13640b4875482c31b9418283cb0c861f1c206865110da036c42f402f8d9601cc280823110921ba4162841b0a6a14cc22e857b0aee0a7c41c84d709f6112416d84930ce6157c2b0842b092208ec11e8005005e215c33086e106c60eec188870f02c208a401f806a90af0354067886d0f660c14370881986c61b923f7c6cb00e614041a088490dd20b1420d85350a6611743a983cb108e1b9418287ef03461134339842b092221b406a83488fdf1fbc40c484787960b141b184030dc2157c18b849906861bec392481986da20641f847ef85421fba40cc2d905ba0e9c3e485630abe0b0426881ed0322205a37dc4910ccd174e43686170f8e1c6440c40dd81660b1425483050a02174c215849101ba0b3c37d834900520aac1e588c70aee05ec27d84890ea92066224834909ae211a0f8c4a902fe07c446340c9858a02cc06484488fdf04fc12e45558aaa1ac43d186630e511d9623682ad0f46198c45082450fb91d2e3a585068a63129420d86ab0d621acc38c84bd0cc610a422682d3119214440d1885680e701cc365448d8e1a1c7c40c40738b0e15fc2b4848d08ba14c4241847d0dca1b9c374841b0dde235c1828573094a1b840398765014a199619d8339054e0e0c332842e80e701cc461823d0fdd1d963b286ce90cb0cec19c82ef05811fbe03988b5118501ce118807281530c143b24073891a11f4241853108ba161c2bf856911ae1bbc45286e50dce1ba418282cb094a106c03987650d9e09cc36e85410d52154437086b1014e198c432833a80e7092c11a8079046e01cc00286e301521ff4370448d8b0e15fc24688d50dde062c37283050a6e08dc11a8233000a1b742a088cb0dc20d643df82c90dc61b9c252846d0fde1cac467c6230dd1232e11986dd0a820c141c886a911ce1b9c35886b5087e1e8c32c82a70f1e035c19746918dce) (ReplayFast.packedGroup 6 0x14a42b78855089923d61ad88f50dc122be47b8005011e22ba47ac7410dd208ec234852f0d321a6c351873b0e1a196447a828b0472097436e81b1047a151c31a828f000a15ac27188f70d9e0e4c04485f1055123de0188097115d23d647a856e906b11a4162852f106a0d222d7c4690b5d23ce019815901d122be0748153115d215e42b825c854b08e412a82a5041e070a412c41b055a209421948f185fa0fe23a0c2310e8206d436a86f10dca23c436788f311cd1f9e1c987e691eb151c41948f386b61b84452839301121b9c3ea846f0b6923c63a086e50de206d447888e78dc608e436e854711ce1afc39b82530a5d23c60da80c306b608f445c823b0dc2001445280970062004c37380e908ba11ec08d852f0dd606f434d817903221d9c2f086d084a70b2423782530dcd23be34c852e91cf0f440da856b09ae216a2f8c14d0be116f615687670e1a16f43ea40918122027400247418e821bb222bc1b508f6115a3a0c1b50e0a1d02435c3170d7a1b0c386849110d5086623a821891cb023c04b800491ab049401183bd057900b61688059005922960da88a50f2d232e26781f69193004c3cb462185761882460c03110c90efe17783be917b009403c80e8917306d412e48b786760054432470188f61c023c5c619059d064e0c9878a91670d6c3ca48b181d603c4060803300a922be0ac8054915b09e42b0488f8776223a034c0690a39004e01881b504ba004c008811b01d1229623b87d281df00c407780ed023600740de489185961f7a444c0c310ff0d4c43dc53710f311f4165487180ae17b242dc2c908b5216625d8440802706d400987968de711c423786f290af06c402a466b850619aa33ec6eb096e19f242ac1a3109f0a2c12e484b87720b7a423c4290a19183624c84ad11da18323c1c337003e0ce23b5c33706721e0c3b5482f8e2210ba171c3fd05c60ffa3ffc47d0e891da630d87690a0d1fee1b4882e8fe30b142ca47ef861619da3f3c31701120caa3bec8130ef9045608a852e8d53129423586a88edb0d6c3b6473f860a119c1c8873e8fbb0d84434475189ba1d422d7c5af0d7d037e06f81bc8f9b0b141a147cb895a15423dac5270c891ece050836710191e9615684a506521e942a74793815a0d223c8c19710211dfe20d82c50efe186a3b6c0a110191d9623087b488631dc4218473d8b5e1ac4391472789861b8a30ac7dd08da198c34383050a0d17de30a88c6830f17dc2fa87110d621f2a00cc0190dc102de0c380b689871b9437584c30de11c161b082c885eb158417a85628db71bc42c3c5870dc9185626e86148da70aec19e46c18a420bac28e46a987221f32353c46f0d230ab4450468b90261e0233fc56f041215aa32ec04d0cfd01ce25880728c9b12bc1ca8556859b0e4429d85530d561f1c18b83d10d621e8c19486b50cb20b32320c46710e10cce23683328c7f119c3d9463988be1f9a319c53f0d4d14562a5865c827708a409d43fb8a2a0fea30dc4630e49171e16283170836118c15684330cbe199c3e3842b0e420d1c168832d015a009403c80ec8b8721fc30c40cb826a032a2cac30508ce0b3a2c5c2af030610ca051c0cd0145145e20d8463086113f623382c509a71f1c38c8855068d00d601a847f8daa099437643078e7a15c209dc1910275096615d844084a711dc22b40c789761582059c3830fa900d601a8307027a119c26e82590daa0c1405983f70ad21b9c371847f0836124c37786d1018e1b8404282ad10861b3c14184d3043a094c3d0849909fa18dc206871105aa1ffc21944fd8faa0e0c2b242538d0a1a1c3868767097a094c3b244d3810a143c45686850d0e060c0be870d0d161d92183c2590166120c11e823b0fa6001212cc3050166068c0da81ad059600d426e846704b2120c26983070c6218dc38c873b0852112c3d08525093215ac40783cb018a0012183c6d5016609642b483f709a6031c3708085090600d423381ad03460c1439984dd0332115422587190d061e842878499043a0c1c22144558a521c9c21f425984b21b9a129c46d010a0ab412942598daa11b405981b503460c141fb85690dd2137426988bd018e19b433986e10e1a1d9c2158085055a1c94129c2d50ebe00a40be868a831b09641aa40358dd2134c22a80b30ad2111423e81b5115e063429b845709ae0d3412e82390436225c1a08305019a1b9c37082a504a6013c343884f0069134e05988b30dc6130e09e86e8892712a416387690f4111fe26e853b094a1caa22ac46d08aa1b9a10cc45304320b6c249884a88ab119c22e80b3031a22c423386e8831b06341b1c1b50dd1063637488970fa608f40c685c2860f00540e242c782fe12a446340c7912e0d64241847d05961f3c06382d906f622543b5833682c3058412f82650db5058636b82630da502ce06688c2814701f401788c30de21bac05988490dd2119c3a986e7058e1b94182813d0dc61d34370816110861bbc11a823701460012163c4670fe21b8c3f382c5058e1fa437042c7855a0d8a09ec46709ba182a059c8c300fa00bc09e8003032a02cc3738483058e0c1c2cb843f0fa614dc00a82b906ba0714164820d036e114c21e83fb83da124c26943078ab2203a163c483032a092c06bc01f087d02ce461813d00fa1bac01786f104661b74183847d01661bbc2c686e5060a)) (q (ReplayFast.packedGroup 6 0x1bb405d832d101102ee35e86bf0e3e1cdc391852f0932117423780bd0dcd0196023804d0f5a028403686d90cea08cc13f86dd0da20a3405d806510a60ce4371838307720b7c24483d10a8e184c36286c30e9e03cc32c8147029a09ac3d483f901f6072417e85be8177151c1ad86e307a2184c36286c301e6196413587a90be203dc07d81c9039a0a942df810911e1013602386d5009a01b436c826101761bb2026c047009a1b8c40983670ffe14e4261404d808e0d6c026881281c3203c36c40bb81761c7205ec197087902e6050835b06760ce405c82ef0d3e045c1e2837b009608cc11a834f06a20a2400280c102c60b2c09d845111d502ee2cb84850e890196050879506720e9c05c80bb009608d41a78351000a03840ca8065037a0b2c22881c4817704e41f940b9814203c40758031017a1aba026c87b0f9e0d4c434813f07e60b641d3879e808f1b84023804d0dde0b3437183610a6a14dc2428596809b0134023806d0db21bb43778391059a09841d286e30daa1ac439b852f08ba11bc23884690dce1bac37481971136171400180310fa608cc0e281b305121eec06088ae80cb03c409a806502c5013602680470172041c37788690dce02ec40286b10f461f6a05dc6cf008e02e403686d9020e21a437386ef072214ec15680e301761e3436e828d0ef6123431986ab0d621af402487a30cc615b431a87a904d60efc19487d5091e03f429482450bb210d4257821081771bbc0188097032202ec3c281430dd6218432086e881c71bbc368817f09621e0407186b0820f1bbc1b082cd0dc5038e33187a3109a0ca205cc06d0db21bb4130804d8f5a1b52023c6e1009a1ed402380b90a72038c37588610daa1ba413a827f0cea137436e86d10a8e0a3430086c50d7a1b0c079870d0cb21ea413581c90396073407b80f901f617741c986ff0802053408385ed050e0cbc15987128173011c02687b506c21c1437183d1023a1b5413a86750dba0e4c19680b8823b0f442a6811d0d9e0e4c41d87e7058a1e8c37486551092176c46c411d84f60a0c36e86d1051a1f9437584c308fa086437384a90355011e3d686d5008e038e026853910c21c9c02685390dd6218437484dd0f6a14dc434845d0dce0c143b4841b0926126c25386d101c61b3c1c980890fb60ccc31886370f461c6421486550df2143c438869481c714e443086e910d21b9c20d853708ba1e4c375830303ae1b740028547051a059c30086bd0ece1a741da4047809a1eb436a87b506c21c1437183d1062e1f9437584c3060a11f410c86e7055a19bc1c18565093206ac14686dd01c60e4c36886cf048208fc023800481c705fc3118614808f025c08e80e3008d06ae1e8830508da06aa181c793047e00140ebc1910f5d06ae3118306808f025c023404d8dc21ed437688130daa1eb433a827507261b74146804d07a202e64358612809b1eb413a86dd04fe1b4433a804d0d3214bc22e846f08e21b9c3c486ea809b0a342a380cd0bfa012439d851504d61ea431a856d01f207240e581cd009a194c32a870d0e6e14bc0d588bf0172173c0ad8593010e0acc3ac41ab89ae068c22386e90e6a2102026c0f90c6a0a342a38393019a013445f80b90b9e17442c981b9060619da026c56f07261814200814d020e013415485e90e1a075c0d548138dda09843da45bd88de16f208ec031032204721e3c721078d1eb611a80910d3f08dc471824a808f064401880450046011c08e408181021a7a023c7ad057a0894023480f84c21bb23dac06d0db10ed61da858b0bbd1ebe14188690062025c022813501e2008c0ac8055044a232c15e4793817a21fa2f7c87906a517ae26785648bb70f4434a45b188da0ab42e182ce884b1384324856c877f02042f5437d850617ba0cdc09d03350d0e2b182f50ac20eac453432d851a0b4611986dc8037006c16042198bb608620dac6370a4a20ba08ec04511a902ee0228125023a008c1be83be816f0ab42d840938126027c45a406d8de208c405d824d036a21a443086e90daa1b9c16886e1016e009416587df00da1b8a168c8610e8a121421240b790c2222437186e110d21b9c37484250b8e05e40bf87850da101b61628463019a0c5c15685c705a205f40c186170c321f1c386866106860cb4097806d016d1e162428784836b06d437247418f6a0d120dac0bb0dda1e4c0da874111cd1e4e37487930dee1b8a321c469058a190a3c9c0bb11211d060da80c3047a22e411d80ef00091bde23486f68877203c15f843a8def0b141e886438a5e1a642d7c7c70f2620d2212c2cb09861f7c37142e3874e212a152c2e30dee16fa05dc0bb0de1073e409855282df0c7c036834681cb06240de8225039d02ee37282310b5e0d9c1b08741017608ec36a86e90dc61b841e888e5058a20ec36740bb8b5e0d9c1b08741054a02b405d80bf01ca1ba437184c30dc20f4416284850f761ebc0b781c3038a190c00281a3033210942fd86e6854b16bc1b383610e8208ec36a86e90dc6130c37083d1058a121441d86cf054a00c4399483b811220ea152c0e911e6054c15288568b5f16bc37247ad91e61eb241ac73b10a916be11887410b5e0f2c1e886e301860b2c1aa45af8dda1d0437485af015a030c41a86e28b5f1bb436a87410dd223d43718469058a16bc297869910ab1f1c38c83430a4e) (ReplayFast.packedGroup 6 0x1b921d6c3ad0dc90ece1d986e48b13162437243b187621b920aec15d0dc90ede1db86e48807100c372436586ca1b921d7c3af0dc90da61b486e48b1f163c372435d86ba1b9205dc5810b1e02ea2c6c8cd0a66163405d45d1894a106c3a541f385fa0e5420041ab8836119c19985fb0892189410381aa82eb05d40f944318a4a10c22d7c54110421f2a17fc2c508ce12b429d872309ba1d44355872b043e088438c85af05fe1742363c6db0ea51aee27885768d3b11ec22c469589d6125a08fc11f102d013602688ee8d270ed42a9468b8ee210ba026c71909ba119416286bb009919de05f80548cdf0944227441d8102022c20e465d8142164a32bc2c50cc21bec30d4649805620022f7c3590bde225a23ac475087d17e613a8562809b0b1423484dd09fa02b4427804c8beb0e7c04485db848e17e42fa88da888b0e4423682ad094a1fb42ed4215888a0852102c2050dd11876222861c8c831ee4374463591561ba2069c0d30dd1064e0c986e882d705ac374445788ae1ba2129c2530dd118ce39a86e88c472294374460d8c1a1ba2309c7010dd1181645c86e88027004c374424184821ba22fec85b0dd117262e486e88bef212437441b383661ba20d7c1af0dd113ce27986e889f313e437444f589ea1ba2275c4eb0dd111d623a86e888f711ec374447788ee1ba223ec47d0dd113ee22284fa836f11140db445b88b61ba222cc4590dd1114e22986e889e313c437444ff888a13fa243c445090d0b2e22282ca8be31bf4374447388e61ba22edc2ad07221e940dac1b506511746199832489c30cc419a80f083ff0c141c485db07a20e5c1ff85f1028e13840ff850e8b9f0e6440a45cb89c207fc28443438a7e0d0a023c279008e158a2d2c46f0d15167e01888e88b270d6c19c45918b02157a1c3c53f070e153a2c2c5470e910f161e288968aff0e7c03940d781ae092a24dc49b0bc10e2e24c82a7086d0a46148838a808f16343ce80468ae71294236842e8ae311bc236855785721bb21bfc34f0f7a0fa4023410386fe040a0d0c2bb034211022a9c54704d61ea407b80f90b950bbe18f831d0eaa0db417745178aaa1c6c28b45398d8e1b32291c0bd0da1145602086ec89cf1f1c39d87408927142428884dd060a1b6a246c5470d25112e2c6857f017502f625f80bc85730ae438a86ea817702ec37842f3827e028c365427384e61b3a15cc6eb0b0a124a09fc13f0dc2123415c82f30dd50ae622582b90dcd112e09f888d0dc10ae615c86ef027e1b841b380a1094a1d1422e844a894f028419d823710ca0054065448d827e1b84050836705721bbc023871d0e8a11743d986e70ad2235c252844b8cca106c21ec7ff0dd10ae609f86e102d3129c3fd8046827f0ae4023813f02d21bbc2bf87528573139c09fc169027e05a43ee86e502d2120c37182cd059215340b4853311ae112c374845302d20c8c3d681970b9210fc21e803105720fec0e2444b860a1b8c1c882c508ce112c15387f6889712343c541698dce05a422584e78ff61bba225c6e702d2221437883690b4a234c25288930d620e6e331861b034f21843744169855a1b94023856902d21bbc1c881a70dd221841b086e3062e0ca43d186b109ce129422586ea834f069c37183610a6a15cc46b41a788c60e441568317058a0ca431886370f461f1c38c840d0d6208c408e855500b21b641e981a7073505a602386e5055a15fc32b83610dc60c5c46f8329109218c4191816889cf15442a082d0894314f4250854e89ab00bc37841eb8e1a1c7c0f5412b852209ac095856e899f03e4389433389b20cca147c483106d05a63e3857f0dc21ba408e83cb0fca05a20b9c173051d129e1b38656851f00742534203851e09a4101856c830f12940c344c3827a1b8a253c0750009061e0c38246893f0b6416e84d489371dcc3ec41ff8ad615c40ff8648892b029404a80048927234c023807c835b0e640e740e5835a0392083c481020d11e637386ef0da21b7425887068197032c076445182be011a212c2c508d21132184c2ff06121092172c2e5085d0fb632e84e6878b21e43e7403f832200fa193c4a5015103fe1f680fe82370e3c1c283270789018608d8061038503160628100826f04dc151444b88f2222a1edc2110c960f6a223c4c7077a157a10ac495042a13ea01fc03f03e50e6e08488a30b7e0e6c2578556886b0e6c44041098a7e04221e2c41d08650ed60e587a8838f071c38983970c490e2e2a380f704d50d0e1c583190fe90cce2108448833f0ffc0cf82d2860f13742338448823f0084002401b8036047a181c369008d0bce2c887e885df12bc21740d781ae171204ec09d0d710ace36687ad0dad064e23b8192854b118c41240c9893e0322141c45f0bed09ee2338768848311dc464421988c61dfa064c5490191006e179801a840b11dc21e41d7899222b20d5c59f0351058e25282ad0aa21ac43d18663114104fe1b4886882430e741588328823b0c5c3e6411788ca0482084c38b0aa5041e26285228177011c05d86e481c7081422540bd899e0b7a05dc6cb0486099401a86eb00fa1bb205cc27b068501b618c831b01f901962a283cf0add011e37880470dc9013626e87190e76218a023c06d008e1b6402680a100ca1bbc05c86e301760ce41c183d10a7602843a1814301e200c435c40bb86ce)))) (q (q (q (ReplayFast.packedGroup 6 0x1b6204ac2210f6100ee235828a805f099436a400380061b8200dc24302c214e2001c0030daa0a04418400387761b4400d8003005e026c19e402f84861b2c46180410dda00bc378823b006a125440c833e8007090c1dd8003012a0ce401d86cb00821bb40178819006a1bc201dc09507760ce41b386fd0dd9000e12186d10006001401d823b118500ee01d86ed04c21e5c36c403b86ce1e52001c2a705761b9c2b884a905de197c33187190d0e000c0d1803b11661b8c2aa843d06c6038201dc2431186010407783630dda137426a400385761b9c2b880a50776000c43b803b00821bb4017889508fa1bc431c86e2807708741dd833907920d9200dc3bb0dd60ae405d81bb01721bb43738261008205fc36c88b30136004c164801b08ae1bdc37884470b2208f424c867d0a2e1f2407f81a305821eec001c003023d006e04d83bb00761e9c1b282730206006c44742ef8ae212a414542e185c20b7a15ec47d0b190a2e0bf8436816702cc2b3424187321de2116c52905dd088e1ab8338841f12842a784af0c51081e24c8439119e141a0e1c42f0d2e106c27441bd81420d9419c41bb81761a220d4c53d0a7e18920bac50902ea141a0c6c47b0a4105d602e8222817302ec05c40ef83461eac1b140e78892113410381a880d70e9c3b540618e9613641e6405f8f0e187a01dc7a706ca0ec42094039807600e434940218042205a029c7c9093d010e0d485a70c51008e23183ed1051005e07d80f70b7d004e37180c3047608c436a802300f208f40028097003a007c04f86cf0dc2014c1b0835f01ce1bb400982cb08d2005c0fa825d0dde063402186e710b210fc408844103760c44265885707d60b7a00bc28b0dc6008c061823b047a001404b86cf013e1b84029835f07260d8437680e7002e00c403c82cb08d20d541e5852f0d321a6c351873b0e1a19643fc856f07f21bc417d830510721bac116806a80a71b8c061823b047a001402f80ef00a60d8a02fc0c30c0a014e16587de804708ec39982310daa030c003803101da0d841af835b0dda1b84011805100a606c442b820f037a070c0bc819908ba14bc37386a50d360ab4397870d0ece16f412380810235008e061803101da0d6c37083610dda08c41af86d511ee1b3c01180138482004c373845d008716d43ed4023818623dc3678239006203b41ad86e104621b5404483610dda0d7c07482cb08d20d540fa81390f861bbc02a845100be0fa4021802304b9010e228803104aa15d409d8061037a1c3c0cc856105ea229c2434023808606642cf802309020a9c37587590eae2072021c6e10dce106c15682f902f205fc01186d1057a0b6c178804302e9161e1b485870a69183601888268b771834163404d88ca0132188c01f002e16ec18882eb08810fc61bd83f08bc3096400245538a5e1c0c2f0438b8112126a12cc19904b10dfe0af815700a90cb60ec8284853715dc2bd88390536086c09b42d18716157a166c315082909ce1b283af0e5902d618f80b50689016e13086d5065a016a127c2730db9071e0d78004813b03cc1258233013a1b220cac2610da903ce13a86dc80b7098436a805b04c60c5c1e886cb0f5a0b34377867504fe09d41c986d10dba151c470824f0e9e1b14318814d01e60cac043869280b7098436a823704c60f441bf86c50d7a1b0c35f80f30e3e196439b852f00b61b84365845d0d5e065401887bf04660714379822b08f1016e36587ad0cea09fc16886d1046a151c1da826b04d2001407d80f701f207340038553038e016a1bfc8e105a1016e3a7805b07f1075e05d81d681830dfc06045b1862e0b142d84503890210ea245c46f039d0fb6162841b055a1a6434d86a30f8e1c643b3842b023a19842aa84490c360164167812f040e122c28183ec8e870c6c38447418966128c3a046918b1e157a2d4c46f055a10bc34884370d2e14a420f800b00fe0ca42d4838d073a18a217bc70d0ece0ca419783190636021c17b874182f61c22394c70d0ece1ca20dbc197000600c42cf82310382089c0db4735858a1aac35887c7097a1e8c330886d04b602b445e4727875e157a317c7bb0a3d02fe05f80e882bb057402a420d875618ba00ac477032e10fc00a801f0b3e1c5c0788135041a1f02391c3b30abd0abe0c082af08651c6e07c80fb0e1115ae1648452806f00dc2b54717832e11dc3e847158cf613921f9c3a307660b7a060c0c107e5183e307862480530b14182842b092221b41a3834900520c7c1e987168e03163436a46ff86d214d237ec261047a1b620cec481033906b62a081ac8df7137c10f850e83eb0e440fa852e8df3206429a46e9861a0eb420840678826019c20846e586ba14d236bc365075e0ce2366c3af0ac5183622f877082c711b40b1449388ce124a101c547040504ae2a3812a8bf7183415c44478b02111a2cbc48110790fde1fb859686d70fdc1b543c187ee0f022ccc3f70b310c4e1fb831286230fdc18843f387ee0fca1f8c3f707e1105e20b86e4882b1054372441388261b92208c4110dc9106620c86e482bf057c372415582aa1b920abc1570dc90f7e1ef86e487470e8c372440f881e1b921d0c3a10dc9102620486e486af0d5c372435f86be1b92205c40b0dc9101e20386e4880b101437243e787ce1b921f1c3e30dc90f861f086e487cb0f94372430d861a) (ReplayFast.packedGroup 6 0x151c13286cb0d1e09fa062c58f076e0dda02ec37f06be22c2007c28d06aa00e406282ad0a8e079c0078693023e0174013c39d05ad003e1568087001e040c013839d002d0316156854703ba12cc08f8017010e009c00740b7855a106c2a380b70502186c0bd81dd09660d5430187a30786044c3a14067896e0b6c281401784d209ac0e48016809f013c03383b30b21019e09882df009e0e8c2c8404f809e163c45483e10746104c033829a809f140402783e10cfa013c2018590809f163c027840b0aee144c2c8404f8b1e15ec2c781310a9a1404104805107e610540af80ef009e1b84133820104de0a0a027c6cb00fa1bb4027829904c61b62027c3230b1e1aec09883f3009e1404385855f0cfa0a2c16580c507010a2e03e836e84df1b34137880285071c2c37086cd04620cb2104c58f02620fcc14d8414832f195c12882188263163c27681310aed055613186ec826312dc2768130827f1bb407981030dcd04c62c884b70b1e0f9c202862e808f161c02340198daa0064377412f832a1b62053c0a70d9d04b620a82eb06c1049e0aa85a8816b02d437840c18836115a05ac2ad08de05fc29786990d361cec3868767010202dc145875f0866128c259808b083a149420f819706e61c4c01b867f0e29011e03e86eb058e011c225813f0da9011e2fb82c7025e04c437880c1058e08242a386dd027e1b542a1854508960c7418180470706149c31386e308be106c093817d03060f4441682b10e120efc31887c7016a04b2093c45f0836231c141865f0cce198c38c873b0cb21a1c44e87a10bba0c2c18083d510ba049c1fe430389ba05fc30a4209819a0c0c10486d48607106c18186bf061a0c5c1e1430d8896189c371430389ba15b4398844b06060c7436e828d04fd0c0e18186630d0e21d2181c45f0e490b1e0608131058e111437742c78dde1bc409888930d6212941b48131073603020bac7a70d9d04c618188690dcd0306370807d0dd604c437883670dde10f443d8175027a1b8c2f780c1078905d62e6871c826304c41b386e082630ae437086f10a7621a437384a511261aac35886b30e321cec3318429027e1b5421e84dd0836117c3228601058e038c09881748137026c36742c389061632097c5cd0dfd04263308435021204ba075c37f01e203ac0198676830f117c0c340ff81fe1b3a103c2a70d4210a4351842b0586081a097c12f07b50bd610d837e85cf0d5c1d842d9866e1e0c16082d9061a1ba41fa841883530b9c32681a880fb01f44438485060614da133c3570e4d00060448083010e01fc13380010bfd031e2b182f5018e0e8c16f432b863601fc19543b586ea0b8a179c23105e502f605e86d083b31834368405383b2014a001c1d9000503fe07f86d087631ab436843a58bd61b420ebc1d70da1066e0cd86d0833b06743684047808e1b421c6c6130da10a3e14786d081cb03943684107820e1b4201fc03f0da10e160ec847886fb165c368437786fa1b420c9c1930da104ee09d86d080c70764031418f831e1b42006c00d0da107560ec81d483d307a43684225844a1b420f6c1ed0da10dd625f86d086c307642684045808a1b42117c1d9045d074e0ec81d283ef07dc368428983b20a221adc4b90da10d5e26486d0862b1334368427984f21b420c8c1910da106260c486d0845308a4368422b84561b4213bc2770da109f613e86d0853b11bc156829c861f0c5420b42e987f615aa07cc21b09f501c607c807b063e01c43238346859f121c0df41ef83de1b4213fc0130db1088e429852284031bbc33e872682cb028411140bd84fe1ab42b183a30179053613f86d0825711ac2a9406f898a1b42036c5110402141a01bc0370a5d019602d828d0a820e940e786ab0d6a11a423880490e7619641da826904d604ac032856d040607340b284e503e619ec33c8681061e17542d581d1029a01b403782e885270b4c44c82ce841304fc36540c988420322096c3d10e761c6426e841b0f6e139c322820901c604b42a386290b660a4a1aac28d0f510cfe2e9885e850b0b14199889d079a0a12198c4a50791050e32c81430f1d0c7624c84a9062322b436842f789ba05d202fc2c508be106c156805f0b610ad630782b4855f1f1c18e81d106ee1f32142c2c50f9a0d2418e80b10b7d0a0623782ae83c30784200427386ee0dd41fc4209879e21420f0c37307fd076e1c28328832f0ca418d85de81c70824071415d81ce00b42d085e882ab12cc251846f055a0bda08fc54704d60ed438d411386320e341944103855a0cbc31d86370b6e1c4405b861b030205ec25981e10e36044a07fc3b70cd503be0aa815c817303bc19180ff01de156c05c40ff8abe000c130827f0da903be2ae80ef032a028408140ef867a0aec35c8194817302e42208261032e1b52034c069062502e62af83350662098440686d48007000c07786e701fe1b5413080ff01720a1207fc559046e08d42f040ef8ab6000c36786d101de1b5407980ff023e12a423582310db20cf4153852f0d321a6c35080490e761d9c21484370d2e10bc0bd81810a4a106c139828d02561ea4101826b03b603ec184851084e7160c18285110a0e087c0ed84e904da133c33d411f8dd619c42c7811f02c308c436c411f80b61b8c2c9810384c61b2a07fc00301de092436a40ef848620fc14240b98472)) (q (ReplayFast.packedGroup 6 0x1794073866d0ce61c6421584910d061fc44368649101610b41b680d50a921364190802903f6142a0a1c5cd0df1025e2f3803f0dc2158c1da8560809f0a2c027405f8416094422d80c5059100fe0a186e705e61b5415c805f007e011c313844508961bba01fc03f05e622ea02fc03f02861b9c17986d505721b8c12f86cb00be025c377405f85e61b5401f81430dce097c365805f057100fe0a186e705e61b5415c86d9007e1b2c13f80970dde017e22580470bee0c1402f4097888a011a01fc1430dce0bcc36a82b9010a00fc37182c90c7e18d201fc2f30daa02140a186e7057200fc0b1844b0bee14d426e809706ba0c1413d884309320a7c2b04163810a1bbc29d8162807f050c37382f30daa0ae403e82d9088a1bbc22585350bee07ac0ee834b0476087c12e823d0432215c0d88005042a18740f8803e843f0bcc36a81430dce0ae416c84450dde112c2fb81eb04760774100805503e2095411e813b000907ae19182f30daa112c15c807d0452094407c82010c3a0b6c16e855f0ac20a840f8829e837308241284145832200120a1c2f30daa050c16186ee8287050c0dc82eb090614c20a1c1b9028a0bcc36a81430d960214175821f09060ae435586b10e321e8c29b835d08aa0a9437141b98d8e051617986d502861b2c04282eb043e120c15c82ed0dde0e44233830503d60d0c30c86530d0a00d40a287e307f2052406d82d510da0a9c1ee84430c96126403681b885db120c17987008287120c17986d50b1a011c3ee86e3062e0bac10f848305721bbc1c882c50286126422182a70b8616520a1c1430ddd0bae4768179043e120c17986d50572163437784ad02861b2c175873f118614dc17f862a8287087c15c80470fba0e44182881b0dc61ad40a1873485d7120c17986d50b1a1bbc04287530db60e442ed421f89060bcc36a858d0dde17ec19182b905d61b2c02388690fba0e4418287050dc6114c18b84d7043e11d42e482a70b3e0ca410e88470c6d087e377839102f223b42fa881b0d661ad421486590a1a1e3c1fc821f04420f4c0a842eb8c46028a07cc25101f208a2027c04f05bd0b6636d86e4858f08c40514097857212a430d865f0cc61c64343863910ea18aa047c097011e0012158c09904fa1a7a152c2c5060d0416082832c8513041414442a1820a0f02055c1050155048e09186ce84fb09f4367429f8eba1b3a14dc3b70d9d054e0a986ce808b01143674097812e1b3a052c0a50d9d046608c86ce82b30564367429987761b3a047c08f0d9d026604c86ce85170ef436742838ad2166213bc56907ed09be2b484fe84cf15f437842518aee1bc2114c57b0de108662bc86f0841b0f9c378420b89ea1bc2104c4f70de1080614f86f083d30a8437841e787d21bc20eec3ef0de1076e27c86f083b313b437841cb89e21bc20e3c2990de106de2c086f080e302bc03840038646000a0cdc46d0661060618c81da807712a401d4165890206da01fc229007d041e115810682bf0bcc376415d873e0a720aac1310ddd028e36c80a302a904e636a826104fd04ce25d849682630004375412787c21bc2092c3b90749015e02b8378824309dc367410d845611ec0ec41038b121bc2080c7f30aa103161f286f081870a1c2df8713039a18b2034c0690a3502d60a6819b0d7101ae09286ce809f0eac367400f87521b3a000c00f00fa1bb4000812e801f013c378858f001e0e8c344806b0dce030c00086d50dc21b8c05a8357018a159c36782790592022436e82ad0a8e1a3c22b40b5809e163c03e800f07461a2403586e70dda000436a86e10a0202d2035c06b00fa1bb40008365005e1b2a035c001009e01f4376858f001e0e8c344850100d61b9c36a86e1016a0d5c2af40c3801e0f7c08086cb01860d7c1a84101800201f423f40678e1a1f62000c00100fa1bb4025c26302c100062c7800f07461a2402786cb00020d940b282d880031b2c007858f0746157c24c820d0d9e17e417380670d121b9c370804b0dc6040c0bc817b046e15c4000847b038a06fc01881c68003106c32b82190ffa0944000404b87be0d7c0258381082604cc08041038b1e003c1d1856301e6157c24c820d0d9e0b9c1b886e30ae20c5c15684370cd2199c28287210ec20484194808700fe04340f280d38396073438440678b1e003c1d180670abe146420a83e30f75019e2c7800f0746019c3dd8139082214642af4067801e0e8c20487bb02660e02007c58f11521c9c00783f30d21003e2c7800f0ac211ec03340838e1a1d9c093406780ce013c03e858f001e1b8427586950dda140428e820b03d2020c13a80d303a5019e007858f0d12130423983b3075e10ea007c00f0b1e1a241f983af00cd03be20d84610eee10bc05bc1810e81020e37380b50da9003e2c7800f05be131c1f9855e801f013c378807d0dda11a42c78489096e1c9c37386e1055a03bc36a82e70abe15841c180f30cea04fc03c8083010e01fc36581030dc609fc02e8799016e089c277865f0cd2199c331851f0092141417d87a9023e00e400781dd05ad040e2a382ad08360c5c152882d065205ec25987410c621c6c1eb82ec81df013c378807d0dda0ab420d858f0a0202d406286cf011203bc2b38383065e18c431b8719081a1c44304858b008205f4066826102ba0b1413f40ef81120ab413c82610dba) (ReplayFast.packedGroup 6 0xf2c1a280ad047a08ec0748031000901d60b186e700e61bbc00086eb00be12a42c186e10db2098436a87ad04ea01d4371819700ee055c106825104160fcc096855e80ef1eb403b80c503b60dfc02a8033049203a2062c2190bfa085c15140758002160c062835f02d2036c11483b3043604dc385830e80e71b84039810300ea1baa039c6e700be12c437080730026058c1a086e7059211bc03a82ad0dd6030434540738dc2017c0b186e708de03441cf857f0a4e01ca068c6e100ea1bac36c86e700be12c406886e30592065c23d81cb08a503460b181750dce11bc02f84b10a9a03141af80d1082502f634d870d0ece16a202fc163029e1bbc2c180bd0daa1dd4020805f0dc21c9c04983650445017e0a786ef0b0602f436a81630eea010409286e70b06058c0118363047a017c1f9817304a208a40ed81e900aa00cc09d80e5000905ce2c181270a46157a0a7c173029e03540c3c231012d03561b280a1046e08c44608339019603c406a80c500ba103c0dc414f82c61b5402086d502e6058c1b28775012603ac11281b1029e1e5a0b9c6e70dc205cc1cf829d02c506161cf881502c501861b1806082e705cc0c1c18b02ef09f436f41738dc2058c00686d482db072c1c640d5875a0352039c4b1055a06d403941698b06031406d841305ea08a206fc20901bd058e01486ec80170ab423786a7086e10bc34b800b083e10742ce85e30309056e1068414829f008419d414d834a05b20a4c1b70bf104f60db82e6824b04e4020412387b20f5c19285ab095e0b94107411185761e5a080c099049502c617e80b081fb076424b40a5846a08cc0e981d504260862007c045014a064411581f703de17041ad827105be003c09140f983960862073c279024a0c44422837505bd037619a80dc81bf080410c40db818a094206ac3a105bd03461c188150ddd033e05088b6816312cc1cb803d05560a5a057c3a705a21f22054c0290a29027e01486f480eb1b9c01486ed08de1dbc15680290dda129423787670e3e10bc29287ea80e300a4376814d005d01860e5869c8057026c2c94029805600a40d34043824e03e201fc1c7043100ae01586e7005221a2015c02b005214d2015c2f300560ae403886ef094a106c22f8029007e1b84332807500861b6c18280610a821b7411f8005014a027c19386ca80c30bcc36a80710dde0ae420d84a5007e1b84014845f0cca01e40c3817d030601d40b9802b0db20b2c2a8810110e61cac358821d09b2198c45d822d013e1b8c002835302ee037a021c07d04ee011c461402b857201c437784a50836117c17986d5005200fc37085350f2e08e43c186dd0706150438386650e721aac35b86b300f2029404f817f0e3216dc21486cb0222124c054889d05ee1b6a014c03f0dc20d9c3658359059200a431a80a280530ae401f86e110320c1403886ef06b21b8c23382c50056056c014402b857200fc3708819060a0d9c36583590dc60354015886c8053010c15c803f0dc220641ac86e306ce1b2c03886ef058a02bc073824d027a119c18280290c2e12f402487c70e3213f432a83470692202c19984d70482149c18f83cb0422058c2ec86070dba03f414a826a8053010c15c803f0dc220641ac86e306ce1b2c03886ef058a02bc23383050c9216ac0678611092200a414983490846129403040af81620522021c03f0dc20d6437182c50572206418283670d9602bc436804301aa0522057c03f0dc2206415c807102d21bba021c03f0dc20d6437182c50572119c40c830500e21bbc1b386cb0c9221b406a80db019e19640f9402b81a200fc37083590dc6039c12682c50572119c40c830500e21bbc30b84bd0f8e1c64343880b066600ac26b84490a0e113c21184ab008500ae15c803f0dc2206418283670d9601c437784bd0caa090423383590dc60b1430b871906661f1c405804901a202bc05880e7049a04f40b485bf0c5200ac0a785a30b66067c07e82950796058c36e854104d505a630c871f1105058e0e3826681a300fc37083590dc60b1415c846710320c1403886ef09be058c2e880d082c7137c30b84bd0e321a1c22781fd0a1d0346373803f0dc20d6437182c50572119c40c830500e21bbc1b386cb0fe221b4153800901a2058c341868d0f8e1c6432c880b066607cc15a41638df601b424c828e82b7137c26986170d061fc437d806d054e1264252828f0dcd05260a483d3067d033e2d58611007e1b8440c83590dc60ae41628467060a01c437783670d9619cc35a868d0cce0ccc067888305260f343b140e7807e1b841b38096819f119c20d84a5033615cc1c382ab050a0f342df87c70292194442f4071807e1b8415c80e702b601c406783590985033e0ad8869019d01c60ad82f30daa00fc370881910d201c4373415b85e60af436a414389ae0f2c12840e78bce14cc23e8483019f1b9c067807101b308c436a40cf807e1b840b4809781461b2a038c03f0dc205a4365824308360ae422f80a3028600d42f3874d0dc60b1403887c70e32155422481a309ae094410c83cb040207a41a48055019e07c409d879680e301c401f86e102d21b2c15c8243028600d42f3874d0dc60c142f9861710da03641234071807e1b840b486cb0572090c0a180350bce1d3437182c5060a097c20d845f02fe060c0be8097053e09e436e807102b6))) (q (q (ReplayFast.packedGroup 6 0x1b9a005c6e10016003c013c03300431bbc05a86d48017058c37586e700ea20a434d870d0016003c37386ef0d9601c41ab80bb010a02ca005c6e710521a6c38687db055a1bac007800b09321bbc13f80bb053e227c3f0400b8dce11bc005800f801e00840b1400f82c61b9c00785010de600ec25480270dde061c3d6867500a61b841d781bc80a702f4297403b804e00ec025c7ad030d00ee00780030a02058c37983050dce12a441486a10852141c26d806d012a1a8c32c86990e76012437780270cea03cc0588389052217b42e540278daa058c0208075004e1b9c007816302fe04ac37786e10db200ae04986d6804f1b9c007800302c605fc28086f3095220a418284310d321a6c35186a10e761d9c32c8429007618f404a806d0556099418285ed10be196c0a883890b7d005e2a3860304d207340e4826b01ee03ec35f8687061214441108027002d003e375807d0dda00840aa85570056003c3738023000500b629d848a801f003c0b0802d04c6155a016c003001e00ac2ab86e70dde1b2c3d680f310521a6435080490e7602c401681610b0a0d5424683cf0406175a016c6e7000620a435080b10d361d9c34c873b0092106c140802d0db200be37b827e805b0a341aa802d091900ae01580210aad00ae00785570096003c377802b0d95003e2ab802102aa003c36a402d891e047a011c53b0732122a007c55704ca1bac365800302721dd437b800e8043000c2d286e6801f11ec13086d904fe0d041648640800f079c114400380be1b9c00780070046014c0b180c5060a058c254846f103e00b434d86a30d421bbc38687670cb210a42d480950a0e01b437084d700421b5405087ad000600bc1288147079616ac1fc8681070621f40e1402182c6098436c827f06c60082029c30502c61b9c254850108de00a420d8487103a16ec3b286a50d361a8c350817902f616dc3b38659085202c421780950a0e144403684d9043a077c02986cb029607841b685bf00f603d408740538daa00a416781c500622312011c023007b02a4019c1870da9008e375805f02c61b9c2378007001e00b437781b7004603e423d81cb04a205043dd80730a3a1b04189867d00660dec2f886d90e1609840a486d480471bac3738007001e06dc01186e101a200f402984990abe0b8c0ec8057814a125a029c0a102c611bc3b881b7083610bc153833d014a0b8c2ae80fc807b058c36a883f0209008e0b18007001e017c37380530f5a00f4011827e807b03cc37381630726020c30c866d055a106c2378029007a12cc251813f010e01fc02b80b701de1c240a6865e80af0c64089854b078d00f615683930836186c416865f0cd2199c331852706320c6c02485050e421f5c043803d01a609b41348061021603dc071817b03c6015c061403d807a0bf416b406183ca042c136405382c6008c09c402d8962173a003c02d0daa001c0c3402d82c60104003c077000e00ae33a87ac800f1b9c0b18077001e1b5403082990136001c37588070d361d9c43e803a800f058c03b8061053200ac37186d5001e0c8c04d86e702fe033428081b70abe19f42638053054e0b04164800708de098405786d90cbe199c06084570f8e10ac17c82c502de00b4046852b0b710186373800f0daa05fc0b186e100c204ac37540618dc21b9c00786d502fe058c296805f04c21b6413f834105920dac2e38060818b1b2c020804b0da901de0b186e7001e01dc119882b070901de0b186ef0dce003c25886d502fe15c42d64021868217f2005c70d055a06043b38729071e002a007c00f00be1b9c0b180210dd604f436a80410dd60d5c33880770db209fc1a080db018a1b8206dc163004605b203bc6eb027a01d436a402182c6008406d80770db1036e13181628043036c007805f0dce1b2c078802102361b64373841b02c6201c351842b0d321c642808029060a0abc3f882c5084a21b41558487034600940d581c1047a059c0a2411b82c602d40ca402182c6201c350842906821b2c05a86d50dc211ac13086d901260d8c18285fd09ae082c28782e3043a1e5c010833c81e31b2c00780b50272058a06dc0db01cb039416386d481cb09940b140db80be058c373846b001e1b2c297869b0e1a1d9c05a86d500ea0206040827e811708ec047405582b2054c02a408188d60ab43ec80810fc2022c122811a805f0c1442f81430a0d003e02f86e7001e0b1c0b1802f001d027e0fb80450d71003e37781630d96003c158823307321b742a0848a801f1bbc0b186d5001e0e643ba857102c6073c2a08832801f027c37586d501b61b843778163001e1b742a08775024a15c41a081630a5e073c34c86a50d360e5439787670e3e06a4451859b059203040e8858b0eaa0c7c0be808d048d003e3758121001e1e3204fc6ef094a058c23586d50eea027c34d871f0e0e20ca06dc6ef02c603561c8829c81a31584422867c818b157c17181d9043209440f483f080e7072c0c6405f80e6017c365816300ef099406c4073812e017e02f836500e6024c075820111820ce40788407081e08a203ac26102c501ce36c816304c21b5406a805f8dce01cc37780010dd6017c3708075002601dc06c817f071501de00986e1055a00043758583053605d446e86d502fe0bbc24d865f00f21f1c03b822903d2080402a803304ae03a203bc013062e) (ReplayFast.packedGroup 6 0x1e5a001c0e5007a002400380030142090c01482b30d7201bc2ae80b0801300f400380030f5a08c40454007805200ac377400380521bb4000800308ca1b5440f86990d461f1c38c842b04c204bc00380370f2d001e01e8001060a00a401586ef06461b6413f8093058a21b43f8880b06660a9c004808d0f9201841704003807a000400386eb005200ac36a86ef012a02ec01184690006011c01a83b900d2004c26b860a800f1bac014802b0daa1bbc05d8033000d00ae015815f0002010c015803f08ca08cc0d686dc808700fc015803d04660ac42d786dc807f00ac01dc001007a1bac11b80850d5d00ae00086ed0daa11a4297869b0e3e00aa01cc6dd047204ba015c2610db208e436e87070932020c3cb40038dd600a4376867101a2011404582e30006076406f8061007e02cc0b881d2800f00ac01486ed027a00d40018006806700042808023005601b403580a5045600cc054851d0626014413740358a02022c36a80bb01a100be1b280a6803b000416e80428037000418284650682016437083930a5e1a6434d86a30d421cdc38686590852032419587ef07f2100437d8129055216ac14380870c9e1c4c1ee8423063209cc0e840158e32000416284670cde13f2007c01d01550036468800180520002005c2a700c100060078000800f08f4051802e80031bb4003800b025e000400d8035008200342c1805b04660b7c1d1812704521c2c09b82cc801b002c097818b00e20a9c00d84990136003400386e102621b6401c867501e60a342388014807304bc3d68096802f00d439140158a5e1a6439b80490072005a005c12f00161b64006801b00f6098c3658081046e1eb40d78005046601d403e400b825e006c0c5807b00760bc4003800d012e026404081010366019c02e82e900f9001e3768055025e025c119800b001a026c03d80530316006c02d8063046e00d402081af000a0b7c00a807d00e60dac11785590e16001a02ac12f0016016c04b807b0316006c0068081046e06bc0028015006201f41b5805500e608cc03ac28903d9015601d82f10132015412580e907f60d34229405b83b601da005c00b025e01ec029818b003600ec3758471015e207a005c00d0dc21bbc04b83910db2016c03d81390316006c3d6806700fa08cc0f6800b0db9006e0c58074801b006c21e800f01c2003203bc1b300ed006e014800f0035022e04586d88047008c37540af860a02ba00dc01b0019000e0888002816b03fc00140b38266000a058c6d3000502be1038002815312d40014065818e000a005c00b00c9029e4068002814b23b400140a3831e000a04fc3150005026e0c98002812b06ec001408d80160ad2045c0b90005005600a8002810b0594001408384b2000a040c717000501fe0ce800280fb167c001407b88ee000a03bc633000501d6102800280e7035c001407182d6000a037c1a1000501b6083800280d70df400140678b8a000a030c8590005017e310800280b31db400140538f22000a023c00b0f3501163448002808312ec001403b887e000a01bc199000500d6265800280670adc001402f8882000a016c443000500ae03780028047120400140218982000a007c6230005003636a800308ee1efc35c400b884e000e0b1800b0dc2031400680030042093401780c5004208c436a824d001a000c296802b0046003c36e827f0a8e0d8c1a083d10592094c29780370d321a8c35084d70e761964214869d03fe1baa011c0030056003437380230ddd00863ba8020801f0034007803300050086062800d00061b5436c805b0dc619741c18003001e1b9c01680208067075c14180e68057058c00586e1001a003c001852d005600cc14f82990ac60a0c05d80d8806700d4001802b049a0034019802f008100ce01980030dde00ac1268363007609fc1a082530e7900ee020803580161b8400786d50316029c13e824a80671bbc37384a50066090c3758003001a00ac01a80410dee04e201ac00f04560d8c23d8041021a06fc11e8189000900ce37786e7094a126400786d50eb609f40c5809e8057028c3658775001e0ac436a400b801a0c8c015800b001a000c019803b046200d201dc0a3006700ac007803b006609340b186e7001a11ac297869b0ece1c3404086ca806700ac00780330077008436540338eea058a015c0030a760c8c00686e702c61aa4019400d82c600ac370800f008e1b5400680470daa00ec00786ef05360a7c020877502ea022c03580450f2d011e01d800f030500ee01586e10dce00ec0ae81548077031401586e10dce003c235803b0486008425281848077031401586e10dce1b5409c8089100e019c34d402b807600f4373802b000614ec02387c50dd900ae02386ed001e00843ba802b0ddd00ee029803b06ca0ae4376800f0dd608ac02c847b025e062c06781c480b31b9c15c80030dda11bc02986d900760d940aa853b08360b2c02c86e310520b1434c869b0e321d9c2aa8449034a138c02f84a70da9017e2c5822d03a1016615c86ed00760d941a081390cba219c067834f080e1382029c03b05721bb437581550dce004c1a082c901820d9404980eb03f206c4029847b09e61162029c0030dce20a4351842b0d361c7c3b386990e3211bc1b2853b058a190c22484e302461d1c02c403b812e0ae4376804101b100ce005816301aa)) (q (ReplayFast.packedGroup 4 0xc401e400f88ca0002005c39f000d002636a8009001e002c0088125025e004c00c858300ca08e40824019809a0002009c0010a020a6c0268583002e157c00e804105bd00460018001000e00f436a800908ca14b440e86990d361a8c3e3870d0856049409783410fce0dac16283050cc20b4c05680250476023c076400b8002000c01e8007001e1b54004809f014a002c05a8089024a04bc02682c50b06005c2af838307e6096c03080df0c620afc06e837f0f8e00c4437400b8002001c052800f013e1b54004881d0d361c3409287e7053e15941c1804f00161f82007c001000e002437786d5001e0044092881d0d321a6c3e3871f058a047424e81088023000400486d5024a0134097400f8dde000400380090722207434d871f0ef600e2004c009047a04ba004c0030dd6002400880210daa025405d8561023202ac007801f004600b2008c0070006000401e812f00261bbc00c80090dd6008c11d808f000a0e7c007801f002201f42348115005a06c43dd81030a320dfc0ad4013800e0004377800900f211a40fa4009825e1bac004803d004608ec002803100fa089c3dd837f017d002601e8003025e1bac2968023002608ec1a08005006201f43dd836b0269001e370800380521bb4003803d0142000c0174007807a000c1b2812f00be) (ReplayFast.packedGroup 3 0x58c00482310012001400580030002160c00b86d90012014c375800f000e007416f804100ae082426b80210dc614bc00a8698800300240c5800b00321b6402986eb051a151c00040038012000c002c235003d000e004852d0016014c37586d903160064007852f0d321cec006804b0cea08dc0038235000a004400d80030025002e00386ef004600940058822804b001c004804b0b5e093a011c03b0011001e01186eb001e00240c581770466090c01380070db9008e03f80088037006c01e40078efa001a010c05d0079007e048803c8033039404e400380060daa009c0cb0079000608b80008023)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483665 : (runProg 6 (evenMask 217) (s2483665,get4 s2483665 0) p2483665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  intro h28 h30 h32 h44 h58 h59 h64 h84 h89 h92 h96 h100 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u25 := (R u89 Z1235 89)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3909 u32 32) u96 96)
  have u67 := (R (R Z3910 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u36 := (R (R (R Z4067 u32 32) u96 96) u100 100)
  have u39 := (R (R Z4068 u32 32) u96 96)
  have u103 := (R (R Z4069 u32 32) u96 96)
  have good : Claims4 f s2483665 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u7 Z1139 7),(R (R Z2461 u44 44) u64 64),Z3589⟩,⟨Z450,Z1545,(R u84 Z2686 84),Z3825⟩,⟨(R Z646 u69 69),Z2025,Z2859,(R Z646 u69 69)⟩,⟨Z883,(R (R Z2325 u105 105) u125 125),Z3292,Z883⟩⟩,⟨⟨(R u65 Z71 65),Z1198,(R u57 Z2499 57),Z3661⟩,⟨Z482,Z1598,Z2758,Z3862⟩,⟨Z701,(R Z2086 u33 33),Z2910,Z701⟩,⟨Z910,Z2356,Z3321,Z910⟩⟩,⟨⟨Z287,(R u121 (R u89 Z1280 89) 121),(R (R Z2592 u113 113) u122 122),Z3719⟩,⟨Z526,(R (R Z1761 u97 97) u100 100),Z2790,Z3884⟩,⟨(R u71 Z751 71),Z2170,(R u57 Z3112 57),(R u71 Z751 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z2377,Z3385,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u71 Z365 71),(R u28 Z1398 28),Z2649,Z3776⟩,⟨Z577,Z1905,Z2815,(R (R Z4070 u32 32) u96 96)⟩,⟨(R Z807 u96 96),Z2259,(R (R Z3206 u122 122) u125 125),(R Z807 u96 96)⟩,⟨Z1095,Z2411,Z3477,Z1095⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1149 7),Z2468,Z3612⟩,⟨Z459,(R Z1550 u96 96),Z2700,Z3829⟩,⟨Z656,(R u36 Z2030 36),(R Z2881 u64 64),Z656⟩,⟨(R u84 Z891 84),Z2333,Z3298,(R u84 Z891 84)⟩⟩,⟨⟨(R u36 Z156 36),(R u84 Z1220 84),Z2548,Z3670⟩,⟨Z486,(R u36 Z1723 36),Z2766,Z3868⟩,⟨(R u7 Z714 7),(R (R Z2138 u44 44) u58 58),(R u57 Z2926 57),(R u7 Z714 7)⟩,⟨(R (R Z938 u3 3) u20 20),Z2362,Z3327,(R (R Z938 u3 3) u20 20)⟩⟩,⟨⟨(R Z295 u69 69),(R u89 Z1320 89),(R Z2615 u59 59),Z3733⟩,⟨(R Z540 u67 67),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2794,Z3944⟩,⟨Z765,(R (R Z2195 u44 44) u59 59),(R u57 Z3123 57),Z765⟩,⟨Z1025,Z2381,Z3410,Z1025⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1469 u25 25) u30 30),(R u36 Z2655 36),Z3783⟩,⟨(R Z593 u92 92),Z1931,(R Z2832 u39 39),(R (R Z4074 u32 32) u96 96)⟩,⟨(R u1 Z814 1),Z2268,Z3211,(R u1 Z814 1)⟩,⟨Z1104,Z2420,Z3505,Z1104⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1167 71),Z2482,Z3641⟩,⟨Z469,Z1569,Z2722,Z3835⟩,⟨(R Z675 u30 30),(R (R Z2058 u100 100) u103 103),(R Z2885 u64 64),(R Z675 u30 30)⟩,⟨(R u84 Z902 84),Z2341,Z3307,(R u84 Z902 84)⟩⟩,⟨⟨(R u84 Z181 84),(R u121 (R u89 Z1265 89) 121),(R Z2563 u58 58),Z3707⟩,⟨Z500,Z1729,Z2771,Z3876⟩,⟨(R u7 Z725 7),Z2154,Z3095,(R u7 Z725 7)⟩,⟨(R u84 Z948 84),Z2368,Z3335,(R u84 Z948 84)⟩⟩,⟨⟨(R u71 Z321 71),(R u28 Z1349 28),Z2630,Z3758⟩,⟨Z551,(R (R u36 Z1842 36) u44 44),Z2802,(R (R Z4002 u32 32) u96 96)⟩,⟨(R Z779 u32 32),(R (R Z2219 u105 105) u123 123),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z779 u32 32)⟩,⟨Z1058,Z2388,Z3427,Z1058⟩⟩,⟨⟨(R Z410 u25 25),(R u89 Z1490 89),(R u36 Z2664 36),Z3789⟩,⟨(R Z598 u92 92),(R u101 Z1937 101),Z2837,(R (R Z4078 u32 32) u96 96)⟩,⟨(R u65 Z843 65),Z2276,(R (R Z3236 u59 59) u64 64),(R u65 Z843 65)⟩,⟨Z1124,(R Z2430 u103 103),Z3545,Z1124⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u71 Z1174 71),Z2487,Z3653⟩,⟨Z478,Z1592,Z2753,Z3858⟩,⟨Z697,(R u57 Z2070 57),Z2901,Z697⟩,⟨(R u84 Z906 84),Z2345,(R Z3315 u96 96),(R u84 Z906 84)⟩⟩,⟨⟨Z261,(R u121 (R u89 Z1274 89) 121),Z2579,Z3713⟩,⟨(R Z515 u3 3),Z1757,Z2783,Z3880⟩,⟨(R u71 Z740 71),(R (R Z2166 u105 105) u122 122),(R (R Z3104 u92 92) u122 122),(R u71 Z740 71)⟩,⟨(R u84 Z1002 84),Z2372,Z3352,(R u84 Z1002 84)⟩⟩,⟨⟨(R u7 Z341 7),(R u89 Z1381 89),(R Z2645 u123 123),Z3762⟩,⟨(R u28 Z560 28),(R u101 Z1891 101),Z2807,(R (R Z4035 u32 32) u96 96)⟩,⟨Z795,Z2252,Z3199,Z795⟩,⟨Z1076,Z2401,Z3446,Z1076⟩⟩,⟨⟨Z440,Z1535,Z2678,Z3820⟩,⟨Z605,(R u101 Z1941 101),Z2850,Z605⟩,⟨Z864,Z2299,(R (R Z3259 u123 123) u125 125),Z864⟩,⟨Z1129,(R (R Z2456 u44 44) u64 64),Z3569,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1145 7),Z2462,Z3593⟩,⟨Z453,Z1546,(R u84 Z2688 84),Z3826⟩,⟨(R Z651 u69 69),Z2026,Z2862,(R Z651 u69 69)⟩,⟨Z884,Z2329,Z3293,Z884⟩⟩,⟨⟨Z87,(R (R Z1203 u20 20) u32 32),(R u57 Z2503 57),Z3663⟩,⟨Z483,(R Z1600 u96 96),Z2760,Z3863⟩,⟨Z703,Z2117,Z2911,Z703⟩,⟨Z917,Z2358,Z3322,Z917⟩⟩,⟨⟨Z289,Z1288,(R Z2593 u122 122),Z3721⟩,⟨Z529,Z1765,Z2791,Z3885⟩,⟨Z758,(R (R Z2191 u44 44) u59 59),(R u57 Z3116 57),Z758⟩,⟨(R (R u84 Z1021 84) u92 92),Z2378,Z3386,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u71 Z366 71),(R u28 Z1404 28),(R u36 Z2650 36),Z3778⟩,⟨Z579,(R u37 Z1907 37),Z2817,(R (R Z4071 u32 32) u96 96)⟩,⟨(R Z808 u96 96),Z2261,(R (R Z3207 u122 122) u125 125),(R Z808 u96 96)⟩,⟨(R Z1100 u30 30),Z2412,Z3488,(R Z1100 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1158 71),Z2472,Z3613⟩,⟨Z460,Z1553,(R u37 Z2703 37),Z3830⟩,⟨Z657,Z2031,Z2882,Z657⟩,⟨(R u84 Z892 84),Z2335,Z3301,(R u84 Z892 84)⟩⟩,⟨⟨(R u36 Z159 36),(R u84 Z1221 84),Z2557,Z3674⟩,⟨Z491,(R u36 Z1724 36),Z2767,Z3873⟩,⟨(R u7 Z720 7),(R (R Z2140 u44 44) u58 58),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),(R u7 Z720 7)⟩,⟨(R (R Z940 u3 3) u20 20),Z2365,Z3328,(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1340 u92 92) u122 122),(R Z2616 u59 59),Z3754⟩,⟨(R Z545 u67 67),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2796,(R (R Z3945 u32 32) u96 96)⟩,⟨Z771,Z2203,(R u57 Z3124 57),Z771⟩,⟨Z1028,Z2382,Z3413,Z1028⟩⟩,⟨⟨Z386,(R (R Z1470 u25 25) u30 30),Z2658,Z3784⟩,⟨(R Z595 u92 92),(R u101 Z1934 101),Z2833,(R (R Z4075 u32 32) u96 96)⟩,⟨(R u1 Z817 1),(R Z2270 u100 100),(R (R Z3232 u59 59) u64 64),(R u1 Z817 1)⟩,⟨Z1116,Z2421,Z3506,Z1116⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1169 71),Z2484,Z3645⟩,⟨Z470,(R Z1574 u32 32),(R u101 Z2729 101),Z3837⟩,⟨(R Z677 u30 30),(R (R Z2059 u100 100) u103 103),Z2888,(R Z677 u30 30)⟩,⟨(R u84 Z903 84),Z2342,(R Z3312 u96 96),(R u84 Z903 84)⟩⟩,⟨⟨(R u84 Z184 84),(R u121 (R u89 Z1268 89) 121),(R Z2565 u58 58),Z3708⟩,⟨Z503,Z1730,Z2772,Z3877⟩,⟨(R u71 Z733 71),Z2156,(R (R (R Z3100 u92 92) u122 122) u123 123),(R u71 Z733 71)⟩,⟨(R u84 Z950 84),Z2369,Z3336,(R u84 Z950 84)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1367 u25 25) u59 59),(R (R Z2641 u113 113) u123 123),Z3759⟩,⟨(R u28 Z552 28),(R (R u36 Z1843 36) u44 44),Z2803,Z4017⟩,⟨Z785,(R (R Z2220 u105 105) u123 123),(R (R (R Z3181 u30 30) u58 58) u64 64),Z785⟩,⟨(R Z1070 u69 69),Z2389,Z3437,(R Z1070 u69 69)⟩⟩,⟨⟨(R u65 Z415 65),Z1532,Z2674,Z3791⟩,⟨Z599,(R u101 Z1938 101),Z2839,Z4154⟩,⟨(R u89 (R u65 Z845 65) 89),(R u37 Z2278 37),Z3246,(R u89 (R u65 Z845 65) 89)⟩,⟨Z1125,(R Z2432 u103 103),Z3563,Z1125⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u71 Z1175 71),(R u57 Z2490 57),Z3654⟩,⟨Z479,Z1594,Z2754,Z3859⟩,⟨Z698,(R u57 Z2074 57),Z2906,Z698⟩,⟨Z907,Z2346,Z3317,Z907⟩⟩,⟨⟨Z264,(R u121 (R u89 Z1276 89) 121),(R (R Z2588 u113 113) u122 122),Z3715⟩,⟨Z522,Z1758,Z2784,Z3881⟩,⟨(R u71 Z745 71),(R (R Z2167 u105 105) u122 122),(R u57 Z3106 57),(R u71 Z745 71)⟩,⟨(R u84 Z1003 84),Z2374,Z3357,(R u84 Z1003 84)⟩⟩,⟨⟨(R u7 Z343 7),Z1384,(R (R Z2646 u113 113) u123 123),Z3763⟩,⟨(R u28 Z563 28),(R u101 Z1892 101),Z2808,Z4047⟩,⟨Z797,Z2253,Z3200,Z797⟩,⟨Z1077,(R Z2406 u39 39),Z3449,Z1077⟩⟩,⟨⟨Z441,Z1536,(R u84 Z2680 84),Z3821⟩,⟨Z609,Z2011,(R Z2855 u103 103),Z609⟩,⟨Z871,(R u101 Z2304 101),(R (R Z3260 u123 123) u125 125),Z871⟩,⟨(R u7 Z1132 7),(R Z2457 u44 44),Z3570,(R u7 Z1132 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u7 Z1146 7),Z2463,Z3596⟩,⟨Z456,(R Z1547 u96 96),(R u84 Z2691 84),Z3827⟩,⟨Z652,(R u36 Z2028 36),Z2865,Z652⟩,⟨(R Z885 u20 20),Z2330,Z3295,(R Z885 u20 20)⟩⟩,⟨⟨Z141,(R u84 Z1209 84),(R Z2511 u33 33),Z3665⟩,⟨Z484,(R Z1603 u96 96),Z2764,Z3864⟩,⟨Z704,Z2126,(R u57 Z2923 57),Z704⟩,⟨Z932,Z2359,Z3324,Z932⟩⟩,⟨⟨Z290,(R u28 Z1302 28),Z2594,Z3722⟩,⟨Z535,(R u36 Z1773 36),Z2792,Z3886⟩,⟨Z759,(R (R Z2193 u44 44) u59 59),(R u57 Z3117 57),Z759⟩,⟨(R (R u84 Z1022 84) u92 92),Z2379,Z3388,(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u71 Z368 71),(R u28 Z1410 28),Z2652,Z3780⟩,⟨Z581,(R u37 Z1910 37),(R Z2829 u39 39),(R (R Z4072 u32 32) u96 96)⟩,⟨(R Z810 u96 96),Z2262,(R (R Z3209 u122 122) u125 125),(R Z810 u96 96)⟩,⟨(R Z1101 u30 30),Z2414,Z3500,(R Z1101 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1161 71),Z2475,Z3620⟩,⟨Z462,Z1566,(R u37 Z2712 37),Z3831⟩,⟨Z670,Z2051,(R Z2883 u64 64),Z670⟩,⟨(R u84 Z894 84),Z2336,Z3302,(R u84 Z894 84)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R u84 Z1227 84),Z2560,Z3675⟩,⟨Z493,(R u36 Z1726 36),Z2768,Z3874⟩,⟨(R u7 Z722 7),(R (R Z2141 u44 44) u58 58),Z3052,(R u7 Z722 7)⟩,⟨(R u84 Z945 84),Z2366,Z3331,(R u84 Z945 84)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1341,(R Z2618 u59 59),Z3756⟩,⟨Z546,(R u36 Z1819 36),Z2797,Z3957⟩,⟨Z773,Z2205,Z3158,Z773⟩,⟨Z1032,Z2383,Z3415,Z1032⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z1472 u25 25) u30 30),(R u36 Z2659 36),Z3786⟩,⟨(R Z596 u92 92),(R u101 Z1935 101),Z2834,(R (R Z4076 u32 32) u96 96)⟩,⟨(R Z833 u25 25),(R Z2271 u100 100),(R (R Z3233 u59 59) u64 64),(R Z833 u25 25)⟩,⟨Z1117,Z2424,Z3521,Z1117⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1171 71),Z2485,Z3651⟩,⟨Z473,(R Z1578 u32 32),(R u101 Z2742 101),Z3840⟩,⟨(R Z678 u30 30),(R (R Z2060 u100 100) u103 103),Z2889,(R Z678 u30 30)⟩,⟨(R u84 Z904 84),Z2343,(R Z3313 u96 96),(R u84 Z904 84)⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u121 (R u89 Z1270 89) 121),(R Z2566 u58 58),Z3710⟩,⟨Z509,(R Z1737 u33 33),Z2780,Z3878⟩,⟨(R u71 Z736 71),Z2161,(R (R (R Z3101 u92 92) u122 122) u123 123),(R u71 Z736 71)⟩,⟨(R u84 Z952 84),Z2370,Z3337,(R u84 Z952 84)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u89 Z1378 89),(R (R Z2642 u113 113) u123 123),Z3760⟩,⟨(R u28 Z554 28),(R (R u36 Z1844 36) u44 44),Z2804,(R (R Z4019 u32 32) u96 96)⟩,⟨Z788,(R (R Z2222 u105 105) u123 123),(R (R Z3183 u30 30) u58 58),Z788⟩,⟨(R Z1072 u69 69),Z2392,Z3443,(R Z1072 u69 69)⟩⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z1533,Z2675,Z3803⟩,⟨Z600,(R u101 Z1939 101),Z2843,Z600⟩,⟨(R u65 Z849 65),(R u37 Z2284 37),Z3247,(R u65 Z849 65)⟩,⟨Z1126,(R Z2434 u103 103),Z3566,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1182,(R u57 Z2493 57),Z3656⟩,⟨Z480,Z1595,Z2755,Z3860⟩,⟨Z699,(R u57 Z2076 57),Z2907,Z699⟩,⟨Z908,Z2347,Z3318,Z908⟩⟩,⟨⟨Z267,(R u121 (R u89 Z1277 89) 121),(R (R Z2589 u113 113) u122 122),Z3716⟩,⟨Z523,(R (R Z1759 u97 97) u100 100),Z2786,Z3882⟩,⟨(R u71 Z746 71),(R (R Z2168 u105 105) u122 122),(R u57 Z3110 57),(R u71 Z746 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2375,Z3382,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1392 u92 92) u123 123),Z2647,Z3769⟩,⟨(R Z568 u44 44),(R u101 Z1901 101),Z2811,(R (R Z4050 u32 32) u96 96)⟩,⟨Z799,Z2255,Z3204,Z799⟩,⟨Z1083,(R Z2408 u39 39),Z3458,Z1083⟩⟩,⟨⟨Z444,Z1543,(R u84 Z2682 84),Z3823⟩,⟨(R Z621 u5 5),(R u36 Z2022 36),(R Z2856 u103 103),(R Z621 u5 5)⟩,⟨Z873,(R u101 Z2311 101),(R (R Z3263 u123 123) u125 125),Z873⟩,⟨(R u7 Z1135 7),(R (R Z2458 u44 44) u64 64),Z3572,(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u7 Z1148 7),Z2465,Z3610⟩,⟨Z458,(R Z1549 u96 96),(R Z2694 u100 100),Z3828⟩,⟨Z653,(R u36 Z2029 36),(R Z2880 u64 64),Z653⟩,⟨(R Z887 u20 20),Z2332,Z3296,(R Z887 u20 20)⟩⟩,⟨⟨(R u36 Z154 36),(R u84 Z1215 84),Z2541,Z3666⟩,⟨Z485,Z1712,Z2765,Z3866⟩,⟨(R u7 Z713 7),Z2135,(R u57 Z2924 57),(R u7 Z713 7)⟩,⟨Z935,Z2361,Z3325,Z935⟩⟩,⟨⟨Z293,(R (R (R Z1313 u25 25) u30 30) u58 58),Z2601,Z3724⟩,⟨Z538,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2793,Z3943⟩,⟨Z762,(R (R Z2194 u44 44) u59 59),(R u57 Z3118 57),Z762⟩,⟨Z1023,Z2380,Z3390,Z1023⟩⟩,⟨⟨(R u71 Z369 71),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R u36 Z2653 36),Z3782⟩,⟨Z585,(R u37 Z1913 37),(R Z2830 u39 39),(R (R Z4073 u32 32) u96 96)⟩,⟨Z811,Z2265,(R Z3210 u122 122),Z811⟩,⟨(R Z1102 u30 30),Z2418,Z3501,(R Z1102 u30 30)⟩⟩⟩,⟨⟨⟨Z61,(R u71 Z1163 71),Z2477,Z3635⟩,⟨Z467,Z1568,(R u37 Z2716 37),Z3833⟩,⟨(R Z673 u30 30),Z2057,(R Z2884 u64 64),(R Z673 u30 30)⟩,⟨Z897,Z2340,Z3304,Z897⟩⟩,⟨⟨(R u84 Z179 84),(R Z1232 u96 96),(R Z2562 u58 58),Z3699⟩,⟨Z497,(R u36 Z1728 36),Z2770,Z3875⟩,⟨(R u7 Z723 7),(R (R Z2143 u44 44) u58 58),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u7 Z723 7)⟩,⟨(R u84 Z947 84),Z2367,Z3333,(R u84 Z947 84)⟩⟩,⟨⟨(R u71 Z320 71),(R u28 Z1347 28),(R Z2619 u59 59),Z3757⟩,⟨(R u28 Z549 28),(R (R u36 Z1839 36) u44 44),Z2799,(R (R Z3965 u32 32) u96 96)⟩,⟨Z776,(R (R Z2217 u105 105) u123 123),(R (R Z3179 u58 58) u64 64),Z776⟩,⟨(R Z1046 u5 5),Z2385,Z3424,(R Z1046 u5 5)⟩⟩,⟨⟨(R u1 Z405 1),Z1476,(R u36 Z2661 36),Z3787⟩,⟨(R Z597 u92 92),(R u101 Z1936 101),Z2836,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u65 Z840 65),(R Z2273 u100 100),(R (R Z3234 u59 59) u64 64),(R u65 Z840 65)⟩,⟨Z1123,Z2427,Z3534,Z1123⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u71 Z1172 71),Z2486,Z3652⟩,⟨Z477,Z1591,(R (R Z2748 u113 113) u125 125),Z3854⟩,⟨Z694,(R u57 Z2067 57),Z2900,Z694⟩,⟨(R u84 Z905 84),Z2344,(R Z3314 u96 96),(R u84 Z905 84)⟩⟩,⟨⟨Z247,(R u121 (R u89 Z1271 89) 121),(R Z2567 u58 58),Z3712⟩,⟨(R Z514 u3 3),Z1755,Z2781,Z3879⟩,⟨(R u71 Z739 71),(R (R Z2164 u105 105) u122 122),(R (R (R Z3102 u92 92) u122 122) u123 123),(R u71 Z739 71)⟩,⟨(R Z969 u67 67),Z2371,Z3339,(R Z969 u67 67)⟩⟩,⟨⟨(R u7 Z340 7),(R u89 Z1379 89),(R (R Z2644 u113 113) u123 123),Z3761⟩,⟨(R u28 Z558 28),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2806,Z4031⟩,⟨Z791,Z2250,(R (R (R Z3184 u30 30) u58 58) u64 64),Z791⟩,⟨(R Z1075 u69 69),Z2394,Z3445,(R Z1075 u69 69)⟩⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z1534,(R u84 Z2677 84),Z3805⟩,⟨Z602,(R u101 Z1940 101),Z2847,Z602⟩,⟨(R u89 (R u65 Z851 65) 89),(R u37 Z2290 37),(R (R Z3258 u123 123) u125 125),(R u89 (R u65 Z851 65) 89)⟩,⟨Z1128,Z2435,Z3568,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1186,(R u57 Z2497 57),Z3658⟩,⟨Z481,Z1597,Z2757,Z3861⟩,⟨Z700,(R u57 Z2080 57),Z2909,Z700⟩,⟨Z909,Z2348,Z3319,Z909⟩⟩,⟨⟨Z285,(R u121 (R u89 Z1279 89) 121),(R (R Z2591 u113 113) u122 122),Z3718⟩,⟨Z525,(R (R Z1760 u97 97) u100 100),Z2788,Z3883⟩,⟨(R u71 Z749 71),(R Z2169 u122 122),(R u57 Z3111 57),(R u71 Z749 71)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2376,Z3384,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R u71 Z362 71),(R u28 Z1397 28),Z2648,Z3775⟩,⟨Z574,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2813,Z4064⟩,⟨Z802,Z2256,(R (R Z3205 u122 122) u125 125),Z802⟩,⟨Z1088,Z2409,Z3469,Z1088⟩⟩,⟨⟨Z447,Z1544,Z2684,Z3824⟩,⟨Z629,(R u36 Z2023 36),(R Z2858 u103 103),Z629⟩,⟨Z882,(R u101 Z2317 101),Z3291,Z882⟩,⟨(R u7 Z1137 7),(R (R Z2460 u44 44) u64 64),Z3586,(R u7 Z1137 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483665 ok2483665)
