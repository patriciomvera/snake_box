import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2110258 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1957999) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3959644179) (lf 3359035) (lf 3959644179) (lf 3959644179)) (node (lf 12752183446) (lf 688135) (lf 12752183446) (lf 12752183446)) (node (lf 5704933395) (lf 15033368672) (lf 5704933395) (lf 5704933395))) (node (node (lf 1630343) (lf 1666398938913718322) (lf 1630343) (lf 1630343)) (node (lf 2751766563) (lf 3359063) (lf 2751766563) (lf 2751766563)) (node (lf 17114325167) (lf 11274977320) (lf 17114325167) (lf 17114325167)) (lf 6376104027)) (node (node (lf 1187857) (lf 14093889002893577404510) (lf 1187857) (lf 1187857)) (node (lf 10920724719606218145800) (lf 3285391) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 963883583311200390) (lf 17046683706) (lf 963883583311200390) (lf 963883583311200390)) (lf 140202699579551)) (node (node (lf 84023517438318590189256710) (lf 3482023) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16174686383) (lf 3219847) (lf 16174686383) (lf 16174686383)) (node (lf 15906611405) (lf 983119) (lf 15906611405) (lf 15906611405)) (lf 1612349146651181094))) (node (node (node (lf 1204359) (lf 140203907735727) (lf 1204359) (lf 1204359)) (node (lf 6375596059) (lf 3350935) (lf 6375596059) (lf 6375596059)) (node (lf 66524279136281) (lf 1106020) (lf 66524279136281) (lf 66524279136281)) (node (lf 1531274456545771588) (lf 983140) (lf 1531274456545771588) (lf 1531274456545771588))) (node (node (lf 92919001391241) (lf 25233924152) (lf 92919001391241) (lf 92919001391241)) (node (lf 6778298373) (lf 3514795) (lf 6778298373) (lf 6778298373)) (node (lf 12752126112) (lf 12214460470) (lf 12752126112) (lf 12752126112)) (lf 6241869909)) (node (node (lf 1812127763) (lf 17114710238) (lf 1812127763) (lf 1812127763)) (node (lf 3959808043) (lf 3359091) (lf 3959808043) (lf 3959808043)) (node (lf 180325276237832) (lf 15033172035) (lf 180325276237832) (lf 180325276237832)) (lf 1013431976446263456)) (node (node (lf 118209782210711) (lf 3358995) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959873587) (lf 3441021) (lf 3959873587) (lf 3959873587)) (node (lf 647239) (lf 14362001492) (lf 647239) (lf 647239)) (lf 130857387475110))) (node (node (node (lf 873787397950718084) (lf 1085498367919587504) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2214797329) (lf 3490121) (lf 2214797329) (lf 2214797329)) (node (lf 1564735) (lf 10201096216) (lf 1564735) (lf 1564735)) (lf 1540282755446358086)) (node (node (lf 647185) (lf 1007675) (lf 647185) (lf 647185)) (node (lf 56628540153895) (lf 3457381) (lf 56628540153895) (lf 56628540153895)) (node (lf 811075) (lf 12214632502) (lf 811075) (lf 811075)) (lf 794717)) (node (node (lf 1677893637) (lf 8658083961) (lf 1677893637) (lf 1677893637)) (node (lf 7315218469) (lf 3252619) (lf 7315218469) (lf 7315218469)) (node (lf 12175328519692063703106) (lf 1695828) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 7181492323)) (node (node (lf 10330428900450345598984) (lf 3522845) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339772698647) (lf 3383707) (lf 31339772698647) (lf 31339772698647)) (node (lf 1695943) (lf 16107044948) (lf 1695943) (lf 1695943)) (lf 1941613))) (node (node (node (lf 319495) (lf 1007699) (lf 319495) (lf 319495)) (node (lf 123705863905425) (lf 3375445) (lf 123705863905425) (lf 123705863905425)) (node (lf 69823216705567) (lf 123155503644696) (lf 69823216705567) (lf 69823216705567)) (lf 122610110881991)) (node (node (lf 1187975) (lf 208915800211548) (lf 1187975) (lf 1187975)) (node (lf 127005875314855) (lf 3506535) (lf 127005875314855) (lf 127005875314855)) (node (lf 5704818693) (lf 15033172026) (lf 5704818693) (lf 5704818693)) (lf 1826911)) (node (node (lf 30238247673875) (lf 3227907) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 3449251) (lf 1450033) (lf 1450033)) (node (lf 1053962173398220994) (lf 819279) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1603340847750348836)) (node (node (lf 118757994471574) (lf 3522857) (lf 118757994471574) (lf 118757994471574)) (node (lf 11437260579666835849238) (lf 11275395112) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 132505178579089) (lf 14362116182) (lf 132505178579089) (lf 132505178579089)) (lf 7315693645)))) (node (node (node (node (lf 1106053) (lf 110621361578709332567638062) (lf 1106053) (lf 1106053)) (node (lf 6107389979) (lf 3391803) (lf 6107389979) (lf 6107389979)) (node (lf 12282282134) (lf 1106004) (lf 12282282134) (lf 12282282134)) (node (lf 6107619411) (lf 139653010145376) (lf 6107619411) (lf 6107619411))) (node (node (lf 1122313) (lf 25233981561) (lf 1122313) (lf 1122313)) (node (lf 6778298403) (lf 3490135) (lf 6778298403) (lf 6778298403)) (node (lf 17114325151) (lf 123156577386536) (lf 17114325151) (lf 17114325151)) (lf 6376087579)) (node (node (lf 14026940553) (lf 14093889002893577404478) (lf 14026940553) (lf 14026940553)) (node (lf 97318121824393) (lf 3408241) (lf 97318121824393) (lf 97318121824393)) (node (lf 1035941177349128326) (lf 1597519) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 12987084341976450695248)) (node (node (lf 100615985504407) (lf 3547567) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879653521) (lf 3375485) (lf 11879653521) (lf 11879653521)) (node (lf 14832738445) (lf 1695864) (lf 14832738445) (lf 14832738445)) (lf 1612345298024710182))) (node (node (node (lf 1335431) (lf 140203773485287) (lf 1335431) (lf 1335431)) (node (lf 4228112407) (lf 3547567) (lf 4228112407) (lf 4228112407)) (node (lf 66524279021593) (lf 16107233392) (lf 66524279021593) (lf 66524279021593)) (node (lf 1531274456545771540) (lf 17046683748) (lf 1531274456545771540) (lf 1531274456545771540))) (node (node (lf 139277) (lf 206716776947768) (lf 139277) (lf 139277)) (node (lf 1368103) (lf 3375461) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 13893025846) (lf 565315) (lf 565315)) (lf 6241869909)) (node (node (lf 82814444134824463330082835) (lf 17114710206) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3959775267) (lf 3391859) (lf 3959775267) (lf 3959775267)) (node (lf 647245) (lf 819267) (lf 647245) (lf 647245)) (lf 6913040483)) (node (node (lf 7896026205551422750854) (lf 3211543) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691405331) (lf 3473789) (lf 3691405331) (lf 3691405331)) (node (lf 778319) (lf 15033172052) (lf 778319) (lf 778319)) (lf 132506789404841))) (node (node (node (lf 1409359877) (lf 1085498367919390896) (lf 1409359877) (lf 1409359877)) (node (lf 10805829785) (lf 3195211) (lf 10805829785) (lf 10805829785)) (node (lf 34638576148527) (lf 10201194520) (lf 34638576148527) (lf 34638576148527)) (lf 1540282755446358038)) (node (node (lf 647199) (lf 8523833403) (lf 647199) (lf 647199)) (node (lf 56628540137507) (lf 3359079) (lf 56628540137507) (lf 56628540137507)) (node (lf 1630403) (lf 1597498) (lf 1630403) (lf 1630403)) (lf 6241820749)) (node (node (lf 5704458261) (lf 8658034801) (lf 5704458261) (lf 5704458261)) (node (lf 1433647) (lf 3375481) (lf 1433647) (lf 1433647)) (node (lf 1695949) (lf 14362001487) (lf 1695949) (lf 1695949)) (lf 6913024035)) (node (node (lf 10330428900450345582600) (lf 3391779) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11437260579666835947558) (lf 3408255) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1827023) (lf 983124) (lf 1827023) (lf 1827023)) (lf 893035))) (node (node (node (lf 1122439) (lf 811091) (lf 1122439) (lf 1122439)) (node (lf 15100813465) (lf 3391829) (lf 15100813465) (lf 15100813465)) (node (lf 12819292335) (lf 10201366552) (lf 12819292335) (lf 12819292335)) (lf 122609976533143)) (node (node (lf 1302663) (lf 208915397443676) (lf 1302663) (lf 1302663)) (node (lf 127005875364007) (lf 3539303) (lf 127005875364007) (lf 127005875364007)) (node (lf 6778560517) (lf 819258) (lf 6778560517) (lf 6778560517)) (lf 140202833862871)) (node (node (lf 30238650343447) (lf 3260675) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719401) (lf 3473785) (lf 3288719401) (lf 3288719401)) (node (lf 7315497029) (lf 1695844) (lf 7315497029) (lf 7315497029)) (lf 1892455)) (node (node (lf 972865490711134344) (lf 3359031) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015642742935) (lf 12214919222) (lf 105015642742935) (lf 105015642742935)) (node (lf 132506252353681) (lf 15033204832) (lf 132506252353681) (lf 132506252353681)) (lf 893029)))) (node (node (node (node (lf 1204357) (lf 140203907735787) (lf 1204357) (lf 1204357)) (node (lf 1279072873855795220) (lf 3440955) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 104465886920854) (lf 15033171975) (lf 104465886920854) (lf 104465886920854)) (node (lf 5839151123) (lf 15435874404) (lf 5839151123) (lf 5839151123))) (node (node (lf 22541666230281) (lf 206716776947768) (lf 22541666230281) (lf 22541666230281)) (node (lf 2751766533) (lf 3359067) (lf 2751766533) (lf 2751766533)) (node (lf 1564849) (lf 11275108392) (lf 1564849) (lf 1564849)) (lf 104576584825608357357961242)) (node (node (lf 7674638256168252833928) (lf 14093889002893577273406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 96768366002312) (lf 3441009) (lf 96768366002312) (lf 96768366002312)) (node (lf 4765294601) (lf 688195) (lf 4765294601) (lf 4765294601)) (lf 1013431976714764448)) (node (node (lf 118208171548823) (lf 3211535) (lf 118208171548823) (lf 118208171548823)) (node (lf 16174686377) (lf 3391869) (lf 16174686377) (lf 16174686377)) (node (lf 15906480269) (lf 17046683727) (lf 15906480269) (lf 15906480269)) (lf 1612349146650951718))) (node (node (node (lf 1597587) (lf 13577380161132323242064) (lf 1597587) (lf 1597587)) (node (lf 1318945) (lf 3375433) (lf 1318945) (lf 1318945)) (node (lf 11585104751532957909034) (lf 1106040) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1531270608053633044) (lf 139654083887216) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 106501) (lf 1040507) (lf 106501) (lf 106501)) (node (lf 30239321546787) (lf 3391845) (lf 30239321546787) (lf 30239321546787)) (node (lf 581699) (lf 12214501430) (lf 581699) (lf 581699)) (lf 761947)) (node (node (lf 1677893651) (lf 17114579134) (lf 1677893651) (lf 1677893651)) (node (lf 7181131819) (lf 3424627) (lf 7181131819) (lf 7181131819)) (node (lf 745551) (lf 17047249022) (lf 745551) (lf 745551)) (lf 7181475939)) (node (node (lf 1253401) (lf 3277079) (lf 1253401) (lf 1253401)) (node (lf 3959840803) (lf 3539325) (lf 3959840803) (lf 3959840803)) (node (lf 909391) (lf 819284) (lf 909391) (lf 909391)) (lf 7449976939))) (node (node (node (lf 2483200005) (lf 1085498367650955440) (lf 2483200005) (lf 2483200005)) (node (lf 15100813471) (lf 3244363) (lf 15100813471) (lf 15100813471)) (node (lf 69823216705591) (lf 13892780056) (lf 69823216705591) (lf 69823216705591)) (lf 1540278906820018198)) (node (node (lf 647215) (lf 8255135803) (lf 647215) (lf 647215)) (node (lf 88858040197222780681601030) (lf 3408231) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6778626117) (lf 1695802) (lf 6778626117) (lf 6778626117)) (lf 761941)) (node (node (lf 46730922074117) (lf 8658034785) (lf 46730922074117) (lf 46730922074117)) (node (lf 4228259887) (lf 3408249) (lf 4228259887) (lf 4228259887)) (node (lf 1794255) (lf 15033172047) (lf 1794255) (lf 1794255)) (lf 1603340847750594628)) (node (node (lf 88520954929289) (lf 3326247) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437260579666835947542) (lf 3441023) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1958095) (lf 17046683732) (lf 1958095) (lf 1958095)) (lf 7584194661))) (node (node (node (lf 1237127) (lf 811059) (lf 1237127) (lf 1237127)) (node (lf 15100813457) (lf 3424597) (lf 15100813457) (lf 15100813457)) (node (lf 12819292319) (lf 11274936360) (lf 12819292319) (lf 12819292319)) (lf 122060220711062)) (node (node (lf 1433735) (lf 208915800096860) (lf 1433735) (lf 1433735)) (node (lf 10920724719606218145828) (lf 3441003) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 55530505150469) (lf 15435874362) (lf 55530505150469) (lf 55530505150469)) (lf 140202833862815)) (node (node (lf 47832447000599) (lf 3350935) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288670225) (lf 3506553) (lf 3288670225) (lf 3288670225)) (node (lf 14832771277) (lf 16107044943) (lf 14832771277) (lf 14832771277)) (lf 56631493189671)) (node (node (lf 118757994471560) (lf 3408183) (lf 118757994471560) (lf 118757994471560)) (node (lf 104465886920854) (lf 1105978) (lf 104465886920854) (lf 104465886920854)) (node (lf 5839167571) (lf 126458870415456) (lf 5839167571) (lf 5839167571)) (lf 893005)))) (node (node (node (node (lf 1597573) (lf 140203907735783) (lf 1597573) (lf 1597573)) (node (lf 1279072873855746060) (lf 3522875) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 66524279136297) (lf 819207) (lf 66524279136297) (lf 66524279136297)) (node (lf 46734814781461) (lf 16107044964) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 2751668233) (lf 206716776947768) (lf 2751668233) (lf 2751668233)) (node (lf 6778331173) (lf 3408225) (lf 6778331173) (lf 6778331173)) (node (lf 1564833) (lf 12214362166) (lf 1564833) (lf 1564833)) (lf 1810525)) (node (node (lf 1543675923) (lf 140203773386943) (lf 1543675923) (lf 1543675923)) (node (lf 127555161366694) (lf 3482023) (lf 127555161366694) (lf 127555161366694)) (node (lf 180325276237892) (lf 1597524) (lf 180325276237892) (lf 180325276237892)) (lf 1013431976714698912)) (node (node (lf 118209782161559) (lf 3326223) (lf 118209782161559) (lf 118209782161559)) (node (lf 16174686353) (lf 3416479) (lf 16174686353) (lf 16174686353)) (node (lf 663631) (lf 17047347326) (lf 663631) (lf 663631)) (lf 130857454854342))) (node (node (node (lf 1597603) (lf 13577380161132323242032) (lf 1597603) (lf 1597603)) (node (lf 2214846489) (lf 3457353) (lf 2214846489) (lf 2214846489)) (node (lf 11585104751532957909018) (lf 17046757502) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1531274456545656852)) (node (node (lf 13691363460) (lf 1007707) (lf 13691363460) (lf 13691363460)) (node (lf 30239724216359) (lf 3424613) (lf 30239724216359) (lf 30239724216359)) (node (lf 680003) (lf 123157516910646) (lf 680003) (lf 680003)) (lf 6510321749)) (node (node (lf 46730922074131) (lf 140203706269886) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315267627) (lf 3506547) (lf 7315267627) (lf 7315267627)) (node (lf 876623) (lf 688207) (lf 876623) (lf 876623)) (lf 6778806307)) (node (node (lf 10330428896601853558792) (lf 3522841) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1499191) (lf 3359103) (lf 1499191) (lf 1499191)) (node (lf 1712335) (lf 15435874388) (lf 1712335) (lf 1712335)) (lf 109412288176133265261609002))) (node (node (node (lf 188423) (lf 1007715) (lf 188423) (lf 188423)) (node (lf 10805780625) (lf 3342667) (lf 10805780625) (lf 10805780625)) (node (lf 69823216705583) (lf 10201235480) (lf 69823216705583) (lf 69823216705583)) (lf 1540282755446259734)) (node (node (lf 9961593105864873607174) (lf 208915800211564) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 100617059377319) (lf 3424615) (lf 100617059377319) (lf 100617059377319)) (node (lf 6778691653) (lf 688186) (lf 6778691653) (lf 6778691653)) (lf 761933)) (node (node (lf 1237015) (lf 3195139) (lf 1237015) (lf 1237015)) (node (lf 7449468971) (lf 3424633) (lf 7449468971) (lf 7449468971)) (node (lf 1925327) (lf 15034081376) (lf 1925327) (lf 1925327)) (lf 1603340847750594596)) (node (node (lf 87971199107208) (lf 3457321) (lf 87971199107208) (lf 87971199107208)) (node (lf 11437233557518980268054) (lf 10200743943) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 132506252353741) (lf 123159664394326) (lf 132506252353741) (lf 132506252353741)) (lf 925805))) (node (node (node (lf 1368199) (lf 679987) (lf 1368199) (lf 1368199)) (node (lf 87650737709102135901454371) (lf 3473749) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 17114325175) (lf 13892911144) (lf 17114325175) (lf 17114325175)) (lf 123709622509721)) (node (node (lf 927837191354318982) (lf 69826438225983) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10920724715757726105608) (lf 3211631) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6912925767) (lf 16107044922) (lf 6912925767) (lf 6912925767)) (lf 140202699612375)) (node (node (lf 47832447049751) (lf 3416479) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702697) (lf 3539321) (lf 11879702697) (lf 11879702697)) (node (lf 15906513101) (lf 16107823216) (lf 15906513101) (lf 15906513101)) (lf 1612349146651181126)) (node (node (lf 3959676955) (lf 3473719) (lf 3959676955) (lf 3959676955)) (node (lf 12752183462) (lf 1105999) (lf 12752183462) (lf 12752183462)) (node (lf 6107603027) (lf 131956428636256) (lf 6107603027) (lf 6107603027)) (lf 15906717900)))))
set_option maxRecDepth 65536 in
private def p2110258 : Prog := (q (q (q (q (q (q (q (q (w 0xb521c7c1370311 0xe4e172839185ce 0xe5e11b8395844a 0xa521ccc231046d) (w 0x40a8825905a2 0xa56173829a84b3 0x99214dc2c70561 0x401b825705c2)) (q (w 0xb4040807f04af 0x9ea016c087010a 0xbc4159408585e2 0xb4a155c2ab04f7) (w 0xb9c17242b3810a 0xdc12e826685a3 0x78410e80f684bb 0x234011807084cf))) (q (q (w 0x39404981288737 0xb261648220873b 0xb8a1cfc1b50471 0x2c40f043a185e2) (w 0xe9613d82d28747 0xbba1d3c2d905ad 0xb6415b42ef85e2 0xb0e16882c2856f)) (q (w 0x54413282e10525 0x39410a4037806e 0xccc17e801084cb 0xabe16c82ae85fb) (w 0xcce1818351007d 0xb521a3c3470021 0xab20c6c18d052a 0x37c01f43a985ce)))) (q (q (q (w 0xab61c882ac8757 0x3f2138c26304e1 0xa7a1c8c0b70236 0x92a14fc2b1058e) (w 0x7ec11b42b1823e 0xb5411143ad845a 0xfa12fc25f075f 0x5421d8c1210246)) (q (w 0xb6414e42938526 0xece119810c853b 0x8da0c9c17d0325 0x72c0eb43b5845a) (w 0x39c070803e876f 0xe861d082808773 0x8da1ddc063007d 0x7d41dec2230726))) (q (q (w 0x25c0718128877f 0xa8617882a08783 0x8da1e1c0b1017d 0x3ca1e2c1d7042e) (w 0x95411543c78162 0x1d603a80c48793 0x7521e5c0670201 0x2e407f43cd8396)) (q (w 0xf461598228879f 0x9ba130c26104ed 0x4fc0f1426384c6 0x9de02e80f484df) (w 0x95a1e6c1370799 0x54202dc05b00b2 0x6c411c4151852e 0x79a1e9c231052f))))) (q (q (q (q (w 0xb6416243d5840e 0x95411142c585ae 0xf5e1ca823885af 0xe1a1ecc22d04a2) (w 0x6221edc1fb03ee 0x1121eec2390432 0x38c1d540458052 0x47408d803e81c7)) (q (w 0x47612f82e48237 0x43212fc17d0315 0x15c07b42e5819a 0xf7e11682448757) (w 0x92a1f0c22d0471 0x81c10843e38416 0x5740b0821287cb 0x94c128838c82bb))) (q (q (w 0xf9e0348100871b 0xb221f4c02900f9 0xbc414042c985e2 0xa1e14582868503) (w 0xfae16d829b03b1 0x7821f6c11f0251 0x4cc0a143ef8396 0x4ce09981408287)) (q (w 0x182035c01d00d5 0x5b41014061802e 0x2d600c80b48283 0x200bc01700b5) (w 0x9a4025400184b6 0x16e139809e8097 0x7ba04fc2a50349 0xb2c11041a5857a)))) (q (q (q (w 0x80e166822083df 0x12a110c2cf0441 0xbc404f404b85e2 0x96e163828e813f) (w 0xa8a134c2a90521 0xb9c14142738552 0x16e173805a8507 0x80a0f7c2e703dd)) (q (w 0xa2c13c420385b2 0xa2e170829284f3 0x9d2000c2c10001 0xd0c00842758512) (w 0x461a680108513 0x562006c00d02b1 0x3c0ac4007800e 0x50e0b88142801f))) (q (q (w 0xa22099c1710265 0xc3c008415985fe 0x5c618183468023 0x5c2144c253077d) (w 0x82c0f34171801a 0x3a405780f283cf 0x2b405080be851f 0x4e609c818e8143)) (q (w 0x95a148c0ad002d 0x44c14742938192 0xa3e05782908227 0xbf20b8c00f02e1) (w 0x12a148c00f001a 0xa42025c18100b2 0x29c0eb4059800e 0x5c600381708303)))))) (q (q (q (q (q (w 0x75e09781310591 0x9060b6816b0481 0x27c0bf81a10315 0x27e0bf80830356) (w 0x63a0bfc0270181 0x3a4193415b82b6 0xd440b8418f83ae 0x6860dc824482e3)) (q (w 0xd641a58307006d 0x59c0b581c28357 0x75e0fb82368387 0xe62148c11f0201) (w 0xa8e11582d505a2 0x78a102c2050491 0x8c41cf42a58436 0x88a15ec2d10553))) (q (q (w 0xb4411c42c1874e 0x75410d8188858f 0xb360fd81808597 0x7ec14d82eb046d) (w 0xb0c107429b859a 0x60c0c28258841f 0x40405d83ba8587 0x18205dc11b01fe)) (q (w 0x3cc000808b04da 0x9cc15c400181ee 0x75414f818884db 0xa7e10d81de8313) (w 0x51c0ef827b0519 0xb660be8190859f 0x652117c22f0471 0x2b412b421f843e)))) (q (q (q (w 0x4fc0cb40af815e 0x97e0da825e84af 0x792170c1fb0675 0xb9e09f8229074a) (w 0xb32175c2d30451 0x3fa166c3a90396 0x8740f042f1816e 0x4020f0c3c70162)) (q (w 0x39406342ff80c6 0x8be0d6822e818f 0xa5a082c0630209 0x5cc1244297845a) (w 0x2e4081430382ea 0xa961528194861f 0x8640f1826d0329 0x7c081426d842e))) (q (q (w 0xb441ee401d803a 0x6641244103852a 0x6661ea82070266 0xba414e82af0595) (w 0x3340d242cb8476 0x6541398220819b 0x78c02d82b4834b 0x72c05980cb0146)) (q (w 0x8640c4405b81d2 0x4dc1654189842e 0x4d409d82588443 0x3c607881e2826b) (w 0xfa165c1cb04dd 0x4ca193c11b07ce 0xa7c0ca41338042 0x50a14fc2a104f6))))) (q (q (q (q (w 0xcd402c41438042 0x12e075804a80b3 0x27a097c12f0585 0x64057409f846a) (w 0x2be09581348033 0x1da025c04f0095 0x7ec110404f8052 0x9601280708257)) (q (w 0xeb209ac2d5044d 0x57c10842218726 0x454079415f842a 0x8461598224822b) (w 0x93a113c04701ed 0x9441b38235823e 0x162159c17302ea 0x5540ab81530462))) (q (q (w 0x55c0a981fe8587 0x5cc0ba8234866b 0x4dc1f58228846b 0xb540d382c68687) (w 0x5cc04d8223038e 0xb4414b417382de 0x5cc1ab822305aa 0xb0c11a82b306ce)) (q (w 0x41c195810b062a 0xb5416883e082e7 0x3a408a42358446 0x9441ca83b4822b) (w 0xd6c0fd830306ce 0x88a0b9c36302e6 0x39410942218442 0x5bc0ba8173063e)))) (q (q (q (w 0x3e20b7c33506be 0x15c0cb40f98162 0x5540a9805882e7 0x7dc1de405982ae) (w 0xb441e941538462 0x75a0aac22905aa 0x94c15441578462 0x16408e816f06c6)) (q (w 0xd440b7836304a6 0xee201fc03f00b3 0x1641d8416f80b2 0x46e02c811a82eb) (w 0x32007c059001d 0x164003400d80b2 0x2ee02c80ba800f 0x38a0ebc059064d))) (q (q (w 0x44407e405980b2 0xf341be40e38156 0x82c15840fd86f6 0xa5e10382b08417) (w 0x93a107c20f046d 0xaa608882010372 0xfa0dfc1bf0491 0xfa049c0970126)) (q (w 0xbd20e0c24d0382 0x38c0f142b18582 0x64410c821b048a 0x38e17782a104f6) (w 0x8e20a0c2bf0281 0x5cc071411d823a 0x4fc11182d30542 0x5ce12d82da81c7))))))) (q (q (q (q (q (q (w 0xfba0c8c0b10229 0xad407841e38162 0x4fc0e581ef034a 0xb4015808681e3) (w 0xb60e581808057 0x21e096813103bd 0x13a096c0290189 0x7e40ea404f812e)) (q (w 0xa8410f82768263 0x5420c0c05d010a 0xeca0a8c1fd03e6 0x902065c0ed0196) (w 0xb641a940ed845a 0x97a0b5c16b02d2 0xe9411441a580a6 0xb820f7c2cb03bf))) (q (q (w 0xe4c11c823d0462 0x7ec1e241f98446 0x14035804e83fb 0x6c412a811c800b) (w 0x43406b824280d7 0xb1411140d7822e 0x43c0448244822f 0xaa40cb40898232)) (q (w 0x1741508181053e 0x15602a81388233 0x3dc079808b00c1 0xb2c15583b680c3) (w 0x4bc05781308273 0xad2097c1850306 0x2041494131859a 0x8cc08783b300fe)))) (q (q (q (w 0x65e08f83ca8303 0x466084813f0231 0xb441d480a703f9 0x43c1d0823683fb) (w 0x4d60fe81348433 0x87e0fd8251072d 0xf6211ec1070451 0x8c410f4241836a)) (q (w 0x4ae0da812a8487 0xcf4118838506de 0x960488024848b 0x702025c0810095) (w 0x7417d408182ea 0x7060da811c803b 0xbf212dc0270785 0x2411182d5057a))) (q (q (w 0xec199800b0006 0x31201cc039007a 0x7c00d803b81ca 0xb401d82f8807b) (w 0x94c185801f0036 0xf417c401b8072 0x94c185801d020e 0x81c0f4401d8072)) (q (w 0x9440088021003e 0xc2c00580030012 0x6a001c03904a6 0xc240fd8229055a) (w 0xe00e8003048a 0x912004c1db0285 0x7a4122400b840e 0x6e0f582448023))))) (q (q (q (q (w 0x91200ec0b90489 0xf94122401f83ce 0xb605d82448043 0x91201cc1990489) (w 0x82c122403b852e 0x2e61f18244807b 0x91205dc1db01f9 0xc3c12240fd879e)) (q (w 0xe001830c8287 0x6661048121049d 0x76e08380a70685 0x5ba01fc003007d) (w 0xc0ba416f8006 0x46e001811a82eb 0x75a016c0030059 0xc01c41d78006))) (q (q (w 0x16600180588073 0x202049c0030125 0x9ec15240038006 0x46c09440818542) (w 0x1bc048801683cf 0x66c03d407380e6 0x6360c682288123 0x8820cdc00b0495)) (q (w 0x7f41d741e984a2 0xe040a181eb8646 0x46c080414386f6 0x8c419c404f809e) (w 0x13c191829b040f 0x9441bd81430396 0x13e1c082910706 0x8ec174829d071d)))) (q (q (q (w 0xdec0da817d03f6 0x13c033837706d6 0x8841bd404f840e 0x19e1c0838304a2) (w 0xcbc19181db06d5 0xdec0fd8381009e 0x76e103823a8287 0x5d4093804300f9)) (q (w 0x6c005819b042a 0x10e129837f01ca 0x94c1bf801b0071 0xf341b5407d8702) (w 0xabc0a1806700fa 0x25c1f4407d85d2 0x61c0da802a8337 0x8c4069820306d6))) (q (q (w 0xce401f808d01d2 0xe7409481d50146 0x3940ba81cb076e 0x1f41bf819b0086) (w 0xabc1d3822304a6 0xc1417682e904e2 0x13c19783550692 0xae1c080670286)) (q (w 0xac0ed81b506d5 0x4d2015c37b03f6 0x8c41de40438216 0xe0412981f70672) (w 0x6d40ed404f86fe 0x8a416a82d100cf 0x4241bd81fb06d6 0xae01583190702)))))) (q (q (q (q (q (w 0xe0c12881eb06f5 0xac197804f0076 0x74063403b8702 0xcbc027803b0036) (w 0xba4033401d8056 0xdec0fd836b055e 0xdec0fd836b0176 0x1d41c8401d803a)) (q (w 0x3b2015c093016e 0x4dc167403b84a2 0x5b40b481670396 0x5240b98228809f) (w 0x9540e14067804e 0x1c0ac4075835e 0x72003c00f001a 0x6ec00e400d82ee))) (q (q (w 0x1f60de801c801f 0x72046c17b0039 0x26c00e40bb833e 0x25604a801c8137) (w 0x7204ec09d0039 0x71400e40998132 0x3b60e3801c818f 0x22200ec1c90039)) (q (w 0x8cc06b40898466 0x4d6116821e81af 0x88a0a1c2310431 0x59c09b814702e6) (w 0x45c106414982d2 0x7d40b6816704a6 0x42c033411786ba 0xd92033c16902ce)))) (q (q (q (w 0x8d20acc329032e 0x1f4127416d84a2 0xa9a0b9c16f0246 0x6bc12a80750206) (w 0x56203ac361069e 0x5ac01d8313020e 0xd841a780670452 0xa8417782dd00cf)) (q (w 0x4dc0a3828d04d2 0x5a40b3801b063a 0xc72081c359069e 0xd94033800b04ca) (w 0x94415082ef05ba 0x51c0a4828d04d2 0xd3c0b48167026e 0x19e081835906c2))) (q (q (w 0x3c0df8205000d 0x40e0b5834e800f 0x1d4006800b000d 0xa34150810300ce) (w 0xd3c09b8169028e 0xd92003c16706b2 0xa3417780070076 0x5a40b38137028e)) (q (w 0x45c1ac8361069e 0xbc2003c36106b2 0x6aa006c1d70236 0xcc1a78007009e) (w 0xc401a814b029a 0x77407b4007829e 0x5f402e82c9032a 0x5a018c2a1010a))))) (q (q (q (q (w 0x1c1474017800e 0xd6003825c8067 0xda01dc0070515 0x1c00c4037800e) (w 0x13e00380ae8033 0x542033c00704b1 0x1c0c04075800e 0x40e003812e815f)) (q (w 0xdd2003c00700e5 0xd04118838b0256 0x45e007824c80e7 0xcda097c25502a9) (w 0x234109414781d2 0x52e097809a8293 0x5a0a6c23d06e5 0x28405280db01ba))) (q (q (w 0x2c4013825b02fe 0x2860a58128802f 0x28407380e10005 0x3a41ba83c70222) (w 0xdcc08383370322 0xc00b83168007 0xd140a682df04f2 0xe0428373020e)) (q (w 0x2c4001814701ed 0xbac0428373020e 0xcda001c373020e 0x5d4052c3750486) (w 0x954021831681b7 0x25404e803e8087 0xc5c08483c8812b 0x51e083839681c3)))) (q (q (q (w 0x51a0a6c1070449 0xa220a7c23104a6 0xcdc1b683710462 0x2c40f7415186e6) (w 0xb940814155820e 0x2a409480f10222 0x26c11880e900b6 0x7ec16b8337076e)) (q (w 0xa1c1d482d301ca 0xaec15a827b062e 0xc040f7826f0212 0xc8409f81cb02a2) (w 0x16e1b6837302aa 0x26c094812d02e9 0x39419b823100d6 0xdcc0a88109062e))) (q (q (w 0x36a054c0ab065a 0x39419b80a1025a 0xc5c1b9836d02a2 0x2a411482d30232) (w 0x554190805b0156 0x16e1b68373065a 0x16c054c1e906e9 0xdb202dc37306da)) (q (w 0x13a078c37303d2 0x4e40ea80a3019a 0x93c10081fb066e 0x6540dc8183030a) (w 0xadc1d4827304ae 0x9bc13682b50572 0x47c02b80ff0156 0x16c07883750522)))))))) (q (q (q (q (q (q (q (w 0xdb40e58301027e 0x2740cc81d6809f 0xcdc118806b001e 0xa44034816f07da) (w 0x16c078837480b7 0x13c1b4837302a2 0x7ec1cc833680b7 0xb54168825500d3)) (q (w 0xc5c084836d0452 0x28e02d832d06e6 0x444062839b0251 0x15c07b80f50156) (w 0x3c19b80e9033a 0x24034825106ea 0xda4001832101ca 0xb4c0428151009e))) (q (q (w 0xb5416882df04c6 0xdcc084836d0452 0xc5c051805b065a 0x8c4035837280d3) (w 0xac41ef40a3866e 0x6e4007837504a2 0x5d41288374819b 0x740d3808d03f2)) (q (w 0x4a408880cd018e 0x1a405180bb0136 0xcb4001832101ca 0x544027836900b6) (w 0x47c054400386e6 0x42c196832101fa 0x244099404f8212 0x5d409380290072)))) (q (q (q (w 0x7fc102801f0172 0xdd4005802102be 0xc5c00d80e503d2 0x5441b98003009e) (w 0x4f401b403986da 0x2bc06b81d90346 0xabc1ef80890286 0x8740e681cf0502)) (q (w 0xa6c17182e905e6 0x8c412883ad03fa 0x4a419b83750222 0x104073809707da) (w 0x29c083832d005a 0x13c18b80390642 0xdcc0a88301068a 0xe61b681fb0006))) (q (q (w 0x39c04b83ed0149 0xdcc0a8836d005a 0x7fa016c0390006 0x13e10280ed02c2) (w 0x17c024813b0031 0x3d4079810f03b2 0xb5404282810752 0x3c1b4822905a6)) (q (w 0x1040468213009e 0x5cc050811101b6 0x52c074814704aa 0xdd400583370462) (w 0x29c016832d026a 0xc1b983450642 0x54401c836d03f6 0x4cc097800e805b))))) (q (q (q (q (w 0x57c0ff8205003e 0x90c1ba800b0042 0xb400d80e5066e 0xc1b6837302a2) (w 0xf4196401f8072 0x57c1d381ff01c2 0x8dc00d82e90042 0x7ec02182550642)) (q (w 0x2e2016c00b06da 0x8540ff808d02ea 0x4201ec00b02be 0x9c13c80bf0156) (w 0xc8409982df014e 0x46005801b0452 0x3b2010c03d0041 0x36c0bc815d013a))) (q (q (w 0x6fc102824f02e2 0xb40108011001e 0x46005831706da 0xc84127804300f9) (w 0x440b780e50246 0xdb400583370462 0xe4001837302a2 0xdcc01c80a5003e)) (q (w 0x684076400386da 0xb4c0d3808d05de 0x944111811d00d6 0x502008c11b045a) (w 0x7ec0c4401f8076 0x8609b81b50256 0x134038808f0031 0x1e05680070066)))) (q (q (q (w 0x24a00cc09b0251 0xa40f3402d81be 0xaa019c0c50056 0xf0401f402b805a) (w 0x412016c06301f6 0xce0198059024a 0xb601980b70059 0xac01480c303cd)) (q (w 0xac01680770066 0xae04c83e88053 0x4a2016c201041d 0x6cc0ad4033812a) (w 0xf60ef83a28073 0x2fa021c0eb044d 0x1a009c013002a 0x3a408980f700a2))) (q (q (w 0x98c03782d3010a 0xb4c0a6400785be 0xf6083803c802b 0xf5a024c13103c5) (w 0xf40d88107042e 0x37401b404d84aa 0x6340a280c101aa 0xec1358061008e)) (q (w 0xb7c13c81a90366 0xf1c05880f70116 0x41c11482d3010a 0x10c0004037827e) (w 0x4fc01b818b0026 0x9e416980850162 0x8a416a829505be 0x86c17b8311020e)))))) (q (q (q (q (q (w 0xc5c10e81d103a6 0xf4169827b03ca 0x605881070452 0x21c13c8107002d) (w 0xb7c042827b04ce 0x4058810705a6 0x842000c1070452 0x9ec00a4013820e)) (q (w 0x4c08381e1002b 0xb9c02483788027 0x89200bc1070162 0xde083826105b6) (w 0x44407c805700f1 0x1e201dc09b0032 0x2ec01d816f00ca 0x4083838d0136))) (q (q (w 0x99a01dc017009a 0x8c03d8057002a 0x44409480d90182 0x41c01d8013006e) (w 0x26c00b80bb0162 0x41c1e88001009a 0x234129833e802b 0x45c08881750026)) (q (w 0x405d809b003a 0x13400b8015001e 0x34406780bc8027 0xb44130810d0476) (w 0xf1c13e827f0506 0x7611880e90162 0x69c00e8111022d 0x3c05d809b018e)))) (q (q (q (w 0x5400081070026 0x7a000c04d002e 0x8dc11c81ed036e 0xb440ab8231045e) (w 0x21408a811305aa 0x8c4169818f0162 0x8ac083800101de 0xc414c4013820e)) (q (w 0x1d200ac109034a 0x4241204017806a 0x20c03f8016803b 0x434087823b0192) (w 0x5e118828505d2 0xeaa00fc16f0031 0x8e033819d0166 0x27a018c13f0101))) (q (q (w 0x7041b6403580a6 0x7e201bc22d04a2 0x3c039403b8362 0x160148004801f) (w 0x1ca014c24700e5 0x47c039400b8016 0x10e0908072807b 0x1ca023c12300e5)) (q (w 0x93c039404980fa 0x13e1258072809b 0x1ca028c24d00e5 0x7418d405b8492) (w 0x14601e8050803b 0xfe0238043007d 0x4a2021c00f00b5 0x2c027405b807a))))) (q (q (q (q (w 0xf6c0a7404f807e 0x1ac1c4405f870e 0xdb2030c33b0462 0x6e400783790326) (w 0x8a416982a100a2 0x15c03083890216 0xb2028c03d0202 0xe1c1ed804d04a6)) (q (w 0x36402c80e50092 0xc9405b809500b6 0xe2401e80ff00a2 0xb6030833b0462) (w 0x2d414f823f0195 0xde4018813f01c6 0x34c1c8800d00ae 0x3f40948033013a))) (q (q (w 0x88c16982810662 0x3619280e50712 0x3408881270021 0xed41c3807504ea) (w 0x6b416a82d102ae 0xcec1a5816d0446 0x1841c482510662 0xdb2006c331005a)) (q (w 0xb4006810b0482 0x8a006c3310712 0xe41bc81f3001e 0x15402580350476) (w 0x740da8053002a 0x8c4036834b060e 0x214004833b01d2 0xb54168829505a6)))) (q (q (q (w 0x261b681090452 0x3e00680610712 0x46036801d06d9 0x2c10a808d009d) (w 0x394007801b0022 0x3e00680610712 0xe1c1ed82530545 0xe240848325001e)) (q (w 0x92007c33b001a 0x9c16f800704c6 0xe24084834b0452 0x1e19d837900ba) (w 0x24008800b0085 0x34007805f000e 0x1e1c4833b00c2 0x2610080010015))) (q (q (w 0x51c09781f10291 0x24027823101ce 0x361c4833b0026 0x3e0268049003d) (w 0xdb41d381b5002d 0x44401f80410452 0x3412a800f0023 0xd2c18380e90012)) (q (w 0x1c18d833b0712 0x18c097801e8013 0xcec1c4803d0202 0xea006c0070636) (w 0xe2400c801384aa 0xc9407280070636 0x4400683310012 0xc1c006833101d2))))))) (q (q (w 0x2619d83890696 0x58c109802901d9 0x2ec002802f02ca 0x41c19280450056) (w 0x11c19880e7011a 0x26c1c4803d007e 0x417f8330800b 0x394100800b064a)) (q (w 0xe2400c800f003e 0xc6c0048013000a 0xe2401b8389000e 0x94c0a9833a8003) (w 0x600083870712 0x80210005 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2110258 : (runProg 5 (evenMask 217) (s2110258,get4 s2110258 0) p2110258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h14 h22 h36 h44 h52 h58 h59 h62 h92 h93 h94 h100 h122 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u96 := (R (R u94 (R (R (R Z1550 u78 78) u86 86) u93 93) 94) u126 126)
  have u90 := (R (R u94 (R (R (R Z1551 u78 78) u86 86) u93 93) 94) u126 126)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u82 := (R u122 (R u94 (R u90 Z1332 90) 94) 122)
  have u74 := (R u122 (R u94 (R u90 Z1333 90) 94) 122)
  have good : Claims4 f s2110258 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2806,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u14 Z605 14),Z3589,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z3921 u106 106),(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨(R u57 Z2074 57),(R Z4150 u124 124),(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u22 Z865 22),Z3716,(R u22 Z865 22),(R u22 Z865 22)⟩,⟨(R u96 Z1588 96),(R Z3990 u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u37 Z2278 37)⟩,⟨⟨Z334,(R Z3232 u59 59),Z334,Z334⟩,⟨(R Z995 u52 52),Z3823,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R Z1813 u100 100),(R Z4064 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2427⟩,⟨⟨Z515,Z3335,Z515,Z515⟩,⟨(R u96 Z1217 96),Z3868,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u101 Z1939 101),(R Z4126 u124 124),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z720 7),Z3613,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1404,(R Z3928 u114 114),Z1404,Z1404⟩,⟨(R (R Z2138 u44 44) u58 58),(R (R Z4155 u114 114) u124 124),(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩⟩,⟨⟨Z184,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z184,Z184⟩,⟨(R u22 Z883 22),Z3763,(R u22 Z883 22),(R u22 Z883 22)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z4039,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,(R u62 Z2335 62)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u22 Z1025 22),Z3833,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z4089,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,(R Z2486 u128 128)⟩,⟨⟨Z538,Z3401,Z538,Z538⟩,⟨(R u57 Z1248 57),Z3876,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z4132 u106 106),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2907 u128 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u14 Z769 14),Z3658,(R u14 Z769 14),(R u14 Z769 14)⟩,⟨Z1553,Z3946,Z1553,Z1553⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u7 Z306 7),(R u62 (R u57 Z3112 57) 62),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z926,Z3780,Z926,Z926⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z4044 u114 114),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u62 (R u14 Z2345 14) 62)⟩,⟨⟨(R u14 Z451 14),(R u62 Z3265 62),(R u14 Z451 14),(R u14 Z451 14)⟩,⟨(R u22 Z1083 22),Z3854,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z4115 u106 106),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,(R u57 Z2499 57)⟩,⟨⟨(R Z571 u44 44),Z3458,(R Z571 u44 44),(R Z571 u44 44)⟩,⟨Z1349,Z3881,Z1349,Z1349⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z4136 u106 106),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2924 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z802,Z3707,Z802,Z802⟩,⟨Z1569,Z3953,Z1569,Z1569⟩,Z2201⟩,⟨⟨(R u71 Z319 71),(R u62 (R (R Z3181 u30 30) u58 58) 62),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z952,Z3791,Z952,Z952⟩,⟨(R u36 Z1727 36),(R Z4058 u93 93),(R u36 Z1727 36),(R u36 Z1727 36)⟩,Z2382⟩,⟨⟨Z496,Z3321,Z496,Z496⟩,⟨Z1182,Z3861,Z1182,Z1182⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z4120 u114 114),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R (R Z595 u74 74) u92 92),Z3515,(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,⟨(R Z1366 u59 59),Z3900,(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨Z2053,(R Z4141 u114 114),Z2053,Z2053⟩,(R u62 Z2770 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u14 Z609 14),Z3591,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z3922 u106 106),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨(R u57 Z2076 57),Z4152,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨Z141,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59),Z141,Z141⟩,⟨(R u22 Z871 22),Z3722,(R u22 Z871 22),(R u22 Z871 22)⟩,⟨(R u96 Z1589 96),Z3992,(R u96 Z1589 96),(R u96 Z1589 96)⟩,(R u37 Z2291 37)⟩,⟨⟨(R u71 Z367 71),(R Z3233 u59 59),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1002,Z3827,Z1002,Z1002⟩,⟨(R Z1814 u100 100),Z4083,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2456 u44 44)⟩,⟨⟨Z525,Z3339,Z525,Z525⟩,⟨(R u96 Z1225 96),Z3873,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u101 Z1940 101),(R Z4127 u124 124),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2843,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z722 7),Z3620,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1414,Z3932,Z1414,Z1414⟩,⟨(R (R Z2140 u44 44) u58 58),(R Z4157 u114 114),(R (R Z2140 u44 44) u58 58),(R (R Z2140 u44 44) u58 58)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R (R (R Z3077 u44 44) u52 52) u59 59),(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨Z917,Z3775,Z917,Z917⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4040,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u14 Z2336 14)⟩,⟨⟨Z410,(R (R (R Z3259 u123 123) u125 125) u128 128),Z410,Z410⟩,⟨(R u22 Z1028 22),Z3835,(R u22 Z1028 22),(R u22 Z1028 22)⟩,⟨(R u37 Z1873 37),(R Z4091 u114 114),(R u37 Z1873 37),(R u37 Z1873 37)⟩,(R u57 Z2490 57)⟩,⟨⟨Z545,Z3424,Z545,Z545⟩,⟨(R u57 Z1251 57),Z3877,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z4133 u106 106),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,Z2680⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2909 u128 128),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z790 96),Z3663,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1564,Z3949,Z1564,Z1564⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u7 Z315 7),(R u57 Z3118 57),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z932,Z3784,Z932,Z932⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4052 u93 93),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u62 Z2346 62)⟩,⟨⟨(R u14 Z453 14),(R u62 Z3275 62),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1129,Z3858,Z1129,Z1129⟩,⟨(R u101 Z1889 101),Z4116,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2503 57)⟩,⟨⟨(R Z572 u44 44),Z3479,(R Z572 u44 44),(R Z572 u44 44)⟩,⟨(R Z1363 u59 59),Z3882,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R (R Z4137 u106 106) u124 124),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,(R u62 (R u22 Z2762 22) 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2926 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u96 Z803 96),Z3708,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1584 96),(R Z3954 u114 114),(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2214⟩,⟨⟨(R u71 Z327 71),(R u62 (R (R Z3183 u30 30) u58 58) 62),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z961,Z3792,Z961,Z961⟩,⟨(R u36 Z1728 36),(R (R Z4059 u93 93) u114 114),(R u36 Z1728 36),(R u36 Z1728 36)⟩,Z2414⟩,⟨⟨Z499,Z3323,Z499,Z499⟩,⟨(R u22 Z1183 22),Z3862,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u37 Z1911 37),(R Z4121 u114 114),(R u37 Z1911 37),(R u37 Z1911 37)⟩,Z2594⟩,⟨⟨(R Z597 u92 92),Z3572,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1384,Z3906,Z1384,Z1384⟩,⟨Z2057,(R Z4147 u114 114),Z2057,Z2057⟩,(R u62 (R u22 Z2771 22) 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2834,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u14 Z675 14) u30 30),Z3593,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R (R Z1392 u92 92) u123 123),Z3925,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R u57 Z2080 57),(R Z4153 u114 114),(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩,⟨⟨Z158,(R (R (R Z3074 u52 52) u58 58) u59 59),Z158,Z158⟩,⟨(R u22 Z876 22),Z3733,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z3993 u114 114),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,Z2299⟩,⟨⟨Z386,(R Z3234 u59 59),Z386,Z386⟩,⟨(R (R Z1017 u82 82) u92 92),Z3828,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R u36 Z1822 36),(R Z4085 u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R Z2484 u128 128)⟩,⟨⟨Z526,Z3384,Z526,Z526⟩,⟨(R u96 Z1226 96),Z3874,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u101 Z1941 101),Z4130,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2880 u52 52),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z758,Z3652,Z758,Z758⟩,⟨(R Z1469 u30 30),(R Z3934 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2141 u44 44) u58 58),Z4164,(R (R Z2141 u44 44) u58 58),(R (R Z2141 u44 44) u58 58)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R u62 (R u57 Z3106 57) 62),(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,⟨Z919,Z3776,Z919,Z919⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4041 u106 106),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u62 (R u14 Z2339 14) 62)⟩,⟨⟨(R u14 Z441 14),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u14 Z441 14),(R u14 Z441 14)⟩,⟨(R u22 Z1032 22),Z3837,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u37 Z1879 37),Z4102,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2493 57)⟩,⟨⟨Z546,Z3427,Z546,Z546⟩,⟨(R u57 Z1253 57),Z3879,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u37 (R u7 Z1974 7) 37),(R (R Z4134 u106 106) u114 114),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,(R u37 Z2703 37)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z2910 u128 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z794 96),Z3665,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1566,Z3950,Z1566,Z1566⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u7 Z316 7),(R u57 Z3124 57),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z938,Z3786,Z938,Z938⟩,⟨(R u36 Z1724 36),(R Z4055 u93 93),(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u62 (R u14 Z2348 14) 62)⟩,⟨⟨Z455,(R u62 Z3276 62),Z455,Z455⟩,⟨(R u7 Z1137 7),Z3859,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u101 Z1895 101),Z4118,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z577,Z3506,Z577,Z577⟩,⟨(R Z1364 u59 59),Z3883,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z4139 u106 106),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,(R u62 Z2764 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2927 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u96 Z804 96),Z3710,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1585 96),Z3988,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 Z328 71),(R u62 (R (R Z3184 u30 30) u58 58) 62),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z992 u52 52),Z3805,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1731,(R Z4060 u93 93),Z1731,Z1731⟩,Z2418⟩,⟨⟨Z503,Z3328,Z503,Z503⟩,⟨(R u22 Z1194 22),Z3863,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u101 Z1933 101),Z4124,(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2610⟩,⟨⟨(R (R Z598 u74 74) u92 92),Z3574,(R (R Z598 u74 74) u92 92),(R (R Z598 u74 74) u92 92)⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z3908 u93 93),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u57 Z2067 57),Z4148,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u62 (R u22 Z2773 22) 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u14 Z678 14) u30 30),Z3596,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1403,(R Z3927 u114 114),Z1403,Z1403⟩,⟨Z2126,(R Z4154 u114 114),Z2126,Z2126⟩⟩,⟨⟨(R u36 Z161 36),(R (R (R Z3075 u44 44) u58 58) u59 59),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u22 Z877 22),Z3759,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z4036,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,Z2329⟩,⟨⟨(R u1 Z389 1),Z3257,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1018 u82 82) u92 92),Z3830,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z4086 u106 106),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,(R Z2485 u128 128)⟩,⟨⟨Z529,Z3390,Z529,Z529⟩,⟨(R u96 Z1228 96),Z3875,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z4131,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2881 u52 52),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u14 Z759 14),Z3656,(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R Z1470 u30 30),Z3938,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R u62 (R u57 Z3111 57) 62),(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,⟨Z922,Z3778,Z922,Z922⟩,⟨(R u37 (R u1 Z1677 1) 37),Z4043,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u62 Z2341 62)⟩,⟨⟨Z444,(R (R Z3262 u123 123) u128 128),Z444,Z444⟩,⟨(R u22 Z1080 22),Z3840,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u37 Z1880 37),(R Z4114 u106 106),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2497 57)⟩,⟨⟨(R Z570 u44 44),Z3439,(R Z570 u44 44),(R Z570 u44 44)⟩,⟨Z1341,Z3880,Z1341,Z1341⟩,⟨(R u101 (R u71 Z1988 71) 101),(R Z4135 u106 106),(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,Z2722⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2923 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 Z801 96),Z3670,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1568,(R Z3951 u106 106),Z1568,Z1568⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u62 (R (R Z3180 u30 30) u58 58) 62),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z948,Z3787,Z948,Z948⟩,⟨(R u36 Z1726 36),(R (R Z4056 u93 93) u106 106),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u62 (R u14 Z2349 14) 62)⟩,⟨⟨Z493,Z3319,Z493,Z493⟩,⟨(R u7 Z1145 7),Z3860,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u101 Z1896 101),Z4119,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z3512,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨(R Z1365 u59 59),Z3895,(R Z1365 u59 59),(R Z1365 u59 59)⟩,⟨Z2051,Z4140,Z2051,Z2051⟩,(R u62 (R u22 Z2768 22) 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z833,Z3712,Z833,Z833⟩,⟨(R u96 Z1586 96),Z3989,(R u96 Z1586 96),(R u96 Z1586 96)⟩,Z2256⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3231,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z994 u52 52),Z3820,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u36 Z1773 36),(R Z4061 u93 93),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2420⟩,⟨⟨Z512,Z3331,Z512,Z512⟩,⟨(R u96 Z1213 96),Z3864,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u101 Z1934 101),Z4125,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u14 Z602 14),Z3577,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z3919,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨(R u57 Z2070 57),Z4149,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R (R (R Z2804 u86 86) u114 114) u126 126)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2110258 ok2110258)
