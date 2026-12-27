import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2449825 : Store4 := (node (node (node (node (node (lf 286725) (lf 483373) (lf 8121016361) (lf 16912539772)) (node (lf 5435957261) (lf 972888033719779464) (lf 8121147447) (lf 13087719478)) (node (lf 120957017759884) (lf 118761551708356) (lf 3244303) (lf 136353804124246)) (node (lf 1333091880732508168) (lf 139103053766813) (lf 3178845) (lf 1333091880732508168))) (node (node (lf 4630585349) (lf 4228341791) (lf 16040960235) (lf 136349643374616)) (node (lf 115459056910483) (lf 6241787981) (lf 16712130777) (lf 116560715481146)) (node (lf 2214830105) (lf 123709622509781) (lf 3277083) (lf 2214830105)) (node (lf 11879686285) (lf 53332690001951) (lf 3457393) (lf 11879686285))) (node (node (lf 22541666164741) (lf 1630403) (lf 139104127393965) (lf 138548935098396)) (node (lf 118208171532435) (lf 909391) (lf 141304224653533) (lf 15435874371)) (node (lf 6644097059) (lf 136904298930329) (lf 3359035) (lf 6644097059)) (node (lf 401453) (lf 141302345490593) (lf 3416479) (lf 401453))) (node (node (lf 139271) (lf 8412670172895966150788) (lf 974899) (lf 100067101294636)) (node (lf 14563942553) (lf 14430150867) (lf 3252619) (lf 15034081376)) (node (lf 1876141) (lf 53332555817045) (lf 3227975) (lf 1876141)) (node (lf 12282290327) (lf 61029808136231) (lf 12214255623) (lf 12282290327)))) (node (node (node (lf 1106053) (lf 1024045) (lf 827433) (lf 100065759117336)) (node (lf 5436219409) (lf 12175328519692063703106) (lf 7986798647) (lf 116560447045686)) (node (lf 10805829783) (lf 12618104422856248672326) (lf 3457297) (lf 136354475212896)) (node (lf 58827831861283) (lf 139103322218701) (lf 3342687) (lf 58827831861283))) (node (node (lf 1155205) (lf 105015911309471) (lf 9224444023324234498218) (lf 100066027552796)) (node (lf 46731190509573) (lf 14027432133) (lf 1024123) (lf 126456320278586)) (node (lf 2214797329) (lf 123709622509769) (lf 3424553) (lf 2214797329)) (node (lf 7449485359) (lf 105784551419033653416149022) (lf 3424627) (lf 7449485359))) (node (node (lf 40134926082057) (lf 46734412161093) (lf 909415) (lf 11274838056)) (node (lf 1253401) (lf 1958095) (lf 140754468831452) (lf 16912449603)) (node (lf 1859747) (lf 6376104027) (lf 3277117) (lf 1859747)) (node (lf 401425) (lf 9445746397716005126304) (lf 3408255) (lf 401425))) (node (node (lf 1187975) (lf 98531217821735768159698950) (lf 811059) (lf 109962706092076)) (node (lf 10404368998033204142098) (lf 14430134419) (lf 3350935) (lf 16644694136)) (node (lf 30239321546787) (lf 51133398294557) (lf 3244363) (lf 30239321546787)) (node (lf 2039991) (lf 1071983720075411622) (lf 1597575) (lf 2039991)))) (node (node (node (lf 1335431) (lf 4228341815) (lf 991305) (lf 109961363914776)) (node (lf 10805715081) (lf 1925325) (lf 16712130743) (lf 126456051843126)) (node (lf 14966579355) (lf 103367511432038389123694614) (lf 3227927) (lf 138553766936676)) (node (lf 129205167038635) (lf 121510330736797) (lf 3490145) (lf 129205167038635))) (node (node (lf 188423) (lf 516145) (lf 68726792478821) (lf 109961632350236)) (node (lf 30238650343447) (lf 15906480325) (lf 16980599019) (lf 13423370312)) (node (lf 88521357631641) (lf 136903762043033) (lf 3391789) (lf 88521357631641)) (node (lf 16040452267) (lf 53332690051153) (lf 3424633) (lf 16040452267))) (node (node (lf 9887797112474236461060) (lf 117111747322053) (lf 909393) (lf 13892911144)) (node (lf 18143619751945) (lf 6510223433) (lf 1720442135784439870) (lf 123158724870216)) (node (lf 1417379) (lf 14832853203) (lf 3408193) (lf 1417379)) (node (lf 3959840803) (lf 15772459235) (lf 10200743943) (lf 3959840803))) (node (node (lf 1302663) (lf 8486466157489704943750) (lf 2023651) (lf 117659287601196)) (node (lf 120407060603027) (lf 51132995624981) (lf 3547567) (lf 123159530176596)) (node (lf 88859811084653856798556166) (lf 68725718556749) (lf 3391829) (lf 88859811084653856798556166)) (node (lf 2039977) (lf 843877) (lf 14362402902) (lf 2039977)))) (node (node (node (lf 873787397950718084) (lf 516143) (lf 1925227) (lf 117657945423896)) (node (lf 1812111379) (lf 1925339) (lf 1117028512710705334) (lf 13087752250)) (node (lf 1318945) (lf 9076798002144061571222) (lf 3424537) (lf 1318945)) (node (lf 1417261) (lf 8265136760400524181660) (lf 3391845) (lf 1417261))) (node (node (lf 1237127) (lf 581699) (lf 139104127639781) (lf 123155772080156)) (node (lf 47832447049751) (lf 15906480269) (lf 16846119099) (lf 15033172035)) (node (lf 123705863938193) (lf 136903762026697) (lf 3424567) (lf 123705863938193)) (node (lf 3288719401) (lf 1585320401457250336) (lf 3187075) (lf 3288719401))) (node (node (lf 95118293049477) (lf 125908377247941) (lf 663601) (lf 125355600674856)) (node (lf 1261025489527668744) (lf 1728595) (lf 17249042656) (lf 138551887888456)) (node (lf 1384581) (lf 14967070875) (lf 3522881) (lf 1384581)) (node (lf 11437512784544503578662) (lf 1603340847750594628) (lf 11274616839) (lf 11437512784544503578662))) (node (node (lf 1695919) (lf 12101424440460528091144) (lf 1859795) (lf 136350985551916)) (node (lf 1286173) (lf 1531270608053633044) (lf 3244301) (lf 138552693194836)) (node (lf 6715398561535624495238) (lf 139103322218715) (lf 3424599) (lf 6715398561535624495238)) (node (lf 94905178124557991190806554) (lf 991335) (lf 15436144742) (lf 94905178124557991190806554))))) (node (node (node (node (lf 548883) (lf 483357) (lf 6912811049) (lf 85772107743256)) (node (lf 2214731785) (lf 972891882211819656) (lf 974951) (lf 109963377180726)) (node (lf 4228128799) (lf 120960574963908) (lf 3260687) (lf 138552827412566)) (node (lf 1400875) (lf 123709890928845) (lf 3277149) (lf 1400875))) (node (node (lf 4630683653) (lf 4228309039) (lf 15906726059) (lf 138548666662936)) (node (lf 46730922074131) (lf 7315529805) (lf 17249018073) (lf 117660227125306)) (node (lf 53328528777241) (lf 119311441764553) (lf 3326235) (lf 53328528777241)) (node (lf 15906218125) (lf 6510338079) (lf 3482023) (lf 15906218125))) (node (node (lf 40133852209157) (lf 1728707) (lf 1067481769849749676) (lf 94569274638376)) (node (lf 118209782145171) (lf 1712335) (lf 140754468946156) (lf 15436636262)) (node (lf 6644129827) (lf 136903761928345) (lf 3391803) (lf 6644129827)) (node (lf 3288670225) (lf 141302345474265) (lf 3441021) (lf 3288670225))) (node (node (lf 253969) (lf 1630279) (lf 1007699) (lf 102266124582956)) (node (lf 972865490711134344) (lf 14698586323) (lf 3260675) (lf 15301640271)) (node (lf 1876101) (lf 68725987057755) (lf 3342663) (lf 1876101)) (node (lf 1107989974220062870) (lf 127008828350631) (lf 12214919222) (lf 1107989974220062870)))) (node (node (node (lf 1204357) (lf 1024029) (lf 8121000009) (lf 102264782405656)) (node (lf 82209907429036952849055752) (lf 1695949) (lf 7986667575) (lf 117659958689846)) (node (lf 12819112095) (lf 12618104422856248672278) (lf 3490065) (lf 138553498501216)) (node (lf 10994736874783114616866) (lf 123709890863261) (lf 3375457) (lf 10994736874783114616866))) (node (node (lf 13221601413) (lf 105015844192430) (lf 1941613) (lf 102265050841116)) (node (lf 10182728842672787832836) (lf 14832771277) (lf 1007723) (lf 136351925076026)) (node (lf 53328528744465) (lf 136904298930391) (lf 3457321) (lf 53328528744465)) (node (lf 7449468967) (lf 123710025195735) (lf 3252619) (lf 7449468967))) (node (node (lf 79791760605864921497911300) (lf 55531042054213) (lf 909359) (lf 13087604776)) (node (lf 18143619768341) (lf 1712209) (lf 8255299679) (lf 16913031292)) (node (lf 11476983971) (lf 6376087579) (lf 3326269) (lf 11476983971)) (node (lf 3959873587) (lf 7181459491) (lf 3441023) (lf 3959873587))) (node (node (lf 1302673) (lf 127008023060679) (lf 679987) (lf 11543371820)) (node (lf 87421711769747) (lf 14698569875) (lf 3416479) (lf 16912449615)) (node (lf 30239724216359) (lf 53332555767885) (lf 3260747) (lf 30239724216359)) (node (lf 12282306713) (lf 1108012517094375590) (lf 13422878792) (lf 12282306713)))) (node (node (node (lf 1335443) (lf 516155) (lf 991273) (lf 10201194520)) (node (lf 14026940553) (lf 1925327) (lf 16577781975) (lf 136351656640566)) (node (lf 12819095703) (lf 119311441748167) (lf 3326231) (lf 136354877866086)) (node (lf 102816082649251) (lf 139103053717661) (lf 3514795) (lf 102816082649251))) (node (node (lf 319495) (lf 516129) (lf 8389501029) (lf 13892812828)) (node (lf 47830836387863) (lf 13758931085) (lf 16980599003) (lf 14228676692)) (node (lf 123705863954589) (lf 123709622493385) (lf 3522861) (lf 123705863954589)) (node (lf 16040452263) (lf 1585320401457348688) (lf 3449251) (lf 16040452263))) (node (node (lf 9887797121271134789636) (lf 125907840344261) (lf 909361) (lf 116559507521576)) (node (lf 1261025489527685140) (lf 53331750363153) (lf 1720442135247568958) (lf 125357748158536)) (node (lf 1876131) (lf 16846135515) (lf 3440961) (lf 1876131)) (node (lf 1499191) (lf 15772475619) (lf 10201653272) (lf 1499191))) (node (node (lf 1433735) (lf 1646665) (lf 2023635) (lf 123156845821996)) (node (lf 120409073885339) (lf 51132995510293) (lf 3178761) (lf 125358553464916)) (node (lf 127005875314855) (lf 51132995575837) (lf 3424597) (lf 127005875314855)) (node (lf 2039961) (lf 8121016421) (lf 15033171975) (lf 2039961)))) (node (node (node (lf 1089541) (lf 516127) (lf 7449960547) (lf 123155503644696)) (node (lf 3422740499) (lf 1053962173398220994) (lf 2039929) (lf 109963645616186)) (node (lf 2214846489) (lf 9076770979996205891734) (lf 3490073) (lf 2214846489)) (node (lf 11068532859376786292748) (lf 1826911) (lf 3424613) (lf 11068532859376786292748))) (node (node (lf 1368199) (lf 680003) (lf 139104127639725) (lf 125354795368476)) (node (lf 84022336846697872777953286) (lf 663631) (lf 2072701) (lf 15033983072)) (node (lf 1008894837821472912) (lf 119311307448473) (lf 3473719) (lf 1008894837821472912)) (node (lf 401455) (lf 1585320401323032608) (lf 3219847) (lf 401455))) (node (node (lf 112710479093893) (lf 125908377182341) (lf 1657385143260282928) (lf 126455112319016)) (node (lf 10805780631) (lf 5839167571) (lf 17249009888) (lf 14228774996)) (node (lf 1876137) (lf 14698569883) (lf 3547567) (lf 1876137)) (node (lf 11437512784544503578646) (lf 15906676933) (lf 11275395112) (lf 11437512784544503578646))) (node (node (lf 927837191354318982) (lf 114912455614661) (lf 137455464104146) (lf 138550008840236)) (node (lf 87971467575436) (lf 1531274456545656852) (lf 3326221) (lf 123159664394326)) (node (lf 1384489) (lf 123709890977949) (lf 3490135) (lf 1384489)) (node (lf 137451705688234) (lf 843849) (lf 16643981319) (lf 137451705688234))))) (node (node (node (node (lf 548899) (lf 1024059) (lf 991333) (lf 92369177608216)) (node (lf 3288473609) (lf 972891882211803272) (lf 974935) (lf 12214460470)) (node (lf 6375612447) (lf 120960776315076) (lf 3293455) (lf 125359358771296)) (node (lf 25841543503907) (lf 139103322218709) (lf 3277151) (lf 25841543503907))) (node (node (lf 1122437) (lf 4228309023) (lf 16040943787) (lf 92369446043676)) (node (lf 46731190542357) (lf 5436448781) (lf 140754200477912) (lf 123157785346106)) (node (lf 53328528777233) (lf 136903762043093) (lf 3227943) (lf 53328528777233)) (node (lf 1433647) (lf 6376087639) (lf 3359091) (lf 1433647))) (node (node (lf 22541666230281) (lf 1859779) (lf 1957999) (lf 100066832859176)) (node (lf 6715326495144419672198) (lf 1695943) (lf 140754468946140) (lf 16643981379)) (node (lf 1368227) (lf 9150593986187843240136) (lf 3522875) (lf 1368227)) (node (lf 401449) (lf 141302345441441) (lf 3359103) (lf 401449))) (node (node (lf 647185) (lf 56630687899719) (lf 1007667) (lf 11543273516)) (node (lf 1269787) (lf 14295916691) (lf 3285391) (lf 15436734566)) (node (lf 1026915284316078212) (lf 53332555816989) (lf 3424585) (lf 1026915284316078212)) (node (lf 1499305) (lf 1108016365720846534) (lf 12482723847) (lf 1499305)))) (node (node (node (lf 1597573) (lf 1423205655862673436) (lf 8120999977) (lf 10201096216)) (node (lf 9731940489) (lf 1679555) (lf 16712130791) (lf 123157516910646)) (node (lf 10671579287) (lf 12618104419007622332438) (lf 3277077) (lf 126459138850916)) (node (lf 102816082665643) (lf 139103322218653) (lf 3408225) (lf 102816082665643))) (node (node (lf 1613957) (lf 105015844192414) (lf 8389501035) (lf 10469531676)) (node (lf 1237015) (lf 15906513101) (lf 1007707) (lf 138550948364346)) (node (lf 6509830169) (lf 136903762043081) (lf 3522857) (lf 6509830169)) (node (lf 11745452199) (lf 1008928926708908190) (lf 3375481) (lf 11745452199))) (node (node (lf 6198790635083801870468) (lf 55531042021381) (lf 7449960495) (lf 109962437656616)) (node (lf 13745439023113) (lf 6510223437) (lf 1720442135784570974) (lf 116561655005256)) (node (lf 1384611) (lf 104576584825608357357961242) (lf 3350935) (lf 1384611)) (node (lf 3691405347) (lf 106993846205060452603936802) (lf 3506559) (lf 3691405347))) (node (node (lf 1433745) (lf 7896134315035445444742) (lf 13651140118577370775602) (lf 13892943916)) (node (lf 102815008792731) (lf 8043744303020015894674) (lf 3449251) (lf 16913129596)) (node (lf 56628540153895) (lf 68725987057749) (lf 3342667) (lf 56628540153895)) (node (lf 16711606441) (lf 1108016365720617126) (lf 1695879) (lf 16711606441)))) (node (node (node (lf 1597587) (lf 4228309023) (lf 598057) (lf 13892780056)) (node (lf 1204243) (lf 1794243) (lf 16577781943) (lf 138550679928886)) (node (lf 14966579351) (lf 9076798002144061571270) (lf 3375385) (lf 138553901154406)) (node (lf 129205167055019) (lf 139103053652125) (lf 3539297) (lf 129205167055019))) (node (node (lf 581639) (lf 175926021586976) (lf 8389501005) (lf 116558702215196)) (node (lf 47832447000599) (lf 15906611405) (lf 16980598971) (lf 14362001475)) (node (lf 88521223381137) (lf 136904298930389) (lf 3359031) (lf 88521223381137)) (node (lf 16040583343) (lf 1585320401457348640) (lf 3506553) (lf 16040583343))) (node (node (lf 95118293082253) (lf 125908377215173) (lf 7449747505) (lf 117659019165736)) (node (lf 1261021641035644936) (lf 6510223377) (lf 1720439936224313406) (lf 126457259802696)) (node (lf 1417385) (lf 14832853147) (lf 3473729) (lf 1417385)) (node (lf 30239992635415) (lf 15504007331) (lf 10469212167) (lf 30239992635415))) (node (node (lf 1433759) (lf 44535120453701) (lf 2056419) (lf 125355869110316)) (node (lf 120409073868947) (lf 1531274456545771588) (lf 3227913) (lf 126458065109076)) (node (lf 127005875298467) (lf 105181121531399715726917660) (lf 3359063) (lf 127005875298467)) (node (lf 136351657033880) (lf 6913040457) (lf 15033491552) (lf 136351657033880)))) (node (node (node (lf 872488965) (lf 4228341815) (lf 7449960491) (lf 125354526933016)) (node (lf 10403111059) (lf 1679437) (lf 25233924214) (lf 12482895930)) (node (lf 6509830175) (lf 9076798002144061472918) (lf 3522841) (lf 6509830175)) (node (lf 11611234445) (lf 6510338139) (lf 3391851) (lf 11611234445))) (node (node (lf 1630343) (lf 811075) (lf 139104127590605) (lf 126454307012636)) (node (lf 84023517546408279781031942) (lf 647239) (lf 1711436586065690716) (lf 15301640259)) (node (lf 1335331) (lf 136903762026649) (lf 3506487) (lf 1335331)) (node (lf 3288703017) (lf 141302345490653) (lf 3375485) (lf 3288703017))) (node (node (lf 112711552966797) (lf 7822338331541218279556) (lf 1007735) (lf 136350717116456)) (node (lf 10268893321) (lf 6107603027) (lf 3195139) (lf 14362992726)) (node (lf 15369314437) (lf 9224371956933029675162) (lf 3178821) (lf 15369314437)) (node (lf 11437512780695877238806) (lf 129757741859012) (lf 11543085063) (lf 11437512780695877238806))) (node (node (lf 1187857) (lf 972891882211819716) (lf 991351) (lf 102266795671606)) (node (lf 120957017759898) (lf 990910679573217476) (lf 3162383) (lf 125358687682646)) (node (lf 26940786663433) (lf 139103053766869) (lf 3539287) (lf 26940786663433)) (node (lf 137451705688218) (lf 843817) (lf 16644104312) (lf 137451705688218))))) (node (node (node (node (lf 9518817198302440767492) (lf 368669) (lf 827465) (lf 94568200896536)) (node (lf 5435957257) (lf 745549) (lf 974903) (lf 13893025846)) (node (lf 6375596055) (lf 1761367) (lf 3326223) (lf 126458870415456)) (node (lf 58826892337187) (lf 123709890928797) (lf 3318163) (lf 58826892337187))) (node (node (lf 13221568645) (lf 105015911309487) (lf 15772442795) (lf 94568469331996)) (node (lf 46730922074117) (lf 6241755205) (lf 2056315) (lf 125356808634426)) (node (lf 6509830173) (lf 119311441764505) (lf 3375401) (lf 6509830173)) (node (lf 3288719399) (lf 6376054815) (lf 3391859) (lf 3288719399))) (node (node (lf 40133852274697) (lf 1613893) (lf 909419) (lf 102265856147496)) (node (lf 7896026205551489900678) (lf 1827023) (lf 139105000063196) (lf 16644595832)) (node (lf 1400995) (lf 9150593986187708924056) (lf 3195197) (lf 1400995)) (node (lf 3288670225) (lf 8302034753247350751392) (lf 3383707) (lf 3288670225))) (node (node (lf 9961593105864873607174) (lf 98531217785703672605851654) (lf 811091) (lf 13087637548)) (node (lf 10404224882845128286226) (lf 14698602707) (lf 3326211) (lf 16643981391)) (node (lf 1368103) (lf 68725718605909) (lf 3195211) (lf 1368103)) (node (lf 1499289) (lf 1108016365720846502) (lf 12483354682) (lf 1499289)))) (node (node (node (lf 1204359) (lf 1564735) (lf 6778593321) (lf 13087473688)) (node (lf 10805715085) (lf 1794253) (lf 16712130775) (lf 125356540198966)) (node (lf 12819095707) (lf 12618104422856248573974) (lf 3211543) (lf 136354743648356)) (node (lf 102815948431523) (lf 139103053717709) (lf 3440993) (lf 102815948431523))) (node (node (lf 73735) (lf 105015575691422) (lf 7315742765) (lf 13087506460)) (node (lf 30238247673875) (lf 14832738501) (lf 1007675) (lf 13422362691)) (node (lf 6509830161) (lf 119311441666201) (lf 3309867) (lf 6509830161)) (node (lf 12819226795) (lf 1843297) (lf 3408249) (lf 12819226795))) (node (node (lf 1155085) (lf 97926681079912863791333380) (lf 131407344681134) (lf 11274936360)) (node (lf 18143619768329) (lf 53331750395921) (lf 1720442135784570942) (lf 117661166649416)) (node (lf 15369314467) (lf 14967087323) (lf 3375425) (lf 15369314467)) (node (lf 3691405331) (lf 15504023779) (lf 3539327) (lf 3691405331))) (node (node (lf 1695889) (lf 8486430125394151096454) (lf 2056439) (lf 116559775957036)) (node (lf 102814874558611) (lf 1744981) (lf 3482023) (lf 117661971955796)) (node (lf 56628540203047) (lf 53332555767837) (lf 3375445) (lf 56628540203047)) (node (lf 1384601) (lf 9076870067985174806694) (lf 14228185172) (lf 1384601)))) (node (node (node (lf 1597603) (lf 516151) (lf 8120770601) (lf 116558433779736)) (node (lf 1543675923) (lf 1925315) (lf 16577650871) (lf 12482797626)) (node (lf 14966841503) (lf 8191327264458147414166) (lf 3408153) (lf 138555109113976)) (node (lf 1053937981860438178) (lf 9298167940976811344076) (lf 3342691) (lf 1053937981860438178))) (node (node (lf 1122439) (lf 565315) (lf 68726792429645) (lf 117658213859356)) (node (lf 47832446984211) (lf 14832738445) (lf 16846250171) (lf 14362894422)) (node (lf 123705863938201) (lf 123709622493337) (lf 3408183) (lf 123705863938201)) (node (lf 8781505959783715651750) (lf 12986944728738600452128) (lf 3539321) (lf 8781505959783715651750))) (node (node (lf 112710479126669) (lf 125907571875973) (lf 7315529777) (lf 123156577386536)) (node (lf 1261025489527685128) (lf 941365585509941392) (lf 141304224751841) (lf 136352864600136)) (node (lf 15369347241) (lf 14967070931) (lf 3506497) (lf 15369347241)) (node (lf 11437260579116744491030) (lf 7315693637) (lf 10470088732) (lf 11437260579116744491030))) (node (node (lf 1695903) (lf 5436416009) (lf 2056403) (lf 126455380754476)) (node (lf 981871590655615122) (lf 1531274456545771540) (lf 3178765) (lf 136353669906516)) (node (lf 127005875364007) (lf 123709890978005) (lf 3408215) (lf 127005875364007)) (node (lf 1531963) (lf 6913040425) (lf 15301927012) (lf 1531963)))) (node (node (node (lf 1409359877) (lf 4228341807) (lf 109412288176133265261609002) (lf 126454038577176)) (node (lf 14161240211) (lf 5436448837) (lf 17249018103) (lf 13893058618)) (node (lf 18143888220177) (lf 9076798001593970114710) (lf 3195163) (lf 18143888220177)) (node (lf 15906218155) (lf 6510338135) (lf 3285391) (lf 15906218155))) (node (node (lf 1122313) (lf 1614019) (lf 139104127590573) (lf 136349911810076)) (node (lf 118207768879251) (lf 778319) (lf 141304224768221) (lf 15302418532)) (node (lf 2886000675) (lf 136904298930377) (lf 3522871) (lf 2886000675)) (node (lf 3288702993) (lf 141302345490641) (lf 3391869) (lf 3288702993))) (node (node (lf 918828891648401540) (lf 8412634141899923931268) (lf 974931) (lf 138549740404776)) (node (lf 14563877015) (lf 5704933395) (lf 3227907) (lf 15033172047)) (node (lf 1417349) (lf 1810525) (lf 3211591) (lf 1417349)) (node (lf 11437512784544503480342) (lf 1892455) (lf 11543830572) (lf 11437512784544503480342))) (node (node (lf 1140957193) (lf 7969930299079227113608) (lf 8121147479) (lf 12214362166)) (node (lf 120956816408716) (lf 120960776315090) (lf 3211535) (lf 126458199326806)) (node (lf 3288670247) (lf 121510733455517) (lf 3359067) (lf 3288670247)) (node (lf 137451504222362) (lf 8121016393) (lf 16912449543) (lf 137451504222362))))))
set_option maxRecDepth 524288 in
private def p2449825 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12e40ff43e987d211c41f645bb81ea0a522dcc23f060516ce24587dc803317d400c45a78c02169a2d1c5d30b4516862fe85a08b3f178c2cf45ab8bde1aca2cec5f10b39164e2fc85928b0f175c2c3457f8bee15fa2bdc5db0af5159e2ef85668a9b17ac2a6429b8bda0a6a120c03d048116a6162876284e30b14138426d858a09b2137c2c504dd09a615e826884cf0af41334269847209a2133c23904cd0a6e2f4829a802f005c14d400d801a0a6a00ac0150535006635d80188b4f1b2c00c45a38c1e00622d0c6c70031167e34080188b3b1adc00c45938d8600622c3c62f003115fe35f80188af7192c00c45678cce00622a6c6b100310a5614a80188483090400c424384860062146c28d003108fe11f8018848b091400c44e78a9a139a2a5c54d0a95148e2a685228a27153428944fb8a9a13ea033c58700cd001e2cf80068a4b16ac29245118b5614422b0c5ab0ac1156e2dd856689bb16ec26e45478b76151a27ec5b909f914b62ad852c8a67156c299446d8b6611b22b2c5b30ac914162e08504883f170420f45438b82150a280c5930a01142e2c9857a8117168c04545098b4616821a6c5c7069911b62d4846c8a0b169c236441f8b3a107a1a6c57f0699022e284808a8a03142c04540678a0a019a27ec4fd00cd138e2808066800f138c00344e789ce001a3d9c3cf0fb116c601887b2842b122c10a41b5859206d2130c5b104c113ce01784f289ab0cb426a479383961e4a05dc031017505c60198170849f08dc12743a9857e0ea2025c02f009509a601a826884cf00d413340bd806202f23b1c2410ec5097611f825c809b00dc02642d785860b5a063c039018d05e601d8178875b0b1c1d642ed84860bb212fc23f04bd113e164844e84e30904138426d848209b2137c24104dd04461638110813b00e404e47e1863e1b723efc49304d60f923eec2db016a0c2a281c50300cd1f6e13586a289bb137400347d9892a11ea275c36d09d515162ad85448a83171c2a04597895211f4275c4eb0979141e2e38506879b001c1e684e70a9a165a0c7c18f03f508b625b81fa845708b403a822a8faf11e41f347d58e8216b23e1c69f0f851f4e25b819103f51c9e07b81fc874b0e9c1d2874c84eb0ecc13a830888e70f3c24983ee863b171c3934317862e11cc18e47d1892609ac18e45038b3e140a3e7c42b09790d4e1a9835503f91f36352839f0d451d6e16d875b09391f2e05f83188f930b6c17b47c78f8e105c1ff865a8f8f193420086d488bf117c17b47c585b60c323e1c5e700f51f0607780fc8b87170c25e47bf8952134209ac055026a040227ac5ab09e91d6e3ad82f48adb0c6c18e82e707590a262b682888f7b059c0f147bb86461dea2dfc333060913ae27585be8f7311e41f7458f8b1e0eea3dbc36d05ed1ed623182f68f6702c405784e08f6311ac17b451d816a122c0ed45198b661462278c4f10a3913fe27f80668a5711dc18144ef89de14aa294c5b30a511ebe3a283ba8ae30b441dd45698ad20a2228bc5170ae11eae09680d28247048c3d547ad88de0cfc25247ab809203623d4c05d020115ae15c810089cb0a24272856a8f4f11dc128832305f91e962da851b8b26146a395c72b0a311e8e1e7849304d60faa26ac48d09a91226244816d03b11e7e1be879e8aeb171c2ba47a186aa03da3cfc2e306051e761d582e706291e6e1e883dc8f3311241cf845c836b108422781b5036207ea26ac26b0eca11e41f54083810a020c11a411182220d641d644d385b60c2a22ec4d508ba134a3cbc46108ca13423cac47d093915ce2d985728f27121c10e81da8f230b6418c47858f0a01ec076822903f91e160c687848f1f09541ee478d84d60c7a3c5c15b0f13101430e478782aa181a2b3c56705111e1611381fa8f07080435647818e161dfe10486728efb136c262477b87260b8417f4779845e07f23bbc39f09a11db60fe81ff02161db23bac2090cbd1dce23c82fe8ee311fc24e476f8e8216f23b6c1af00f51dae1e783dc8ed3101432c44eb89d616bc24e4767840e19ca3b2c26b09260c6a3b1c48d091e09c23b0c4b503f916c611f8241050116662e0859889db0b8c17f42a989da16c424e426185060a0415482608ebf0b6c17c451f8b76147a298c5c10a611d7621f84c28eb71ca42d746b38d6600623acc15b0da51b6e2f786db00f51d5e17280a08b3716cc2cd46998d32179c00c475586860cbc3804753891a12923a8c7410b15149e39685268e9f044407b45358a6a171c28a474d80ce0a2427f85bb0acd1d2e1c382fe8e930e4c2624747870a0bfa3a2c5570b23164c2c8473385c20c6a2e2c2350e66171229fc4f10a7d1d0e1b7812707691d062e385c48e7f071411a410d896a11ea062c3cf07cd0276086809d01891cf61cf83b48e770e4c26347398b9614e62d985388e6f172c2bcc5b30af11cd609682348e67171c2a7473185c20c5228bc5c10a2d169617282fe8a0f169423644f380ce012c27e85b909e513a603384e90a0d1cbe2e085be8e5b171c29a472b8b66154a270c00700ce13742dd84fe89bf001c27084de8ab313c42ac47298b8215c2393c53503b504ce09c813300f50a5e14b8018874302d4186421581720e8410a8725861611ac0ed472387f21a42390c25505f91c7e20283f90e191c76202868e8e371aac38cc2010cf1) (q (ReplayFast.packedGroup 6 0xc7a09ec44108761ba40a8810101fa016435f80f10b41048e00687f281170b7c17b40018002074c0fa403f8d3e09fa000c03f0d5a0004100867a8003000409e406f865a1292000c55d0df2048c10881cb0c461bac364800102fe1474381832d06561b64385812d009208440e584870f2601bc0ec823502d605a42a985550a32036405381010b62013c169808a82ff188c37c853d0a1605fc385832b067e1c0c2d9839b0792040402a805d05ad05fe396854f04221fbc3114123824604f610186408247157425180018332188c00082110396122438a851d0e06121c3c981d9015a059c26a8099882a1b62037c1cb0422121c0bf81d8800314e42e5872d0a9e14f4285853b09de14dc39485430422188c37585ff090e12bc26784d1000214e42e58487042212bc268839b099e1cb42a7853d0a3614dc2a180f90396188c37585ff03a604b41cf83a3073a08d438181c30372123c03385030a5e148404c81f9083a062c09e834b0b4d00fe037803f02461a7c305824f04ff15ac3f1424f89ae1a940968487042e071411a854f0e5a1d041fe84150d521a6c24686b108ca1e5c267839b0f9a111419687f6824709fc30b855d0c2a048c25181c5095e121c26b861b0c2a184c2e8860d0422072c0e9824f0a6e1cb429c85430a9e172c11a84cf09a204bc08e844508961124223839b073e0e74274861f0512186435b829d050e03f4072809d03f20c5c18c82c303060f8c23b843b08510a1e26784490c3e1f9c143424f838a12bc24384d70c36184c2e88211039612243c981d90c3e02b40b3816b050e173c2e685590a1608d4097811d09d2158c34082db073e093c1844681815a186426a82ad882a1842143c48d09ae186c26784d1088a0e6c1cf82ad0c31048e2b5812284ff09fc143855d80b20402143c4a309ae08440e58199050e14743b186dd058e0b143404287842214dc29d853d0e5a14e42a1872909de142c2a785cb0fae084424384af099e13443f7828686970ba407e809d063102660748099015e034a143c2c1095e121c10885f3000307142258449088e08d408d812909fa019c28184e90aba14bc2c2856300020ea416d80b5061a093e20a82668003072c1438349069607e40c5800102d2060402480d10812093c17d47d78fde1bc23b1c2110396122428e84d7090e12bc3c981d9015a059c3b187ef0396084424381d902ce1e4c05684890a3a1ec637d870709aa105436847638d6e153c3a084cf09a211141cd8763098e11d423b831907ce1bfa3b1c6b70876110421f82c30dc3102437e445f859a1d32161c317063200f417382e9002e090a156c7d7063109fe26284c908ee11bc25884b3088210fc156856b04fd0ab610881cb058e0b0c16283c9038a1b8409682350a9e1cb43c9851d015a1f8213fc015002e10242bf403f80de09fc315869f0d42182c09080a5007e15ac26b86a506de085c0e282350a9e15442a985570e5a1ca428c85910f62117a13fc27f055a135c10881cb04061d8a156c06f055a00fc2b5c4c5099212c4259844100190ab6101863280df01bc3598029020101be35982ad051601bc02f8100855b1fa415686630c16085c0de856b09ae1a940968487046a153c396874107fa1054354869b065a1ac43e687968ad7131426484b1096615ac3ee42ad855a080430342ad8fd2084415684d70fd90ab610884c50992129c25884b3090e1fac39685390a9e172c10084d107361fcc15683c90fe11fce00a80170acd1fae10881cb0a3a0804338832d0fd51fa63f486070402182a3f4c7e909ae1fcc33186a5037a04b42438217046a153c396874107fa1aa424684150d361ac42328797099e0e6c3e684450fef09ac1f287f588f20c52358c51d03b2076c35886a285e70bcc1dd47f384221fb63f8854f0e5a1fb410881cb09121474243879303b202b40b382010ce2135433b47f1840219cc3f7c12d0e7d1fb610087eb882a19a23f4c4c508de12923f3c09d01f91b2e15c84428d871a84100866e8597131426484b10966110435f403f807e1f9416586c30d96190410186ac8d971b2c31581210fc6135c352836f042e071411a85570b2210541da869b065a1f32365c4a304061b2a01fc6c3007e1f9635587d9840618fa01fc03f0597182c13fc2030c05048e26284c9096212cc2208017002a168a01fc7d90c561ab405281210fc6135c352836f042e071411a85510aa6155c39485190b220ff417d812301b20eec1da86a9048e1a6c01f82cb0f9a09ac13f47e3898a132425884b308821f7600b80150d311f660e582110406190436584d70ec718e40968487038a08d42a7872d0a3a12243c981d90c6e18f4056816709aa105431846cb898a132425884b308821b1e00b80150b0d117e05280d901a6010402286c706de0eec17d82bb046e1aec22f81d88d8f1ae436f86bb0ccd1b0e35082030c691aee0b586ba8d7f005c00a85a08d7705a42d8458f8a32163a340c681062d1ace3598627040218aa35bc48d091e1bfa359c203040e198a358c0ad02ce1352340c0ad0f25199e24381d88c971c1420686568c5f193c32484e08c1f11dc17f45f78d721b7c2f984e08bdf10b43a6458989d216222f6c7d3002917a61a9839101de005425b81fc86bb12e41ae45df862e0c64249826e8baf0f4423d45c7856a0ac418145c1897216ec0fe447186aa) (ReplayFast.packedGroup 6 0xee2046c08d03e21054323408d8aaa1a6c0f6849f02f60ff420486a90d4e0a4404681e109a902360e2808d0d4a10742e78559105a04b42b0441d811a1f342ae845c852307b41fe86a908121a9c1e7869b093e023435285e50d2e1a74222844b08a20f94131826b0d461f342428291087e0f7412382550d420b6c18485770aea15e4394858b0b960bd41dc84e506c20474097841c8e8b115422f84ab099d159629e85390a16172c40e42918cc60704148856183e6182a148c12d105a1d141dc425d879e0a4421c825d07b9142627e84f700a1114e229823488b715640e0823485e708d4284845a84f304b416881c9008e08d42a985570a3215942c880d905e609e220ec4850ac21d3413384ab088e1072417c4ab105d15862b1856109d21714225845c90670b6c18440bb843206ec11a409b813602ea418c2e105f920be256874c905713fc2a3820c90530f4c23d482786fa0bfa22fc2d508bd209605a88218a3a11ac185446788ce0f6240ec30b08c60b7a12ec02d04b907b60f6855583e2191a277c745046907b60f686a10aaa1024353881d096611d61be84c48497123419c84a483db092c0f6843f07e907b635981ed07eb1024353403f807e198a125c2ef03d219f40e2808d0d4a179434b869d0992130c125835f094e12cc3158399042e121c093829d046a153c2ab87410b22133c2688447089609fc16a83ba86831ca417b424b8d3e13242618381072a20920f6c1ed098a1324259881c83db1a7c1c08395103a0b0c25884c2811b135c413808d10521a82046c4d707ea1aa424684a5067e1a6c046867d03da191c277840f0d4d023626b83f50d521234252833f0d360d0430582830d46074c05a84ef0d4e092c26b82830bce1234252833f04da1a6c1a0860b0d460b6c0f8864700920234052862b071a131423a81b387d605140d944ef89ae0a0c1fa86a9091a12942f3833f04da209c21c83cf09dd0fd626b882b067e1a6c1fa88210d4d20ae26b84a508de209c41584c490530cd4414482d846a157610b855c90571a7c1c4838d06f20b0c21d86b290530e14262869f08ee12cc25882fd05620b0a413c4d70d3e130c26484b309620e24161482589620b0a2aac4c3099212c42aa4823861614bc06945558d3e0df42aa48218d3e208425984b1103a0b0c1c484c89043131426183791039207e1c284d70989207634f8439087a0b0a40dc4d90ea515561c782c287b70c0c1ed84c68a1314242aa48198e5a076240bc48f064a1cc2409c1ad1025205607781fc901f147440785b29027052c0cb4811895e1ab228bc5610ad1133623284ce865707340e784dc85f312141cf84cc836712341f583e5036605e2141c48f06561292046c2f90a2e0352013c32904d609f41418101004e0232407c50b0a7920360b18566901708740e5853b0e721472404c2b30201201e368826b0df50236046804c900b015408047d58faa1342401c0b101a51f9e24a83d502ea0f9a0a1c507028607e21b8c371086a12f211dc23b046e0bd2000c7df0c8e0004202865902c21f9a400c4b309211e36249878c8fbf104c00046bb83b21aec0ed46ed8dda005c00680150b4d089622287de823f011408f80d88447089411184fe868f0c7c18c826b068d0d261a482f706eb0a9c1ba47ff8a02072c33f47fd86c20ed23fdc031005e035a3fcc2a1053e0bea3fbc243048a11ea2c1c2bb057e0ee2272c2cd06d60eca153c2f7054e0be21bac4e50b060dd22c0c34909fa140c2c0858507520b6c3af82f7054e0dd23f9c34907511fc611d823705f11fbe24984d48fdb10fc26347eb808a04a406c434d838604a411a41078236041c069434985ba0d2417b41c78256071a082c2dd06c20e741a641038206041426847e985820afc2664501847608f428341c7808a071c16a8500844312bc1d18220843f12bc10f87e38896133a000c0010c8e1f8c32f47e78402190a248c65109211f8e10186250402190c32880fd0202054402e80590af603c400a81a30962131a3f0c7930a6a1eaa2a1c487016a0e7c2a14491801a005c00a857a84af084c12b40018002124438b87d783d21a52248c4910fad1f76224848309991f661dc845508b9088611084d084a7094c1ee47d78d561c64355813d0fb11ea62428700827b1ba409e84b109661ea4143413d827a131a3d1c6ab02c21c623bbc4b10872131a363c00d0d8d1d8e018802f01a91afe22283e48b8b086410d84e289231244000855d03d21712358c4af04260b7a340c12d024218e22e2c4c9098a12c4259856b08820804330456b8d0e005c00680150b3d01be247806e89230004248855d83d219f22a1c2db0f560c2c297c5750a29124600084d706960714297848d09221a44346812d0426171412b452f869607a4297453b895e0b7a12bc4af05ad07861e7832d04d61e8c1f2803b03c205dc0ba8765089e0ba414b842104ae0f72297c1c509ae1a3409684af042608d42a7874105ae105434886830a5e0b7c345452f89aa146e204868e89df0f941f581b3089d135613583cf0f4612261f281b3028a05e220ec4cd07c71cdc18443c986c20dac144434b83d2182216fc4850eed0b5e2418449099d0b2e271856104cd0b0e00687dc850f003435f418b8dd215ac165406780ce140c2978521031603a40fc427f873a0e8c3a6424f808a04ac06c417f8f72))) (q (q (ReplayFast.packedGroup 6 0x7b23d3c64d07f6196a347c68f0e4310241fe870c8d1f19641f8865a8ccf1024218c4150da50cc6198834304d90ad626182b509890d8e07e80ff011e017a10ec21d0ccd0abe1be838f0ad5022e051808a855712d43bb84c7087a15aa095c12b008a035a14ec4b901e607f2116c42304590a1617487ca84a704dc3e04091842e084c33e84b50d2a12dc25c856b08ee02441af836d0d1209441814091842e084c33e84b50d2a094c4108091073e04b425b84b90ad6129c23b83b50b1a082c394872f0c5212f4142868904a20e44181428585b60f5c17a425381220e7c242812d042e084c33e84b50d2a12dc25c856b0bc219fc10d8219094e0a1414e83b50b1616343a0872f0fba20943e78252853b11dc1af836d0d121c8419c849d0d250a161cf85ad0b6a1d042c882f9076a0ee4223836308bd024610b82130cfa12d434a80910d1e0824060c1610cc1024610b82130cfa12dc25c856b096a1a5441687a7025a0a7434285e10cfe086c10c80910d2611f424e85970b6e16d421884f10b220ed41dd839d04fe156c043850f01ae036404b80bc8123085c109867d096a1a54064820b041218a43308217042619f425b84b90ad601741968477075e057c0a8859f01de1a8405080c101f60abc155813b01220a123d3c35f06da1e9c344482d842e1a2a412c2170d21208610b868e903b085c34a475b8f0619ea29ac0d70a6a077a3a2c0f301fd0d76079835c85770aec3a243498fe20d2223fc47f0eb503d600780f48fd700ec01e83e88e4b0b1416483e88b030afc2c04349857e0d22319c4850c651076160841c88bf0aec22f448b89161c92046c03301191f7e245882484ff0afc13f47db82f61f7a317c5d90c5d03d625c80f4820b12b40824253879e094a376c4970dd9048e336812285871a7c16142878dd20a1a1e3c4b7078d09c601e827084df00f413746ab804e1aaa3eac0d50fd6010441647cd832207fa3cdc43b09851cae39580d28b83154c11a43578876132208bc11706ae0eb22b0c39f101d03d607a801300160a642e0856103fd1d7e12a879a84db00f41364747896a131a376c2e901860c7a169c2d3025e0eea363c2d307711a8607780fe8c670e7c16f8463061118ae088831e8bcf05340ac82428bcb0c0417f82af04bd0d06093836f0681091e123875e8b53083c35f457986be13122bbc1c10ce915860d781968aab108c0cb4223890e088c27f83a309a10d061a083b482bb103c382414f879e05740a7824107d5138631986c689ab11f43ca82170fa9129617083210e8d0fd63748439087a0a1a1f6c49304d60fb21e3c4b509721bb21dfc017074b0054006829b0fed0d961b2839d07690d3616883b28623009c3558311080a1a9a188c0270d56056c16bc4130c8d09ee170832505fd009e0138554811b05ac0b484e0804f07a433e821704f61a840138263082a1a6c2b081e90cfa023435685e50d2e1a7416b83fd0d5209ac3518487095202d43e281df0afa15dc2bc816b0ab21cbc2e5834d06e2133c3df844707490b5e0f4867d090e023435684a904f61a8401384150d3615842f286970d3a14dc39685390e5e153c2e58371069a133c3df82d7088e112c35483a50fb509ee1df81e90ac2179c01385a9082a1a6c19c867d011a1ab4254848706220fd435182710f9a02d40e2827b03be059c1e3854f0e82133c222820b07ce18ac23c874a878f07a433e84870ac20fd435180b5011a1ab420a869b004e0ce41df83110f9a071413d81df02d614741d385e50d2e1a741a6820909fe082c331832b0c56006c0a8869905ca1d2a13dc72d0a9e08d410581190c560e1c1e3827b06090fd60f4867d090e023435684a9077e179c01385a9082a1a6c19c826b05c21aa418c80ad09c90c460f4867d090e023435684a9004e098c20a869b0ac213442e785cd0a7e142c18886a304d60ff43544311816a14742358310877f07a4013856104c619f404686ad07360efc16c82e10d46122c05a83110af212a42e584d0877f179c01385a9082a1a6c19c84a507fa1aa413586a305222072013c4150d362084351848f065a129401382e1102e163c148c3bd05fd009e0f4867d090e023435684a902f62084351848f082a1a6c1968027062a0c6c1cd80ad09a2173c29f81df02da1aa426a83f4804f1a840f4867d090e023435684a902f62084351848f0ac2032420a869b065a1294148839b09a217342c888350d4a0ef41df83c107fa082c35480270c5520d60968834852320843518479011a1ab425481e9091e105434d832d0cfa0c5c0568487052213942e786a90a7e0fac0b381de906b0db41da482d865613fa410c1e90cfa158405a848b011a1ab425484e50d52123441081df02ce0fac1e783f4904307a42b0808d0d5a12a420a869b0cfa207424580b509ca1aa4246833f0bca1a5c34e85370e5a14e4397854f0b960d3426787bf0522082c223844b08f218ac1d2874b06e21a82272c16d09ca0b5a40ec08d0d5a12a40f4867d0ac202d424583070d4a1f343a8c2df0b9e173429f850b10411ce609682df01ae13c42e7430d88d60c3235fc4d10ea20ed22c7c2e1064a123c40b8733022a0bfc2aec34f0759139639c81de89bb028c05384dc88a3163c06c441d8896111c3a6434186821632148c2d7099e1afc35441ed8f7e1cdc1874175892a05d40f141e185a2) (ReplayFast.packedGroup 6 0x28407d80fd08ee22ca11cc3070f2a16b42ba8741047220cc16f82bd04ce12ac256887d0abe0dac2ad447383ce11cc10b88a70d251bf634d82010cd111ce2398755059103c6249815f02a21684174886b01421aac07882050e2e1b94414885c8c5705840b18153116911ce1ff84730c56103437e462b865e096a239c1e7114e0c4e06f80e103ce05840b18153062619c42ce820104121a8c3818799096a03bc3be80fb03fe0e54445431381be124c1e787950b5a1cb43a088b907360c4c31584cf088a11cc120886b0d331d6c10282090cc518ae25384a908f60ba42d3431389260f3c34c84cf088a11cc189824108f61b942598015072a10f443d4473892618ac18f84730076090a34cc493079e119425384af03b211ec0b382e9062621b434c48b989260f3c26a879708ba129c0ec844508f6059c1898472914f1a2c1978821882e1a0a1ffc3ff0e26104c32d479981de205423b80a087ff079c1ff88b7114e079c410879907ee1c3a453c1e707fe038445348b7873e1914329865d042e22da453c8a702c2058c0a98799116922de3ca84d50b5a119439685750e82076441983e108b922d62d086790412080438b86ab01de12d407d80fd03fa22ce0ff82b7111706bc02f806b045d0ffe1ff871311161bfa1ffc3ff11660cbc3aa84010ca922ce3e386d69163058c0a9857a915f058c2cf48ad842e084c33e48ab87e61962410c21710420fcc34943ff882a0ffc32e462b85d218ac05048a982c2190c0b18153040215ec323886b85d221aa453c20f042e084c33e81610cc208240b181530d2a167c25a88148bcb17940168300914b10cc38248a389b61314261822d105111fe10186a486b7082c31c42ed86b60bb220dc39f0dfd09d62bc82db04ea11fa04dc09b0835045e088811703f9228620b8630913f082c31f489d8726183c3be47918f220bda3fec39d0ff9226e1f88658911f0e7c4474899829a056400c489784161c523acc7590daa102c386475987fe0fcc3ac45b9848616e244ac44908b91e663cc849c91271c0c1058636911f0db444748918c7e0cf431a488f8f7e08ce11983b4911b14442e247998f3216b2445c32f0f8d22261c080fc910f082c385488584061a62441c2050d492206381859d0412057c33846c78b5a1e52092c1250d8d21fe3ee823488370ed415083610ab5026e3a084ab05f20b7c20d821b0136141a419c39f10650b2e15e82ca84731d042ba82390c661ad243ec5b50b2216b43a08575073e0b7c319847f076612ac2568267053e145a43cc631082e1892295c393020212c425988790a560964159825e90f7136c2644879896612c4006839500b7016c080486d88e6136c4364877823a0ed243ac4b5098521ce22584fe901311dc25b84b9050e0e44404830290e312c43a4c43b0e911bb617480c301420444376486f829a05642d0486d896a06d4261486b81de0282433c00d002e219a242c4850df521a6242870290cf00542d1486587260c12431c483090e1a42430c7ef0a35217e24384850d152176080805d050d0e961c483a490b7102438747f588121872194c32904d61fd41f54859801e00242c948578882065a42ac381072a15aa414c381072a0a1a3cfc38f077d1b4e20884050da51e3e1e782550f1e1e7c21c843d1051042607e80ff0212023c09d485385d211ea428c32104b220c2414c00d002a005c2ce43bf802a003400b801884b7105c20686d284b3096c12c829b002a005c11f407780ee0efa006c0770019005603b80148bd301dc2f445ed80ee17b200bc077002d15b603b856c8edb01dc3b6478580ee1e1203dc07700f504ce03b81328f37044418c47258132197a1d2c07706a60e922bcc4db0af11ba61be838f050d113e21e84c6836306c422746e5896220a236ec4b109660a1a34fc2e706b91a1e0c5838906f20a1c30ac4b10f35159625286f6897f12fc23d436788121c12164c4150dad0b1e37b863f07261c5a150c3b505420ee2149c32d0fa105fe1c9837d071e138203bc0770906121c37282c70d0d01de0bf86e900ee1272145c39f0ac901de03b86e902ff07c4164407790a21a1c03b869f0b5a1cb410881cb03b2059c0ed80ad0e820b2412b86e502fe1b7428e861480ef2144164815500ed01e601084f280ef0d9c14583c700f201dc149822f03f6204c39283f90dc921460f282c88c2b07bc30a474989b6130a336c4db0e910d9e10483670cd91946117881486cf0554164c3670ca10b1e1b3865102e61c92162c43309d505fe16282c7059205fa427c42b033521360cf84c686cf0d9c20986e8909705ec0fa484982a6058c172824286cf07a41b3484785b60e7c1a0436786ce0ff4372436782f60d9a422c7350a9e1cb42ba87de8297052c0bc43ef8fea0fba421c12f09d114de0ce80fa88c306740ff43e582da075a10ec1cb04390f5625a81fa86cf0b1403c82c9091a0f9439283d502f105fe249817e83bf135c1c684c483af077c23081d6820712a429b872d0a721cbc2a785cb097a08d4267836702061072420c6530de6103437b483f836a20f624683e687430b6c1d0483b8812197a41cc8390da6105432c48398812101c326483788121c42416c70f08661c5a412c4130e2d1f760e286568f9f12a416f47cb8cce101c32c47998e821e620f6c6570c9a195432f86450cb618141cf8265016a)) (q (ReplayFast.packedGroup 6 0x49406e8637073e02fa06ec03b0c4a18fc06e840d0c75037601d86250c7e100431e81e70fde228201dc125042e079c01d80dd0ca6197432a8795073e22dc1a185ad0b6a135411c85750b22129c13a40dd8076049410b80dd04c21bbc37b86f901e303c43e74261842e098420987010e2e1c3c16d84a906da1f3c2e487290e5e0bd41eb84bc84c3104c38b81318412042e0b0867881e30aa42e540dd80760494209870103ce216c10b80dd0b9e15640a9816102c619e40de8235023222d206ec39f0d620b7c22e86ab094e11140b0877d072a20a40a9816307a210e421485a1032a03bc40a822f015601ac02f80fa817f085c244845d0582037201dc1250076197424e85ad042e026c05f865902160e6c1f9865b058a03c2085c49d0b5a1d04396821709a21e5c22e84a7095e076c32380ad0892196c08b80f18816193205fc8b1017e22a206ec21709a21e5c22e84a708c612ac25681d90efa06ac1af83b3076a0bd414f810b051100ee0928217013600ec37b80dd0e2e12a41b6813104c21efc1cd80f109260a1418ac209023a19e2130c7170b92073e397882d097904c628986a281bb079c092803b013614ac06e839b01e2124c20a86d704d60c5423c83fe823b05440af85a081e31c3c1fb871281bb1c3c10b83f70e26103c36b826b01e214e42e584d1094e12bc355811701ba0984016828081e309ac249811d0d561e4c056856d026203c438d411d84d6085c36286e7096a0cc408b8679015a03740de81db067a075c0e785cf0ab208d408e812f011a006c130452b8f46144e250824182a6058c2d0403b848200ec42086f904b708240b0866e8077096c01d8840858b1d04396857884b7100437a403b807605843614241824a085c04d8795080216b439687410482144c16286d50dfa0e6c2bc825a858b144c3ca85ad0e821cb420082170a560e6c12d85790e2a1c3425482c48a571e542d687410e5a100410b87bf09aa1e5c38a84a703b602b408b825a8a271e542d687410e5a100410b852b0d36144c37e839b0af11a6e29584170db2081434d46fd8e2a081435446d5842e1efc40884d48a5712840b0815302c6169c286c2090acd09063ca85ad0e821cb40928401042e026c120825b0a1a144c1cd852b0af309ac23f87d08a5710041a04513842e13543cb845d095e07640ed84450d52059c056849304d61ee43b2450d842e1e542d6872d0e82100425a834104d6045c23fc0ad06790fbe0a8815f0b250d06206870c8483079c200809b04821fbc1a086a90402058433b434189420d32120c34102c200ec20b86fc80770f3c24984a1021a054c0b18241048600ec4364341880209bc36a834107360c5c05f834d82a6058c2c943418f2a16d42c884d5069a129c2bc433d8926075c0ed816708ca1e5c267839b088a0fba08bc7d1022e1d92092c1e70c8a02a620986928137026c054833d024a18e444382070ce621c4189877d096a11fa189c37d0f3d0496054833d06760c9c177809b03ce0c4c1a0864f0c921764322865d0caa19341cf8217024e135424e84650b5a16dc2da872d0aea15642c881d9042a08d409282a1034e20ba1a0c1e701520cf4193833b01360bbc189850d0682144c0938217073e13be0e284ef03c1144e20987008683104c36b431390f22242054c1f30152026c31c8709040e19cc0b0864a8153026c0f380a90c4a07cc32e85130c9a081c3218161062502a60f980a8865f049c39f42d386de0e7c1da85950ab21cfa085c11d1085037e31882d3021502a604d80df042e104c37386c50dee18fc1b78127065e1c041cf82db0e861afc2c5859508ca1cb42ba85590682085411a80a9038602da197c413065e0b22244c0310066075a230c39909b60ad206fc1e70d261a2431487950b6a16443a1839f114d026e04d852b0e16082433980e101be220c0a8815f0911026e04d833d064e079c29584610687191432e86550cbe0e7c1a14461867a20cc10b8461073e104c38b87cf0b9e173429f850b0412122c33c80ad040a1aac19e815f01c221f2351c2050d5511861938703041219c410286a301c2037c0a8815f08c21672419c33b067a1432410c15f0b3d19b60a988ae8a5714ac04d462b8efa158e3bb847709660964181452b86760cf4070852b0cd900ae015825e836712340d945138c8a085c32e865304e60cbc32a88b7047114364108692894302fc435434389521352198c4b50efa1d24414410b89520dc420e40ab821608ba003c0070a1a02aa0aec29f05e9026e0f3809b0a260d0c19884a10da2195c201870703660572289c09b09a7195c20987088913118400c447381e622221ffc48907d50d1610086a4813707cc04d4307887619820d9c3cf03650af634883fb0d05026e1ff83df03ce026c32286530cba085c15e8307047209cc1a242bd81361954197864d0cba0af4189c40b0cb10af604d865d03ce191410b831307fd026e1ff83df03ce03242398307073e0d1413982bd042e086c10c86930bc219fc342868905b61e542d685b50aea1644269883304ce0b2c2af8563025e144c04d42bd88e60c1c1a283ff01be03840f382bd0c56216a43ec1510b42118607780a101f611dc230485d84021aaa3adc101098e0ae402f40b783b2076c05b808c8eab11140b383e8857b09cc1ef8239081a1bcc0b086c302c6054c2d580ef0f32) (ReplayFast.packedGroup 6 0x61c0cd842b05520c420c5c12d093a16d42c883b5073e0eec2c185af0e52022c2db84f10432086c10b85c50a2202f43d580d7014e062c0de827709e5062e096849d0b6a16442c1821b043213fc2d78729047616dc278808b076a0e7c10b85c50a2202f43d584dd014e029427e84f7077614cc109820f03160a94151819b03060f54188418b847609fc0288187085e066a01fc0790426062c1af84db098a12d401f418b82f204b42b980790426083c25d815d0d5619e43e984b50ec21df41aa882908c1057610d8217025a12742db85af0b6a13c439485910116160c1da83bb073e057405280d301b202f4043888c82bb04b424e85b50b220ed41cf83bb0b5e1ca404585b709e2086c109821702ba021c06b80bd041a151c287415d825a12742da85910b06086410d8213105501e60ae82cd0c7e081c0ae82cd0c7e0dbc0bc80a50dce04b40c585cf0b9217342ac84f10e52164411a80bb01b20bec16082150ae2071403c418b859a136c33c815d0c7e0dbc0bc80a50bf61b14096831b031615442a985570e5214642c887b501b21ff416083bb08ce133c043841c8317062c31f80a5025a08d410181c50d56197425a875d056a07943878399108e0fc41a7835306aa0d44380871303fe124c0c6822f02260d1a18ac8190add0b360ae8179025a12742b985ad0b6e16d43a085590b2206143fe819d06de0dac3168428830b04b424e85b50b221ff42d68741033a16bc39485b70ab208ec1dd82cd085105760bc84db02ba1b9c36285fb062a19e407cc1c101f204b411a818506be128442e4185825a155c2c884670ffa154439485310a9e1d040e082c107760b541308419094e118c255808b09860bdc144842b014e13ec2738051030a066a18ac18b0c2a20a20aec4db025a12742b985ad0b6e16bc2da87410ab216642c882350ffa05741af836b09920704215819d085208f433283b707b10576096849d0b6e156411a80f90976070424e85b50b2204b41dd85af0e5216dc2ac82350b5a1d040ce815d08aa133a0aec23b08c6057418a43d9846e0f6435e454b90d621ba15dc2c10576133c18ac4af095612b4106854b05110a7e14f82a3062915ce2fd87fb0f4a12722b6c12d046a02ec0e0882a803f086c10b812d0f2a16dc2ac80bb0b6a16442d7872909e20ed41dd808b08220e7c16a85c50a2202f406b80d3003e13ca214c235039210a22aec3810d3d14ae04e810882f30c6c29581790697085c1a542d987fa187a0bcc52b063605e4142c7f5050905e6295831b02f20a160f8860482f314ac18d861b02f605840b181530c0e168c0f483fd0c3e0f3c2468201040e009c30184b5021a03bc40a82d905d207fc0d7861902f20e7c142452b863618843c486210826056c3024513886a1072250c4b509891066267841909a111fe02080d888e30ff437a446786d60b341dd43b1883a098411c81bb07620bca214c0bb046a09841d187d888330e8c20e440b872a110426343f78576133a1f9c46309560d221dbc43f10f508ce256839d046613421cbc25510920c021a1c2e3104d0cc60d5882e863707bc01d43158b3615cc23382f4849b101c33a400788d6073417b82f5049a001a160c3a310ed0aee11a83bb03520aea10ac12f046a02241dd41a787e619da0cec2c1057e11720a4c14d02b2167a01dc03b024e07cc38441278826195a092c0fb01fa01740ce8471072d02e6247827b060209541378817063604542ae409b83f6069c0ff403b83e600ec04d81e7029202e41a184130e2e036e44f82090cf21a8c0a8815f0b420b9407782ff0eae0e441bf80db101202fa05cc1490076026c09280b90c92176432e8655113a1894093839f042e1dc426a85ad0b6a119425584ad0e5a15d43a0859103b2085422e83b90356117a05cc125029200ec04d84130e02227431f82030d56227431f8127073e17ec3628217096a1cfc2a785570e5a16443be874106be1ba416f8797076e106425681db03b202e40b5845e829300ec04d82e106620c5432e865f0416189417f830107220dfc24883f70cb20524102864682930b8425084b7005a15ec0a4847b09260fcc32d43f784120f8e0b08642862b0cc42098717041618fc35184a106290f5e20886d887a31d94135847e876708243c1436582be0a5a198c03b01360cc432e82e105fe0df41c784910ef618941b2865b09260f4c08682030c8d0d9645583df05c20c0412a87c6866300ec04d84130ef60b8431f82ff0dd20ff4389849307a60434197c2030d550b4e036822e8553136c43a4285891a20f41f5844504c60f8c22e427582d60b2a130c41d105e133a11cc45d09a212b420e41a7821e03da06ec205004d02fe07787cd002900ee0f9803a815312d40c8819f10aa131a01dc1e70076049c05486490bb21914329865d042e0dbc24e85ad0b6e16d439687410ab2164411a874306ca0eec1d182bb034e06a426681d8815300ec09380a9042e104c37b82d3082602fc387803b013602a438086f7042e03742a785570b221d0c1cd83f70e260b1406fc40f0dad037610b832e817f104c01d8207021502a60f380a88077026c0928217007618fc31285d50c5a18d43ca85ad0b5e16d43a0872f0b2202fc32084a906da1f3c3df84cf112610041cd839d074618f416280de817f00ec31a863f0f2a16d42c885af0e5216b43a0872d0c5a)))) (q (q (q (ReplayFast.packedGroup 6 0x132c02786490cb619542ad82c50abe19341348278809f14a428c8045025610240c081d502d214041e6846c8037010c09682350aae164423387fd0aa614643fd854f0e820674396801b0c9210641d884650162076a00dc12d046a155c2c884670ffa154c28c87fb0a9e1d040ce85290e5a029c20a83fd011211943cb82df07360e8c00d4043825a08d42ab859108ce1ff42a985190ff6153c3a0819d0a521cb401882c1076a15c41cd839f0036192432a864d083209841968465058a07640b7865a80371d040ce872d00a20ff413086b50d5e006c3604021825a070411a85570b22154c28c87fb0a9e1d040ce81f103d2066424d867f0c5219141fe80f9082a1a4424f8683000b001428d866d01ea0aaa002c35f10aa0ed41e9839f07fe09ac3454003803a05e418d8003041e085c1098027096a1d840fd8111000a029425a81e90cc202740a3815f033e167c261809f093e128c42383190d15001625a81fb03d2013a001c01d02f20c6c010800300860012025c12d049e070c28c85c0808712bc031806500c204b40e482350a9e154c3a085190a76133c12b84d1088e0e6c02180d901a6093c02380ad03e2193432d82930ca9010e2a0836106d60dbc05380a305e207a43ff83c90ad2137c29181d101d2050a002c35f004e12d426381b506be12d4263842b025a072416a823505e6153c2a9855708921464294859107720e6c1cf84cb0d6e00140f480d9049e011c0f8865b0c8a1954326801b865a0b12002c35f096a131c1b5836f014e028c0f481f1010e001432d86250c861fac0a8815f03461a843fb400580c201140e3812b0302014c0ea816909f2140426f4003863605e400e802106c20dac1b78075009612bc09681e903e2006c2a785530a821d0428c819d0442133c10f87fb04c2111c00180050cfe072c033401b895e04b411a80bb038a176432286430c92193c40581cb0fc202c4057815108321954056874d0a06138c2e7848f0a4213c42a280e901b207e40c484df0036010c2bd864d05d20284196879a809704b402582350aa614643fd85510b32153c3a0872d015101d618d8179003a00841b0836b025a07a403a82350a9e15442a9872d0e82166428c87fb015212bc3ff8418815306740f4836106d60dbc1af812d004e12d4263842b010e02ac0ed80b1076208f405440ab88ca11a420c80a98cca05841ec40898a3a076c35d80ad0d6a1abc08b86c0810f198431481510346057c350859e80eb07c40f482f1014e0d841b5804b095e06ec0e2864f0bb2191432481cb0832173c2e4853f0a0a1e4c0ec81410b61012e0f8836f06be009c25a84c7038a189432181510346057c350857a80430084096803183920b543d78234804304b4010802f03d21782010c031004e04b403a8235095e1afc1d1839d057e0224043858b0b2a16343a084f10e52133c06c82fb0352138c27a82370042071420e82490095021e0f8812d006202240138075097607a4101812d046a12bc35f839d057e071423386450c920aec3f085cf0b9202bc2788729010e036401082fa8113009c0968075040608d425786bf07460e7415f80a7014607a40f880890b161cb42a08741099e06a428181c50a42191431780e90396087409f81f8811304b405180a7004e01d410184bb010f0eec11a84af0d7e0e8c1ce82bf03760714233845508ae13a4317864905760a241e585c90312107a03ac54f0aa2154c2ab87410e5214642c887fb095e1afc1ce846704761062018c12d00ea00c405480ab010e02240428450815707c40e285d881530e8c16086bf0b1a1ca43da408780ea00c40f4812d03e2021c054858b0b2a1634396874109e21ca40ce80d904760bec3da80210d7e133c1ce81a900fe138c27f824909ea00fc02540a9825a11641dd403387761ff42a785510aa61d04394851900f100c609681e903e2021c055802f039202a2017c031005e00cc29a40ab825a0e8c16080b10d7e162c232831c815302940fb84bb0152162c2ca87410ab206742b640a983e2029425a812d076a0e6c1cf81c50c861954312815102be102c2ae80bf0af5021e0e2864480eb04b411a854f0aa2154c2ab872d0e821ca428c85290b220b041dd82d5076a0e7c1dd87fd0ff6067425a8079014a029c03a81e904761d840fd81f1013a051c0278081007e014427f40818c861954312815f10d615ea03fc19d04c101e63fd82fb0f6a1fe411b841880eb1ff40ce80a503d207c411d807508ce098203ac4b5034a08bc055810f03fe013c02886430a6e1892028c16b030203340eb404f8cc202a4314403f86561aea00ec0790426083c0bc812d063615cc01f808706de0074355818b0c7d0076118849d06de0d7c00e8213042e083c096831100fa16d42c885b70a6613c40cc84b5030e07ec263804f010201fc11681470772035c4098197073e02b403a813b020218a431b849703c50076096849d0b6a16442c185b70a6613c41b5836f06be086410d8213041e014406c819b003a1422028c21b043213f427b835f0426083c053805103370c440c3c4b503f6131c0c1884e810f00fc0bc80790426083c04381870d55062e25a88a2830f12d410388a30c7d021e09685730436084c10b849d0b6e16bc2da84f10a661ca42c8823b0116160c3fe83b507760e7c0c582cf037e021c04080d901ae02f4287855b09ba) (ReplayFast.packedGroup 6 0x2074022400785de007c00382ef003e0084001849b04261aac10b820f06da07c40f486450046162c2ca858d09e21ca4397808b0412082c330862902a200bc09580ad0f322082017c21706da082c25484bd0d0a19fc2f0821b0432084c27f851f01ce04141b885ee8047085c0f4812d06da20d41dd839f0d16085c16884d900950086177801f0042001e0f8800680430bbc001801f093612a410286ab06da04b435f83a3073e082410581f100c60084321815102be02042bd80ad012a008c2c585950e5a1d042ac84f103b6075c267823501ae1eac0e681ab010a029c317402385de007c00181f106da12a409680210412190c0b086590c92018c0178030804304b41778003003e07c4031802f06da008c2c680210e5208ea011c2ef0006007c0f8806306da04b41dd84a90d7e0e740e287350086008a031c1e90c8a136409684a906da1afc1cf868b00a31054025c06f0d05011600f800303d2001c32f869500961c0c022841500de1b62025c39f0ac216cc01fc7370f2d0086096858b0b2a1cb43a0855909e21cd401f8020808b000c26c4021838606e4010403f814e11fa011c5530a321544394854f0e8204b40258078800f007c18d860506960c6c001862306da12a400f80070b1a1cbc10480650979001e18d862303d2182426c820b06da17443068613058200fc30c839f05b6223c1da82090b9e17242e6812f0c0e14fc394850b05ea1edc2458023012e058405b80070c3900fe104860702c21874207806f0c2100ce17480c30631007e18d8003008a00cc10b803f025a15cc023801f03ca1a4a00fc36d095205ec24e85ad0e821fa400f4047842e079434a403f83ca1822019c033007e04b410480470e2d00fe1048622806700fc096857300a212a41b680330f2a19e40b0870f00c6073c2c640638d8a0db425480318776020c25486bf073a00c421984190ede12f2019c6bf073a16b42db85af0b6a1d042ac87290b2208ec0194051825a15cc36486eb0e2e06143ca836b06c216b42db80630b69011618d800300a201d4022877504122092022c12d0ae6011432f865d0c9e0db400f4045808a0dbc105812d0ae6057438b4045825a15cc022807d0cf2021e0b0885a810710dc14f85c280fb0db4254812d0432086c24e84eb0b5e16d4394859104761ff41dd842d08bd011609685730432086c10982170dd6180438b867b0c821a5435687950b6e13c4296820f046208342a4850300fa01140958785030202b423787bc80eb188c31084a909d60824032c60702c210cc30e40518636000c01f812d0ae6014432f865d0c92193c254836d093a13ac35f85ad0b6e16d421a839d00c71d042ac85910851014609685730826071436287170e6a12a41b6854f0aa21afc01887410e5e0e741b88418807f18342e886230c4212a41b6849d09d616b42db85b50e8215642c88233099e0854160851280670b041fb40038006001401f81f10ece00cc32b403f800a000c02081f1007d010610b81e90d1900fe001800502f201440f483450dbe1ae432b81bd0d1a18e403181290236013c25d83fd0e0e00fc0b5844b0082173c29f852d03ae033c0c04041899e1174232831507e500fe32b85f30dbe13fc1b3848d096a1a3432b85f30d721b7c0d983cf04c6043403380750df602d403287c5008215f429f803e80eb1fbc173825d077d019e1ca844e80cb02d43e2852f01a9018e35c86df046a153c2a9872d0e8214642948065008a010435d806308ca1f8a032c0d7030202b405a816702da1ec2031c54f0e821cb42f986b90dbe1aec01f8797039a13fc2d883a707ca1bec20a87070da2201c196833c80c31cac11a40518cae00cc339404f814e028c06880cb011a075c2938180806705841b34005800605e400287090f2a16dc2ac82030d4a12d409084f1014a034c06c85af0e5216b43a0872d0be61b7c3be835f01160bdc3da87c908d60b74019865703ca1a3410b80b109aa076404184cf075206ac2c440338242034c08f8033043617142888217017900ce11a84d10372041c2c483a8800b000c38481790f2a16bc39485ad0e821cb42f986b90dbe12ec00280330d1a085c027812902360144029c053099e13442c081ab089a0764235834880a7119423183f303b20a9c198845c80a3029c05180cb03b6075c23281cd099e06ac2fb404f8d1a085c023c79508b616da019c1e509a500761ba87b4800b000c18d8673000a006e0aa81f4800b000c33980050d4a084c0018673000a079432b86390e120c6c3ca85b70ab212ec00d823502321f6c1c0839510e20efa00dc1e50fb9001631c85f5096a05443be840b07020efc05f8364800700740bc8003000a083c10b8213004e081c25a81e90c5207c440a86450cda146a002c207000a0804013400583d2006c002812d0a8607c425a81c1046a154c28c80d901a602b4019804b008e189432a864d10d60cb408b88b10d1d00ce09685530a32034c05885570b22119c3fe854f0e8206742a88729005e12d4019835f098e10ac3f883b0800b07c40cc849b025a1784342867f0c5219141fe80f9037a1054348849f046a1a0c2ab8591000900860ce86bb007e1194111401b8146029c0f884b5025a070411a854f0aa6155c3a085190b2206743fd87fd08ce0084021835f05e2131c262842b0946006c16a82f30772111c224839b073e)) (q (ReplayFast.packedGroup 6 0x1b2a050c213016202840f5860a814302c404480a1041e011c1fc840503d612d4301861f0c3a20540b98495029d02c605080b104260b5a058c0890142083c0238003003f12d420984050c4a19641c681fd00ce1ddc00f4089808e022410b82130cfa083c00180a9040e1982054c4b503f61d840c78191096a178c0af819f0b3e16ec263838900290226109808903ce182a044c04703ce12d4107800303f6081c30387d3109a0e2404440a18026188410b805b83ce1a4a029c193032a168402d8286803b007426881070151011e00980cd0e2e036424e85af0e5216dc27885590b5a1d042ba872d0dd61b242ff80a1008e033c06e869501ce014c05380b1016a1474245846506560e9c43984ce816317fc36486eb00261c5c24e85ad0e5a16dc2ac80470e8213c42d7872901ce014c05380cf00060ebc06b80b1019608d405d81c109fe16c428185470656161410681d903ee12bc0a086d50a0e0b741d440d780261c5c24e83f90e2a1c0c24985ad0e5a075c0b380d681cf033c00183af0242029406980bb016a02c428185850fe6134411c83730f69014e24e85b70ab2033c2788003075e014c08d880280a712742d787290b5a1d04396805281af004c38b849d0e2a16b43a080030e06039c22e844501ad039e381871507360ca41eb40dd83ca0282069c121014a034a06cc0a1019a07bc31140d787da031436940cd819a082405080d582b60554068c4050ce9033e09481c90469033610480130cf20554050404b82a217f414e81fb102a06340c885a10266012c14340bf83ca22b205ec1e5016f0554330404b80b2012a057c1ef0c41007625584ad003902a626784d10896160200ec4630039028600980a1104a197a050c0a10412190c0b080130ed21972050c0a1082602a2055c0550d5102a600981308143104c009885a80d701ac314408382c2181a030c3fd0ca9013e09080a500c1008608d8020802707c40094027841619ea009c003009e01f40418003009e135c0098027040608043128643071a077c05083571001004e25a80790136130c26282b506f2004a04dc4b510ea028421d84c506f21242041c003009e135c054809b0f5a020a04dc04f0006135c054833f0ea61a3a009c4430846026c005801302c902a6001804f0cce01f626b816100fa009c3598201071a077c3bb84c90966028e21e812280fb12d403c807c81430e2422084c8812f135c0f48097004e080c10086290cc20e340ef8357099212cc220856a812f12d403c84c509860ad431483790ad6081c1834095841e22b425a876103f6131426182b506aa108c2b5408986f2219a041c1df0eba01f626184c5056a10e41bc84e1040e048a03cc38d094101d6312805f000a0dec175835c80db138c39685250a3a075c0e6817080bf1894321805f000901ae2f1806b097203cc1bd80fd02721db2035c6290cc205440af859f00bf01d4350805d00c9015631e80790ced013e02a804f00fa123404181e901121c4402f854f0aea0f3c34a865f07fe105413186d90fde0e84381405f8e22197c0e282350232048402f83b302c219ea02fc6410e2205840b181530b4e03bc07d80fd056e017c1e3806d00d61942044c04f1075020e10b87d680ab013c0f98622809f013c001820b0c4a08241028643004e0154002404f809e1024371820902c219aa027c0830416071403e80890412081401381e9012a0f3c027842b07ba054c0b0802d0ace189c07a80ef012e08d408c80fb01fa0adc091805f096e01b40358778812f1054050404f838a1054050823502c204a408d8415038a12a433086650bba19a43f78671016a028c28a85bd06e2040c04b851d02d6013c3ea40a38cc219a43f78671016a17741ef872d0aea025c13a87c481430f3c254848d0a9e1cb43a084cf088a0f9c0b38161012f198433481d70fde02d433840958416000c046c4090c7619d40a8815f00aa15fa045c4890bc102261058003041e084c10b8027041207a43148661053a05440af859f00ea17b402e86a08107000c0f98082810b03bc03a80fc81070824102820b0c0e180c013815102be01542d1407d80fa020632f83fd0e2901f603e865b0412190c0b0889a80ab003c02a407d80060ff4105863d0412081433b802700f3054442c815f0b26015607780750d4203f402e80550eda12e4032407586f60e2c032c0bf096e0052031c2090ced012e1c58100808b0a6425b87268087197c2bd84b5028e07ea003c15b116100160028155029a05642b340058c86057c0a8857a8007001c177800500061c2a018c2070c7100161048007000a195c011c1550ce5008609484fe800b001c1778023004208240024021800e008c177867300420016002870a80430c6c00380230e1212742db855900420d6c441870902f6010c1af80310b2d010e0a8802f00320164080811910fd00c60b088a480470bbc00380030e16037400382ef00061c2c10482ef000e0c6c001870b06b619cc0a8815f003200bc1af8022805f03bc08486a10142017423b82eb017d008e177800700061c2c1ad867302a2057c00c80ef024a04640038673000e008417780030e16058438284a9004608d42a8872f086612f2011c17b0fb9008600382170d1a00840f487088043001c1778003004205843c04021800e05ec325401f81e61242003c2ef0006007c00381f103d2) (ReplayFast.packedGroup 6 0x39c33e401f809e11f424e85ad0e5a007c02981e502b601d4045805680eb101435e405780a6011c0278057003e00740ad81550086029c23e849d0b6e15642d687410e5a000c03a8235080a15da03ac19d0232032c03a802183b60cac23287e3004101d60f281490c5203bc1c680fc803b11f4021849d0b5e1ca42db84f10ec61fc400e40538086013c23e849d0b6e156400f805700a6011c25a8003093600cc0648625071a131c0da8075038208d408c810101fa00a4077857b0fce07d203ac62500f201d402f83c108e50076021847d093a16dc2ac80cf0b5a1d040ce85af0e5213c400183af008e12ec00e401f80ae011c25a804f08fa000c1078217003e079431488150291015e0298047009e11f4021849d0b5e1ca42db84f10ab216b43a080030066048405280d301761fec3f880ad012e0674067823501ce070403f80bd096a1914321849501361954044805680ff0294059807f0f91025e10b804f012e0794103866102ae1c7204bc047041e12d410b8043009e11f424e85b709e2034c0568053000600cc3228175092a081c32187d3074a015e3f6876880a7011c0fb804f08fa12742db8559000600cc02b809700a60fe431e80ab071a070411a811902b2053407e80ef0b25025e1078217012e007a02bc04f08fa010c24e85af0e5216dc27885590b5a1d0409080a50ff61fc402b8217033a039a02bc057009e025e0f2872280af013c019805387f2196a027c0430192011c0298057006619743498487000600d4027807b0c7e17f425a809702721db404e854a812f0e3402dc7c110dd013e197805300ae00cc32e805b02b6013c387408781ba0f441cd8479044a117202dc1c100d9013e02384b500860294090803500b6124c02980570d26121c0018217009e08d405685510e52021c26184c701130d7c1de83c30f21021e021805300ae1a4c10b804f015a00d402d84870006011c10386790876110414383ab05ce1e3420386d680f7055438d406d82aa19e201ac05300ae1a4c2438003042e010c019865d0dce17ec0238701016a016c1ef806d0c7e0e3403d86ab03961e4c407853d0e5a14e41d3850b0a9e172c3e280cf0e36087c0ab8035080e1c3a03dc63f096a131c0aa886f029a03bc40a81ff035e1552036c043016a0b6c24382170242029402780d3104607240dd8515074e01b202dc05300ae1c4c019865d02b60fc43874059890e1cb43a084cd0a39015e0198013090e0162029c1e90066079432e4033808603240bd803300a6126c0fa4053806605ec0298003090e218c42f841510c21a0a029c033008e014c24380970d25014e009804300660146064884a806707a4028848308fa1ea43898033082a1b5c13584090e1e1bb4120403383d2014423e84830e261ea402180470976032417780890d56014c1c687db0e321a1c1e283c100660472029c05108fa011c0f487a909061c4c04487e480a3104c02881e9013e014c35584af092a17f40018043038a011c25d80c905de080c31f838d0fb60464099823502ee153c3a084cf088a031442d4053813e07a40238089008e12d404f81e90bfa01440018701014208a4113807b015e18fc1c68133098e014c02d8199096a131c24a82ef020203f402b80870dca110a057c043008e071409080a5046a1544394885b02c2091c07c40a183d2011c25a809f092a0bbc3b0808708f60f3c42d409f83d20ff4389405b88e60fd2029c63f100a19e2028c21300a601440f4804700b6104c044c4b501f6216a02dc41300a2125402384b505de083c3b0808708f60f3c02d4087813e0bb202dc1e910b50146109805100a7104c3554051841e000c0f487210826011c25a80510c7e014c263838906f2081c14387d30cf1014e21f82070cf1014625a838d053a019c3bb8286808f011c23e848700a61a4c028805983e21912028c053008e121c23e86950d46011c24380530d2a082c23e869310be082403584d900a1014e023847d03d21c5c35181e9008e11f438b820b0c7e1ea41048679023a030c435404380a6010c23e848700b607cc029c04308fa121c30481e90c41010e08381ef0026011c04480030142021c0298043015e03b40838137071a08ac322805901cb16b424e40598c8e12bc0e5810f0c86176c39685410e8208742678167088a040407e8151026a0164072857b03f203ac0c18104821f080430581ef0c8d03b608786028087041c00180470142014c08b81ef071a04dc25d80ed04a604040148042822f041c0438053021f07bc312410780a61814009878b015d014e2098053010e011c00980030c4218fc09b838d020504160d081b700f5040e09e871a80a7021c0508003008e004c20986210c7e012e1c68137096a094c07681fb098e11cc0258053028e1552076c4b5098e040407e8029034603b4169875a81f7124c1e78853048103e63b583f501ea090203fc36906e601fa043c0f9010e081c209840503de03ea07cc20701f20284009884a810f081c0098679010e02ba07dc64302c2196207cc7870c0902be057865c81d3218c0f640dd890e0b1206cc48309c9035e3ac87c6806b00d41654033892e00ca066c385062502c613987ca80570acc01540a9835a052a050c01303ca079c31084130c0902260238003041e084c10b8089014219f43148609053a04dc1c684b50152131c1558101045a))) (q (q (ReplayFast.packedGroup 6 0x131c00c804f077d010e05a854f08121cb402c870503ae11141e780428083004c025802f006a007c1078217008222b404881fb0152013415783d3084a20f2026c3390ee620fc3a3404990be195c32a8645073e0122012c01f019200d400982710e420ce4012401383d2012c01a8013065a007c044800100de1bc43448217090e071439a854f0e5a1d040434013803e0224025809b03d2217c00986ef0d120e7c10b81c51089012e0178035067e135c3a9804b00de0222025c33f070a183c40f402f806a00bc036804b006a00bc00086f9009a0202025c04b006a01b4017404b806a00bc19682050412082c355804b05c21d2c31283fd00aa0136135809e809700040f486890116121c025402584aa0a0413e8093004a0132017c03500ba017c01784d90495018614581d703b601d42328064805f017402f81e9003e00bc42f870b0cbe1c0c38a869502da085c05a828b03ad00be42f801f019212a4102820904161aac03f802f042e02d4030806a80eb05f4422406b810a18e2017c0c90d1a1984314812d073e05440af859f005e0d7c2d485e880bf00d402e833903d201ac246805f079e0ffc01e839680bf00d402e833900ea197c10282090416017c3554075906e0814104820b011a1aaa035c03503d2017419c80810952007c102820904161aac03580ab00f2085c05a80d900bf189402f838709d9017602e81e910be022c025c013009501be000847080db1364037405d8df221a40094047800219ba01ac05d00fa01b442e807500fa01ec023803500ba12ec00f80c9012a081c036409583ca0bbc31f82c70a56152a02dc2ef0976016a03dc05d006a011c000856480b70b1c315403580fa017438087a9006a1c241cf801f03ca1a4c024c217016a00fe145851d007e1f7a01ac03500fa017403d4035808e01f402e801f006a1bdc1c281550cf2070402481190242016c31f404980ba1c0400f81e50d26085c36b826d046a01242a7407d80ba0b2432e4075804201760f8805d00ea011c03e80010ca60c943bd8095065e189203ec05d00ea011c03e83250ef602540b086b280fb105403e40758cce017400080750ca501f600086cc80bb0174023801f107201f413681e903661e9a03ec07d012e1b3c368839f03d207144228682812f01f413681e90366025a04dc48500261bc204cc39f1089025e3d380a507fa04b420d84ee812b0b84192848f096a04341e7826f014e0e1404d405d803e011c10986ab03e2032402e8217041e07a43b080950bc6027426b84a3022200042ef82e10d11025610b81e90129017613684b5042e083c0f4809503f6127c05482bd07d60fa421381b0808f011c38b813100b9014e190874a8093121c024805304ca1c4a02ec0470e2e0174104806c80bb011c32e804701be1c3a00ec717041219e42fe820b00ba18fc113813300390176104820b0cf218fc3e9829d050e0e2c02e86a10239011e0f8872503e2011a030c39f0ea1011e04c8097008e007c05086a300c20b84247858f04de0f3c23d84b709720964180406183d2206c06480ad01d202942548061073e0b7c2e785cd0a7e142c3ef82bc815b085c322868308061a42053c2e10171028604c8097008e007c192826d03d206cc06480a101d207a405084a9014a029c1cf82df0b9e1734104853f0a161f7c06040a7864a018603086fe814b1b44201870681430c9413682170c8a1a0c20181b30d21027e19a82e1102e0a44141409b85c21e742eb8850813307c404c4049816a012204cc6a3012e011c0f482090416026402a83fd07c5026619a848d079e0584313874b05c209b41ff40498e5a15d40244097808e022e000825a811300043294047808e02240238098811307c432f4047808e10c40f8865880930c3428e4047808e007c10286ab009201d4064820b041207a40f88625000a0b9407785e50eae0cd40638109022617a2024c2050d56011c00f81e9009201d617083250bc9012642f820b041212a4064807500fe0124042839f081e1a0c10b80b500ca0a2c422817d03ad02163c0808382a2057c0198018809318a431886390092019203fc6710c6e0544019888080eb082c1048335081e17ac334863102a201d43a540798ce218dc0a8874b05ca220203ac2e502be090a023c1f1008d019610b80b50e71011e000804680af000437a4053816a1cb402c875503ad012e37984090ca5011e05886cc805b00b411f402180021bda00fc00100421bdc31081e703de007c34984870636036c38b83850b4a047433c82070c7e04dc0258102804307cc30b805303e6008431181f10c0a07a402382d9091a06cc1e78753007a0e5c13682e1097e09ea029c1f30509013e21081451079011e0f981f10c0a0ce4156404382ce20f2010c1f303e2181420480210c3900ce017839106fe0192010c2090105007e19383370f5200ea00ec08502390006027847d093a16b4396801f000202fc0f2808b009e11f4021849d0b5a007c0008053017e00742db8559014e1d04396802103820352010c0bf03ca08d4065802104021e4c05b4021833a1a5c010867c8003014c00f804f08fa010c24e85b70ab216b43a080030066011c25d80c905de1894323838d042612bc00084cf0232114a029c01f009e11f4021849d0b5e1ca42db84f10ab216b43a080330242029410187fb0fe2191c34e81e5115a) (ReplayFast.packedGroup 6 0x12c42598259001a005400b801a801b12cc2588477001a0e3c181403986fe012201bc3af075900261c3800880630e14004402586660022011c3f9003900260048883001200c401b8023004a00ec10580830c7100c60aa80238efe002600e8127004600c40cc80010de2126c385839303ca0804352874702b2226400480ef06c500de00086f080130024028403580120102019c009009d00b6004802c805f00241cb402b8012090a00dc0090036168c1468295052e009418d802b0065006e00e8795093600bc01a835f003500d600480010b7216aa00dc009000216ac2da85910192090c122828d052a0a5c066817f025a1cf410182070b3a0b0c2b3810d092e006a017c0090b4e00bc2ce80010b56090c11f8301064615341048417000900be00485b50b2200042d5820b0b0e16e41af838700ad00ae1d78337019a016a012c47d003900861ef805c80071ecc001401f8eca000a00cc26b000500462498002801f0fa4001400b879e000a004c01d001601cc0388069006e00440048039001e006436d801f0ba60cdc07181370b0e2214034807300e2006436d800b003e174c19b80370072038c09b8025001e00440048587040e159c010802b06ee0e0c14d402b80d201cc03880190db6007c2e9800b066e00d401b803901c604dc01281d30c1e1de2012c071001e009200fc49b00d201cc03880190db600d4240849d003e17c42d6872d00961f0c01580c9006a074c00d803e8057032401a81d300e601c4008800f096a08bc02a804503f6006c0cb401f801601a4039807100321b6c190800f009a00f401c8317005e0e6c01a81d309aa08bc25484af0c021d843e1401985de010a005c02b00220024007803300b217c400583230bd60b8400f80350902004424e85b50b2200240078019007a00e40f0839b063e124c1fd8002803f004400f8009001e04b400c4059806a1204008801f093a16b43a085750e5a00240078019006a02d41cf8059061611ac23181dd05f20f8422287eb0bf1015e00c812d0e79009607b87a109d9002e01a8481002200ac00f849d0016015c0088009001e00642f880250069002e0088009001e00cc01e8039062e0e6c2d687410e66002c02bc217006900ae01580358bc60074209803480ab01cc008873b03f60a7411688570535010e0088009001e00ce00085aa8017124c44a800380661c54005869100261c4c240804300ae000c1c9863d040e19dc18d801a80a30ae415885c702020c1417285e701c207d2024c28f009203cc0148362800700cc38a8003008612d4009877c8087010c31e82070cee015c02880330e2a0e1419b85a507dd0146009800b0035010e00180330e2a12d400580130e260e3400086f5009a1264021871e806700cc38380030416082402a4033841219dc1d7800b0026006c005869100261c4c015c4810635000e00e86a900061c1c02b802b0e1a104c0ad865a8057002c34882050e2a08440e584a50dfe00ac30f851d0e5a1b1a015c1ef081a196a001c6a904060ebc00586910d52120401580030de900ae31e800b0d22081438a8393075e120424d862b0636187c40586ff0ef60c8c06b400b801600ac0b080508057000437a805f03ca0b94009871300661c1c1c282ff06661f1a005c05f00021bd4172800b00661c1c00086f500c20ccc031863d070e0c0c12f802b0562019438a8209040a02aa032c4c9078a0402031c0010dea0184199820b04061c5435483850e8e0c0c2e3825e80c30bfc3a5863d070a225a02fc0130e2607941a683410cb500ce0098713075e11f4001831b0dea017c38a820b040a18f4354803307de018a019c3af0066018a02fc1e50cb6017c31e80130e26081c206867702c21c3202fc3af00261c4c23e80030dea079432d83930c560d02020c0ef008101760d3867480b70a6c00b800d002a08fc12182fc80b30e7c18740138936004a029c3c509b5013e0b1804e8087019c3bb804307b501460318714809f054c121404d85c2014a020c0410ed9012e0e582110a3901261bf874480870b8c03b404181fe023c07e403f801e0024008850d0c0100d60f285da805f0d643a74021896e1f3200fc00f0012168a00ec013003a008400f838f0dd20e1436e802f0e9219e2017c0210026007400f82ef0976081c163401f803a00840098035003e00bc3498487042e00fc38480250e020c8c41882510dba1df201fc021006a004c199802f003e0324020863f040e00fc33c40418e9607d4172886e805f004c017810b002600d400e8021005e0104103805a808309541c285be805f004c38781e50812197200ec0210026007438b820b0c7e007c064802f0cf2047410280330d550076009802f0cf2007402081550cb901060098051003d007600987170d46004c00e403f85fe0b9408e402f8026082438b402180260082012c0b5073e00fa009c1f1006a009402580130b1e09ac19c82e10172012c0098035004a163c135868e804b00d4009804b005e007c0f4885f009200941ef80410086013402c878f009d01661cf80b500c1013e0e280990dc1013600f812d006a09cc34586850cfe0e7c0e287350a9e155c2ba87410b2218cc22e82df0542099c22384ad0a2d010e00f803500260ce40f4804b00920094020802f0df61f743468043046a046434083930ee60bfc0808343060a183c172802904a2)) (q (ReplayFast.packedGroup 4 0x9c0298864804f00740168025829a104c32c40218042189400984130c7d0086009863f080a056c31d400582aa001200fc161000900661728032801312d400686a6800b00243308217000219bc00c8021000a198a00cc627004e000433780210cc612d400f8025098e00ec07a8018804b009400e837d071e130409184110ebe19a2012c0210cc612d4261801d004a00ec06840258042198c25a8474804307dc34c82030c4e011c00e80090cc200ac3038481093a16b4010872d004a19c2010c7bb004219a2015c2ef004219a419d866f003a00bc06840258012012c33040218822007200fc0170ce900660a9880c8013079400a8642800b00240028669003a056c20b8642801300141268668800b00740028019005e0084008800880330c8c004c02b0ce1001600e8005001200941918671001e19840f284010c850026002802f00420072002c039005619c419182e10032007c3988005022a00dc004402b803a00f40028025001e19840f284130c85001600e82ff05ca00ac002403d803a11f41c9800901e219ea01dc439014500ae206802f0ce9006e172802a801f085c24080e5073e120439685750e820b7c22e879708c611140ec830902ce098c1f0800e802f101400e401588260072006c00d096a058400086c2801b00341c78562801b) (ReplayFast.packedGroup 3 0x118001000a001c00680190005001e00e8005000e00c400b801f00360082003c005002a001c2098644800f003c00384130ca9001e006800b0022214c2098006800b004c00440038006001200cc0190009003600680048017002c0024007800e0012010c0210009007e0b18004802f054c002401582b60012004c009004a1c5a004c209003e001600b8009000a0052012c4130cbe10140ad8710802b005432c40218ac60f6a000c001002e1bcc00a815b0ca50026012820700420004004402584121c42004c6f3072608043538009003a009c08087c1005200942bf40278726007424d84a1006a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449825 : (runProg 6 (evenMask 217) (s2449825,get4 s2449825 0) p2449825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h32 h44 h52 h56 h58 h63 h74 h89 h90 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s2449825 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u32 (R u30 Z1502 30) 32),(R u52 Z2656 52),Z3936⟩,⟨(R u7 Z338 7),(R Z1868 u116 116),(R u57 Z3003 57),Z4037⟩,⟨(R (R Z704 u74 74) u94 94),(R (R Z2167 u74 74) u122 122),Z3385,Z4144⟩,⟨(R (R Z991 u18 18) u28 28),Z2365,Z3742,(R (R Z991 u18 18) u28 28)⟩⟩,⟨⟨(R u1 Z39 1),(R u63 Z1569 63),(R u101 Z2729 101),Z3957⟩,⟨(R (R Z436 u74 74) u89 89),(R u37 Z1907 37),(R u92 Z3088 92),Z4056⟩,⟨(R u32 Z770 32),Z2250,Z3446,(R u32 Z770 32)⟩,⟨(R u82 Z1114 82),Z2389,Z3829,(R u82 Z1114 82)⟩⟩,⟨⟨Z155,(R u101 (R u65 Z1698 65) 101),Z2799,Z3978⟩,⟨Z532,(R u37 (R u7 Z1974 7) 37),Z3198,Z4093⟩,⟨(R u1 Z827 1),Z2268,Z3589,(R u1 Z827 1)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2471,Z3875,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u7 Z303 7),Z1763,(R u57 Z2922 57),Z4000⟩,⟨(R u92 Z591 92),(R u121 Z2093 121),Z3322,Z4119⟩,⟨(R u90 (R u82 Z908 82) 90),Z2330,Z3645,(R u90 (R u82 Z908 82) 90)⟩,⟨(R u92 Z1375 92),Z2613,Z3905,(R u92 Z1375 92)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 (R u30 Z1515 30) 32),(R u56 (R u52 Z2660 52) 56),Z3943⟩,⟨(R u7 Z344 7),(R u37 (R Z1888 u5 5) 37),(R u57 Z3014 57),Z4041⟩,⟨(R u71 Z736 71),(R Z2191 u44 44),Z3395,Z4150⟩,⟨Z1041,Z2369,Z3757,Z1041⟩⟩,⟨⟨(R u82 (R u65 Z67 65) 82),Z1591,Z2748,Z3963⟩,⟨Z458,(R u101 Z1932 101),(R u63 (R u57 Z3106 57) 63),Z4060⟩,⟨(R u32 Z775 32),Z2254,Z3510,(R u32 Z775 32)⟩,⟨(R u7 Z1139 7),Z2404,Z3837,(R u7 Z1139 7)⟩⟩,⟨⟨Z161,Z1723,(R u63 (R u56 Z2811 56) 63),Z3985⟩,⟨Z546,(R u101 (R u71 Z2000 71) 101),(R (R Z3210 u94 94) u122 122),Z4099⟩,⟨(R u82 (R u65 Z847 65) 82),(R u37 Z2278 37),Z3602,(R u82 (R u65 Z847 65) 82)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2485,Z3882,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u71 Z319 71),Z1791,(R u57 Z2927 57),Z4005⟩,⟨(R Z621 u5 5),(R u121 Z2106 121),Z3328,Z4127⟩,⟨Z919,Z2336,Z3665,Z919⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z2643 u116 116),Z3914,(R u92 (R u90 Z1424 90) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1554 32),(R u56 (R u52 Z2664 52) 56),Z3948⟩,⟨(R u71 Z365 71),(R u101 Z1892 101),(R u121 Z3029 121),Z4045⟩,⟨(R u71 Z746 71),Z2196,Z3425,Z4156⟩,⟨Z1058,Z2373,Z3762,Z1058⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u32 (R u30 Z1608 30) 32),Z2758,Z3968⟩,⟨Z499,(R u101 Z1937 101),(R u121 Z3136 121),Z4080⟩,⟨Z785,Z2259,Z3528,Z785⟩,⟨(R u71 Z1171 71),Z2437,Z3860,(R u71 Z1171 71)⟩⟩,⟨⟨(R Z269 u5 5),Z1749,(R u56 (R u52 Z2865 52) 56),Z3989⟩,⟨Z557,(R u56 Z2028 56),(R (R u63 Z3234 63) u64 64),Z4107⟩,⟨(R u90 (R u82 Z895 82) 90),(R u101 Z2307 101),Z3615,(R u90 (R u82 Z895 82) 90)⟩,⟨(R u57 Z1253 57),(R u121 Z2519 121),Z3895,(R u57 Z1253 57)⟩⟩,⟨⟨(R u71 Z327 71),Z1817,(R u121 Z2936 121),Z4009⟩,⟨Z632,Z2124,Z3339,Z4133⟩,⟨Z940,Z2346,Z3708,Z940⟩,⟨(R u92 (R u90 Z1435 90) 92),(R u56 (R u52 Z2648 52) 56),Z3924,(R u92 (R u90 Z1435 90) 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u63 (R u32 Z1562 32) 63),Z2700,Z3952⟩,⟨(R u1 Z392 1),(R u101 Z1901 101),(R Z3050 u127 127),Z4052⟩,⟨Z758,Z2219,Z3434,Z758⟩,⟨Z1076,Z2377,Z3776,Z1076⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u37 (R u1 Z1672 1) 37),Z2784,Z3973⟩,⟨Z512,(R u101 Z1941 101),(R u121 Z3150 121),Z4089⟩,⟨Z799,Z2263,Z3575,Z799⟩,⟨(R u32 Z1187 32),(R (R Z2460 u44 44) u64 64),Z3866,(R u32 Z1187 32)⟩⟩,⟨⟨Z290,Z1755,(R u56 (R u52 Z2878 52) 56),Z3993⟩,⟨(R (R Z572 u28 28) u44 44),Z2064,(R (R (R Z3314 u96 96) u120 120) u127 127),Z4112⟩,⟨(R u90 (R u82 Z904 82) 90),(R u101 Z2317 101),Z3619,(R u90 (R u82 Z904 82) 90)⟩,⟨(R Z1363 u28 28),(R (R Z2566 u18 18) u58 58),Z3899,(R Z1363 u28 28)⟩⟩,⟨⟨(R u71 Z332 71),(R Z1840 u44 44),(R u121 Z2942 121),Z4014⟩,⟨Z652,(R (R Z2141 u44 44) u58 58),Z3375,Z4138⟩,⟨Z964,Z2358,Z3719,Z964⟩,⟨Z1473,(R u56 (R u52 Z2652 52) 56),Z3930,Z1473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u32 (R u30 Z1503 30) 32),(R u52 Z2657 52),Z3939⟩,⟨(R u7 Z339 7),(R Z1869 u116 116),(R u63 (R u57 Z3010 57) 63),Z4038⟩,⟨(R u7 Z713 7),(R (R Z2168 u74 74) u122 122),Z3386,Z4145⟩,⟨Z1023,Z2366,Z3746,Z1023⟩⟩,⟨⟨(R u1 Z44 1),(R u63 Z1571 63),(R u101 Z2736 101),Z3958⟩,⟨Z444,(R u37 Z1908 37),(R u92 Z3097 92),Z4057⟩,⟨Z771,Z2251,Z3449,Z771⟩,⟨(R u82 Z1121 82),(R u63 Z2392 63),Z3830,(R u82 Z1121 82)⟩⟩,⟨⟨Z156,(R u101 (R u65 Z1703 65) 101),(R Z2802 u120 120),Z3980⟩,⟨Z535,(R u101 (R u71 Z1988 71) 101),(R (R Z3206 u94 94) u122 122),Z4094⟩,⟨(R u1 Z830 1),Z2269,Z3591,(R u1 Z830 1)⟩,⟨(R u32 Z1199 32),Z2473,Z3876,(R u32 Z1199 32)⟩⟩,⟨⟨(R u7 Z304 7),Z1765,(R u57 Z2924 57),Z4001⟩,⟨(R Z594 u74 74),(R u121 Z2096 121),Z3323,Z4120⟩,⟨(R u90 (R u82 Z910 82) 90),Z2332,Z3651,(R u90 (R u82 Z910 82) 90)⟩,⟨(R Z1393 u89 89),Z2636,Z3906,(R Z1393 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 (R u30 Z1516 30) 32),(R u52 Z2661 52),Z3944⟩,⟨Z360,(R u101 Z1889 101),(R u57 Z3015 57),Z4042⟩,⟨(R u71 Z739 71),(R Z2193 u44 44),Z3397,Z4151⟩,⟨(R Z1046 u5 5),Z2370,Z3758,(R Z1046 u5 5)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1601 u96 96) u127 127),Z2753,Z3964⟩,⟨(R Z461 u26 26),(R u101 Z1933 101),(R u63 (R u57 Z3116 57) 63),Z4062⟩,⟨Z776,Z2255,Z3512,Z776⟩,⟨(R u7 Z1148 7),Z2409,Z3854,(R u7 Z1148 7)⟩⟩,⟨⟨Z164,Z1726,(R u63 (R u56 Z2815 56) 63),Z3986⟩,⟨Z547,Z2011,(R u63 Z3225 63),Z4100⟩,⟨(R u65 Z849 65),(R u37 Z2291 37),Z3604,(R u65 Z849 65)⟩,⟨(R u57 Z1248 57),(R u57 Z2506 57),Z3883,(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z320 71),Z1799,(R u57 Z2928 57),Z4006⟩,⟨Z626,(R u121 Z2109 121),Z3331,Z4128⟩,⟨Z922,Z2340,Z3666,Z922⟩,⟨(R u92 Z1428 92),(R Z2644 u116 116),Z3916,(R u92 Z1428 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 (R u32 Z1557 32) 63),(R u56 (R u52 Z2665 52) 56),Z3949⟩,⟨(R u71 Z367 71),(R u101 Z1896 101),(R u121 Z3039 121),Z4047⟩,⟨(R u71 Z748 71),Z2198,Z3430,Z4159⟩,⟨Z1060,Z2374,Z3763,Z1060⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u32 (R u30 Z1609 30) 32),(R u56 Z2764 56),Z3970⟩,⟨Z500,(R u101 Z1938 101),(R u121 Z3137 121),Z4086⟩,⟨Z788,Z2260,Z3534,Z788⟩,⟨(R u71 Z1174 71),(R (R Z2456 u44 44) u64 64),Z3861,(R u71 Z1174 71)⟩⟩,⟨⟨(R Z272 u5 5),Z1750,(R u56 (R u52 Z2866 52) 56),Z3990⟩,⟨(R (R Z569 u28 28) u44 44),Z2029,(R (R u63 Z3235 63) u64 64),Z4108⟩,⟨(R u90 (R u82 Z899 82) 90),(R u101 Z2310 101),Z3616,(R u90 (R u82 Z899 82) 90)⟩,⟨Z1341,(R u121 Z2525 121),Z3896,Z1341⟩⟩,⟨⟨(R u71 Z328 71),Z1818,(R u121 Z2937 121),Z4010⟩,⟨Z635,Z2135,Z3351,Z4134⟩,⟨Z952,Z2347,Z3710,Z952⟩,⟨(R u92 (R u90 Z1436 90) 92),(R u52 Z2649 52),Z3925,(R u92 (R u90 Z1436 90) 92)⟩⟩⟩,⟨⟨⟨Z35,(R u63 (R u32 Z1563 32) 63),(R u37 Z2712 37),Z3953⟩,⟨(R u1 Z401 1),(R u101 (R Z1904 u69 69) 101),Z3052,Z4053⟩,⟨(R u32 Z764 32),Z2220,Z3437,(R u32 Z764 32)⟩,⟨(R Z1099 u18 18),Z2382,Z3778,(R Z1099 u18 18)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u37 (R u1 Z1677 1) 37),Z2788,Z3974⟩,⟨Z514,(R u37 (R u7 Z1962 7) 37),Z3158,Z4090⟩,⟨(R Z809 u96 96),Z2264,Z3577,(R Z809 u96 96)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R Z2461 u44 44) u64 64),Z3868,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z291,Z1758,(R (R u56 Z2883 56) u64 64),Z3994⟩,⟨(R u92 Z578 92),(R u57 Z2067 57),(R (R (R Z3315 u96 96) u120 120) u127 127),Z4115⟩,⟨(R u90 (R u82 Z905 82) 90),(R u101 Z2320 101),Z3620,(R u90 (R u82 Z905 82) 90)⟩,⟨(R Z1364 u28 28),(R u82 Z2586 82),Z3900,(R Z1364 u28 28)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1845,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4015⟩,⟨(R (R Z699 u74 74) u94 94),(R (R Z2143 u44 44) u58 58),Z3380,Z4140⟩,⟨Z970,Z2359,Z3722,Z970⟩,⟨(R (R Z1495 u89 89) u94 94),(R u56 (R u52 Z2653 52) 56),Z3933,(R (R Z1495 u89 89) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u32 (R u30 Z1504 30) 32),(R u56 (R u52 Z2658 52) 56),Z3940⟩,⟨(R u7 Z340 7),(R Z1870 u116 116),(R u63 (R u57 Z3011 57) 63),Z4039⟩,⟨(R u7 Z714 7),(R (R Z2169 u74 74) u122 122),Z3388,Z4147⟩,⟨Z1024,Z2367,Z3754,Z1024⟩⟩,⟨⟨(R u82 (R u65 Z64 65) 82),(R u63 Z1572 63),(R u101 Z2742 101),Z3960⟩,⟨Z453,(R u37 Z1909 37),(R (R Z3099 u116 116) u122 122),Z4058⟩,⟨Z773,Z2252,Z3501,Z773⟩,⟨Z1129,(R u63 Z2394 63),Z3833,Z1129⟩⟩,⟨⟨Z158,(R u101 (R u65 Z1704 65) 101),Z2806,Z3982⟩,⟨Z540,(R u101 (R u71 Z1997 71) 101),(R (R Z3207 u94 94) u122 122),Z4097⟩,⟨(R u82 (R u65 Z840 65) 82),Z2270,Z3596,(R u82 (R u65 Z840 65) 82)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2480,Z3880,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u7 Z306 7),Z1773,(R u57 Z2925 57),Z4003⟩,⟨Z599,(R u121 Z2100 121),Z3324,Z4123⟩,⟨(R u82 Z913 82),Z2333,Z3654,(R u82 Z913 82)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z2641 u116 116),Z3907,(R u92 (R u90 Z1422 90) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u30 (R Z1525 u26 26) 30),(R u52 Z2662 52),Z3946⟩,⟨(R u71 Z361 71),(R u101 Z1890 101),(R u121 Z3027 121),Z4043⟩,⟨(R u71 Z742 71),(R Z2194 u44 44),Z3417,Z4153⟩,⟨Z1051,Z2371,Z3759,Z1051⟩⟩,⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z1602 u96 96) u127 127),(R u56 Z2755 56),Z3966⟩,⟨Z493,(R u101 Z1934 101),(R u63 (R u57 Z3117 57) 63),Z4063⟩,⟨(R u32 Z777 32),Z2257,Z3515,(R u32 Z777 32)⟩,⟨(R u71 Z1167 71),(R Z2432 u127 127),Z3858,(R u71 Z1167 71)⟩⟩,⟨⟨Z188,Z1732,(R u63 Z2821 63),Z3987⟩,⟨Z548,(R u56 Z2025 56),(R (R u63 Z3232 63) u64 64),Z4105⟩,⟨(R u90 (R u82 Z892 82) 90),Z2299,Z3613,(R u90 (R u82 Z892 82) 90)⟩,⟨(R u57 Z1250 57),Z2511,Z3885,(R u57 Z1250 57)⟩⟩,⟨⟨(R u71 Z321 71),Z1813,(R (R u57 Z2929 57) u58 58),Z4007⟩,⟨Z628,Z2112,Z3333,Z4129⟩,⟨Z926,Z2341,Z3670,Z926⟩,⟨(R u92 Z1429 92),(R Z2645 u116 116),Z3920,(R u92 Z1429 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1559 32),(R u56 (R u52 Z2666 52) 56),Z3950⟩,⟨Z387,(R u101 Z1898 101),(R u121 Z3040 121),Z4048⟩,⟨(R u71 Z749 71),Z2217,Z3432,Z4160⟩,⟨Z1064,Z2375,Z3764,Z1064⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u56 Z2767 56),Z3971⟩,⟨Z503,(R u101 Z1939 101),(R u121 Z3138 121),Z4087⟩,⟨Z795,Z2261,Z3572,Z795⟩,⟨(R u71 Z1175 71),(R (R Z2458 u44 44) u64 64),Z3863,(R u71 Z1175 71)⟩⟩,⟨⟨Z287,Z1752,(R u56 Z2869 56),Z3991⟩,⟨(R (R Z570 u28 28) u44 44),(R u56 Z2031 56),(R (R u63 Z3236 63) u64 64),Z4109⟩,⟨(R u90 (R u82 Z901 82) 90),(R u101 Z2311 101),Z3617,(R u90 (R u82 Z901 82) 90)⟩,⟨Z1355,(R u121 Z2529 121),Z3897,Z1355⟩⟩,⟨⟨(R u71 Z330 71),Z1819,(R u121 Z2939 121),Z4011⟩,⟨Z644,(R (R Z2138 u44 44) u58 58),Z3353,Z4135⟩,⟨Z958,Z2353,Z3716,Z958⟩,⟨(R (R u92 Z1445 92) u96 96),(R u52 Z2650 52),Z3926,(R (R u92 Z1445 92) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z1566 63),(R u37 Z2716 37),Z3954⟩,⟨(R u65 Z424 65),Z1905,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4054⟩,⟨(R u32 Z768 32),Z2221,Z3439,(R u32 Z768 32)⟩,⟨(R u82 Z1108 82),(R u63 Z2385 63),Z3803,(R u82 Z1108 82)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u37 (R u1 Z1678 1) 37),Z2796,Z3975⟩,⟨Z519,(R u37 (R u7 Z1971 7) 37),(R (R Z3179 u58 58) u64 64),Z4091⟩,⟨Z811,Z2265,Z3578,Z811⟩,⟨(R u32 Z1193 32),Z2464,Z3873,(R u32 Z1193 32)⟩⟩,⟨⟨Z293,Z1760,(R u57 Z2919 57),Z3996⟩,⟨(R u92 Z580 92),(R u57 Z2070 57),Z3319,Z4117⟩,⟨(R u82 Z906 82),Z2325,Z3632,(R u82 Z906 82)⟩,⟨(R Z1365 u28 28),(R (R Z2588 u116 116) u122 122),Z3901,(R Z1365 u28 28)⟩⟩,⟨⟨Z334,(R Z1865 u116 116),(R u63 (R u57 Z3000 57) 63),Z4034⟩,⟨(R (R Z701 u74 74) u94 94),(R Z2164 u122 122),Z3382,Z4141⟩,⟨Z976,Z2361,Z3724,Z976⟩,⟨(R (R Z1496 u89 89) u94 94),(R u56 (R u52 Z2654 52) 56),Z3934,(R (R Z1496 u89 89) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 (R u30 Z1514 30) 32),(R u56 (R u52 Z2659 52) 56),Z3941⟩,⟨(R u7 Z341 7),(R u37 Z1875 37),(R u63 (R u57 Z3012 57) 63),Z4040⟩,⟨(R u7 Z723 7),Z2170,Z3390,Z4148⟩,⟨Z1030,Z2368,Z3756,Z1030⟩⟩,⟨⟨(R u65 Z65 65),Z1590,(R u101 Z2745 101),Z3961⟩,⟨Z455,(R u37 Z1910 37),Z3105,Z4059⟩,⟨(R u32 Z774 32),Z2253,Z3508,(R u32 Z774 32)⟩,⟨(R u7 Z1135 7),(R u63 Z2401 63),Z3835,(R u7 Z1135 7)⟩⟩,⟨⟨Z159,Z1712,(R u63 (R u56 Z2808 56) 63),Z3983⟩,⟨Z544,(R u101 (R u71 Z1999 71) 101),(R (R Z3209 u94 94) u122 122),Z4098⟩,⟨(R u82 (R u65 Z843 65) 82),Z2275,Z3599,(R u82 (R u65 Z843 65) 82)⟩,⟨(R u56 Z1201 56),Z2483,Z3881,(R u56 Z1201 56)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1788,(R u57 Z2926 57),Z4004⟩,⟨(R Z620 u5 5),(R u121 Z2102 121),Z3327,Z4126⟩,⟨Z917,Z2335,Z3663,Z917⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z2642 u116 116),Z3908,(R u92 (R u90 Z1423 90) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1553,(R u52 Z2663 52),Z3947⟩,⟨(R u71 Z362 71),(R u101 Z1891 101),(R u121 Z3028 121),Z4044⟩,⟨(R u71 Z745 71),(R Z2195 u44 44),Z3424,Z4155⟩,⟨Z1054,Z2372,Z3760,Z1054⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1604 u96 96) u127 127),(R u56 Z2757 56),Z3967⟩,⟨Z496,(R u101 Z1936 101),(R u63 (R u57 Z3118 57) 63),Z4079⟩,⟨(R u32 Z778 32),Z2258,Z3524,(R u32 Z778 32)⟩,⟨(R u71 Z1169 71),Z2435,Z3859,(R u71 Z1169 71)⟩⟩,⟨⟨Z247,Z1735,(R (R Z2856 u120 120) u127 127),Z3988⟩,⟨Z551,Z2026,(R (R u63 Z3233 63) u64 64),Z4106⟩,⟨(R u82 Z894 82),(R u101 Z2304 101),Z3614,(R u82 Z894 82)⟩,⟨(R u57 Z1251 57),(R u121 Z2516 121),Z3886,(R u57 Z1251 57)⟩⟩,⟨⟨(R u71 Z322 71),Z1814,(R u121 Z2935 121),Z4008⟩,⟨Z631,Z2117,Z3335,Z4132⟩,⟨Z935,Z2342,Z3707,Z935⟩,⟨(R u92 (R u90 Z1434 90) 92),Z2646,Z3922,(R u92 (R u90 Z1434 90) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u63 (R u32 Z1560 32) 63),(R u52 Z2667 52),Z3951⟩,⟨(R u1 Z389 1),(R u101 Z1899 101),(R u121 Z3041 121),Z4051⟩,⟨(R u71 Z751 71),Z2218,Z3433,Z4165⟩,⟨(R Z1072 u69 69),Z2376,Z3774,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u37 (R u1 Z1666 1) 37),Z2770,Z3972⟩,⟨Z509,(R u101 Z1940 101),(R u121 Z3149 121),Z4088⟩,⟨Z797,Z2262,Z3574,Z797⟩,⟨Z1177,(R Z2459 u64 64),Z3864,Z1177⟩⟩,⟨⟨Z288,Z1754,(R u56 Z2875 56),Z3992⟩,⟨(R (R Z571 u28 28) u44 44),(R Z2060 u120 120),Z3302,Z4111⟩,⟨(R u82 Z903 82),(R u101 Z2313 101),Z3618,(R u82 Z903 82)⟩,⟨(R Z1362 u28 28),(R u52 Z2553 52),Z3898,(R Z1362 u28 28)⟩⟩,⟨⟨(R u71 Z331 71),(R u52 Z1837 52),(R u121 Z2940 121),Z4012⟩,⟨(R Z647 u69 69),(R (R Z2140 u44 44) u58 58),Z3372,Z4137⟩,⟨Z961,Z2356,Z3718,Z961⟩,⟨Z1447,(R u52 Z2651 52),Z3928,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z1568 63),Z2722,Z3955⟩,⟨(R u65 Z431 65),(R u37 Z1906 37),(R u92 Z3085 92),Z4055⟩,⟨Z769,Z2222,Z3443,Z769⟩,⟨(R u82 Z1109 82),(R u63 Z2388 63),Z3823,(R u82 Z1109 82)⟩⟩,⟨⟨Z141,(R u101 (R u65 Z1692 65) 101),Z2797,Z3977⟩,⟨Z523,(R u37 (R u7 Z1973 7) 37),Z3187,Z4092⟩,⟨(R u1 Z823 1),Z2266,Z3579,(R u1 Z823 1)⟩,⟨(R u32 Z1196 32),Z2469,Z3874,(R u32 Z1196 32)⟩⟩,⟨⟨(R Z296 u69 69),Z1761,(R u57 Z2921 57),Z3997⟩,⟨(R u92 Z582 92),(R u57 Z2074 57),Z3321,Z4118⟩,⟨(R u90 (R u82 Z907 82) 90),Z2329,Z3644,(R u90 (R u82 Z907 82) 90)⟩,⟨(R Z1366 u28 28),Z2594,Z3902,(R Z1366 u28 28)⟩⟩,⟨⟨(R u7 Z335 7),Z1866,(R u57 Z3002 57),Z4036⟩,⟨(R (R Z703 u74 74) u94 94),(R (R Z2166 u74 74) u122 122),Z3384,Z4142⟩,⟨(R u52 Z977 52),Z2362,Z3733,(R u52 Z977 52)⟩,⟨(R (R Z1498 u89 89) u94 94),(R u52 Z2655 52),Z3935,(R (R Z1498 u89 89) u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449825 ok2449825)
