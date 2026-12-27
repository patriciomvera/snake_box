import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15033171975) (lf 286725) (lf 286725)) (lf 87650737709102135901454371) (lf 12953575613) (lf 139104127393965)) (node (node (lf 918828891648401540) (lf 102266124582956) (lf 918828891648401540) (lf 918828891648401540)) (lf 1333091880732491784) (lf 100344827939109294114897932) (lf 3187075)) (node (node (lf 117108257235091) (lf 125357211287616) (lf 117108257235091) (lf 117108257235091)) (lf 97318524526761) (lf 118211594469526) (lf 3244331)) (node (lf 51129237069845) (lf 11584834533905444192282) (lf 123709823778976) (lf 3228003))) (node (node (node (lf 1409359877) (lf 10201096216) (lf 1409359877) (lf 1409359877)) (lf 29139809902597) (lf 55531042086981) (lf 202317522370608)) (node (node (lf 1187857) (lf 105565196386356) (lf 1187857) (lf 1187857)) (lf 102816082649251) (lf 1958095) (lf 3211529)) (node (node (lf 1237015) (lf 15436636262) (lf 1237015) (lf 1237015)) (lf 12148170915) (lf 104576584825608357357961242) (lf 3506487)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 1603340847750594596) (lf 3408241))) (node (node (node (lf 73735) (lf 105563585773596) (lf 73735) (lf 73735)) (lf 99517145063557) (lf 7896134315035445444742) (lf 1859763)) (node (node (lf 14027071633) (lf 13087719478) (lf 14027071633) (lf 14027071633)) (lf 1433647) (lf 5704933395) (lf 3178773)) (node (node (lf 18143619768341) (lf 15033172047) (lf 18143619768341) (lf 18143619768341)) (lf 12685058197) (lf 68725718556701) (lf 3227973)) (node (lf 35736342749213) (lf 35738356244527) (lf 16040911075) (lf 3391869))) (node (node (node (lf 79791760605864921497911300) (lf 102265856147496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 56628540137507) (lf 876623) (lf 208915598884956)) (node (node (lf 15944596496403) (lf 13893058618) (lf 15944596496403) (lf 15944596496403)) (lf 16040583343) (lf 51132995510293) (lf 3277089)) (node (node (lf 50029859676187) (lf 17047404630) (lf 50029859676187) (lf 50029859676187)) (lf 1499317) (lf 121510330736797) (lf 3244369)) (node (lf 123705863954585) (lf 105015911309471) (lf 68726792478821) (lf 12214255623)))) (node (node (node (node (lf 1106053) (lf 15436144742) (lf 1106053) (lf 1106053)) (lf 15235113123) (lf 565315) (lf 1957999)) (node (node (lf 647185) (lf 109962706092076) (lf 647185) (lf 647185)) (lf 1450153) (lf 14832738501) (lf 3260675)) (node (node (lf 86321931657349) (lf 13422362691) (lf 86321931657349) (lf 86321931657349)) (lf 864788446912544936) (lf 6510272585) (lf 3457325)) (node (lf 88521223397517) (lf 105015911211163) (lf 6778806307) (lf 3457381))) (node (node (node (lf 2483134469) (lf 116558433779736) (lf 2483134469) (lf 2483134469)) (lf 55528894341157) (lf 125908377215173) (lf 202317387923504)) (node (node (lf 5435957261) (lf 12080242740) (lf 5435957261) (lf 5435957261)) (lf 11068532859376786292772) (lf 6510223437) (lf 3244301)) (node (node (lf 30238650343447) (lf 2080963) (lf 30238650343447) (lf 30238650343447)) (lf 12282388627) (lf 1810525) (lf 3211583)) (node (lf 2080595991) (lf 106115557138605) (lf 15369789637) (lf 3539313))) (node (node (node (lf 1122439) (lf 10469629980) (lf 1122439) (lf 1122439)) (lf 125905692565637) (lf 40136939708425) (lf 7986798647)) (node (node (lf 1812111379) (lf 116560447045686) (lf 1812111379) (lf 1812111379)) (lf 3154468903) (lf 14430150867) (lf 3408153)) (node (node (lf 1677910025) (lf 2080847) (lf 1677910025) (lf 1677910025)) (lf 34638307680279) (lf 139103322218715) (lf 3342663)) (node (lf 35736342732825) (lf 34638576148527) (lf 1892581) (lf 3539325))) (node (node (node (lf 1155085) (lf 109962437656616) (lf 1155085) (lf 1155085)) (lf 127004935774371) (lf 1794243) (lf 16980476124)) (node (node (lf 46732801122323) (lf 125356808634426) (lf 46732801122323) (lf 46732801122323)) (lf 35737416622121) (lf 117112149942421) (lf 3326245)) (node (node (lf 50031738740763) (lf 17047486560) (lf 50031738740763) (lf 50031738740763)) (lf 1499305) (lf 9298167940976811278492) (lf 3490133)) (node (lf 123705863938193) (lf 140200551833775) (lf 7315693645) (lf 12885426183)))) (node (node (node (node (lf 1204359) (lf 2080903) (lf 1204359) (lf 1204359)) (lf 29139809902627) (lf 1614019) (lf 13503516619794991923246)) (node (node (lf 1187975) (lf 117659287601196) (lf 1187975) (lf 1187975)) (lf 32438613270563) (lf 14832738445) (lf 3350935)) (node (node (lf 117110136316053) (lf 14228676692) (lf 117110136316053) (lf 117110136316053)) (lf 3691421747) (lf 6510256153) (lf 3424565)) (node (lf 88521223348365) (lf 855787295844155546) (lf 15504023779) (lf 3424615))) (node (node (node (lf 4630814725) (lf 126454038577176) (lf 4630814725) (lf 4630814725)) (lf 88255274378863047984037892) (lf 125908377182341) (lf 1007715)) (node (node (lf 3288604689) (lf 123157382692916) (lf 3288604689) (lf 3288604689)) (lf 130303739125925) (lf 101553310987325458780586000) (lf 3244303)) (node (node (lf 84023517438318590189256710) (lf 123158724870216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1482805) (lf 68725718605853) (lf 3375425)) (node (lf 10805829787) (lf 139101174472861) (lf 1062975421309026468) (lf 3539315))) (node (node (node (lf 1122313) (lf 123155772080156) (lf 1122313) (lf 1122313)) (lf 8412526037914533249156) (lf 12101424440460528091144) (lf 8389615707)) (node (node (lf 10134659219) (lf 126456051843126) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 14430134419) (lf 3326235)) (node (node (lf 10330320810210796666888) (lf 125358553464916) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11437512784544503578662) (lf 139103053766813) (lf 3195211)) (node (lf 53330676293661) (lf 106115691405495) (lf 1876137) (lf 10469212167))) (node (node (node (lf 42334217805837) (lf 117659019165736) (lf 42334217805837) (lf 42334217805837)) (lf 1384489) (lf 6241787981) (lf 139104060407996)) (node (node (lf 46730922074117) (lf 12885450816) (lf 46730922074117) (lf 46730922074117)) (lf 26941055115281) (lf 990909030104334484) (lf 3375401)) (node (node (lf 120407060603027) (lf 138553901154406) (lf 120407060603027) (lf 120407060603027)) (lf 1482921) (lf 6510321697) (lf 3195229)) (node (lf 7084274890716363292816) (lf 1581121) (lf 7315497005) (lf 13422362631)))) (node (node (node (node (lf 1597603) (lf 98966247473176) (lf 1597603) (lf 1597603)) (lf 55528894275619) (lf 1613893) (lf 139654017433774)) (node (node (lf 1433735) (lf 138550008840236) (lf 1433735) (lf 1433735)) (lf 10994736881380318601250) (lf 778319) (lf 3514795)) (node (node (lf 117110136283269) (lf 15033983072) (lf 117110136283269) (lf 117110136283269)) (lf 3959873587) (lf 6376104027) (lf 3359031)) (node (lf 6936696433977169445004) (lf 106115557187741) (lf 1876069) (lf 3285391))) (node (node (node (lf 13221666949) (lf 94568469331996) (lf 13221666949) (lf 13221666949)) (lf 125905692565667) (lf 1630279) (lf 811059)) (node (node (lf 10805715081) (lf 17047126068) (lf 10805715081) (lf 10805715081)) (lf 8707709976289488486564) (lf 1008921229322190992) (lf 3457297)) (node (node (lf 7895918115861830975622) (lf 17047289928) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1387137825643986964) (lf 53332555702301) (lf 3506497)) (node (lf 12819095707) (lf 139100905906333) (lf 13208400242012121219142) (lf 3449251))) (node (node (node (lf 40133852274697) (lf 17046929436) (lf 40133852274697) (lf 40133852274697)) (lf 56627600613411) (lf 936859236700815496) (lf 2072701)) (node (node (lf 10403111059) (lf 12482797626) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 51132995625029) (lf 3490077)) (node (node (lf 10268876937) (lf 123159664394326) (lf 10268876937) (lf 10268876937)) (lf 12819292327) (lf 139103322218701) (lf 3342667)) (node (lf 87046200935750735069642768) (lf 140200686117047) (lf 7449960491) (lf 11543085063))) (node (node (node (lf 95117487743109) (lf 138549740404776) (lf 95117487743109) (lf 95117487743109)) (lf 10920688686960707141640) (lf 5167947789) (lf 2089150)) (node (node (lf 46732801187861) (lf 13893107776) (lf 46732801187861) (lf 46732801187861)) (lf 35737416572945) (lf 14430126278) (lf 3506473)) (node (lf 981871590655615122) (lf 1384601) (lf 123709823778976) (lf 3342687)) (node (lf 2885984291) (lf 175926223028256) (lf 68726792233005) (lf 14227767303))))) (node (node (node (node (node (lf 548869) (lf 15033491552) (lf 548869) (lf 548869)) (lf 11208532131) (lf 12953575585) (lf 138554371768524)) (node (node (lf 139271) (lf 105564659515436) (lf 139271) (lf 139271)) (lf 11879653543) (lf 14027432133) (lf 3195139)) (node (node (lf 99516339626131) (lf 126456722931776) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783085) (lf 6510272597) (lf 3309867)) (node (lf 10478164982626875818004) (lf 11585104751532957909034) (lf 1859683) (lf 3375461))) (node (node (node (lf 2483101701) (lf 13087473688) (lf 2483101701) (lf 2483101701)) (lf 55528894308389) (lf 55531042021381) (lf 1657385143260282928)) (node (node (lf 1140957193) (lf 12080144436) (lf 1140957193) (lf 1140957193)) (lf 95669055742114) (lf 1712209) (lf 3227913)) (node (node (lf 17044108140563) (lf 16912449603) (lf 17044108140563) (lf 17044108140563)) (lf 12148170899) (lf 14832853203) (lf 3522871)) (node (lf 2214846491) (lf 103916399599773) (lf 1603336999258325028) (lf 3441009))) (node (node (node (lf 188423) (lf 10469531676) (lf 188423) (lf 188423)) (lf 125906229469349) (lf 8486430125394151096454) (lf 1728691)) (node (node (lf 14027202705) (lf 109963377180726) (lf 14027202705) (lf 14027202705)) (lf 3288719399) (lf 6107619411) (lf 3277077)) (node (node (lf 13745439023113) (lf 15301640271) (lf 13745439023113) (lf 13745439023113)) (lf 12148056213) (lf 68725718491165) (lf 3293509)) (node (lf 53328528793629) (lf 35738356244511) (lf 15504007367) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 105564391079976) (lf 92918464454789) (lf 92918464454789)) (lf 56628540203047) (lf 12175328519692063703106) (lf 1711436586065690716)) (node (node (lf 29138736029715) (lf 116560715481146) (lf 29138736029715) (lf 29138736029715)) (lf 8781505959783715651750) (lf 12544200348022960848916) (lf 3326241)) (node (node (lf 32437539397651) (lf 125359358771296) (lf 32437539397651) (lf 32437539397651)) (lf 12953510041) (lf 139103053717661) (lf 3342673)) (node (lf 88521223381137) (lf 140200551866551) (lf 59930565189677) (lf 12214919222)))) (node (node (node (node (lf 1204357) (lf 16912449543) (lf 1204357) (lf 1204357)) (lf 8338730055520019054755) (lf 581699) (lf 7449960551)) (node (node (lf 647199) (lf 11543371820) (lf 647199) (lf 647199)) (lf 1384585) (lf 15906480325) (lf 3285391)) (node (node (lf 99516339658901) (lf 13423370312) (lf 99516339658901) (lf 99516339658901)) (lf 864788446912512144) (lf 6510272537) (lf 3522861)) (node (lf 121506840682651) (lf 102816351084699) (lf 7181492323) (lf 3539301))) (node (node (node (lf 4630618117) (lf 117657945423896) (lf 4630618117) (lf 4630618117)) (lf 55528357404677) (lf 117111478853765) (lf 1007735)) (node (node (lf 2214731785) (lf 13893009460) (lf 2214731785) (lf 2214731785)) (lf 11068532859376786292748) (lf 6510223433) (lf 3326221)) (node (node (lf 47832447000599) (lf 13422420040) (lf 47832447000599) (lf 47832447000599)) (lf 12550824099) (lf 68725987057755) (lf 3277119)) (node (lf 4228112411) (lf 139101174472885) (lf 15906676933) (lf 3359091))) (node (node (node (lf 1237127) (lf 13892812828) (lf 1237127) (lf 1237127)) (lf 125906229436549) (lf 44535120453641) (lf 7986667575)) (node (node (lf 5570207763) (lf 117659958689846) (lf 5570207763) (lf 5570207763)) (lf 4228243499) (lf 14698586323) (lf 3424537)) (node (node (lf 18143619751945) (lf 2080975) (lf 18143619751945) (lf 18143619751945)) (lf 34638307581975) (lf 123709890977949) (lf 3408201)) (node (lf 53328528777241) (lf 34638576148511) (lf 1892553) (lf 3383707))) (node (node (node (lf 24740957921293) (lf 11274936360) (lf 24740957921293) (lf 24740957921293)) (lf 127005338427555) (lf 119860593524930) (lf 16980476092)) (node (node (lf 29139004497941) (lf 126456320278586) (lf 29139004497941) (lf 29139004497941)) (lf 3288719401) (lf 120960574963908) (lf 3211559)) (node (node (lf 10404368998033204142098) (lf 126459138850916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1499289) (lf 53332690034719) (lf 3359063)) (node (lf 123708011454621) (lf 140200551833759) (lf 7315693613) (lf 12886007872)))) (node (node (node (node (lf 1335431) (lf 85772107743256) (lf 1335431) (lf 1335431)) (lf 55528088969251) (lf 1630403) (lf 140203773452463)) (node (node (lf 1302673) (lf 123156845821996) (lf 1302673) (lf 1302673)) (lf 58827831877675) (lf 8707854109071898083468) (lf 3416479)) (node (node (lf 99516339626117) (lf 14362001475) (lf 99516339626117) (lf 99516339626117)) (lf 3959857203) (lf 5704851481) (lf 3473717)) (node (lf 103914654638229) (lf 846779546229620890) (lf 15369789603) (lf 3457383))) (node (node (node (lf 10000375941) (lf 138548666662936) (lf 10000375941) (lf 10000375941)) (lf 95119098552483) (lf 8412634141899923931268) (lf 1007699)) (node (node (lf 5436088337) (lf 125356405981236) (lf 5436088337) (lf 5436088337)) (lf 130303739125901) (lf 123709085556937) (lf 3260687)) (node (node (lf 118207768879251) (lf 125357748158536) (lf 118207768879251) (lf 118207768879251)) (lf 1387137825643986964) (lf 68725987057749) (lf 3408193)) (node (lf 10805829783) (lf 103915996946589) (lf 1892455) (lf 3228023))) (node (node (node (lf 22541666164741) (lf 125354795368476) (lf 22541666164741) (lf 22541666164741)) (lf 8412526040113757855876) (lf 114912455614661) (lf 8389615675)) (node (node (lf 10403094675) (lf 138550679928886) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 14698569875) (lf 3375389)) (node (node (lf 88520954929301) (lf 126458065109076) (lf 88520954929301) (lf 88520954929301)) (lf 11437512784544503578646) (lf 123709890928845) (lf 3244363)) (node (lf 35736342700049) (lf 106115691405487) (lf 1646761) (lf 10470088732))) (node (node (node (lf 9887797112474236461060) (lf 123156577386536) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26940786663461) (lf 5436448781) (lf 139104060407996)) (node (node (lf 46732801155093) (lf 13087801408) (lf 46732801155093) (lf 46732801155093)) (lf 3288703017) (lf 120960574849172) (lf 3408169)) (node (node (lf 120409073885339) (lf 17047535718) (lf 120409073885339) (lf 120409073885339)) (lf 1482905) (lf 6510223393) (lf 3244381)) (node (lf 8265006124671624741008) (lf 35738356162593) (lf 68726792429645) (lf 13422878792)))) (node (node (node (node (lf 873787397950718084) (lf 100065759117336) (lf 873787397950718084) (lf 873787397950718084)) (lf 29140078370853) (lf 55530505183301) (lf 7449976881)) (node (node (lf 1433759) (lf 17047060524) (lf 1433759) (lf 1433759)) (lf 96218878664867) (lf 909391) (lf 3547567)) (node (node (lf 6641530511650192507012) (lf 15301640259) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3691405347) (lf 6241869907) (lf 3408183)) (node (lf 8117414157133615939732) (lf 139101174472891) (lf 59930162520133) (lf 3309935))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 13221798021) (lf 13221798021)) (lf 125906229436579) (lf 56630687899719) (lf 679987)) (node (node (lf 11879456905) (lf 102266795671606) (lf 11879456905) (lf 11879456905)) (lf 8707709976289488486540) (lf 1728595) (lf 3358995)) (node (node (lf 7896026205551489900678) (lf 14227767375) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1387137825643986964) (lf 68725987057693) (lf 3522881)) (node (lf 12819095703) (lf 7084401006900703232156) (lf 13208400242012121219110) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 94569274638376) (lf 40134926016521) (lf 40134926016521)) (lf 30239724216359) (lf 647245) (lf 68727732019293)) (node (node (lf 14161240211) (lf 13087752250) (lf 14161240211) (lf 14161240211)) (lf 12819226795) (lf 6241820741) (lf 3522845)) (node (node (lf 720660063086346376) (lf 125358687682646) (lf 720660063086346376) (lf 720660063086346376)) (lf 12819292311) (lf 123709890863261) (lf 3457357)) (node (lf 88521357631641) (lf 140200686117039) (lf 1941613) (lf 11543830572))) (node (node (node (lf 95118293082253) (lf 17047027752) (lf 95118293082253) (lf 95118293082253)) (lf 1333091880732508196) (lf 7315628109) (lf 17114710206)) (node (node (lf 46732801122309) (lf 116561118134336) (lf 46732801122309) (lf 46732801122309)) (lf 4362477609) (lf 14430126230) (lf 3522857)) (node (lf 981886983952621714) (lf 864791196094234776) (lf 15101296800) (lf 3408225)) (node (lf 6644080675) (lf 1441187619047604256) (lf 139104127590605) (lf 14228185172))))) (node (node (node (node (node (lf 548899) (lf 15301640199) (lf 548899) (lf 548899)) (lf 11476967587) (lf 869299194305052832) (lf 130307430383788)) (node (node (lf 253969) (lf 11543273516) (lf 253969) (lf 253969)) (lf 1384615) (lf 14832771277) (lf 3227907)) (node (node (lf 117108525670547) (lf 138551351017536) (lf 117108525670547) (lf 117108525670547)) (lf 97318390276241) (lf 5839167561) (lf 3391789)) (node (lf 10478164982626875768844) (lf 11585104751532957909018) (lf 6913040483) (lf 3391845))) (node (node (node (lf 4630585349) (lf 109961363914776) (lf 4630585349) (lf 4630585349)) (lf 55528088969221) (lf 97926090784102505085681668) (lf 1657385143260282928)) (node (node (lf 2214731789) (lf 13087703092) (lf 2214731789) (lf 2214731789)) (lf 1417261) (lf 53331750395977) (lf 3178765)) (node (node (lf 30238247673875) (lf 16913031292) (lf 30238247673875) (lf 30238247673875)) (lf 12550856883) (lf 14832853147) (lf 3359035)) (node (lf 2214846487) (lf 139100906021037) (lf 13134568224772871192612) (lf 3457393))) (node (node (node (lf 319495) (lf 13087506460) (lf 319495) (lf 319495)) (lf 99517413499013) (lf 8486466157489704943750) (lf 15168323762)) (node (node (lf 7674638256168252833928) (lf 12214460470) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228259887) (lf 5839151123) (lf 3227927)) (node (node (lf 1677910037) (lf 16912449615) (lf 1677910037) (lf 1677910037)) (lf 846776247694688404) (lf 105180088500219139439820828) (lf 3211591)) (node (lf 35736342749209) (lf 35738356211759) (lf 16040911047) (lf 3441021))) (node (node (node (lf 110511187435657) (lf 11274838056) (lf 110511187435657) (lf 110511187435657)) (lf 88858040197222780681601030) (lf 1679555) (lf 208915598770268)) (node (node (lf 46730922074131) (lf 117660227125306) (lf 46730922074131) (lf 46730922074131)) (lf 1450033) (lf 121510330785989) (lf 3359011)) (node (node (lf 50031738724379) (lf 126458870415456) (lf 50031738724379) (lf 50031738724379)) (lf 1581239) (lf 139103053652125) (lf 3391829)) (node (lf 123705863938201) (lf 140200551866543) (lf 68726792478765) (lf 12482723847)))) (node (node (node (node (lf 1335429) (lf 16912539772) (lf 1335429) (lf 1335429)) (lf 1351717) (lf 680003) (lf 7449960495)) (node (node (lf 647215) (lf 13892943916) (lf 647215) (lf 647215)) (lf 1400875) (lf 13758931085) (lf 3293443)) (node (node (lf 117108525703317) (lf 1597519) (lf 117108525703317) (lf 117108525703317)) (lf 864788446778294416) (lf 5839069209) (lf 3375413)) (node (lf 86322065875085) (lf 855787295844221098) (lf 6913024035) (lf 3359079))) (node (node (node (lf 2483200005) (lf 123155503644696) (lf 2483200005) (lf 2483200005)) (lf 55528894275589) (lf 125908377247941) (lf 974947)) (node (node (lf 3288473609) (lf 116560312827956) (lf 3288473609) (lf 3288473609)) (lf 11068532859376786243596) (lf 5436416017) (lf 3162383)) (node (node (lf 47832446984211) (lf 116561655005256) (lf 47832446984211) (lf 47832446984211)) (lf 12550824083) (lf 53332555816989) (lf 3326271)) (node (lf 4228112407) (lf 106115557073053) (lf 15906676901) (lf 3391859))) (node (node (node (lf 1368199) (lf 116558702215196) (lf 1368199) (lf 1368199)) (lf 8412526040113757855906) (lf 44535120437257) (lf 1684411688424226870)) (node (node (lf 1812127763) (lf 123157516910646) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 14295916691) (lf 3490073)) (node (node (lf 2214797333) (lf 117661971955796) (lf 2214797333) (lf 2214797333)) (lf 65425170161703) (lf 139103053766869) (lf 3539273)) (node (lf 35736342732817) (lf 11732417495893935505438) (lf 1892521) (lf 10200743943))) (node (node (node (lf 42334217707533) (lf 13892911144) (lf 42334217707533) (lf 42334217707533)) (lf 127005875298467) (lf 1679437) (lf 16980345020)) (node (node (lf 46731190542357) (lf 138550948364346) (lf 46731190542357) (lf 46731190542357)) (lf 4362477615) (lf 120960574963860) (lf 3227943)) (node (node (lf 102815008792731) (lf 138553766936676) (lf 102815008792731) (lf 102815008792731)) (lf 1581237) (lf 12913148743045081579550) (lf 3408215)) (node (lf 123705863905425) (lf 7084410014100092207262) (lf 8389501005) (lf 1105987)))) (node (node (node (node (lf 1335443) (lf 92369177608216) (lf 1335443) (lf 1335443)) (lf 29140078338083) (lf 1728707) (lf 139654017630414)) (node (node (lf 1433745) (lf 125355869110316) (lf 1433745) (lf 1433745)) (lf 58827831894059) (lf 663631) (lf 3449251)) (node (node (lf 117108525670533) (lf 14362894422) (lf 117108525670533) (lf 117108525670533)) (lf 3557187619) (lf 6510157849) (lf 3506485)) (node (lf 121506840682645) (lf 855786745484361882) (lf 15504007331) (lf 3539303))) (node (node (node (lf 11074117765) (lf 17046896664) (lf 11074117765) (lf 11074117765)) (lf 99517145063587) (lf 8412670170696942895236) (lf 1007667)) (node (node (lf 82209907429036952849055752) (lf 126455917625396) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130304007577765) (lf 123709085524113) (lf 3293455)) (node (node (lf 118208171548823) (lf 126457259802696) (lf 118208171548823) (lf 118208171548823)) (lf 169328347856932) (lf 53332555767837) (lf 3440961)) (node (lf 12819112095) (lf 139100905971885) (lf 61029808365607) (lf 3252619))) (node (node (node (lf 40134925950981) (lf 126454307012636) (lf 40134925950981) (lf 40134925950981)) (lf 1368103) (lf 13490512069) (lf 8255266875)) (node (node (lf 12013707411) (lf 17047142454) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 8043744303020015894674) (lf 3391773)) (node (node (lf 10805780631) (lf 138552693194836) (lf 10805780631) (lf 10805780631)) (lf 11437512780695877238806) (lf 139103322218709) (lf 3260747)) (node (lf 53330676293657) (lf 106115691405471) (lf 126459139653800) (lf 11274616839))) (node (node (node (lf 9887797121270329483268) (lf 125355600674856) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 22542605918217) (lf 6241755205) (lf 2089198)) (node (node (lf 29139004465157) (lf 109964048269376) (lf 29139004465157) (lf 29139004465157)) (lf 35737416605713) (lf 1761367) (lf 3424553)) (node (node (lf 120409073868947) (lf 17047715964) (lf 120409073868947) (lf 120409073868947)) (lf 1581225) (lf 12986944728738600452128) (lf 3277149)) (node (lf 1335331) (lf 1441187619047604256) (lf 68726792429613) (lf 1105999)))) (node (node (node (node (lf 1089541) (lf 102264782405656) (lf 1089541) (lf 1089541)) (lf 24741763391493) (lf 55531042054213) (lf 7315529777)) (node (node (lf 1695903) (lf 100067638165556) (lf 1695903) (lf 1695903)) (lf 102816082665643) (lf 1712335) (lf 3383707)) (node (node (lf 7822122132367603810436) (lf 15302418532) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691405331) (lf 8255152219) (lf 3424567)) (node (lf 8117414157133615939724) (lf 103916399665325) (lf 59930162274341) (lf 3342703))) (node (node (node (lf 7231862348606289805445) (lf 100066027552796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413531813) (lf 98530627489893313900199942) (lf 13651140118577370775602)) (node (node (lf 14026940553) (lf 105565330604086) (lf 14026940553) (lf 14026940553)) (lf 8707709974640019669132) (lf 5839167571) (lf 3424531)) (node (node (lf 7896026205551422750854) (lf 14228774996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 169328347742228) (lf 68725718556749) (lf 3547567)) (node (lf 1318945) (lf 1564735) (lf 13208364209366475784230) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 98967321215016) (lf 40134926082057) (lf 40134926082057)) (lf 56628003282983) (lf 630851) (lf 1711436586065690716)) (node (node (lf 7748434236364146507923) (lf 109963645616186) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452267) (lf 6241820693) (lf 3178785)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (lf 855784546461073558) (lf 139103322218653) (lf 3178833)) (node (lf 106113677910173) (lf 140200686117023) (lf 7315742821) (lf 12080021511))) (node (node (node (lf 95118293049477) (lf 98967589650476) (lf 95118293049477) (lf 95118293049477)) (lf 1333088032240467976) (lf 6241755149) (lf 17114710206)) (node (node (lf 83418980732527781374738436) (lf 117660629778496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288670225) (lf 118211594469526) (lf 3162411)) (node (lf 1286173) (lf 1531963) (lf 123709823778976) (lf 3490145)) (node (lf 2886000675) (lf 1441187619047604256) (lf 139104127590573) (lf 14362001415))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301927012) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15235063971) (lf 1597507) (lf 138554371571884)) (node (node (lf 385041) (lf 13087637548) (lf 385041) (lf 385041)) (lf 1384613) (lf 15906513101) (lf 3252619)) (node (node (lf 117110136283283) (lf 17047224384) (lf 117110136283283) (lf 117110136283283)) (lf 106114751766673) (lf 5839167513) (lf 3440941)) (node (lf 88521223397525) (lf 11585104749883086422042) (lf 7181475939) (lf 3424613))) (node (node (node (lf 1409392645) (lf 10201194520) (lf 1409392645) (lf 1409392645)) (lf 29140078338053) (lf 117111747322053) (lf 202317522141232)) (node (node (lf 3288473613) (lf 109963242962996) (lf 3288473613) (lf 3288473613)) (lf 11068262641749675245580) (lf 5436448841) (lf 3195149)) (node (node (lf 47830433718291) (lf 2080835) (lf 47830433718291) (lf 47830433718291)) (lf 12282388643) (lf 120960977617050) (lf 3440955)) (node (lf 4228128799) (lf 139100906021021) (lf 1603340847750348836) (lf 3482023))) (node (node (node (lf 581639) (lf 109961632350236) (lf 581639) (lf 581639)) (lf 125906229502117) (lf 1646665) (lf 7986798679)) (node (node (lf 1543675923) (lf 13893025846) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 6107586579) (lf 3277079)) (node (node (lf 18143619768329) (lf 16913129596) (lf 18143619768329) (lf 18143619768329)) (lf 1499191) (lf 123709890978005) (lf 3227975)) (node (lf 53330676293663) (lf 35738356211743) (lf 1071983720075411622) (lf 3473789))) (node (node (node (lf 7379454317793297612932) (lf 13087604776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 88859811120685952352403462) (lf 1794253) (lf 139104127525053)) (node (node (lf 29139004465171) (lf 123157785346106) (lf 29139004465171) (lf 29139004465171)) (lf 35737416622125) (lf 121510330785941) (lf 3178789)) (node (node (lf 50029859659795) (lf 138553498501216) (lf 50029859659795) (lf 50029859659795)) (lf 12282306713) (lf 9298167940976811344076) (lf 3424597)) (node (lf 106113677893777) (lf 140200551866527) (lf 8389501029) (lf 12483354682)))) (node (node (node (node (lf 1597573) (lf 2080775) (lf 1597573) (lf 1597573)) (lf 24741763391523) (lf 811075) (lf 7449927727)) (node (node (lf 9961593105864873607174) (lf 116559775957036) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 32438747504683) (lf 15906611405) (lf 3326211)) (node (node (lf 117108257235077) (lf 14227767363) (lf 117108257235077) (lf 117108257235077)) (lf 1466419) (lf 6510256201) (lf 3391797)) (node (lf 121506572230805) (lf 855787295844221082) (lf 106993846205060452603936802) (lf 3408231))) (node (node (node (lf 4630683653) (lf 125354526933016) (lf 4630683653) (lf 4630683653)) (lf 88253503491431971867082756) (lf 117111747289221) (lf 974899)) (node (node (lf 5435957257) (lf 117659824472116) (lf 5435957257) (lf 5435957257)) (lf 97318390292621) (lf 6510223377) (lf 3211535)) (node (node (lf 47832447049751) (lf 117661166649416) (lf 47832447049751) (lf 47832447049751)) (lf 6863008549520194945170) (lf 68725718605909) (lf 3350935)) (node (lf 6375596055) (lf 139101174472877) (lf 130307497435301) (lf 3424627))) (node (node (node (lf 1630343) (lf 117658213859356) (lf 1630343) (lf 1630343)) (lf 8412490009117514285188) (lf 4899512329) (lf 8389615723)) (node (node (lf 82814444134824463330082835) (lf 125356540198966) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228243495) (lf 14698602707) (lf 3195163)) (node (node (lf 2214797321) (lf 123159530176596) (lf 2214797321) (lf 2214797321)) (lf 11437260579116744491030) (lf 121510733455517) (lf 3162443)) (node (lf 53328528777233) (lf 11732412989545260630046) (lf 1876169) (lf 10201653272))) (node (node (node (lf 24740957888517) (lf 116559507521576) (lf 24740957888517) (lf 24740957888517)) (lf 8486322024707362447494) (lf 5436448837) (lf 139104060407996)) (node (node (lf 29138736029701) (lf 17047175226) (lf 29138736029701) (lf 29138736029701)) (lf 35737416605737) (lf 117112082825364) (lf 3309863)) (node (node (lf 102814874558611) (lf 17047519332) (lf 102814874558611) (lf 102814874558611)) (lf 12148088985) (lf 1843297) (lf 3473755)) (node (lf 123708011454609) (lf 9371810785588483047582) (lf 8389500973) (lf 1597575)))) (node (node (node (node (lf 1597587) (lf 94568200896536) (lf 1597587) (lf 1597587)) (lf 55528357404707) (lf 1859779) (lf 131407076245678)) (node (node (lf 1302663) (lf 126455380754476) (lf 1302663) (lf 1302663)) (lf 10994736874783114616866) (lf 647239) (lf 3482023)) (node (node (lf 117110136348821) (lf 15033172035) (lf 117110136348821) (lf 117110136348821)) (lf 3557187603) (lf 1794139) (lf 3522869)) (node (lf 121506572181645) (lf 106115557187757) (lf 1035953273856082082) (lf 3211631))) (node (node (node (lf 13221601413) (lf 92369446043676) (lf 13221601413) (lf 13221601413)) (lf 99517413499043) (lf 8412670172895966150788) (lf 811091)) (node (node (lf 10805715085) (lf 138550545711156) (lf 10805715085) (lf 10805715085)) (lf 6936768500368374268044) (lf 941365585509941392) (lf 3326223)) (node (node (lf 6715326495144419672198) (lf 138551887888456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 169328347856916) (lf 68725987057741) (lf 3473729)) (node (lf 10671579287) (lf 139100905971869) (lf 65428391780391) (lf 3342711))) (node (node (node (lf 22541666230281) (lf 138548935098396) (lf 22541666230281) (lf 22541666230281)) (lf 30239321546787) (lf 14027399367) (lf 8255135803)) (node (node (lf 14161191059) (lf 105565599039546) (lf 14161191059) (lf 14161191059)) (lf 12819243183) (lf 1744981) (lf 3440925)) (node (node (lf 10805780629) (lf 17047388244) (lf 10805780629) (lf 10805780629)) (lf 11437512784544503480342) (lf 123709890928797) (lf 3293515)) (node (lf 53330676293649) (lf 140200686117051) (lf 7315742763) (lf 11275395112))) (node (node (node (lf 9887797121271134789636) (lf 126455112319016) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 26940786663433) (lf 7315497029) (lf 17114710206)) (node (node (lf 46731190509573) (lf 12885549120) (lf 46731190509573) (lf 46731190509573)) (lf 4362477613) (lf 103367511432038389123694614) (lf 3457321)) (node (lf 837756402579759250) (lf 1581209) (lf 15101296848) (lf 3318163)) (node (lf 2617548835) (lf 175926223028272) (lf 59930162339885) (lf 1695879)))) (node (node (node (node (lf 872488965) (lf 105563317338136) (lf 872488965) (lf 872488965)) (lf 55528357437477) (lf 55530236715013) (lf 202317522370640)) (node (node (lf 927837191354318982) (lf 102266661453876) (lf 927837191354318982) (lf 927837191354318982)) (lf 102815948431523) (lf 1695943) (lf 3178761)) (node (node (lf 7822230218758660702340) (lf 15435874371) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12550840499) (lf 6241869851) (lf 3473719)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 1603340847750594628) (lf 3375473))) (node (node (node (lf 1105927) (lf 102265050841116) (lf 1105927) (lf 1105927)) (lf 95119098552453) (lf 127008023060679) (lf 1859795)) (node (node (lf 11879587985) (lf 12214362166) (lf 11879587985) (lf 11879587985)) (lf 8707709976289488437388) (lf 6107603027) (lf 3490067)) (node (node (lf 1253401) (lf 14362001487) (lf 1253401) (lf 1253401)) (lf 12148170901) (lf 51132995575837) (lf 3178821)) (node (lf 18144022470681) (lf 35738356244535) (lf 13208400238163494748198) (lf 3375485))) (node (node (node (lf 79791760533807327459983364) (lf 100066832859176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 56628540153895) (lf 745551) (lf 208915598884972)) (node (node (lf 1220629) (lf 12482895930) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 5704818709) (lf 3244321)) (node (node (lf 32437673631771) (lf 138552827412566) (lf 32437673631771) (lf 32437673631771)) (lf 12282405017) (lf 139103053717709) (lf 3211601)) (node (lf 123705863954589) (lf 105015911309487) (lf 8389501035) (lf 12080701492))) (node (node (node (lf 112711552966797) (lf 100067101294636) (lf 112711552966797) (lf 112711552966797)) (lf 1333091880732508168) (lf 7315496973) (lf 3162371)) (node (node (lf 86321931657363) (lf 123158187999296) (lf 86321931657363) (lf 86321931657363)) (lf 4362477585) (lf 14430027926) (lf 3195179)) (node (lf 18143888236557) (lf 34638576050203) (lf 15101198496) (lf 3514795)) (node (lf 6644129827) (lf 175926222913568) (lf 130307497500845) (lf 14362402902))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13aa4bbc2f707ed 0x183c2dd49798852 0x77c04f497b84c6 0x1f0c387497d83d2) (w 0x260638c835292ff 0x1c424c1c6530cbd 0x155433449858d2a 0x1a143da8752930f)) (q (w 0xfb24c4c00708c6 0x11aa4c5c093012a 0xeea4c6c5490ab2 0x1cea4c7c3d907c6) (w 0xc4419b473b8d36 0x264e18983349323 0x1c4c4cac7a70f11 0x1a124ccc5a1132f))) (q (q (w 0x230a342c0070d0e 0xc4c18888dd07c6 0x1a0c3de86ae8d0f 0x57c4cdc007011e) (w 0x60c037899d82c6 0x1ee439a499f830a 0x2c00a824e9343 0x1c663e58718849f)) (q (w 0xfd41a889a38e62 0x269632482ef04be 0x1f024d3c7cb0f19 0x26ae39989a98f86) (w 0x26be1fc89ad8cc2 0x26ba4d8c9ab07f1 0x14406249af83aa 0x26d618983369367)))) (q (q (q (w 0x1f124dbc6990ed1 0x198c19b89b9930a 0x88c19a49bb8626 0x26fe2648500937b) (w 0xcd24e0c2290669 0x1a4435b49c38436 0x14a432e4691811e 0x271608b83448d6f)) (q (w 0x27a3d5c7ab0c79 0x150433049c783da 0x40426684ec9393 0x272e3e587be8203) (w 0x13e24e6c3d90cf1 0x1a6c38b49cf8992 0x19aa4e8c3370e2f 0x128c31149d38bb6))) (q (q (w 0x275e265864493ab 0x19c238ec7b90e39 0x132427d49d98ac6 0x27760e483fe93b7) (w 0x277e0db80d9026d 0x1e42391c69b0e45 0x26a43d047918f72 0x278e39983fe93c3)) (q (w 0xffa3bec77f0ef9 0x155427649e59356 0x27a61de867893cf 0x13b24f5c5630cd9) (w 0x268c1a949ed8aae 0x181e247860693df 0x118c35787bd0ea1 0x1f2c3cf49f1811e))))) (q (q (q (q (w 0x27d6103864493e7 0x26924fbc7190de1 0x19d44b749f9877e 0x27f61d5866c93f7) (w 0x236e46d87e70035 0x1c1c3c3c7b90f0d 0x280626680dc93ff 0x280e3fd893d013d)) (q (w 0x19c2488c9110035 0x1ef437f4a058bfa 0x281e4bf87328dff 0x19ca504c5fd0cd5) (w 0x1ccc1fa4a0b875e 0x1c1a506c7850d26 0x41c5004a0f8f72 0x283e50787109403))) (q (q (w 0x1b3a382c7c30e09 0x150433246cf8f7a 0x284e1d7866a9423 0x19e250ac4cb09d9) (w 0x25bc4748a1787ae 0xab44ff85a69433 0x1f0c3c249ff8bea 0x1e8250ec7a11437)) (q (w 0x1c2250fc2ad0e0a 0x28863e387098f4e 0x18a43b287c30f41 0x1a6e34d86da8ecb) (w 0x27a36dc6970e25 0x27a511c2d7036a 0xc441a843d587aa 0x289e4cb85a2944b)))) (q (q (q (w 0xc4419c4a298672 0x28b63d387c69457 0x28861568a210cbd 0x28be27186330cc1) (w 0x1504518c6530cc1 0x28d61df83f49467 0x1a4e387869313c5 0x19e44b4470f867a)) (q (w 0x122c2448668946f 0x176c29486689473 0x28f6503833c9477 0xd1236ac7c30da9) (w 0xebc3364a3f846e 0x1a5c389833c9483 0x27a521c5a30f12 0xcac00d4a4585b6))) (q (q (w 0x27cc3c64a47865a 0xf6c1ee809e8f1b 0x29261d8866c93e7 0x12cc2c04a4b8ac6) (w 0x293e1de83fa949b 0x19b2528c63f09d9 0x29562ae8a53876e 0xa6252bc55d0cd9)) (q (w 0x296615382ad0bae 0x199252dc10d02b5 0xe9c3364a5d8bea 0x27a530c56314bf) (w 0x6d45224a638602 0x6c4522c38f0726 0xf561e983d494cb 0x158c533c4c909d9)))))) (q (q (q (q (q (w 0xe4a535c10d14d3 0x1c941c24a6d853e 0x5b41c94a6f8d3a 0x29ce33c890694e3) (w 0x29d61f283e7013d 0x28da53bc3130675 0x1b6251bc1e1036a 0xf7c1c646d98d32)) (q (w 0x29e61ce838e87bf 0x29ee18c83bf0709 0x18a23a8c75108c5 0xa741ef4a7d943a) (w 0x5b41f0838e87bf 0x198253fc3df013e 0xa7c1c64a818c6a 0x1f143b48a2e9507))) (q (q (w 0x1c4438a86950d32 0x1d9e3dc87668d33 0x168c3b4c9970669 0x2a163188635145f) (w 0x186417082dd0719 0x2a1e3dc87c48c33 0x2a2617f84af0c51 0x4b413182611335)) (q (w 0x1682545c35306a2 0x1d3c2314a8d8b0a 0xb6404f474f8d02 0x5542bf42d9817e) (w 0x2a4638c87be951f 0x1c92549c4cb09d5 0x133c27c49cb9396 0x2a5e2648644952b)))) (q (q (q (w 0x1b0254cc4cb09e1 0x1c07e867f0f76 0x1acc3cc872a8d83 0x2a7604783cf1537) (w 0x1d740ec805d0961 0x23c35686810dba 0x2cc13d8281059e 0x34c29281788d03)) (q (w 0x9340068252953f 0x94e3e5876a849b 0x13ca3b5c0f30679 0x153454c4aa18aaa) (w 0x7544f2865e9533 0x2a9612f827c9547 0x9ea553c9a307ed 0x18c432f4aa984be))) (q (q (w 0x1e143e08aab8b42 0x10c02283548f0b 0x197c4d583f68f83 0x216a556c653077e) (w 0x8a411188970b9a 0x2abe2cf85a70b0a 0x2ac617b85ef1559 0x2ace324825f06a1)) (q (w 0x270a4e3c1e1138d 0x18c42d04ab58626 0x1e2455cc663156f 0x1c4c34a86970f8a) (w 0x1dfc36646958e22 0x96c1e483508d9b 0x2af603f82be9577 0x1a2e231868b0ea9))))) (q (q (q (q (w 0x87414047558eea 0x2afe17d83fe8eeb 0x2b062c285eb0b41 0x167a561c41d0b4d) (w 0x286c3794ac58b0a 0xfe2564c5a7158f 0x1d4c2314acb8392 0x26864d086f48ea7)) (q (w 0x91c1a24acd87fa 0x1bd63dc86f4959f 0x1ab24d0c9a10501 0x1d76047875d0f76) (w 0x1bda4fcc31913f1 0xbec55486978d2e 0x2b4e03f82bc95a3 0x2b5639a871d1565))) (q (q (w 0x1a74325812b1301 0x26060ea89688d3b 0x1b2a357c6af011d 0x179c32f46cb8f72) (w 0x1e26516878895af 0x179c2cf4a2d8cba 0xc1c181809e95b3 0x4ac325835295b7)) (q (w 0x2b7e4f0862895bb 0x1b6c37b4ae18cbe 0x2b1237bc76b0db7 0x88c5154ac5883a) (w 0x4a4092899a95c7 0x2b9e188833495cb 0xc641fa89a315b9 0x1e242d04ae9877e)))) (q (q (q (w 0x18d431c86630f13 0x2bb632184ee95d7 0x2bbe2b0854f08d5 0x13bc578c6430689) (w 0x24a44a58aee95e7 0x2bd62a6852695df 0x24a44a5898d0cd9 0x2bde1888354931b)) (q (w 0x16823c2c7c30f09 0x2be62c28aa9158e 0x25ba57dc25506b9 0x88c1404afd8b9e) (w 0xc7c1ce834495ff 0x2b744d183f89603 0x2c161b688b89607 0x118a583c4c909dd))) (q (q (w 0x14ec33047598eb2 0x1bc2585c6531613 0x2352586c5bf134e 0x2352587c9610c96) (w 0x1912588c9730c92 0x1ed43514b138b2a 0x2c5629986648d47 0x1a3a0c7b50e81)) (q (w 0x68258bc7bb0cfe 0x82a58cc07b03c6 0xa7c15b4b1b853e 0x48427d4b1d8466) (w 0x2c861f18678963f 0x1c463888a870cc1 0xcda543c7e7013d 0x1f1433047118e22))))))) (q (q (q (q (q (q (w 0x2c9625586289647 0xcda593c5ef0cc9 0xfac04f4b2981be 0xc444e14b2b87d2) (w 0x8a410d8874965b 0x2bac34a8334965f 0x2cce29184f89663 0x9ea099c13309f5)) (q (w 0x10da59ac3390db6 0x14941c744378822 0x66403e8a46966f 0x2aca523c525166e) (w 0x123c2b34b398622 0x2cee11188948acf 0x23a359c7990d65 0xbf454dc3cd1536))) (q (q (w 0x1d3c39f4b3d85d6 0x2d0621f84fe967f 0x1fbe3f787f708d5 0x1c423fbc6090c4d) (w 0x1eec36e4b4381f2 0x19ec48346dd8d5a 0x1b7636e808e968b 0x189c5a3c6090cf9)) (q (w 0x19ea5a5c4ab1693 0xc9453f4b4d87ae 0x88c4174a7f8746 0x23845434b4f902a) (w 0x2d4633c88ee950f 0x2d4e24784910575 0xe3a3d5c7cb0f55 0x1eec3734b5582de)))) (q (q (q (w 0x19fe00382310cfe 0x288a5abc6390b41 0x1f2c3924a23817e 0x2d664ca85a68e4b) (w 0x1a5adc1590189 0x88434246838d06 0x2d0a5aec317062a 0x1acc0474b438a82)) (q (w 0x16ea5afc6c70d67 0x12c4ef4b618b0a 0x63e0c78a9e93bf 0x19a54fc2dd0545) (w 0x104c22140678092 0x110620984408887 0x165a222c4130889 0x128430a4597882e))) (q (q (w 0x10d620884348c2b 0x1352219c4110865 0x128430b44d5882a 0x9be026826e8c2f) (w 0x4da09dc04b0275 0x12c09e41378096 0x4e60258138827b 0x12da25cc49d0971)) (q (w 0x128416c449d893a 0x12de1f1867c85b3 0x12c2098c0430261 0x11c21e44b1892a) (w 0x17e020805e887b 0x1092030c04100c1 0x12642b644258812 0x15b624d86108933))))) (q (q (q (q (w 0x9922c7c40f0b1d 0x1141334265808a 0xf7e19283de84cf 0x25ea308c4cb15e9) (w 0xfac33c497b8c92 0x27604e8a6487d7 0x2b9230cc4a10c31 0xbec59e4a658086)) (q (w 0x291e2348a4695cb 0x1a02545c6471515 0x1a3c0034681892a 0x1a2634480068d1f) (w 0x23a003c68d000d 0x1ab4047468d8d62 0x23e35a808e8d5b 0x33a05ac6b90169))) (q (q (w 0x1af406746b18d7e 0x33e35d80ce8d6b 0x118a100c6e50401 0x1d6c24044638eae) (w 0x14863b785208903 0x18f22c7c7810b1d 0x1ebc31e46b98f5a 0x18f63d8863c8d77)) (q (w 0x193235ec7b70c99 0x1f2c067464d8f66 0x8063e58200819f 0x1e9235fc7a70f25) (w 0x1e9c05a46e58f4e 0x12063d38480816b 0x1ae2358c77f0d61 0x1ee435a46b98f86)))) (q (q (q (w 0x1aee3dc86ba8d6b 0x1bea385c73d0e15 0x1eec37e46fb8e7a 0x1ab63dd86ac8dfb) (w 0x1dc2353c7bd0d4d 0x1ef4341473d8f7a 0x1d463de87508d07 0x1b123a3c7b50e8d)) (q (w 0x1ed437646c58f6a 0x163e3da858e8ddb 0x1a22326c7b50c99 0x1ddc3a146898f32) (w 0x1e3bb80068e87 0x118a047c777011d 0x1cbc35544638eee 0x1b4639786d08d57))) (q (q (w 0x1ba2371c72f0dc5 0x1cbc39646e98e5e 0x1a3e397868e8e5b 0x6a20bc4170035) (w 0x119400d44118822 0x105620a801a88cb 0x6a203c4070035 0x11a400d44138826)) (q (w 0x1cbe486801a88d3 0x6a3abc90b0035 0x219c00d475b910e 0x1dc6494801a8edf) (w 0x6a3bbc91d0035 0x248400d477f908a 0x1e4e48a801a8f03 0x6a3ccc8a50035)))))) (q (q (q (q (q (w 0x230400d47a591e6 0x1eb6411801a8f4f 0x6a3d7c9250035 0x5c235401b9232) (w 0x3e007846a802f 0x10f200cc01908d5 0x110a21ec4970816 0x127c2204443893e)) (q (w 0x111624f84448883 0x104a203c7ed080d 0x1fd43974413809e 0x127e3f9875688d7) (w 0x1dba397c7db0eb5 0x20443b847578fae 0x1dbe40387768eb7 0x1e023b8c7d30efd))) (q (q (w 0x1ffc3c947779012 0x1e063fd89108eff 0x1e923c9c7df0f31 0x1f8c3d347998fd6) (w 0x1e9e3e787ac8f4b 0x6a3d6c80d0f5d 0x25c04e401b9006 0x1ebe1d18a46813b)) (q (w 0x8c2340c1a70d01 0x1a1437387530be6 0x10442784231962e 0x1ec600b87808dcf) (w 0xe4a0bac17508d1 0x5d62348175065a 0x214a3d9c31106a5 0x13c23dac8370446)))) (q (q (q (w 0xcac1c947b78c86 0x1d4a0bac52502ea 0x197c29885430c9e 0x5b41c847b98cca) (w 0x21d23ddc3d5013e 0x161c3d547bd8bce 0xc0c18387ba8f87 0xf8c1c64303872e)) (q (w 0xf841c84307864a 0x122c27843e182da 0x123427847cb891e 0x1f2e3e58b530576) (w 0x1f4e18a83170d09 0xace15982b10079 0x1f6e196832b08d1 0xe5619283e30729))) (q (q (w 0xcdc3fdc97f0e35 0x5a404c3110f66 0x208e1968b370ac2 0x10c401d8603057d) (w 0xbb42ef89f0908b 0x2504400899a90cf 0x258c10c8887922e 0xe8c03d82b6914b)) (q (w 0x6dc06c813c9183 0x21ac432899a827b 0xd44315838291e7 0x242e18c825b051e) (w 0xa02486c5cb1259 0x17244a88911843e 0x1bd44a9890d00ba 0x7241778735134a))))) (q (q (q (q (w 0x243618c83bf1596 0x20bc48ac5eb0c51 0x24662c085c90946 0x1c6455985cb112d) (w 0x24862e58854923b 0x172425189151265 0x245649889350b02 0x173c140821f12d5)) (q (w 0x1682492c1490b96 0x172c4b589298bb6 0x18b413a85cf0cd2 0x24941a9834f02a2) (w 0x25c213ac31901da 0x27e448a82750b96 0x1c642888513077e 0x1b2c3998a1b0e62))) (q (q (w 0x1cdc37287350dea 0x9d617781c907fe 0x23a4475821f1551 0x9d446e85cf0b96) (w 0x144c1ff87350dea 0x209248ac2ef0392 0x2464416850f0b96 0x1c643728ab31062)) (q (w 0xefc1fb87310e6e 0xbbc48a881d0632 0x1cc448e8888922b 0xc641df8acb0a26) (w 0x245648a8881102e 0x2b0248ec2f70c51 0x172c46788d1043e 0x286c28988c30b9e)))) (q (q (q (w 0x24960e483ff0e66 0x18a44d2c6f50f45 0x2bd61798628948f 0x22da59ec36d120d) (w 0x27f444f4b6386da 0x22ca5b2c8d711da 0x17ac33789010756 0x87c57c4b678bb6)) (q (w 0x2dae481890116d3 0xdb445a8b691165 0x172c1798b6716d6 0x87c5464b678b9e) (w 0x2db612b8a6496d7 0x242a5b7c9fd1179 0x27a456e4b718792 0x2dd64f488b896e7))) (q (q (w 0x2db25bbc6791171 0x643d84b6d84b6 0x2de61da866c8f63 0x2dee4b885cb126d) (w 0x144c1f8837b16f2 0x5c3b84b7d9566 0x5c46d4b7f8032 0x10fc22c48db8032)) (q (w 0x2e0e17783f69703 0xfc41a38a5306f5 0x5c00c872e970b 0x253c13a8850970f) (w 0x1444486884c84eb 0x223a13ac57b04ea 0x9d613a8839122a 0x9d441489151025)))))))) (q (q (q (q (q (q (q (w 0x20fc48a88e284eb 0xdea13acb8504ea 0xfc41a3866d076a 0x1c0c14b427584ea) (w 0x12a44f8490d800e 0x2e161dc866c922b 0xff25c4c1130341 0x2e360ea8b8b85f6)) (q (w 0x2e345c7c57b12cd 0xefc41987190e62 0xc64419834716fa 0x2dea5bec955077e) (w 0x17ac5614b8d8a26 0x172c10f89371723 0x286c4aa85c912da 0x1c6455989710e66))) (q (q (w 0xefc18c8b830e62 0x9d44768b7d1132 0x2df617d83f684eb 0x270a5c9c0f3066d) (w 0x2e5e3998b9592fe 0x2e6e40b8b999706 0x13fa5a8c3bd16a1 0x195c3ac4b9d8242)) (q (w 0xa4c0bf8071070a 0x1c3439282a9055a 0x176c17987130e12 0x73c0e186910cd2) (w 0x242c41387cd1042 0xc643928a41102e 0x266a0e1c70d0e32 0xbcc48c41cf80b6)))) (q (q (q (w 0x1b940e18919905a 0x1c643898ab31062 0x86c18c89c30e1a 0xe0a0e1ca41102e) (w 0x267c3ac82910caa 0x59403580710d22 0x1c940c1818502be 0x267e38a86d90e1a)) (q (w 0x70c4cf85351231 0x20c4524881301f2 0x1f344108ab31216 0x1c343928719104e) (w 0x20a44e187130dca 0x206452088170632 0x182417986208387 0x20d433486770bb6))) (q (q (w 0x1c4c37281c3077a 0x205c40c83191386 0x70e40f89fd1482 0x24665bc8a411141) (w 0x6400b800f0f31 0x2de628988f4933f 0x246447d888316ce 0x5c0078792973f)) (q (w 0x144c4534ba18032 0x22b443e8b671747 0x246648c8b9f13fa 0xcc44fec34706f5) (w 0x2e1e0078b8696cf 0xccc52480eb1099 0x15ec4494b9f92fe 0x15b43124ba58a22))))) (q (q (q (q (w 0x2ea62bd8850974f 0x58c443c57b110d 0x4a44434bab82be 0xe143158809024a) (w 0x2ea4035806f1756 0xab415482910a22 0x1c2407985db05e6 0x1c94485821b0e26)) (q (w 0xc645c9870d0e32 0xbc403582ac9753 0xebc5d48ba49757 0x2e96334866d0762) (w 0x1ecc315899d0709 0x1ac037829114ca 0x1c3439282ad0552 0x3ac19987130e12))) (q (q (w 0x1c9448582f30632 0x2e7c199871b0e1a 0x223c426821b01d6 0x2e943fc890f1276) (w 0x19a41d783b10bb6 0x242e18c8b670cda 0x21624cec6791135 0x4940674b678cf2)) (q (w 0x14444438ba58982 0xa445b3806b00de 0xbcc15682a906fe 0xf241e583bd0632) (w 0x14c13e406b8bb6 0x267410d806a910f 0x1c2453983af0762 0x3cc5c9870d0e26)))) (q (q (q (w 0x19a433683bd0632 0x299426380ce80d7 0xa4414987590d0a 0xaa4038806f06fe) (w 0x1a443468319055a 0x2eac17983cb0792 0xccc38687130e12 0xec410d884d01d6)) (q (w 0x24ec47d8a41111e 0x176c03587f9121e 0x2464485866d0cd2 0x1ae18c82750386) (w 0xce20e1c05d0501 0x176c33442758ff6 0x15ec28888e68667 0x242e2e588dc86ff))) (q (q (w 0x3c46d49198a26 0x238c1bf881c91b7 0x16142df406b80d6 0x20cc288895486ff) (w 0x192412f837e94e7 0x2eb6283895e9753 0x1ae0358a73171d 0x15f2539c3611031)) (q (w 0xb8433c4b8f8946 0x29cc40d4baf8cea 0x2ece30486209763 0xef438b86770f52) (w 0x17f440b8b9b156a 0xc4c41a86690bb6 0x176c5d94b9b85f6 0xef441a86690cee)))))) (q (q (q (q (q (w 0x25fc372873307ee 0x168a5dac9930e26 0xd9440f4bb7883a 0x19dc3728bb29773) (w 0x2e6e5cd8bb89767 0x26225dac2fb1769 0x2ee25ddc0e901f6 0x2ec45cd8b4f176a)) (q (w 0x1e925cdc81d1036 0x231c00c800f002e 0x21fc492883c918f 0x227433683b5076e) (w 0x724428492585f6 0xfda5dac1d51763 0x182433a4b7596ea 0xbec5dec6211773))) (q (q (w 0x19a42ed87370dca 0x2dd61b08b751172 0x2e825dfc21f0b41 0x2dd449248ab9156) (w 0x20fa492cb9b05f6 0x22725bac3ff0392 0x24941b08b6f96de 0x2e841b288a09743)) (q (w 0x2496035892516de 0x25fc399898107fd 0x86c3874981936a 0x2e8635f871296df) (w 0x19a25e0c6931369 0x86c0e14bc38bfa 0x2f1e36d8280978b 0x2f0447482230e1d)))) (q (q (q (w 0x19dc2bd89809793 0x19a42ed86210c12 0x1b9439983f7077a 0x3cc4da871312fe) (w 0x144c46e498185f6 0x2f362e789811797 0x18a41fb84790d01 0x1b9439982ad155e)) (q (w 0x25fc34b8709132a 0x22043b585eb0e26 0x23a441f8223170a 0x7540e489810fca) (w 0x3cc17d8bcd1792 0x2cee10d8b3a9303 0x16825bfc00f16fd 0x172c48185850666))) (q (q (w 0x88c57f805d11ea 0x23d42e58902970b 0x168456185851793 0x2e4c38989950666) (w 0x235c48083130446 0x2f0e5e1866d075e 0x1ac247cc8f9133d 0x1a4426081630246)) (q (w 0xa4c3a987590d0a 0x3cc1898291051e 0x195c25f863c933f 0x1c44cf85b50b6e) (w 0xc4c15682a90c42 0xec44238333008a 0x24d402980570cda 0x222447a892b1212))))) (q (q (q (q (w 0x1c2437281c30502 0x1c5438987170d2e 0x3cc1898b93166a 0x1bcc4bf833c8667) (w 0x3cc19988dd0386 0x2222199c5c90b9e 0x173c199821b0a26 0x12fe1b2887e8667)) (q (w 0xccc2dbc2f31106 0x2e1448043339786 0x2e161b288c2933f 0x21fc4678ac111a1) (w 0x2f3e2d0891a979b 0x2e142e583651799 0x267e59d81c3133e 0x2e162e5858511d5))) (q (q (w 0x1c4c4ca8697133d 0x2f0c1998b3b067a 0x16dc5cd80f31302 0xcce5cd89811786) (w 0x1cc149874f0d49 0x24922dbc2ad0552 0x2f02199c06b0666 0xee442680eb0392)) (q (w 0x25fc55a49258cda 0xef45a349818e66 0x2d1e1fb8621133f 0x19a439b87a30bb6) (w 0x70c4ab86970dea 0x223c10d85cf125a 0x1a025cdc2fb124a 0xfdc23c81d50392)))) (q (q (q (w 0xab42d3862907fe 0x1c244ca86e50e66 0x270c389897f0d2e 0x86c5cd89510bd6) (w 0x1fe417d8925111e 0x1ec2492c8ad0626 0x281c19a47b1801e 0x238c49288289737)) (q (w 0x70c5cf86f2924b 0xbcc10d85cf125a 0x254a5cfca41111e 0x168449685850b96) (w 0x1c4c34b89950386 0x2e7c4a885eb066a 0x2904447821b05e6 0xc4c49288fb115a))) (q (q (w 0x20a44648361115a 0xcce035833311c6 0x26e04d80930615 0x24962ee85870b41) (w 0x2e4a5cfc6ed04cd 0x27344ba4bc38626 0xef433c8974979b 0x26d44bf873307ee)) (q (w 0x3cc5e6890505f6 0x23b44198955116e 0xccc469836111a6 0x5c3ab406b80d6) (w 0x2172199c00f0032 0x14444394bcd86c2 0x21bc40a8bd18af6 0xcce436833297a7))))))) (q (q (q (q (q (q (w 0x1d42035c06b17a5 0x21b649285a70842 0x1036206840f0f55 0x2f4e17483c107ed) (w 0x2f560e283c307f1 0xb4c13d859d0c41 0x19122cec2eb059e 0x20e25ebc415082e)) (q (w 0x189a5ecc3b5076e 0x16fa5edc4950936 0x18343a94bdd8b1a 0x183634186850d5e) (w 0x8e13d802304fd 0x2f7e11b8abd0031 0x2bea5f0c1d107f1 0x84c2d04afb877a))) (q (q (w 0x2f963e9875297c7 0xebc3b5821b1101 0xbcc17d888297cf 0x2fae1de867697d3) (w 0x25225f6c6e51779 0xa025f7c3bd0cf2 0x27a45c142f185e2 0x2fce1dc881297e3)) (q (w 0x1a323d8c93d0f61 0x7541fc493d8e82 0x3c00b87ac97eb 0x12c25fbc9470032) (w 0x188431482d10eba 0x2fe63cb856c8ebb 0x249443685e90ea1 0x2fee1e5835290db)))) (q (q (q (w 0xaa4155821d00e5 0xa040fb827e843b 0x14c112828097fb 0x30062c985b097ff) (w 0xd4a601c1d30d19 0x9ea602c35116da 0x1dd2603c20f04ae 0x133c322477580a6)) (q (w 0x302e17b885a9813 0x27c2606c5fd10b5 0x303e4a1891b100a 0x222c3ec888513e1) (w 0x2f8e2c48be29823 0xe123e0c7c10fc1 0x1d542a24c138352 0x30560e983fe8eab))) (q (q (w 0x249c4f84c1785f2 0xc645594c19901e 0x307610886829837 0xcd435780e301de) (w 0x2f4c5ea8c17136a 0x307e189873b0e2e 0x14f40e282d313e1 0xffc1fb864f0ca2)) (q (w 0x308660b865f0cca 0x9fa611c6ff0d5d 0x210c4f84c258696 0x16243424c278fa2) (w 0x4a45fd4c298ea6 0xc6455d4bfb8632 0x30ae0d183849577 0x9ea616c9a91461))))) (q (q (q (q (w 0x1e02617c2d1058e 0xfe2618c1130206 0x2efa615c3c31856 0x30843104c338b0e) (w 0xbec5514c2185f6 0xf243464c358ca6 0x14cc4d743c98796 0x229c2e588b48797)) (q (w 0x57c0df8182935f 0x277617d89dc837f 0x30de1d981030689 0x30e641e81130f49) (w 0x175c0b586d10eb1 0xe140668383070a 0x30ee2fa8bbe8da3 0x30d261ec9b91461))) (q (q (w 0x26e419a4c358bce 0x179c1118c3f8cbe 0x26543e3865e9883 0x31162e588ea9887) (w 0x9fa3b2c4ab0ec9 0xf143574c4784be 0x1f146104c49878e 0x25fc4c286e50e66)) (q (w 0x179c111876b0e26 0x312e5c78ae09843 0xd424f0c9e10c41 0x97c2dd860917d6) (w 0x1f1c3324c4d8c92 0x27943324c4f932a 0x193c328875898a3 0x18fc2774c538cba)))) (q (q (q (w 0xc6c18e868298ab 0xbcc2f58af898af 0xca42084c59843e 0x178c6194329864e) (w 0x316e2a3857a9867 0x13b462ec0390865 0x318635f871e98bf 0x259a631c1b3026d)) (q (w 0xd844694c658a22 0x31a64cb876a98cf 0x25d2635c2230b46 0x269c636c5bb1772) (w 0x31c612f8c6f8c92 0x18244ba8beb07f9 0xd5c62b8c4898e7 0x31263ca872306aa))) (q (q (w 0x52402b8c730b76 0x1bc4398827f17fe 0x234c324825f18e2 0xbec63588b706c2) (w 0x2514491880b0392 0x88c5214c6b8b0a 0x3b4635890516c6 0x1a9c3574c6b8b0a)) (q (w 0x60c0c281ab00ea 0x9742f584db18e7 0x9ec2d083f500ae 0x1a5c4ca873515fe) (w 0x1c5438989850db2 0x88c0e482fb0ed6 0xd841b288b7120a 0x161407689451016)))))) (q (q (q (q (q (w 0x31d663584210846 0x88c63bc3111669 0x31ee258862298f3 0x116454a84b317ed) (w 0x52462485bf0872 0x1bc413f805100ae 0xbec283895f18e2 0x16144a289231016)) (q (w 0x192463584230832 0x52663a88d304be 0x2d8a624c1bd0af5 0x31ae3ca871715c6) (w 0x31e4571861b1331 0x31ac2dd8b630446 0x192412f8149120a 0x16142ea8c7511a6))) (q (q (w 0x9c463280ed0b66 0x144c49b41498b32 0x5260a48b8c96c7 0x5244b685cf16c5) (w 0xda40dd81368293 0x13e427f84d10cf2 0x21e42e98b6298d7 0xcb45aa41498292)) (q (w 0x2a0e1958a8296ab 0xce25b1cb550f5a 0x26ac32f4c71845a 0x31f6372873698eb) (w 0x32061fd8c7f8c52 0x320e1e381c707f1 0x321645d865311a5 0x13b2643c55f11b5)))) (q (q (q (w 0x15346434c898c86 0x26864d083fe990f 0x322e47085fb11b5 0x18a4646cc7d07fd) (w 0x324617d81c2991f 0x19b433585491915 0x2acc4d183fc9927 0x321e4708c86992b)) (q (w 0x313264bc97b14c9 0x19b264cc719134e 0x31f43104c9b990e 0x327e3d5870c993b) (w 0x22ec07c825f18f1 0x32861b9836b113e 0x17ac44083b916e9 0x26144ca87350b42))) (q (q (w 0x88c079833d0e26 0xee44404b7585f6 0x328445d883f18b2 0xbec5ba881d06d6) (w 0xdac45d4b758b0a 0x328e40e83111943 0x174c2218c6b11dd 0x16cc5ba886106f2)) (q (w 0x152446d4b758fce 0x23843348ca58ab2 0x2a840c98580994f 0x32a62aa848b090e) (w 0x32ae3c586fb0385 0x329c1dd8ca90c09 0x10645ac87129953 0x132c07584eb067a))))) (q (q (q (q (w 0x18041dc88db107e 0x329c2ed88e11952 0x23a444f82230aaa 0x122c46d4b5990c2) (w 0xd044f38aa10996 0x329c33688e116b2 0x180446d4b598aaa 0x13ac08684cb0776)) (q (w 0x26542d384191542 0x88c18883350e26 0xdcc1b5889f1176 0x23844308b59103a) (w 0x329c33688e90bb6 0x14344724b598aaa 0x155427584c91953 0x29444eb88da995b))) (q (q (w 0x2c0068039065e 0x2374656848b0866 0xda41bc85d3103a 0x23842aa8b5906e2) (w 0xdc4430400b994e 0x169c557821f113e 0x2d664708ca494a3 0x19b2528ca511101)) (q (w 0x2dac4754b5996b2 0x23742e985cb10c2 0x29464408a51083a 0x328a650cca11039) (w 0x8a419a8ca38ed6 0x2be448c88ea994b 0x207445d821f05de 0xdc41b9836110c2)))) (q (q (q (w 0x1e2c38b8ca5113e 0x176c46b888114a2 0x2c47188e9194e 0x16845c288dc994b) (w 0x2dd44724b859586 0x173446e88eb0a0a 0x265c5c24b758ba6 0x2184111833d170b)) (q (w 0x227c41f80f916ea 0x2d6465283b50772 0x235c474800b11c6 0x270a005cca70bb6) (w 0x32825bac21b1946 0x1a5c13d81c304be 0x2dd610d8b750e26 0x227c1b985131039))) (q (q (w 0x238a5bac2f716ea 0x23744308b751526 0x1744333888111d6 0x17f42e485cf0b56) (w 0x235c0058c931916 0x1b6c0e1400b994e 0x32861778b6896eb 0x185a651c0f31011)) (q (w 0x329633c867505c2 0x97c6224ca791de 0xbcc0e18b3511ba 0x20fc38980eb0d2e) (w 0xc4433683b11386 0xd9445d8377103a 0x2d941ba88610436 0x2904440865907e2))))))))) (q (q (q (q (q (q (q (q (w 0x70a5b2c00b0aaa 0x324c4744c4585e6 0x2f9e0798be715c6 0x265444085eb14a1) (w 0xd9445d8be70e26 0x2d944718377103a 0xdd44308b59075e 0x2946005836d113e)) (q (w 0x29445acc5cf11d1 0x2c1bb881d1796 0x2cd2005cb6511c6 0x14544734a5184be) (w 0x145446e4b658016 0x1682649c5cb17cf 0x26542dd8cad8c36 0x31e43868713134e))) (q (q (w 0x23a42c28ae30446 0x97c5b288dd0b9e 0x239c64988eb0c92 0x29a44714b658016) (w 0x37c07580f3107e 0xdb444f4b6596ca 0x23ba5b2cb6518f3 0x2d9445d8c93939a)) (q (w 0x2c28788e696cb 0x21842e98be6995f 0x2d9600588e716ca 0x19e433a83db0c2d) (w 0x32ce1bb881c9963 0x16cc2ea4b6596ca 0x2d9428588e4996b 0xddc40e800b11ce)))) (q (q (q (w 0x1e363c685b896cb 0x185a65bc36b1039 0x32e633a867907d2 0x323a65dc1d507f9) (w 0x32f60ea82fb0956 0x88c65fc361113d 0x1ccc50d8cc18b42 0x23bc33b83bd1976)) (q (w 0x161464686210c12 0x173c2e588e911d6 0x239c0ea8cbd11ba 0x2d9446b82fb0016) (w 0x330e4e98cbd996e 0x20fc11180eb0679 0x22041da83b9113e 0x173c5f34cc58bd6))) (q (q (w 0x1ccc4bf8cc511d2 0x32f417d8cc307fe 0x235c00588e703aa 0x19b265bccb716ca) (w 0x330e3028cbd891e 0x172c6534cc58cd6 0x227a653ccaf11ba 0x207431c83731386)) (q (w 0x1bec50d8c91177e 0x18a43d487a10e2e 0x23ac2e588dd0956 0x220417d821f18b2) (w 0x331e2a6866c995f 0x326e6538c9b11c5 0x13b408681110775 0x20744bc8be6994f))))) (q (q (q (q (w 0x199c64584cb194e 0x19a45b2800b11ce 0x2aca643cc871936 0x1c642e488eb16a2) (w 0xc440e883ff0e62 0xed41dc889f107e 0xbec00588e7190e 0x2d9446b8cb71176)) (q (w 0xc444de4b519936 0x22042f58cae937b 0x26f40e88692990f 0xed41dc889f107e) (w 0x239c5a888e9190e 0x32dc45d82fb0016 0x1a4e64d8b6511ae 0x22045a8c5eb0c41))) (q (q (w 0x20fc33b83b90c12 0xfdc0e883bd11de 0x2614372873507fe 0x2c47389bd0e26) (w 0x235c65b88bb05f6 0x23aa5b2cc9b16ca 0x220462c850f1216 0x239c5b2889f076a)) (q (w 0x326c65b88bb0016 0x2372485c69311c6 0x2c47385cf0a1e 0x242c474869311c6) (w 0x242e50383368d27 0x2d960e880f907fe 0x2182643c4ab0c4d 0x189a645c6930ba6)))) (q (q (q (w 0x322c5f34c9b8f1a 0x2072005c00b11ce 0x21840058be786f2 0x88c546400b8d26) (w 0x12be25789148d27 0x13aa48ac54d09d9 0x1a940394c8b8992 0xa02657c6ad194f)) (q (w 0x8341a24cb78436 0x19dc0de8a4e9993 0x23bc33285290b02 0x188431486090946) (w 0x293e39a87c50f46 0xbec52787871981 0x10642cf4a4f8b0a 0x173c47484591983))) (q (q (w 0x144251844b11ba 0x1724475444b8872 0x2bfc13f88e904be 0x2b8c1118b849997) (w 0x23742e788e90bce 0x207444f80f30a26 0xddc1b688bb10c2 0x2c476836506ea)) (q (w 0x333631a865c970b 0x13aa527c5e7149d 0x273c4714ccf8a52 0x18d44bf833499a3) (w 0x13244bc4cd38e66 0x1bde37b8c9099ab 0xcda66bc5e715c1 0x197a5aec33d16ba)))))) (q (q (q (q (q (w 0x219c4f88cd98c9e 0x177c66c4cdb85da 0x3376307862699b3 0x310a66fc22304f5) (w 0x338611185a7150a 0x23a446e82230ded 0x1682671c5c90b96 0x1c4c4ca8ce58bce)) (q (w 0x23b411185850ed6 0x173c5e54ce78016 0x338c4758ce711d2 0xd9446b836910c2) (w 0x19925e5c36b103a 0x179c3494adf95be 0x173c47588e919c7 0x286c28a88dd0b96))) (q (q (w 0x23b40ea83ff0e66 0xbec1b5881d0016 0x324c46b836910c2 0x23ac52788e899cf) (w 0x2c47685cb0b9e 0xda44308c9311ae 0xcd2527cce711ce 0x25fc50d8ce796ae)) (q (w 0x179c1118aff0de6 0x1f4c071833699d3 0x33ae357868d0d06 0x1f4a676c5570af5) (w 0xcf419a8cef81de 0x37c29484ec99e3 0x33d628688dc99e7 0x33de1b5881d149e)))) (q (q (q (w 0x33a422185c911d1 0xbec46e805d139e 0x2c47687e7149e 0x324c46b836b103a) (w 0x33dc472836910c2 0x2b7a527cbcb11c6 0x293c65f4bcb85e6 0x324e294857a949f)) (q (w 0x32fe17c81d707fd 0x33de3c587171379 0x27c267cc5e70b4d 0xffc64183c503ae) (w 0x107467c4cfb87ee 0x33f600588ed11c6 0x33fe0058cf911d9 0x23b4318859b0cbd))) (q (q (w 0x196c3d5459b8016 0x2394325859b0b42 0x14a427584bb0992 0x293c45d800b11da) (w 0x1a522cdccff0832 0x1f1467e859b0bce 0x1c343898985132a 0x2c4768223137a)) (q (w 0x166e52788bb0622 0x97c32dc2fb04f5 0x2b46568871299fb 0xc441bb88d7066a) (w 0xdcc44f8a4f1176 0x193c39d8cfa9a03 0x2b843d4852b0a6e 0x3f2681c62915be))))) (q (q (q (q (w 0x1abc09881cd0a0a 0x1a2434186c30d8e 0x1f9446c88df018e 0x23ac68082110442) (w 0xfdc1e383c50b92 0xbec1ff8a4f1176 0xdcc44f859b11d2 0x3f640e837711ae)) (q (w 0x4b4344c4ff11c9 0x9fc02d868d0d0a 0x3f419b87130d2e 0x1f9446c88df0242) (w 0x97c22387e70886 0xc4468082110442 0xf1c1e285c911d6 0x166c47482fb07ee))) (q (q (w 0xddc46b8373113e 0x3f652788bb103a 0x1a140738b4b03b1 0x16c359868d0dc2) (w 0x1a5c372833704fe 0xd5438d871f12fe 0xef41e283c701fa 0x236446f83f707fe)) (q (w 0x88412f86490fca 0x23bc17d8d010422 0x23a42e488eb0622 0x235c1b9889f0b36) (w 0x293c45d881d06ee 0xf1c06381ce81fb 0xd5419b827f078a 0x1c644bf86f51566)))) (q (q (q (w 0x3f439887330e6a 0x3404110821105f6 0x1724475864904be 0x236446f859b11d2) (w 0xc441bb88d70fca 0x22ec40e8373113e 0x9cc19a40fd949e 0x14ac3a941cf86a2)) (q (w 0x9ce330865f08f6 0x14ac2cdc6510cc1 0x3f45f388608d67 0x1b0e29b8cda81fb) (w 0x1bca363c52b0cc9 0xdcc44f4b4b9352 0xbec40e8af90446 0x2f9c4308cb311ae))) (q (q (w 0x23a44758a4f1176 0x3f446e85cf0b96 0x32ce1118af897cf 0x23b2680c10d09e5) (w 0x2d645f3800b0bce 0xfda07ec0fd11ba 0x1cec38b8723039e 0x112c31441cf8622)) (q (w 0x1afc372827f0b7e 0x192434b89950897 0xbec52788bb04be 0x161400588ed0bce) (w 0x239a5f3c5cf11d2 0x32ec32e81bd1926 0x2f9c39b87c707fa 0x23a42f382fb01fa))))))) (q (q (q (q (q (q (w 0x324e00588ed0b9e 0x1c7c50d86970895 0x324c31a8ab30e36 0x293c45d825f0c92) (w 0x2c47685e705f6 0x112e2e788e90b0a 0x1d1413f843d1619 0x4ac532868300ae)) (q (w 0x2c3612f8649024a 0xd54649c6350cbd 0x2f9c38f87c7161a 0x894109844b078a) (w 0x23a42f3858515f2 0x236446f84470b9e 0x3f400588ed0fca 0x293c45d825f0c92))) (q (q (w 0xef41fb444b85f6 0x16ec586c6090cf6 0x23bc37a87350c92 0x17413f86f1134e) (w 0xbec12f844b11ba 0x2f9e07e8a4f1176 0xd54090812b0d11 0x1bc438c8be70c72)) (q (w 0x2374221805d04fe 0x3f43f382fb0896 0x22ec12f86490b66 0x1cd41fb444b949e) (w 0x27b2344c2fb0dea 0x3f2578c11715e2 0xecc5784be78a26 0x544070868495e3)))) (q (q (q (w 0x2bc441f81c90f72 0x239c5b68be711c6 0x1b9431484ab095a 0x1cd439b89a90d96) (w 0x227c4408b7d0e66 0x2ffc665820d043e 0x1a2413f8c9117fa 0x22ec3f288d911be)) (q (w 0x172c46e805d149e 0x172447485e701fa 0x23ac17d800b11da 0x12b44f84be78896) (w 0x26a43728cd90c52 0x14c42a187330e6e 0xbec0e48c5113ba 0x25f4241858097fb))) (q (q (w 0x132c33b861311b6 0x155c08b89ed09e6 0x293c47087e706f6 0x238a46dc0fd027e) (w 0x145447388db0a26 0xf1c4778bfd107e 0x179c5f383bd078a 0x172c2e488dd11d2)) (q (w 0x236446f844b11d6 0x9c400588ed0fca 0xfc407e8a4f1176 0x9fc4fb83568897) (w 0x236e08b89ec91b3 0x311a470cc570d5d 0x6ec33c4be780a2 0x13fc2688bfd826e))))) (q (q (q (q (w 0x4a454d4c4789f2 0x97c32483551566 0x112c5c288d69537 0x237428688e519a2) (w 0x3f42d987e70886 0x48421c84fc970b 0x1c644d383550b7e 0x286c6718b589997)) (q (w 0x239409583550e36 0x192407e800b11da 0x22ec1888b8504be 0x265c6714cd1949e) (w 0x3cc5accb5915c6 0x2e1407e800b11da 0x23b2682ca4f1176 0x22ec5c2800b16b2))) (q (q (w 0x1c6454d4b59949e 0x32cc3c182fd05d6 0x10a447485e719c6 0x13245ac80df09de) (w 0xc446688d0511c6 0x2c47687e511be 0x112c07e8a4f1176 0x112c46b8c79170a)) (q (w 0x237e20c84ea8fcb 0x2a6e19b8cf30cc1 0x265429488df19fd 0x23b44de87130d2a) (w 0x88c52788bb0016 0x24642f388e30992 0x2c47685c911d2 0x23943f288eb01fa)))) (q (q (q (w 0x112c46b836d113e 0x96c12b899a8017 0x14ac29b87508897 0x2c2e58cf491bf) (w 0x2e3f288eb01fa 0xbfc3f2c5ed10cd 0x23746358ca890cf 0x23bc2e685d30886)) (q (w 0x218407e813f0fce 0x174c221400b8016 0xffa07ecc6b0b9a 0x19443f247e783aa) (w 0x197a3f2c6610cca 0x1b0a46ec64f0bca 0x1b0e1e387e50a56 0x2acc12f86390b75))) (q (q (w 0x23ae1888b728fcb 0x24660f381dd013d 0x168a527c2230b4d 0xcda5acc3350c72) (w 0x1f4c3418b7381ce 0x16ea5c2c219045a 0x1a32161c2c70586 0x10645214c798dda)) (q (w 0x155427684eb01be 0x168423b84249487 0xbfc1ff4ca98b46 0x1092679c1cd19a3) (w 0x11dc67acb170e7e 0x34162ed898699ff 0x8a42fa8c930669 0x166e298859a9a0f)))))) (q (q (q (q (q (w 0x30a2684c2291661 0x18dc2cf4c298b0e 0x193c2f0865e9a17 0xc5c07183388bc3) (w 0xecc4e24d0d8446 0x34462158af29a1f 0x3c3f7832f17ad 0x3c08d432f802e)) (q (w 0x34c2934d13802e 0x641974d1589a6 0x104c27c877e865f 0x1fbc00b8019082a) (w 0xb6c16f820a9a2f 0x212e4258b7e85bf 0x25fc4d48ccd0669 0x29e618f8a7896ff))) (q (q (w 0x333607c80eb1051 0x1a3268cc5330cc1 0x4e214ac753052a 0x141c4ac41b7836e) (w 0x141c47e4d1b8a22 0x347e2f38a8c9a3b 0x13b427581070821 0x23ec17b888e9a43)) (q (w 0x23f417b88909a47 0x349e24584369a4b 0x6da694ca9f0cf9 0x2a4432e40d981b2) (w 0x179c6218d1e836f 0x36606c83949887 0x13bc27684890865 0x14a4627859e872b)))) (q (q (q (w 0x313e27784ed0832 0x20aa695c5290cc9 0x187a696c509139e 0x171433a478d8f1a) (w 0x34c6590800a9a5f 0x185c33a4d338ca6 0x7542558c809a6b 0x34de1da866a9903)) (q (w 0x34e620d841f1311 0x67a69dc5e104e5 0x2b0269ec3a302de 0x190c27c4ac18452) (w 0x110602784409a7f 0x18926a0c5ef12d9 0x1d6a6a1c0b30162 0x35164a58019002e))) (q (q (w 0x351e20f822d0b45 0x33fa6a4c3bf1011 0x34342d185a101de 0x1c6c4bf8a1b15c6) (w 0x94418881f506aa 0x83440789271172 0xcd2128c87b12de 0x352e13d8cff8db6)) (q (w 0xc44079827506a9 0x15c02988e084eb 0x252c0078d4491c3 0xf040eb868c9a8b) (w 0x1d6a6a6c3f707fe 0x6840cd807d02de 0x13c2214d4f8746 0x111602784448887))))) (q (q (q (q (w 0x30c2446c88d170d 0x24c04e4b87822e 0x30c61918c36813b 0x33725d2c31d1749) (w 0x1f544794c3785d6 0x1eee1cc87ba91e7 0x3062613c849184d 0xe8c5b14c199292)) (q (w 0x33762048cf496c7 0x1f925efc3b317bd 0x11422547e58c92 0x12be24a84ae8897) (w 0x238267ac4091a71 0xdc42248e18082 0x183624d860c908b 0x336a3aecbdb0eb9))) (q (q (w 0x2541864cdb85fe 0x13244f343098612 0x279e0728ba4861b 0x185a422c42f1089) (w 0x1143ae4ba5812a 0x34e62a686688ebb 0x67a6a8c1730a4d 0x2e842df4d5382e6)) (q (w 0x1614324825f15c6 0x355e391878a9aab 0x2c6a6accacd04fd 0x356e19585950466) (w 0x52c5808a3511d9 0xbec13f873101be 0x22dc10f8899041a 0x31bc378865b0446)))) (q (q (q (w 0x172c4b8825f0b0a 0x31b20a5c5cf12da 0xc64559871f0d7e 0x31b612f86490b0a) (w 0x12d46aec18f0b01 0xf9453a839312fa 0x1eb45b1829f07ce 0x20344a38c310226)) (q (w 0x2d8e1ce8b01063e 0x63c53a84b50aed 0xa7c1c9838d0372 0x255408c81070f5a) (w 0xe745b188570292 0x20344a3831f1602 0x23b41df8c6c8293 0x87c45b88990292))) (q (q (w 0x1c3432d8ae3041a 0x97c0a58c6f0de2 0x25b44b888790b0a 0x5262e785cb0ba6) (w 0x52e33a85c509f1 0x2b1c56149478c86 0x87c48885eb16c7 0x24dc286895e98db)) (q (w 0x5260a48c6698df 0x97c27f812111b1 0x23664b884430c92 0x2364633cd2f188d) (w 0x17417d88d313d2 0x31bc07e887906c2 0x4fc4068149126e 0x5241b689048293)))))))) (q (q (q (q (q (q (q (w 0x25d4138813f06f6 0x526288896707e2 0x236637a8c91126d 0x1a1236ec6dd03b1) (w 0x34ea637c2210422 0x26a419e833519de 0x14ac4f84cef92fe 0x19926afc5f31a77)) (q (w 0x358e2f98d618a6e 0xe3a099c4d10265 0xa7415b4d6582e6 0x29be0ae8a6e9acf) (w 0x23226b4c2910d09 0x35ae40d88c30a26 0x13ba6b6c3d70719 0x1f6c5364d6f8076))) (q (q (w 0x28123edc3a302e6 0x3d43e94a6d8772 0x26a454083369ae3 0x2dc0404d7392fe) (w 0x197a040c19b033e 0x32f43354d758c56 0x35de50389bc997b 0x7243874d7987ee)) (q (w 0x324c19b4d7b81d6 0x10ac08a84ee9afb 0x109c2b084ea9aff 0x1c3c0ea88349b03) (w 0x2b240e1470f9172 0x241448088630bce 0x2a0a564c81f11ea 0x27d45694d838746)))) (q (q (q (w 0xcac00684330916 0x624fac29f0746 0x361e2758d858ac2 0x4c00687db13ea) (w 0x361c216801893eb 0x4c00687db13ea 0x361e18183ee93eb 0x36261888d571565)) (q (w 0x626c3c2d71b0d 0x343ed89f51b02 0x17fc00c4d818026 0x343e11b8d0e9b17) (w 0x626c6c2fb15f1 0x158c3388d8f8c02 0x4c00687db0746 0x286c68f896e9b23))) (q (q (w 0x364e17d83fd0e66 0x4c00687db0031 0x365e03f80189b2b 0x343ed83a3163a) (w 0x1f6c6cb4d998026 0x11026cbc013001a 0x191430c85c70992 0x35e26ceca751b37)) (q (w 0x24cc46188f505f6 0x61c2794d9f914e 0x367424380c50726 0x175400c85610916) (w 0xadc2d68203040e 0xe8c6cc80670576 0xa7c009800d0fb6 0x2b72033cd970656))))) (q (q (q (q (w 0x228445e8d998622 0x1c6439d83f7103e 0x12ac314879f0f52 0x36866cf88689b3b) (w 0x22c44668d7911fd 0x36826d1c96310e6 0x36140d04d9d9b3a 0xe8c6c2819c9b4b)) (q (w 0x369e009800d0fb6 0x1cdc3728b251b41 0x13246c04da187ee 0x23fc6ce88fc9b53) (w 0x36746d08da29b3b 0xef46d4832b1a1e 0xc1414f830305ca 0x369c0dc82d7013e))) (q (q (w 0x176c0338d971446 0x4c00687db1b16 0x24e428a88349b3b 0xe8c6ce830712d2) (w 0x37c6d24d9d853e 0x206a387c9690e1e 0xc44343885f0386 0x1bd4399897f066a)) (q (w 0x70c42e46878e6a 0x1bd43438819114e 0x1c3c1f183f70e6a 0xcac687800d0fb6) (w 0x27c18282e5077a 0x288c6d381b905ae 0xaf410680670026 0xe8c6cb829f1b3a)))) (q (q (q (w 0x70c2558a468d0f 0x240443185e70e1f 0x23fc40f88f5120a 0xaf410682390d0e) (w 0x6e404f83051b3a 0x288c16b83031b4e 0x4c6cb806705ca 0x19e6c8829f0746)) (q (w 0x2a0a343c2fb10e5 0x361a033c3a300ce 0x2c741b3830514ea 0x365c14f83a30026) (w 0x56c1ad813c86cf 0x288c16b809f0176 0x366c2ea415b8372 0x367617d885c948f))) (q (q (w 0xcd41888aeb119d 0x368633287c90e2e 0x291c53a8d851631 0xaec15b8d8b0406) (w 0x365c0dc836702b6 0x27d431f838d0726 0x1f6c1d18067021a 0xcac14f8013001a)) (q (w 0x338c4b740679b52 0x56e5be87331436 0xcac15b82031b35 0x30c04f4367853e) (w 0xd9c51182d70af2 0xe341c981b90026 0xdea1b3c32b053e 0x25f40d0810d07ae)))))) (q (q (q (q (q (w 0x15e62ab83e507c6 0x8e611c8d8b0579 0x155c2bc83670ba9 0x365c11c8d0f0c7e) (w 0xcac03389f5071a 0x4c00687db053e 0xb7c04f40678746 0x19c1198b1d060a)) (q (w 0xe341c98d970372 0xcac00989f50c7e 0x82a033c29f0746 0xcac1198b1d0506) (w 0x296c1bd4283853e 0x68209ec359027a 0x4f21acc4e909ca 0x288c181809f0176))) (q (q (w 0x4c15b82df0416 0xe4c0dc8da91a1e 0xa7c1c68d970506 0xe8c6c0863f0656) (w 0x11642e58444827b 0x2ec061835906cf 0x111651182d7013e 0x97c2c2812b04a1)) (q (w 0x258441a89730c96 0x338a128c8d512de 0x228448088bd1b12 0x15e663e83f689d3) (w 0x1f6c1b384870031 0x6e422282bb001a 0xd640098da90726 0xcac14f838d1b2e)))) (q (q (q (w 0x27d61d180671b02 0xa02274c4e91205 0xef448382fb0d12 0x135c68082508d13) (w 0x1a241e88d85088e 0x8341ac89f500a2 0x8e431f8283027a 0xa7c1d1838d1b2e)) (q (w 0xcac6878da91b02 0x19c009800d0fb6 0x365c31f828310f6 0xdea128cd810746) (w 0x29d41eb83e300ca 0x18fc1418d0f04a2 0x36041c68d970026 0xa7c19583a300ce))) (q (q (w 0x78c1bd406593ea 0x22d2128ca7507c6 0x241a1acc96b19c2 0x21ec4ba83591b26) (w 0x13cc20c840304a2 0x1940de818b030e 0x111415d85db0b96 0x8e4141813d041a)) (q (w 0xe4c1de8d970372 0x19c6c0863f071a 0x1f6c1d18d911b52 0x343c14f8013001a) (w 0x56c45c40658656 0x124a09ec90700cf 0xc1453142518ac2 0x356a141c013163a))))) (q (q (q (q (w 0x1e14399426984d2 0x14a40d0435996fa 0x35b44ba444581be 0xa0425189b28d13) (w 0xadc2ed820d0c52 0x27dc59c47858576 0x14444b149b39552 0x624fac82f12a2)) (q (w 0x4c00687db0aca 0x207a523c3a30cde 0x143c4b34a5b96f2 0x255449b80190ab6) (w 0x4c00687db00ca 0x124c00c4a63948e 0x8e4032843514c6 0xa7c009800d0fb6))) (q (q (w 0x2a0a531c3a31b2e 0x298c061830b05ae 0x8cc00982bb0606 0xe8c6cb829f057a) (w 0xef44d94a638b96 0x25d4183838d11a6 0x21e453189b392e2 0x8cc1728a47116e)) (q (w 0xaf415d820d046e 0xe8c14f8d970656 0x298e1de8a82948f 0x9541368a2511a5) (w 0x25c42c1862d0416 0x1c6450d86930b42 0x356e11186f10de6 0x95410585951365)))) (q (q (q (w 0x88c5318d5b04f6 0xd426adc29f0656 0x20ca6c0c6390c5a 0xd84580810b0292) (w 0x25541d18d5b116e 0x52648282e512da 0xa0a6adc48f0339 0xad40a4887914e2)) (q (w 0x363c2ed832b0606 0x365c11c8065148e 0xe8c00987db053e 0x1b943c24149801a) (w 0x234c57187130d2e 0x25b44ba830714ea 0x21e445b890505f6 0x8e40d080df071a))) (q (q (w 0x343ed8a471b1e 0xadc11b8b1d0026 0xcac14f8d970292 0xdac41947858746) (w 0x36165a9801894e3 0x343ed81490f0a 0x1e161d1829f0026 0x172c49b8a0d1585)) (q (w 0x21e448282fb12da 0x25542ed81bd077a 0x83458e823900ca 0x363c6cb8149056e) (w 0x4c00687db148e 0xcac14f8785071a 0x241417d89b30746 0x83458e88790656))))))) (q (q (q (q (q (q (w 0x52415b8237116e 0x363c14f83a31b2e 0x4c00687db148e 0xcac5238d8f0d12) (w 0x4c00687db053e 0x8dc45c41498746 0x2b0c2948a2c8d13 0x179c21a88a70926)) (q (w 0x15b221ac5cb115a 0x1e8c1a8862104b6 0x1e0c3c387970e32 0x194432785a10ea2) (w 0x10d431a862b0c62 0xef453a846d0186 0x2274344838d0032 0x83419588a31152))) (q (q (w 0x19400687db0472 0xe8c15d82e50b66 0x8dc14f80131b2e 0x2b8a21ac1490bce) (w 0x23dc47888bd1776 0xd6438b88fb0fd2 0xe342d083bd0f16 0x179c31886510c9e)) (q (w 0x37c35b81a08f0b 0x1e1c38b87c515c6 0x2c4a35bc5e70f16 0x106447a8b8109aa) (w 0x30c35b8cf91586 0xc2c47d88bd0176 0xef451182d706b2 0x179c1198015071a)))) (q (q (q (w 0xaec181846d0f0a 0x4c00687db1b2e 0xa7c0328149041a 0x10d40fa832b0746) (w 0x107456444359b2a 0xd6235bc8fb11ea 0xdac35b878594c6 0xb9411986590b96)) (q (w 0x83411c82bb0bce 0xaec1818435053e 0x1f6c14f8d970292 0x1941d18013001a) (w 0x1e1452d88fa886b 0xd942e5836b0d6f 0x241a4d9c5db0746 0x23fa506c3a30f0a))) (q (q (w 0x367c1ac88fb0a1e 0xef410681e30af6 0xe3453a8d850d6e 0x26cc2ed832b141a) (w 0xa7c11c8435056a 0xe8c009800d0fb6 0x1940a4820d046e 0xcac58946b79b2e)) (q (w 0x19400a84d5141b 0x28b6009800d0fb6 0x2a0a35bc5cb0d6d 0xe8c009891907a6) (w 0x291e379828087a7 0x296e2028b5b07a9 0xf4c06f8d850341 0x4c00687db0606))))) (q (q (q (q (w 0x2b2614f8d970746 0x25bc4ab8ac31271 0x20625adc713132a 0x230a5d1c8ad1746) (w 0x28ac6b54bbb8a26 0xddc2e58b5b1746 0x83415d85db1ada 0x19418182b7046e)) (q (w 0x4c00687db0472 0xcac14f8d970746 0x2d4c0d04ac99592 0x2b241b18019023e) (w 0xc0c15b823707a6 0x343ed83a3002a 0x1946cb829f0026 0x10fc30c85c686c7))) (q (q (w 0x16541368307145a 0xf4e1d1829f0656 0x20bc2e3c5131265 0x83415d887b1366) (w 0xcac2ca826d0416 0x9a41d1829f060e 0x23ec3c289508c33 0x9a41b5887b0c32)) (q (w 0x9b4105820d060e 0xaec2ed832b0b2a 0x8e41e9829f0746 0x4c00687db1b2e) (w 0xe8c1b1814900ca 0x10d44b743d3853e 0x8e4183826910f6 0xad400687db1b2e)))) (q (q (q (w 0xcac2ca826d0416 0xe8c14f801307a6 0x26a46ba8350856b 0xfdc39887330e32) (w 0xadc10582e504aa 0x1ecc0d289f087a7 0x35d417686510a7a 0xfe432f866519b2)) (q (w 0x1c6439a87c507ee 0x83419a870d130a 0xef453a80a107a6 0x4c3de887b071a) (w 0x21ac2ca829f0656 0xc4413487d510ca 0x524437886310be 0x1f6c14f8d970472))) (q (q (w 0x1941d18013001a 0x18661b18269056a 0x23d235bc3630d6d 0x286c56189b38b96) (w 0x82c12a8cdf0de6 0x23ec2ca832b0d6e 0x18640a485e700ca 0x365c11c83631202)) (q (w 0x4c00687db053e 0x1adc15b4a2d8746 0x8e44808a2d05ca 0x343ed829f1b2e) (w 0x18641b183a30026 0xe8c21a82bc945b 0x2aaa21acd97053e 0x1c4c4c289950f8a)))))) (q (q (q (q (w 0xcf427088c89593 0x36846708ac9137a 0xad430c84350bb6 0x365c11c80650292) (w 0xa7c009800d0fb6 0x298c5be44e18746 0xc4419a89850e6a 0x8e451684e1119e)) (q (w 0x343ed829f1b2e 0x186415a83a30026 0xc4453183d289c3 0xaf448088cf0bb6) (w 0x1864270820d0446 0xa7c6cb82390656 0xe8c009800d0fb6 0xad41b185950292))) (q (q (w 0x63c2bd89f487a7 0xe4c11b8b010216 0x2fc195829f0746 0x82c16a809b0616) (w 0xcac4598237056e 0x1f6c14f8d970472 0x1941d18013001a 0xf4c1b182690b2a)) (q (w 0x24c1f78a8289c3 0xe8c15a8363012a 0x82c16a830a8127 0x24c3448095856e) (w 0x365c14f83a30656 0xf4c1b182690b2a 0x13545c08bba8127 0x684085881b1626)))) (q (w 0x644648015091e 0xadc05f80bb0186 0xf4c15a889d046e 0x365c11c80651a4e) (w 0xe3453a800d0fb6 0x4c195829f0746 0x56b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(5,1523770),(7,119860593524869),(11,119860593524883),(12,119860593524899),(13,1008895386771816544),(17,1333091880732508165),(47,9740205143287027277828),(48,9740205152083120300036),(50,7859240819739455676573),(51,628942455370082086629784666153),(53,66498742336053757865033852),(64,544755279439118144216222564484),(71,14942214005766452543494),(73,76775312869135345593376925),(74,307647164981960973384654319580393866657932),(77,105564995911839),(78,846779546229547167),(90,128451320029296518781566984),(103,124824616366432827151122451),(108,77076917049169904617586839),(126,1148536113822105734),(128,120960574496915),(152,10256777031044749778962),(153,14429659283),(155,819742003801809042),(156,963857191877664914),(157,963870386419859607),(158,628942455813051654475497324585),(164,7600900826617349382268),(165,140203236450514),(173,628942453340841138439009509417),(186,66801232054392092378579076),(199,121506639339669),(219,1400688211777126492),(223,85837127659277656353087508),(225,10920801280799883427865),(231,130870573697653067947089961),(256,124825206662251983023669283),(270,49851485795126143728871316108232327184),(280,11419197076555677939049360733958707010131013451780),(284,567042432050778493411266945164),(294,1026919682631073957),(295,1026915284316102803),(296,71334482607099957166186636),(297,3383639),(306,10846928735012546469922),(307,10847144912193109418018),(308,1040434329870999715),(311,1035927981531660455),(313,980563363679120083354257047618),(314,292179540974397115527594188822),(321,510088122598960060052230357132),(330,65798611401359282513404559324264660998),(345,71636086715060426458071173),(346,5172601302332864211928303451480118),(353,13208400238163494576175),(364,1076457628526428294),(367,8338788606713825362083),(376,10920675176161690656776),(385,510089633756252594936701231238),(387,1148521271623344298),(388,105564995944616),(390,1139534415213011092),(404,887309743919513732),(407,8043708269823272599732),(409,119860459012136),(428,37782916814576383626125348),(433,69823067010600747205419165),(435,963884682957062280),(447,13208400238163696074790),(458,8412674679794329354372),(484,119686534117683002794442758),(485,37783433305407044301864985),(489,69823066983571452188663861),(490,7600927858112328761478),(495,846779546565206189),(496,6936818045461833441437),(501,17114259615),(515,89070240825411),(518,1860053724232704050),(520,887298196832829572),(521,109412279795844),(522,950348591616016516),(523,1022406185653944452),(530,11953868503918762827780),(537,1026932878649892996),(538,4787220657026523637387880838242345),(539,1026937276964839556),(542,179226167279687),(544,14362935495),(545,15436677319),(546,6936696433976229470229),(549,1582191373794258791636246970105860),(561,14942340130748496445506),(562,923326993851793540),(564,986377388634980484),(565,89070240825423),(576,128452353245149422426816524),(588,1576312102422495262),(590,114912656949392),(591,900808995714924616),(599,262472608100405034160608231430),(600,12396644407632368042000),(603,140203705983159),(604,123159329734800),(607,106114415247404),(618,981902380739747986),(624,69823066983571452188663908),(628,4665518767532953097974909158015017),(656,128150638308093626264731674),(691,9298226489421435977940),(694,1648378493627318318),(700,202864257908784),(711,14647192232167689969698),(715,126459139874978),(717,208915598630941),(718,111232096331939019871346729),(731,27404360062709763976092039114932252269254893764612),(739,1026930672914833433),(752,208915598762085),(771,138554371711148),(774,18444864046566870888793636277804122116),(776,139102919499930),(778,17047609574),(779,16040902830),(798,15938536383717355175986),(806,1787994479853748278),(813,1333101226581344292),(831,2028404381750012634529708617285636),(832,402910274813403923555219794054312712437766),(833,14499438098204019703812),(834,14647012050793696116740),(835,1008898681950707761),(837,14794766178158820032578),(838,14610172612439680614406),(839,15089733908562725355524),(840,15089787958356128956422),(841,13134568225872584024105),(842,11400650846886330859556),(843,3481897),(844,11400650838089163898900),(845,3547421),(846,15237402452140222726169),(849,3252489),(851,3219725),(853,3350797),(854,14351918195407746891782),(855,14462598659850004201478),(856,129660319644891343849947155),(857,208915598680155),(858,127242468005662085500534803),(859,4685746706263386828222050159337513),(860,15385134061506068627506),(861,15532708014095745040434),(862,1837534075754823734),(863,3481959),(864,1703885825068828578298268649308164),(865,517249968874847473924858459855352206852102),(866,3252503),(867,1711436585126076507),(869,3449113),(870,3514649),(871,3219739),(872,28683330126454147512456834814838538996538088325143),(874,3416349),(876,3514653),(877,2531625),(878,1947304454500553425822304321011718),(881,3350817),(882,3481969),(883,544758000333823975430472908932),(884,3350821),(886,3252519),(890,3449129),(891,25692367184208747146018841),(893,3547433),(894,3186987),(895,3219755),(898,3416365),(900,3481901),(901,3547437),(903,32644576126734451198951449),(904,4612235508163019161620),(907,3547445),(908,3383607),(910,3449143),(913,3547447),(914,3383611),(918,3350847),(919,774708206148550700),(925,3547457),(926,3219805),(928,3252549),(929,3318085),(931,3252551),(935,14352044320389790793794),(936,14499618272979467206722),(937,14610298737421724516418),(938,2150173130585465956269840052797468),(939,756693807639068712),(940,15053020595190753755202),(941,139648849559684),(942,7464194158209324258287834796113936),(946,1535786853071396912),(947,3449173),(948,196266382737444),(949,1387155418031357977),(951,1026909785281298532),(952,729668911339962396),(954,10920688689159931633669),(955,1035916984536039526),(958,3514721),(959,963859390498111574),(960,954852191243370580),(962,31240651139917927807672078023388373028),(963,3449189),(964,1715930838434856996),(966,35667370448773167937355846),(968,3449191),(969,810737003167514676),(972,864780198695960640),(978,819744202422255670),(979,729666712316706840),(981,15237560108916392214578),(982,1134996176338190460),(983,4482954797575102453441908524089478),(984,119860996178004),(985,11437512784544503603222),(986,8412471988114417819676),(987,990909029164671124),(988,119697676230353639839383581),(989,510089633756239082487679156358),(990,1026913082406707240),(992,1396215947962236935),(993,124826092412248034099478578),(997,527425932905113608858195280020),(1001,14647012061241271173124),(1005,66195588485396870957416580),(1010,108210298332287599078989865),(1011,1441205211434975257),(1015,14631403655),(1019,202326179184688),(1021,2548021),(1028,4353710854812477866004),(1041,547233880264946906173145325715),(1058,76170185836009530773053573),(1061,119860458913820),(1075,2535571098588731946571302363709446),(1078,973128469002902271657532473380),(1091,10920657160113913798661),(1094,119860459044908),(1106,37887541377321827859103476480848560132),(1109,119860459110452),(1120,56523776100114064710279313),(1123,119860459126838),(1132,1042421682784182024677563334681),(1133,1013427028241064093),(1134,208915598762029),(1135,118781573940590636859768898),(1136,1582191373794627758048966672064521),(1141,11438129791437348708377),(1145,415961757322706005379592093700),(1148,119860459208768),(1157,176475173437460),(1158,2150098839976533167854894152990724),(1160,10920927381589718278152),(1162,1139531116543885460),(1164,7600927848764735201414),(1166,1657384041869484077),(1168,110511388409884),(1170,195720251220004),(1172,1603411766250586148),(1182,11990734953972924284934),(1187,140203236450483),(1211,175926223028269),(1212,1031445275242807497),(1213,1612345298024587311),(1214,8301962670360853979270),(1215,3416373),(1216,1445687919536087081),(1217,208915598770235),(1218,3449141),(1219,139104060448981),(1220,2150158270771006118228631549427716),(1221,864796144299327633),(1222,139654957113532),(1223,77076068507949713904205980),(1224,169328482099220),(1225,169328750534692),(1226,3481957),(1227,2924853),(1228,1391671665264181284),(1229,1582191371073917402547305542893572),(1230,12752093228),(1231,17113669695),(1232,2398292924906760044552),(1233,2629943),(1234,3023145),(1235,3383655),(1236,3416445),(1237,3121473),(1238,176480005865564),(1239,98962892193844),(1240,209461327675424),(1241,127006478499904),(1242,169328750534676),(1243,3514709),(1244,3121461),(1245,37783433354950488090910740),(1246,1387164214258737193),(1247,118211795796118),(1248,1387164214124494893),(1249,1387137825644060713),(1250,7859159751647963676829),(1251,8301962670360853946502),(1252,1711436586065502237),(1253,3121467),(1254,17114341559),(1255,14430150854),(1256,238047824592916),(1257,16980082797),(1258,1657439569220304944),(1259,124259512524978),(1260,1139540462392541341),(1261,14430150806),(1262,1441187617638162457),(1263,100065961246871),(1264,209464347951152),(1265,228702781046816),(1266,209461327560736),(1267,15237393441090730926099),(1268,2089023),(1269,139102516641949),(1270,1013427028240867476),(1271,11843341154166113714198),(1272,2150158270771006118235229424582662),(1273,9408767325230800699526),(1275,2548009),(1276,31132238197548901095252000),(1277,15973777508),(1278,864790095777169463),(1279,37782658411531216999448588),(1280,7859128224799693914259),(1281,954858789118541908),(1282,1139536614571606189),(1283,2629941),(1284,139103590383789),(1285,1139540462862344365),(1286,127007687401635),(1287,2531629),(1288,1711436585125978141),(1289,139104060186797),(1290,120960977641620),(1291,17114341563),(1292,125357278396474),(1293,3416421),(1294,3023205),(1295,13614183541548704366604),(1296,37783433354926297895436300),(1297,927846538478362758),(1298,11437512784544503603238),(1299,1391667816771911716),(1300,30528992813381748808515604),(1301,1387138925356941332),(1303,3726683693039764258852),(1304,208915598639163),(1305,1711436583582261277),(1306,11806208973589176516640),(1307,88521357598816),(1308,16980222149),(1309,16979435613),(1310,176475173322772),(1311,6936791021115491508372),(1312,139102986444973),(1313,626465669815014528843965177892),(1314,510088122598982573651716604038),(1315,1873523836016951304),(1316,139102986444957),(1317,139102516682909),(1318,1013430876196380832),(1319,13134568224770857803817),(1320,255032272778388115965983621140),(1321,139102986346653),(1322,139103321890973),(1323,139103321948317),(1324,6085460710890110692861538700902412),(1325,283149160814082838668574682778137638568070),(1326,1711436584656273453),(1327,139102986395805),(1328,139102516633757),(1329,846779545894019135),(1330,1582191373794443236556237485244420),(1331,120960709206164),(1332,1139528917520195732),(1333,1139528917520195737),(1334,1139536614571483293),(1335,15237708729900702588978),(1336,138550747037720),(1337,100615514914840),(1338,9408767324131020636294),(1339,1387141124380196884),(1340,855786745685713050),(1341,11585104753182225391642),(1342,196270073970736),(1343,62266579616690819971547270),(1344,208915598639155),(1345,855787295844180131),(1346,553998284067610660),(1347,837765198806908986),(1348,1657384043010334737),(1349,3456755716564354659121853755961995210138894340),(1350,1603340847884836900),(1351,123709018022039),(1352,3121463),(1353,120960977641668),(1354,14698602694),(1355,124259244089522),(1356,1139531116543770772),(1357,940927525004258135419468030002),(1358,193137688850243785514731831302),(1359,131403183644834),(1360,1139534415078654100),(1361,37783433354953237272592409),(1362,10920936392636995239944),(1363,170978420703280),(1364,10920936392637465042980),(1365,14021128846213328445476),(1366,4612172442925231693872),(1367,13134856458997514928181),(1368,562985691509088301),(1369,11437445230550093021225),(1370,1387141124380270633),(1371,1603349094557589540),(1372,114861087508179586625798180),(1373,11437512782895236112425),(1374,71334187369106840803901597),(1375,175926222856224),(1376,1603338098971156525),(1377,13134568224771998818340),(1378,13134568225872584286281),(1379,2924841),(1380,1391681011582804004),(1381,1441187619047448601),(1382,1337604827618082848),(1383,8449455562006669402260),(1384,11400551744051941285924),(1385,71334187369105191335133341),(1386,11843273600171703156777),(1387,208915598884965),(1388,1603350193599430724),(1389,7600927850414807957638),(1390,11437373172956055093273),(1391,563009333223882800),(1392,563017030879019056),(1393,11363649243207575085076),(1394,23576378033474275484352518),(1395,169328482099236),(1396,26296534919090384597680153),(1397,4612172462718655553572),(1398,117111143162004),(1399,139652809531549),(1400,8301994199407341633693),(1401,7859195784293474664596),(1402,1657384041869320233),(1403,11437512780696078565398),(1404,32644797613767974040444964),(1405,824256598410518567),(1406,17047298148),(1407,10920927384338698674184),(1408,842272647731773588),(1409,26296534932601183614009369),(1410,17047232564),(1411,118211795779732),(1412,1711436586065600541),(1413,1711436584387567645),(1414,1441292075940716592),(1415,139652339515511),(1416,139653413257335),(1417,127007687327907),(1418,1711436585126076501),(1419,14351864145614343290884),(1420,66497856833785376866992273),(1421,68311208692245968312369315),(1422,56826413396899792099238028),(1423,14430126103),(1424,17114292407),(1425,230905831440476),(1426,1657384043010400304),(1427,208915598639149),(1428,169334790332466),(1429,9408767324130752200838),(1430,1387138925357015081),(1431,1026913077574344741),(1432,4612172462718655569956),(1433,121510733471942),(1434,16020112000496532172603412),(1435,8154447273364238590130),(1436,11437445230550093045801),(1437,1026915276597567525),(1438,17047134272),(1439,11990861078954968186946),(1440,127008023060630),(1441,4612235504314728464413),(1442,130854770163776),(1443,13578244930325969379376),(1444,1657464863356223536),(1445,3121449),(1446,140203706032315),(1447,8412471985915394564120),(1448,1657385142790258733),(1449,8154384221869138354346),(1450,855787295844049043),(1451,1603340847750209572),(1452,13135468944696331903012),(1454,119997251088368065889599494),(1455,10293634499191645536262),(1456,13208400242012121243686),(1457,10957852424074271727652),(1458,29319587364910404303454237),(1459,12751962140),(1460,32644797613767974040477737),(1461,13134568225872583958569),(1462,1582191373794258791633498526580740),(1463,19647000139807061178581012),(1464,94912114086816707875545129),(1465,1387137825643929619),(1466,11400416626716331769881),(1467,12752158772),(1468,900825484295143449),(1469,138546787434568),(1470,175926223028265),(1471,15385147566806989709348),(1472,8523364150336397279368),(1473,1441187619047579689),(1474,8053089726611606117099180201844742),(1475,815240603533221972),(1476,66497856869815823421767813),(1477,1441187619047546912),(1478,1134975282664087577),(1479,123709823385681),(1480,13134536690777708666916),(1481,1387155418031472665),(1482,1878030185027444777),(1483,1445684620799877161),(1484,2398355981899552628777),(1485,176475173437476),(1486,14430027799),(1487,14647174191377277050914),(1488,2941237),(1490,16040902801),(1491,911234489611508778457467584558),(1492,13208332683067693391913),(1493,90673421170501635002310673),(1494,1135024762163732505),(1495,2089135),(1496,8264843959344669401113),(1497,1914170042116571184),(1498,1008892082800304153),(1499,13134536697925339783204),(1500,2089071),(1501,900819986736922649),(1502,202327253155888),(1503,13134568224772871004201),(1504,2398342471100536193044),(1505,1387155418434150425),(1506,89463204114834492072730649),(1507,1391638675888308232),(1508,105559961960512),(1509,4612172457770047873065),(1510,100616588656680),(1511,13135108660576446341156),(1512,8117324085136235757593),(1513,1441187618846269481),(1514,1441187618846138393),(1515,801729803912790148),(1516,1139514621720625180),(1517,24696709168),(1518,13208400238161615437859),(1519,584373592600742293711931859101),(1520,1441205211435089949),(1521,1603340847750127651),(1522,2150158270771006118239079124484100),(1523,10921089541413544525865),(1524,105564659392553),(1525,17114710079),(1526,233663334547504),(1527,647231),(1528,1441292072853545001),(1529,9334903776744562720792),(1530,1441205211435089945),(1531,138553096503420),(1532,1765472083938951214),(1533,11437512782895235981337),(1534,1148517970739388562),(1535,10920927381589449711621),(1536,1062975419295498403),(1537,980472087565787576298069237766),(1538,421969742677092898114105378711087295365124),(1539,10920720216006859235363),(1540,124259512541362),(1541,774711499246936104),(1542,9335119980314075955240),(1543,564532698138107373520033136656),(1544,425883413369146834369548369936),(1545,94905178124557991190716439),(1546,1441187618107891729),(1547,1441187617638129681),(1548,76770700660638330011238416),(1549,11437445230550361497641),(1550,973040820109872077192202076164),(1551,8782476496976976179004525519249414),(1552,20771236167982662500094916836267859974),(1553,11031504262140027600902),(1554,89462835188960216867856392),(1555,386269332112014665571836854288),(1556,2048768509300306193827614299308036),(1557,96725650673923516201844767),(1558,229256563753019),(1559,1333126515751460900),(1560,815246651317002387),(1561,1603340297994346537),(1562,37782658542144952981594137),(1563,1657381293090267177),(1564,55012803243485373355442204),(1565,13134644785966536302633),(1566,169882935853115),(1567,4612235516959112183844),(1568,4612235513110821486633),(1569,563017030543646756),(1570,10920801279150615986201),(1571,1148536115768508568),(1572,15101296673),(1573,68010194641359991324114992),(1574,886458769287655812822064316457),(1575,64383048193591433140936802),(1576,4612172457769041264672),(1577,1010273924621906151859196362818),(1578,124808865546388),(1579,14499438109751106387972),(1580,463926290647719977),(1581,123709756711072),(1582,1026932878649893013),(1583,68916889244808478203642053),(1584,2941239),(1585,819743653069250706),(1586,1135030259721871385),(1587,1148544913002381464),(1588,1607831799772512281),(1589,1148536115768402072),(1590,30528513220551081382453256),(1591,119988322805682997972582406),(1592,11363649242107861958661),(1593,25942680003083386629978382538154258800297690316804),(1594,176480005865580),(1595,16624685590768289017266196),(1596,10883930309550351187974),(1597,7464758663099659460066894753955856),(1598,3023169),(1599,176478864670768),(1600,32644576126743798457171993),(1601,1441205211435032607),(1602,1135009372893569078),(1603,1657385142522028080),(1604,120960574709908),(1605,120960709206212),(1606,202864257794080),(1607,486432744583594016),(1608,10920801290145732263961),(1609,208915598770227),(1610,255035295425001064963810598944),(1611,487301465229098890224713613853530280558596),(1612,124830999178612695540056105),(1613,35667370426252419813392432),(1614,176478999117872),(1615,11400637341584805478450),(1616,32644797613773472068378665),(1617,35666447904377508301316118),(1618,2089190),(1619,14315015690164528848900),(1620,881511234689263242528459882500),(1621,13171304057792448725017),(1622,13134581735571753148452),(1623,1582216129874555527191914881269764),(1624,17114644673),(1625,32644797613767974376046633),(1626,125357748715623),(1627,10920711208807604494344),(1628,17114644663),(1629,11806353092076257017881),(1630,16980222140),(1631,1441205211434917905),(1632,1603389776487817314),(1633,1139541013154988204),(1634,139103523274924),(1635,139102919499964),(1636,846776247694557221),(1637,8377167543997992023902489911115814),(1638,954846687443263509),(1639,117112082825309),(1640,175926222782481),(1641,176479871082532),(1642,1031445275377049801),(1643,563017030409257008),(1644,25502392427),(1645,63140865323836744350787136037151031302),(1646,207996898847158477818741964804),(1647,10920927384338698674214),(1649,13134644787066249322537),(1650,1603350193599430692),(1651,13135468948546837192740),(1652,4612140911130032021512),(1653,419240837358325359305714266051415610802180),(1654,123709353623709),(1655,567611759686263561220191520715571594469382),(1656,119997251088368065554096134),(1657,175926222757905),(1658,2150185509078721673959301611405318),(1659,1607840595999891497),(1660,1603350193599184932),(1661,435579043897361967706576557386363226685446),(1662,10920936398135492943908),(1663,163281033904164),(1664,990909029164490905),(1665,20771378174561053910273186345859284998),(1666,139103322153069),(1667,14020912673430744506413),(1668,4612172462718655569965),(1669,1603340847750471748),(1670,11363649242107258019859),(1671,7859128224800969089181),(1672,64382716332372881547886725),(1673,65894058146388948857061525),(1674,120960977117331),(1675,981897982155718742),(1676,1711436586065600597),(1677,123159664304153),(1678,963875879078330393),(1679,1603350193733672996),(1680,66498779337635443300679812),(1681,954868685662224433),(1682,963875884916981809),(1683,1067478470241067140),(1684,1148522370128240802),(1685,208922041360492),(1686,7859204771695882215448),(1687,17114652871),(1688,17114259514),(1689,140200014487675),(1690,17114644654),(1691,139104060088493),(1692,139104060399829),(1693,170158797699037393845380075860786378047494),(1694,66497819940297229112336524),(1695,14430027955),(1696,1135032457738616877),(1697,1657385143259897873),(1698,17047437516),(1699,13134536697924534312965),(1700,35665710021103761037115412),(1701,1955580078185611837476),(1702,8032626513990533241755717719015430),(1703,628940037776913479627451900052),(1704,990912328639144093),(1705,66499000599488434212601996),(1706,31133566412661804620914708),(1707,2924855),(1708,19647332181198188725927944),(1709,71636418824001700930732172),(1710,8301971669863325982869),(1711,1393944955634461183224634582716776889777782790),(1712,1711436585126076493),(1713,1711436584656314445),(1714,8080529691580627828893),(1715,56826413396900891879309452),(1716,982944340645534065972954054660),(1718,9408708775686597656746),(1719,959382180425007237),(1720,119988322805688494993874950),(1721,1878069770264682516),(1722,208915598860396),(1723,1445711009414553641),(1724,30527775301252385926938665),(1725,2398315446753187569689),(1726,14020912673431214268436),(1727,959382182841000069),(1728,1396170314471628838),(1729,855786745148760221),(1731,345761116286968219347333376463141248147590),(1734,32644797613773472068345892),(1738,7600977395508267212957),(1739,7600900826617349382285),(1740,11437373172956055117849),(1742,810740296265924657),(1745,4624944044805335474108457109930032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x315c02f8125069d 0x1d843af86a30d0a 0x1b7c0ec43ef8082 0x1ad402f81a50d46) (w 0xd3a30cc31d13ce 0x51c1a7c3570c5e 0x186458b869f00be 0x12c4314879f0f46)) (q (w 0x36042cf84d907de 0x10439d872307fa 0x130409286b086af 0x1a1462b872100be) (w 0x1d843af83ef0d46 0xd5c3d486290962 0x108c67c43578082 0x1b8c0ec44d9844a))) (q (q (w 0x12c4306876313ce 0x18a43108043034a 0x1bd438c87a3069e 0xd5c6ac827f0de2) (w 0x14f42f382fb09b2 0x12c21abc5330a5e 0x9fc011862907de 0x1e1c38c86fb0f46)) (q (w 0xbec1ab87830f16 0xd5e299853d0bce 0x37c1ab85cb1211 0x80c15b80bf0342) (w 0x2840fa817d04aa 0x144c41643578a52 0x22c21f7c10b0af6 0xd5c0d083ef0b02)))) (q (q (q (w 0x621abc5290a66 0x13666ae81a1091e 0x22b426c850f1161 0x2fc2d989af09b3) (w 0x1444498460d8186 0x138a30cc92d104a 0xd5c20e83ef0eca 0x2c4c25d85e705f6)) (q (w 0x1454414435781be 0x15ec30c8357129e 0x13540c7810b1702 0x543068b131602) (w 0xf9c0328d2707a6 0x2fc105839302ba 0x1adc15b80c30176 0x8e40a48595056a))) (q (q (w 0x365c270800d0fb6 0xa7c1d1838d14ea 0x24e00980930656 0xfc409e835912d5) (w 0x25ac11188b4831f 0x21ea033c067056b 0x82c16f826f060e 0xcd216fc29f0656)) (q (w 0x1e2c38b8c430c6a 0x83411b8d1f10ba 0xb7e43a887705be 0xc0c48082231141) (w 0xd5e1d1820d056e 0x22d444e85e715f1 0x111454043ef9166 0x25fc4d48335067a))))) (q (q (q (q (w 0x288c2748b7d0e66 0x111617283ef077a 0x56c0c785e712d5 0x5242228a8282b7) (w 0x1f6c14f8d970472 0x11161d18013001a 0x196a274ca6309d1 0x97c188860d99fe)) (q (w 0x1e14467896b0c33 0x176c27482fb07de 0x8e40a484450576 0x343ed829f1b2e) (w 0x2ce21f7c3a30026 0xef4222cb7d1346 0x13a645988cf071a 0x1e7c1fe85730c51))) (q (q (w 0x16fc3ca89a70e76 0x136445384590872 0x68405d8d5d1b46 0xe4c1de8a2314ea) (w 0xadc04d82fb071a 0x123c69385db04e2 0x365410682bd090e 0x192412f80650b0a)) (q (w 0xd5c2748223113a 0x8e41f782b50656 0x343ed829f1b2e 0x88c45c83a30026) (w 0xfbc1ab82b509d2 0xa7c6cb82390656 0xe8c009800d0fb6 0x9be16a826e856b)))) (q (q (q (w 0xe3416b8d351b0d 0xad411b82b70136 0x4c14f8d970656 0xb7a15ac2710746) (w 0xa7c58e82b7040e 0xfbe503899085ab 0x14cc62944d987ee 0x8bc2c086e910e6)) (q (w 0x26a4546859f0062 0x1614432886b1436 0x7542bd8872845f 0x2054117873307fa) (w 0x37c26c885d0216 0x81c15e848f0342 0x1ef418582df0186 0x11b414f82a503ea))) (q (q (w 0xb5416b82e5077a 0x21dc42f88630746 0x288c032886f10ea 0x5246ca82b505aa) (w 0x343ed829f0472 0x4c6c183a31b2e 0xaf40b68d5a840f 0x288c10382330506)) (q (w 0x8e415a8d8305aa 0x343ed829f1b2e 0x36540a483a30026 0x6840ac811e840f) (w 0xb8c3dd8919018a 0x2d4c032800d002a 0x80c6ca82bb090e 0x4c18182b7046e)))))) (q (q (q (q (q (w 0x31614f83a31b2e 0x79c0d08a5b023d 0x8dc30a80c507aa 0xaec15b8b53090e) (w 0x5410383031ada 0x3414f8d970656 0x365403283a30026 0x4f609e8902823f)) (q (w 0x4f2062c3d10189 0xd5a09ec87b031e 0x22ca033c87b00ce 0x4f448385e702b6) (w 0x3141b0806710f6 0x343ed82390c2a 0xa0c18381490026 0x365c14f811f07c2))) (q (q (w 0x3cc41740678746 0x298c03340c592a2 0x47e27080678746 0xe8c049ca630125) (w 0x4f6033811f086a 0x23ec40f85131365 0x1941b18373027a 0x24c450413d80ce)) (q (w 0xe8c08f8435027a 0x24e03383d306c6 0x205405f8bd110dd 0xaf42478373012a) (w 0x24c42e8237056e 0x1654134836307a6 0x365c0328d9500ce 0x19e19583a3053e)))) (q (q (q (w 0x24e56082290ed1 0x19d44a540958622 0x154400c40bf8942 0x4f62558a7c823f) (w 0x1a4a08fc565023d 0x264a0a4c2230ed2 0x88c3498159932e 0xc74092835482b7)) (q (w 0xbbc10d82a8831f 0x81e0e48ae88407 0x1d4417382f50d5d 0x8ce111827c845f) (w 0x8e627f8121069d 0xafa134cc6f04e5 0x97c1a740338066 0xad60eb86908507))) (q (q (w 0x37215dc2ef0fcd 0xb560b78b5506b6 0x2aa216fc2471601 0x1a8c346430385de) (w 0xefc5f0430780be 0xd8e10d833c86af 0x26221e8cc7d0c4d 0x88406485ed0a3e)) (q (w 0x197c3308cd903f2 0xe141c18993066e 0x1ccc392897f1352 0x10521eacb7d0e62) (w 0x1a8c02f43e1899a 0x11b663c8266886b 0x197a250cd710679 0x112c1aa44e98bde))))) (q (q (q (q (w 0x18560fc890c8ae7 0x1a262f685430cc9 0x1992136c26d0415 0x17b46b046b78bda) (w 0x1b8e1768cea8dbf 0xaf2374c51f10cd 0x4ac6514721831a 0x1d960eb8cd08ec7)) (q (w 0x27aa3c2c21919d5 0xe9433647bb8772 0x24661d2866a8fb7 0x19aa4a5c3bf07ed) (w 0x286c56049af8736 0xf461e883fc9367 0x25524fac62d1951 0x212a516c95f14ce))) (q (q (w 0x296e2b1854d0abe 0x215c2b0854f17ed 0x10a42794a6392aa 0x18ac3178c4094fb) (w 0x2c5e5cd83fe9627 0x242c4ee4b1d8c5e 0xa02485c62f01d6 0x168a5a9c62f19fe)) (q (w 0x3cc5164ac7958e 0x14a45914b5b81be 0x17ac5df4b81930a 0x133c6a84b9b8c5a) (w 0x266419c4ba38a96 0x18b431782230bce 0x23441b2890297a3 0x37c20c8a2898a7)))) (q (q (q (w 0x18b43178a6709d6 0x172c4344c798992 0x172443a4ca98b9a 0x144c4984cd18b9a) (w 0x317267fc51119c3 0x317627584ed1472 0xe6275803909d9 0x349e65e85511a89)) (q (w 0x2f5a6acc5491095 0x2cdc00b800f0fde 0x10bc2794d5b817e 0x192c4af4d5d822a) (w 0x88c6724d6b91a6 0x349e693866c99cb 0x35c645e864b11f9 0x360e45e86491205))) (q (q (w 0x361643f864b1121 0x88c6c3c9990669 0x19ac50485db12de 0x21ea6c4c62d0c5e) (w 0x15246a24d8b9216 0x176c33485591b1f 0xee46c588589b23 0x362e483887b1b12)) (q (w 0x197c33085e11abd 0xbe439287c51856 0x1c344c2873305d2 0x88c4c98cef163a) (w 0x249c407862b0c5e 0xb52677c1d51292 0x13e216ac325020a 0x357e2648d7f0886))))))) (q (q (q (q (q (q (w 0xc9403382d517ad 0x2fc4be42d5817e 0x27e05f809e92fb 0x291253fc0bf14fd) (w 0x2fc4e34a45817e 0x27ce05f89f2938f 0x2caa53ac0bf14e9 0x2fc5114b2b817e)) (q (w 0x6605f80189447 0x5a56dc0bf15b5 0x2fc4114017817e 0x3e05f800e9047) (w 0xcba5efc0bf17bd 0x2fc68b432f817e 0x344e05f8d129a2f 0xf4a032c0bf00c9))) (q (q (w 0x2fc27043d3817e 0x19e05f806689c3 0x24e205fc0bf023d 0x25a42e5811f8a2a) (w 0xb561d182d49b27 0x36562e78443139d 0xb540058cef12de 0x191c4b084c91abe)) (q (w 0x14444ab8d9312e6 0x25ba16ac81112d2 0x31e2677c5c91626 0x19142d4896f0446) (w 0x132464580390652 0x24e2194c8110aae 0x357e2e785a98a26 0x255c6af8c2112dd)))) (q (q (q (w 0x25cc32389610652 0x249c40782d519de 0x2c2216ac9071292 0x242c48343298c56) (w 0x362c4ba82d510b2 0x4fc198837b10f6 0x36261d78d8885ab 0x25d43248cef12e5)) (q (w 0xd9446a8d8919df 0x25ca16ac87b05aa 0xda446a86490b9a 0x2c7216ac2d51b13) (w 0x21ec10d82ef03aa 0x19242e489729b17 0x362c483836511aa 0x362c5cd896e9b17))) (q (q (w 0x21ec4e18713132a 0x362431782d51136 0x173c62289389b17 0x261c2ed8bbf12de) (w 0x357c4b74bbf8c5a 0x2efc4ab8b9b1abf 0x270c3898697132a 0xb5444d862f0436)) (q (w 0x24e25dfcd8b12d2 0x25bc02e8d8b8b9e 0xbbc3168c3b0502 0x265446a8365120e) (w 0x1c4c4ba8cef0d2e 0x21ec10d89c3177e 0x18bc16a889b1b12 0x2efe28a893685ab))))) (q (q (q (q (w 0x177c39989a904e5 0x31bc17d8aa30fce 0x18ac49587f11212 0xbec1118b1c99df) (w 0x1de424c4d8992da 0x1de6196801a8933 0x1cd46c9c9e907f1 0x366e0ea8d97930a)) (q (w 0x367e27985ab0cd1 0x173c5df8da194b6 0x369637286249b47 0xcdc06f80eb1b45) (w 0x368e16a862f1b36 0x365e0ea8d9705a9 0x369e5978b3b10b5 0x369c3dd8d8910f1))) (q (q (w 0x8a443f4da98f6a 0x234c467883d0f76 0xcd40758da906d2 0x18bc6d18d97066e) (w 0x273c4ae4d9783aa 0x368e2e685d30886 0xd1c324864b06f6 0xfc409f83311b2e)) (q (w 0xbdc60689869b2f 0x2ec2606c68705f6 0x176c33489870ac6 0xef433b86090c42) (w 0x1b9460683ff07ee 0x2ec64c287350e26 0xffc42b81bd19d9 0x21e44b382fb1216)))) (q (q (q (w 0x1cd46cb82d51762 0x158c5da4bb1930a 0x20da606c669130e 0xbec17b885b0f76) (w 0x72460685db168e 0xb3c49e4b479b26 0x337c0e28c9113ea 0x305c5be822317fe)) (q (w 0x21e44b68d8905f6 0x2ec45a3880b128a 0x1a5c4ca86e50e6a 0x135c16a8713130a) (w 0x369c3dd87b4927b 0x191c4b84b479b42 0x155c4b685c916b6 0x21e44b388570446))) (q (q (w 0xcd406f80eb168e 0x365c317893d066e 0x2d6e32388ca927b 0x368a5d8c8d1188e) (w 0x2ec4606c6490c96 0xda42e685d30886 0xb5409f893d1b13 0x365e0158184927b)) (q (w 0xcd406f80eb168d 0x24a44c34b47866e 0x2344325895c9253 0x2d6e3248b5a9b43) (w 0x25aa5a3c62f168d 0x25626d1c95b0c8e 0x21c26d4c9650c8e 0x13ea6d5c8770c8e)))))) (q (q (q (q (q (w 0x256a6d6c67906b6 0x24ba6d7c8cf0c96 0x33ba6d8c8c30c96 0x25fc19b80e30a2a) (w 0x7543f38b1d0e66 0x1dfa677c2fb0c5e 0x36d63238db38032 0x1b9439a8b0d0c4d)) (q (w 0x1dda586c713130a 0x10b421884cd0032 0xcdc06f84f313da 0x155c2c084a3161a) (w 0x242c17d862f10aa 0x1dde6778da918b6 0x97461b89a504fd 0x8442518b0d19d6))) (q (q (w 0x155c5a985810442 0x24fc497884f00ba 0x1ddc32389130ffa 0xbec0de81d3038a) (w 0x1dde6778da91216 0x269649a850d12b9 0x13cc21684311b6a 0x37c26584cd0a52)) (q (w 0x26a419b8a9b0cc2 0x18bc1ff873312fe 0x36ac17d87770c56 0x25fc4d48a9a8eef) (w 0x1dda61bc62b0c5e 0x173c2e48443139e 0x256a3bbc93d05aa 0x33be58989330a1a)))) (q (q (q (w 0x35d43e4873b1b25 0x24f416a8cef0f7a 0x214a677c5cb0eee 0x36a6589896319da) (w 0x2b8410c82c719d5 0x128c19a8d470c3e 0x160438b87870dca 0x155c3e487c50f8e)) (q (w 0x1ef443988371aea 0x21943ea8cd110d2 0x7240e28da910d6 0x33bc0de81d303aa) (w 0x24f4316862b0c5e 0x2742163c5cb0eee 0x35d462787c901be 0x18bc668861f8f7a))) (q (q (w 0x33b44b149d18c5a 0x214c1ff87e7037a 0x242e58982fb1216 0x132461b873313a2) (w 0xb1e3bb893d058e 0x27466d58b131b45 0x1ccc485861f10e9 0xb1c4e884c9186e)) (q (w 0x24f4316862f0eee 0xb1e09f82d51b12 0x88c19a8b8118f1 0x36b230fc62b0c5e) (w 0xd946d847778992 0x14a4279490b91ea 0xd94325885e927b 0x23324e8c86310e2))))) (q (q (q (q (w 0x24125c0c8ff06ca 0xd945c089011252 0x274a494c62d068e 0x36142d089d3875e) (w 0x24a41bd8d6b1b5e 0x2d4c38982f3132a 0xcc4316862f066a 0xd946d7492993a2)) (q (w 0x14544944c379202 0x17461b8c410446 0x18ac317890b13a2 0x172c2e482c7027e) (w 0x16844e988889217 0x24dc47a89331736 0x155462e49298c5a 0x13240a582d493a3))) (q (q (w 0x265c494490b9216 0x18bc4998223066a 0x23f432389029253 0x2d6e5ad8da0932f) (w 0x23e24cbc99706ca 0x36544cb4c378abe 0x2cfc4fa4cd1858e 0x6140c1802b02ca)) (q (w 0x2c2d180eb0396 0xe9436c89951082 0x220c5c085290ac6 0x31e433587150e26) (w 0x17a42ee85eb1486 0x5241118b470bb6 0x23dc4788901120a 0x18bc1a3836518a6)))) (q (q (q (w 0x265c26484d70c5a 0x33442ea8447058e 0x192446745d59216 0x284c44b49f592d6) (w 0x284c43f489792e2 0x225e44b864911a6 0x26545cd85a10bb6 0x27d411183350e26)) (q (w 0x18b431785d506f6 0x242c668813f0662 0x284e2f381488bab 0x290e31789011206) (w 0xcd463c85290d29 0xd944fa82230bce 0x18bc66885d51486 0x1756163890b132e))) (q (q (w 0xd9459fc64910bd 0x242c2ea886310ee 0x303445e45d5858e 0xb1c2ea836906ea) (w 0x1434283892c858f 0x211c0a781848bab 0x19a433585290772 0x10842ed888900ea)) (q (w 0x14c2d185a11736 0x2d4c36c899500ae 0x2e4c11187150e26 0x24b4499893701e6) (w 0x2542029c62d0c5e 0x1745a982230a26 0x1af2029c2fb00a6 0x14e2ea80530d56)))))))) (q (q (q (q (q (q (q (w 0x14c62085c712a1 0x18bc2d985c90b96 0xfd2029c2c70c56 0xd6c27f407593d2) (w 0xee450445d58cf2 0x2554447884d0d7b 0x14c65c82d49217 0x32a465c4053868e)) (q (w 0xb54029886f0a26 0x17544cb4053858e 0xb542e785c90886 0x2e0616489f0968f) (w 0xe0c05085bd02ca 0xef45958609070a 0x19e433a8439009e 0x210400581bf0baa))) (q (q (w 0x19ac29483b9074a 0x249448288830cd2 0x265c4818a431736 0x168c2e585db0842) (w 0x144c11188f50b42 0x1b644ca8b471202 0x1c543898725134e 0x218c0798b930e1a)) (q (w 0x23ec47b88f10fd2 0x18ac317836500a6 0x14e16382d50c5a 0x290e464864912a5) (w 0x17242218c47132d 0xfc416a813f0b9e 0x16844e9888e932f 0x1c4c5a9899505e6)))) (q (q (q (w 0x25544a889bd0446 0x174289862d1192 0x2542494c3f11252 0x274e315862f1882) (w 0x274c0798bd10b8d 0x265c16385cb1252 0x14c09f833106f6 0x17ac2f388968b8f)) (q (w 0x1c4c4ca85a10bb6 0x290c4fa8b930446 0x18b431789970b8e 0xcc4029837b058e) (w 0x144c65445c7827e 0x21bc42f864910ee 0x14e16380530b8e 0x1f9a2e3cb9f0d51))) (q (q (w 0x1734521489785ee 0xb1e0298369058e 0x24d2326c64d0d19 0x110c2898bb10c92) (w 0xb5409f85d30b9a 0x14e163805306d2 0x1ec2163c5510665 0x32f433682d58aa2)) (q (w 0x24d644789298772 0x265e4b4855d10b1 0x274e4a7855d1099 0x21ea5a3c51312ad) (w 0x25525cfc9390ba6 0x192c4644bb18a26 0x18ac56b4bd1929a 0x2d1e5a38938981b))))) (q (q (q (q (w 0x13f25d2cba5013d 0x185a27ec04b009e 0x21da629c677053a 0x37c3884b3f967e) (w 0x13ca388c4ef0a52 0x1d4a65cc42b022a 0x13ca668cc6f19b2 0x159416a4cef8856)) (q (w 0x3626068811a9b0b 0x15ec06881930235 0xc3427d80390cda 0xcd20c9c4c90aaa) (w 0x12cc2bb430d9592 0x35762b08d5c8967 0x19b465e854d1a89 0x33963168ce49b2b))) (q (q (w 0x36862af85fb0cd1 0x368e00b80190821 0x10c42168da98fde 0x9a666c8268885b) (w 0x36ae00b800f0edd 0x5c00780190035 0x3c00b8db29b5b 0x36d62aa8c789b67)) (q (w 0x7ca526c5531499 0x66c0cf81b3016e 0x366e6cd83369b6f 0x36e62b0854f002d) (w 0x298e26b8a5b14c5 0x36ee1f1832506b9 0x31ba6dec55f1b59 0xdac41a4dbf81d2)))) (q (q (q (w 0x2eda6e1c0531b83 0x174c2214dc58c5a 0x74458e4dc78b9a 0x29ac28789569b93) (w 0x2c4c6e4897510b2 0x25bc49c822305f6 0x21ec4b485c90b96 0x29ae5878053106a)) (q (w 0x36d44ab8cf71b89 0x2c4c4ba4dcb8446 0x172c4b789391b96 0x29ac43d88d50b92) (w 0x17345878b11120e 0x20ba535cdc31622 0x14c40a88331626 0x370e17d8c86961f))) (q (q (w 0x24da4f0c9e10cbd 0x372e43489331626 0x37364a685091259 0x3734281850f125d) (w 0xbec2558b0c8a07 0x20946e7c3351b9b 0x18bc40a882d169e 0x18bc5174dd180a6)) (q (w 0x374e20e8a2f8c5a 0x1724535836b1ba1 0x69c69d4dd18b96 0x1d941ff866105a6) (w 0x1cd43e28dc316fa 0x18ac38989850dca 0xdac40f4d3b85f6 0x37466e880531bab)))))) (q (q (q (q (q (w 0xcd401680e91839 0x20c260ec62f066e 0x375e1b5882b0c8e 0x132c2164dd980a6) (w 0x2c8a6edc4ed09e6 0x10b42774b238a66 0x204c66684c91a72 0x205c2fe8a090772)) (q (w 0x373419b89c301be 0x14c2e788250c5e 0xdac0298815105a 0x2fcc40b4ddd9bb2) (w 0x14c17d85eb1b92 0x2d3c0a485db0cd6 0x20b44188ddd105e 0x14c317836b102a))) (q (q (w 0x25e4214871097e7 0x1c46315862f0992 0x10f4167860f0b79 0x30740d387450d5e) (w 0x1c5c5be83ff0eca 0x1efc3e489a70e76 0x1c4441485330cc2 0x13d4316862b088e)) (q (w 0x14c3e68821104e 0x143c41445bd85f6 0x16f42218825139e 0x20b441980531062) (w 0x2fcc6ec8053102a 0x2c8c41445bd86d6 0x2d3c19a861f130a 0x20544168833105e)))) (q (q (q (w 0xdac029862b0c5e 0x37545f98dd90b7a 0x16f653580531ba2 0x37142d08d051051) (w 0x1c4c4ca85cb104a 0x14c316862f066a 0x14c2e4882f169e 0x1724587461f86d6)) (q (w 0x375c2de836b0c3e 0x17142ea461f80a6 0x281c1fa47118cea 0x2d3c0de83350e8b) (w 0x115c2e7857f05f6 0x207c2ea83bd0886 0x18bc1b58679102a 0x16f430f871100a6))) (q (q (w 0xc1a2dec36914d6 0x2df405581a70b3a 0x1b9434b8053163a 0xcd44c287350e26) (w 0xbec5a98a2f0c5e 0x187e2b18d008b3b 0x5940af86850529 0x18bc1c2838302c6)) (q (w 0xcc41bd42958c56 0x217c32588708e23 0x2c8e2e58b5a961f 0x36f25f9c62f1b9d) (w 0x30764c386691a72 0x2f444ca85a10bb6 0x28bc19a841d0e26 0x17246d7822317e6))))) (q (q (q (q (w 0x2d6c6b8862d0c5e 0x2c4c2e48dae97a3 0x2c8c6d88bd11ad6 0x1832587cb0f16b6) (w 0x1672306c62f0446 0x9417d822317b6 0x183417d804516a6 0x1c4c3728447145e)) (q (w 0x27d4111862f066a 0x172c59f8d830b9e 0x18ac68c459d8b7a 0x15442708daa93eb) (w 0xff2270c853112a 0x1a7c1a686ad038e 0x12ac02f8c2f1186 0x18845ed80410042))) (q (q (w 0x14c52386291512 0x2a3c6d6469f85f6 0x188c60484ff0946 0x19d430485c10b8a) (w 0xce466f869f128e 0x1cec38b86fb0f46 0x16843c587871436 0x18bc17d84e10446)) (q (w 0x20da270c5db0c5a 0x19b427082c7858e 0x138665e866b0b92 0x13842ed81d1191d) (w 0x270c6d383a50cd6 0x18bc6e684ab066a 0x1832270c2fb0b92 0x230c4998d79069a)))) (q (q (q (w 0x1c3cd45c185f6 0x3242eb82cd0ada 0xe141c18dc30c52 0x1cc439b87250dca) (w 0x201448d83bf07ee 0x88c1108211119e 0x138419b83350016 0x18bc2e08dcd0956)) (q (w 0xbec2e485b30c56 0xb360078d16800f 0x13fc0aa857b0ab2 0x27ec4b185c5152a) (w 0x36d444744e189ea 0xe944448893083a 0x16845cd85db0cd6 0x28bc19a8713132a))) (q (q (w 0x18b431784e10446 0x13fc09a83ec89c3 0x27ec30985c50cf2 0x15242ac832e826b) (w 0x16c14a88508b83 0x24c41df82570772 0x170446689411126 0x176c2f486690cd6)) (q (w 0x1c944ca85a11736 0x94022870d0e26 0x183419a8b530812 0x2c09a8223145e) (w 0x18bc17d800709c2 0x2c3c2e483310c5a 0x176c48c40078e22 0x265417b85a110b6))))))) (q (q (q (q (q (q (w 0x18bc19a8713161a 0x133c0a541358c5a 0xe9465e83328297 0x4d643a81351b4e) (w 0x216c19a82f71619 0xcba14ac62f1b4e 0x12642ba44e1997a 0x57c0c081f90d1e)) (q (w 0xcd46a380c902ca 0x1df41c28383066e 0x1ce4392897f1436 0x7445f087310e66) (w 0xa5427083b9106e 0x12ac09a800b077e 0xcc4316862b0c5e 0x21d442f87d510ca))) (q (q (w 0x15640aa857a826b 0x19d42e2833309fe 0x1c434813510e6 0x1c440a585c909ea) (w 0xd343264007961e 0x321c5ed83f7185e 0x1a5c372873504f6 0x2614020805b038e)) (q (w 0xcd45a98b1d0e26 0x1dba09ac2fb0c5e 0x55600780170032 0x5bc1c5803d17ad) (w 0x2c6405d81990912 0xa74185809103c6 0xf4c03f8ad3157a 0x279419440bb8746)))) (q (q (q (w 0x14a44d6418183a2 0x145c2678d5119f6 0x32436042958c56 0x1c944d4838513ea) (w 0xefc5be87310e66 0x2ec0aa43298016 0x37c46782fb052a 0x201448d8d3b066e)) (q (w 0x1c4458785c91286 0x1ed419b83290c5e 0x177c0c085db1a76 0x201448d8ae10bda) (w 0x369c467896d1286 0x83411182210422 0x18ac31784ab026a 0xbec2d984f500a6))) (q (q (w 0x1c58785c91b96 0x2ee53585bd0b3a 0x69c1a682cf0c99 0x1b9458e8bdb07ee) (w 0xcd44c287350e26 0x16c34b827b0c5e 0xcd45a987130082 0x29ac58784f50c5e)) (q (w 0x16742de8dcb05f6 0x25445a18852826b 0x14a42bd8a6703ca 0x1ccc06f89a90cc2) (w 0x25b44f48b7d09b2 0x4d41118963119e 0x18bc17d85c90176 0x16cc58787110c56))))) (q (q (q (q (w 0x29ac2de859d000e 0x1074583886e8177 0xcdc2cf80df0832 0x1f243e287170f0e) (w 0x172443a87bd181a 0x18bc05d887910d2 0x16740038b0f0c5a 0x31e2003ca6b0b7a)) (q (w 0x28bc20e88fb186e 0x52c2e489010446 0x33dc67240bb91ea 0x24142e48901026b) (w 0x2c3c43188bd0176 0x167453585bd000e 0x20aa003ca6b194a 0xfda05dc81b0c96))) (q (q (w 0x1e9a0a5c3c505da 0x17340034295802e 0x206c32488308653 0x1c1948379069b) (w 0x1892003c5bd00a6 0xddc41a43299772 0x2ea1e9c0530717 0x2ee02983d3139a)) (q (w 0x19ac2ed89991379 0x273c2e286770802 0xd9440d8b4f0c5a 0x14c4178375102a) (w 0x12646e988288933 0x20bc1e985cb104a 0x17241ba8b4f0176 0x4d441940bb80a6)))) (q (q (q (w 0xd9440a881b0176 0x14c2e4882f06ea 0x27341c540bb86ee 0xddc02980bb069a) (w 0x115c2214007800e 0x1e2432f40538afe 0x17c403882ac8177 0xd365c78622826b)) (q (w 0x15ea1c5c04508d9 0x159447c43d3938e 0x6414a446d8aa2 0x4645eb4295801e) (w 0x304c3684499820e 0x16761778b6e89b3 0x43407f81090f01 0x128625083348b7b))) (q (q (w 0x73434645c198de 0x31c63745df8382 0x183611f87808be3 0xa5a316c0c70d81) (w 0xe1c2c383c11846 0x18be39287ab070a 0x1b72326c2ef07fd 0x76c0cc40ab8156)) (q (w 0x1b462a88dac8d3f 0x6a373c4150dcd 0x226a388c10901fe 0xbe434647399582) (w 0x1e2611189928efb 0x30ea23bc47719b9 0xc5c5b949478b0a 0x5b434f45c18b82)))))) (q (q (q (q (q (w 0x26661ce88988d3f 0x21f24d6c54d186d 0x18c46c349c7874a 0x29436e49e58c6a) (w 0x27ee2b18d9e93eb 0x23ba517c2290679 0xd8c44d4a4794be 0x29ae4da88ef00ce)) (q (w 0x1aba1f0c43107c1 0x35bc1ca48df91be 0x92c11d87569513 0x225420e8888951f) (w 0x2c3621185a2960f 0x1b72587c5fd1231 0x11ec2d34b138166 0xde01b84329633))) (q (q (w 0xd3a219c2fb1295 0xad24a5c043008a 0x3e44c842b5838e 0x2c8e2a68dbc963b) (w 0xd4a5a9c2450689 0xc3c3218b6f963e 0x2c361128b0c96e7 0x2e3e07c83ef07f1)) (q (w 0x21f25b0c25f16c1 0x5e25e8c3b70772 0x130409841798372 0x5e41c941b9897a) (w 0x35740074179871a 0x19426584cd082a 0x12f65408ab280cb 0x13063e982150669)))) (q (q (q (w 0x2e425f9c3011acd 0x8a42f582f7027a 0x304e07d8c70827b 0x2472098cb5f0261) (w 0x128248ec5eb0956 0x1286357868d170a 0x24525afcc5f1915 0x70425049158996)) (q (w 0xfe40a580b1170b 0x17043be40b187ee 0x1df639d871707fe 0x1594337c6010cdd) (w 0x289e5138ae6985f 0x27aa62fc3bf1af1 0x1cec55f4c71876e 0x320c1178cfa98f3))) (q (q (w 0x2c6623a8b18845f 0x323e2b285510529 0x2f92672c7410849 0x25fc6b983370a5e) (w 0x33de092868e97cb 0x23e2680c5fb0ce1 0x103c5e74d058c02 0x345e00f8cae979f)) (q (w 0x19c08181130ead 0x101a68cc83710b6 0x101e42181030226 0x247e48485cb123d) (w 0xaa22b2c5651a01 0x134c00b4d01851a 0x36dc69e80dd00fe 0x33dc3ac40dd82de))))) (q (q (q (q (w 0x33de0e986ae89a7 0x216c12282370ead 0x8d4120872e9a77 0x266211acd3b047a) (w 0x90c547423d8742 0x90e29786608483 0x7624ccc53d0ea1 0xbdc5a841d98166)) (q (w 0x342e68584e2951f 0x2f964d48cd917c9 0x20f46188c391601 0x152c2ad80169863) (w 0x66c03d8a449873 0x34ee0b78c391a7a 0x34ea6a8c29d0615 0x17413f4d3b8022))) (q (q (w 0x26446df8ae69abb 0x5bc61c819a9acf 0x35be4be819c9ad7 0x167a5b1cb631921) (w 0x2c026b8c409081e 0x8d26c3c85b1a32 0xc7c68c8d871a76 0x2df4503876a9a33)) (q (w 0x300e0e28c029a77 0x5a6d5c3890331 0x1e9461c8d3d00fe 0x19c61882450686) (w 0x2c0269ec83d10fe 0x7a45224daf848a 0xd0c0b9854b0336 0xc7c0338c311a7a)))) (q (q (q (w 0x5ce43f87e30766 0x231a618c55d14bd 0x15643374d3d8c02 0x36d66ac866c9b63) (w 0x2e126dbc2a50c09 0xfdc1fc82ff05da 0x2e4a5c2c73b0e2e 0x71467b4dbd8622)) (q (w 0x36fe1b8881899ef 0x17cc32e4dc586f2 0x10405545f38a7a 0x74c17f83fc8157) (w 0x372662b83528cbb 0xffa6e5c5db0c41 0xc5c19b4dcd839a 0x138a6e8c0e91b9f))) (q (q (w 0xe844e34dd38a52 0x375631b84e2938f 0x343a01bc48d006d 0x1554591448d8642) (w 0x28960038a249a1f 0x30ba3d9c0070f65 0x1c6514c2f8772 0x9d600382749947)) (q (w 0x1d8a6a4c0071a91 0x123c16347638c96 0x35ae1d18d6a858f 0x353a404c0071011) (w 0x103c6144d4f80ce 0x30a60518d16881f 0x73a589c4951625 0x252c54541cf800e))))))))) (q (q (q (q (q (q (q (q (w 0x2d863248b609517 0xd62614c0411851 0x5cc41e43598446 0xe9c1d2883882e7) (w 0x375e14f81789a2f 0x342e21085e91a15 0x23326ecc63506a5 0x645eb417382e6)) (q (w 0x87c5b14ddd801e 0x377e104859696c7 0x7244ee8c0b07fd 0x11c02285be9817) (w 0x378e1de8b829bc3 0x379608c81070f4d 0x169c140844d0c51 0x1cdc50d86f50dca))) (q (q (w 0x17ac10f87330e6a 0x3766dc80dc9bcf 0x18a429484a30aed 0x4543d34de98cca) (w 0x281c2e04deb820a 0x26f43fd8b389bdb 0x25dc5038ae69bdf 0x2a8451c83329be3)) (q (w 0xec2084df3922a 0x43e08784f29beb 0x43a6fbc2f91b99 0x19c5c3410f8862) (w 0x14542868958970f 0x37ee26682349bf3 0x13ac01c81050821 0x37fe2ab89ed1bfb)))) (q (q (q (w 0x2682690c0391a41 0x28f41fc4e0185de 0x6a51ec1c901d6 0x335a701c105022a) (w 0x1c3266bc2ff095a 0x4540d04e05881a 0x37f66fe84ec9c0f 0x2d72704c0eb1011)) (q (w 0x31be6788c6f01c6 0x24ba2c5c58b0b71 0x37e44988df90a16 0x464083801a9bf3) (w 0x38361cf89c49c17 0x2302707c21f1c01 0x35ba460c07b1b56 0x17943ac4d6f80fe))) (q (q (w 0x36ae29585e58bf2 0x149a706c31f1c19 0x14062808e1193be 0x384e17b82291af5) (w 0x2b361778acd1221 0x1e2270ac50d109d 0x2b325e3c223178e 0xe7441c4acd80ba)) (q (w 0x7244fc4e17873e 0x386e503864c9c33 0x36a270ec2230679 0x36a601c84eb084e) (w 0x19b270fc5930931 0x3bc4524e219a1e 0x2b9c0a581c501c6 0x1c6c4bf83f91012))))) (q (q (q (q (w 0x1ecc38c87310cba 0x22961148df08cbb 0x2992181c21f0605 0xd441a9826304c2) (w 0x23941cf884e9be3 0x4400487a691cb 0x389607c833c9c47 0xcf2260c4c10d09)) (q (w 0x1304713c0fb044e 0xc4c64f89b49c53 0x90e3288242993f 0x361a35bc53d0d6d) (w 0x20dc5aa8d87846a 0x332413c4e2b9c2e 0x247c4c44e2d8696 0x247e1aa825704be))) (q (q (w 0x210c4428a7f117d 0xf3c39487510fda 0x18ac32786b7123e 0x51426e86611502) (w 0x1c644d482430a26 0x38ac60b87310e66 0xef404180a106e2 0x20e07880e506fa)) (q (w 0x203a078c6791831 0x179c607491f8cf2 0x193c35b8c11159e 0xc7c12186610cca) (w 0x31e43e44a7f9c2e 0x38ac04184dd14fe 0x20e1de80df06e2 0x14440b9c36102e5)))) (q (q (q (w 0x20c53fc3c709bb 0x90c35b8cda8107 0x1bd471681509833 0x15c17c87350d96) (w 0x57453c4c79982e 0x336435b80f09c5b 0xffc39989a90486 0x385c18f8c7905f6)) (q (w 0xef41b88e2b0106 0x1bd4612815081e3 0x15c17c87350d96 0xef41b88e2b182e) (w 0x309c0338406984b 0x336435b8c1113e2 0xffc39989a90486 0x20c0788c2505f6))) (q (q (w 0xef448f83711c56 0x20e53f851102e6 0x20e04183c509b9 0x3044607839d159d) (w 0xc7c17f86b70bce 0x15043328243078e 0x3c604189c90c9e 0x34c08e82350065)) (q (w 0x2222019c39d14f2 0x5ce42d811d8ba6 0x199407885db0065 0x5f41de84d7027e) (w 0x144c0b982e50a82 0x38b40c140338106 0x5cc01987c90d36 0x144c2a080ed077a)))))) (q (q (q (q (q (w 0xdf448f8ae50106 0x2672019c3c7077a 0x1b540c1815d14f2 0x9403040f18a82) (w 0xf3c04281ad02a2 0x1a2c3a9872b0d46 0x1b5c3b384e30812 0x29e435b815d0306)) (q (w 0x3b41be83bd02e6 0x193c17d85410486 0x1b2428989c90c66 0x3c439983ff0066) (w 0x1861de808301da 0x6140d580a71539 0x1843e4869b0306 0x3c439983ff0066))) (q (q (w 0x150407683bd123e 0x3c2019c37d0106 0xb141ff406181da 0x20c03087330066) (w 0x18617b8033877a 0x1692041c37110e5 0x17e433240a78456 0x8ae1b088d481e3)) (q (w 0x2160438085079d 0xb9629e85f918a1 0x18a2203c39f16cd 0xf141e38caf0152) (w 0xa448f87370dca 0xe3414682ab0552 0x1c1418f83bd080e 0x244a26ec3ff0e66)))) (q (q (q (w 0x16963f6886501fa 0x1aac396808500e5 0x137411585a50eb2 0xaa4014837d027e) (w 0x101c1c6828d0556 0x1ccc382831f077a 0x19e4493408587fe 0x6b404383ce89bb)) (q (w 0x279c07286b5043a 0x1d644c486ab0e5a 0xa4042820f09ba 0x57414682ab0552) (w 0x247c203838f071a 0x1cc418f837d077a 0xffc39987050e6a 0x197c31a86330a0e))) (q (q (w 0x90c46e82e50bde 0x1841ff87331352 0x17bc62840858066 0x2142a0803300c2) (w 0x18616986208067 0x21604382d318f5 0x1a1415580290551 0x1efc3e489e70e16)) (q (w 0x23744cc866481cb 0x2b7a072c0e50486 0xaac657853d08e6 0x42f787c90e16) (w 0x237435b8750841f 0xa34072820f0486 0x13741c7838d02ba 0x247c2f7831f080e))))) (q (q (q (q (w 0x71448f8c0319ee 0xef41e281c903a6 0x212072c03307e6 0x1cc353875f0a26) (w 0xaa4312802908e6 0x1f1c38586e50556 0xb2c16985ef0f92 0xaa40148072810b)) (q (w 0x1e8403040298556 0x1d3c35280290e0a 0x21412188dd0d6e 0x247c26e8a9d0596) (w 0x3941de85ef06fa 0x7540e981c50392 0x1912042c03307e6 0xe3426a8a9f0412))) (q (q (w 0x3966b28b550cee 0x1d6c2ad807f1711 0x2a0c6b28b551a8a 0x19e44b4889b10b2) (w 0x2141de8e17063e 0xcc0de81c903aa 0x21629e80f08067 0x3c648987fd13e1)) (q (w 0x8261c682dd0cf9 0xca107c11316a5 0x14444b4403397de 0xefc4f4822a843b) (w 0x3052019c0330016 0x1adc172c9f119b6 0x24fc07843cf99b2 0x194432782e481e3)))) (q (q (q (w 0x101e28888cc85cb 0x336a26ac2431311 0x1f141e744dd8f8a 0xf3e3e282430e6a) (w 0xf141e38dbd130a 0x249c4a4880f11aa 0x17e64f480331172 0xda443d8c2115f9)) (q (w 0x203c28989390bf2 0xcc45c89271292 0x14d40c1403393d2 0x215c2ad89668bf3) (w 0x18ce10f827a8c4b 0x19f63f780171bb9 0x19f216ec2dd0c2d 0x172c45346b5997a))) (q (q (w 0x1cb61df88d28e57 0x1d7e47383bf1199 0x1d9e386871911d5 0x174c6e38c47125d) (w 0x23ae09f851306f6 0x86c48fc36910e5 0x267630086689333 0xe844c649c98ab2)) (q (w 0x25bc6c88ac4931b 0x9c42e88973173e 0x1c4c4ca837b0b9a 0x263445c83111726) (w 0xfc40198975027e 0x27a446a83bf11de 0xd844c6c9e9043a 0x28c1678c7293cf))))))) (q (q (q (q (q (q (w 0x2ffc66f8ac11a16 0x1a5c4ca818515fe 0x1c5438986d9136e 0x172c4b789731c3a) (w 0x72428989390b9e 0x25244078529132e 0xda443d82fb01e6 0x25d44c689e71172)) (q (w 0x25ca53fc9e90066 0x25bc5a3815b0b96 0x135c1d285fd11de 0x27a443d803312ea) (w 0x2b044b94a9f8bb6 0x26542e785cb12de 0x1dac37b87131272 0x19a454f889b0436))) (q (q (w 0xda443d8a7f0cda 0x25d44c689e71172 0xce28889e90066 0x306237bc1291701) (w 0x26361fc83f7038a 0x1efc1fb8bd51831 0x197a4f3c0330e62 0x17145d249b19362)) (q (w 0xf9c1f28675009e 0x21c253fc679188e 0x2ac442f4a9f86e2 0x2dcc6644ac586e2) (w 0x15dc38c8c43032a 0x115c4f388750afe 0x217c3ea886b0b9e 0x194c43b8b3f0886)))) (q (q (q (w 0x311c0058ca906e2 0x2a7c04185a514fe 0x5ca041c13f0066 0xe7c1d9800b158a) (w 0x20e28885130106 0x26a40b9cc9315b9 0xfdc39887330e32 0x20a0cac2f70bde)) (q (w 0x20da041c3610a0e 0x25f2041c08306e2 0x40c6b58b5507ca 0x1ffc033820f0efe) (w 0x1724221420f863e 0x15b41e845a58b9e 0x128c559879b0582 0xc6423181bd12fa))) (q (q (w 0x233c48d857b0aee 0x198456b8bdb0a52 0x1b9466c86b70486 0x1ccc39b87191352) (w 0xcc17d83f70e62 0x311c2d28653009e 0x31845d442c1827e 0xb04005479b9566)) (q (w 0xb06041813f14fe 0x18d41a886f706a5 0x28432f8d750052 0x3944488a750bde) (w 0x2c472831f041e 0x1d3c35287ff0ffa 0xa6489893f19b2 0x2acc4ad85c912b9))))) (q (q (q (q (w 0xa4329831915ae 0x1c144d486b70486 0xfdc39887330e32 0x135c16088cb05f6) (w 0x2622014c0830066 0x90c011831d0636 0x1bd45598cd90d6e 0x1ccc39a87191352)) (q (w 0x25941fb825f0e62 0x245c4a088010d0e 0x172c49840e584e2 0xcc28880e50a26) (w 0xa60418029080e 0x2c072c5e71559 0x169453f885305f6 0x2142107c83d188e))) (q (q (w 0x83c42742c18a22 0xa6041813f0052 0x1c64041c73116f9 0xd842838028841f) (w 0x4fc53f8bac8053 0x1e6c6978970880f 0x311c21c85a512da 0x2eb443c88d3027e)) (q (w 0xdc420388ed0632 0xd8401488d30066 0x101e2f58b628053 0x1a964538505115d) (w 0x1bde399897f1b7a 0x24fc489814b079d 0x1d8c0218129130a 0x1bdc3528ca31b7a)))) (q (q (q (w 0x4fc6238bbb0066 0x174c1bd43cf8886 0xfc409f83cf0d4b 0x3f607e837a879f) (w 0xfc409f85cd06f5 0x2caa1e7c029079e 0xda46ce46f783d2 0x167a3cdc03307ee)) (q (w 0x179c2c2866509b6 0x144c45385cf1166 0x1e6c3998a1b1352 0x22d4289872a8f37) (w 0x2df4438472b8f36 0x14e02985d48f37 0x1e6a3fecb7d10d1 0xfe40de80530a0e))) (q (q (w 0x1e6e1e783690066 0x1ccc4bf8bc31a61 0xf3c395879b11cb 0x144c3fe479b8052) (w 0x23942e583690066 0xf3c014872b0f36 0x22c469983ca8e57 0x194c64f43cb8066)) (q (w 0xcc5be891e8f37 0x88448f47fd8a22 0x26a43b586b717ca 0x20043fe873312fe) (w 0x144407989171282 0xa41e7872b0796 0x1d8c07e895e8797 0xcc1f8813f11a6)))))) (q (q (q (q (q (w 0x34ea1e7c8b7101a 0x1d1470e472b8446 0x173c029896d037a 0x141c49b895f0b96) (w 0xda443c82fb0a26 0x22dc0798033079e 0xa601483cb18ca 0x16944238c471c29)) (q (w 0x36d2029c13f0b9e 0x211a1e5cbd9197a 0x101c62c83cf9242 0xdc441b805310a6) (w 0xd8452a83cb107a 0x2fb439b40538052 0xccc17d8dad0fce 0x32f42a885db06e2))) (q (q (w 0xa41db8a530cd6 0x101e0da83ec8797 0x14c16080530795 0x262c243849c80a7) (w 0x2ba40de86790afa 0x4fc07e86a5115e 0x227c44e87df07e2 0x19a452b8bd105ee)) (q (w 0xa441d8c310aba 0x25f41a643cb80a6 0x19e433a83e90c12 0x1f7c39b86e50aba) (w 0xbdc2ae86690bb6 0xcc1fb8a5717a2 0xf2c52b8bd105ee 0xd36029883b0052)))) (q (q (q (w 0x22c21e5c4cf0a01 0x14e029834d0a22 0xd3618883131175 0x6d433a82e107d9) (w 0x2b0a280c6790af6 0x30c4280457d8452 0x1d161f8855d0a03 0xcc41f884f511d5)) (q (w 0x311a27ac7451a36 0x1d8c42780fd009e 0xfc409f84f5107a 0x14c19880290066) (w 0x15ec02786f689eb 0x1bde2ae85d50cf2 0x173c4388da70501 0x144c0a7892f06d2))) (q (q (w 0xcc1f88d2507ea 0x261439a87130d2e 0x1bdc28380531786 0x295c61883b90016) (w 0x15da37bc4f50052 0x13c3a2cb2b0182 0x1d8e2ea86790af6 0xfa43fec5cb0c2d)) (q (w 0x141433c88470cea 0x35621f4c763109e 0xa437b83e90ab2 0xa0443943e989ea) (w 0xbdc1fa814f06d2 0x2fd438986971332 0xcc5e189850e6a 0x30bc368866c829f))))) (q (q (q (q (w 0x53c368c8930772 0x2f0c4c2873517ea 0xa40198b210016 0xb041f484f500a6) (w 0x269c3f2402987d2 0xd8463340538e32 0x1ccc4bf8e1d114e 0x24bc49982fb07ea)) (q (w 0x32942e585c91952 0xcc09f85130a0e 0xa601480ed0392 0x2b5a0a7c5e718a1) (w 0x1c644d483530c6a 0x2632160c7310e66 0x1e2c3c3873b0f8a 0x26ac33243e98066))) (q (q (w 0x182425b800a89eb 0x1bde2d98616896f 0x4942108cd909a9 0x2f8c2cf8b0d1352) (w 0x179c1f487330582 0x2524407803316fa 0x363a1f4c029124e 0x25d41da866d1b62)) (q (w 0x161462c889b07d2 0x172c4b789731622 0x235428989390b9e 0xa41b8887b0052) (w 0x144c5cf43e986c2 0xfc409f837b04e2 0x13561f483690052 0x25ba2d4c0290b51)))) (q (q (q (w 0x21ec2d485cf0e56 0xcc1f488b909aa 0xa6014821d0052 0xce031823f0079) (w 0x18e41b8d1910b5 0x87650d89a91571 0x35ba1f4cbb916c1 0x30e45aa801707ca)) (q (w 0x319c65244d582de 0x8261f282088b53 0x2de0cf80b70335 0x2d541c983e50545) (w 0x81469442a382de 0x25f418288c08727 0x268c3d9472b813e 0x18a245dc3f90ec7))) (q (q (w 0x854328898908e2 0x336432f80e301de 0x26a4372899115ce 0x3144399873712fe) (w 0x22b469185ef07fe 0x1fe4487888f12aa 0x11c601483f11276 0xbdc5478d410c41)) (q (w 0x23966cc895a9183 0x23ae09589e91175 0x22ba48fc87d1122 0x248645b8195832a) (w 0xef4490809511c9 0x1b9446086090cee 0x269439887370e32 0x273c48f82f707fe)))))))) (q (q (q (q (q (q (w 0x1a942e685d11b8e 0x11c623883f1027e 0x1ccc46889b3119d 0xbdc1ff85cd0ba2) (w 0xdc4238887f113a 0x26a4555887488e3 0x1ccc10682411436 0x236c1ff8e0d099a)) (q (w 0x216c2f782f706f6 0x11c4437887910e6 0x11c601483f1027e 0x21c2472cab11125) (w 0xfe453387310d3a 0x45c1df83190aae 0xdc4437885f10e6 0x1a76238800b0052))) (q (q (w 0x223c4648ab112a9 0x22944ad491f8052 0x1c6456e88af1122 0xefc18c83f90e62) (w 0x233c1148c42914b 0x321443f889d11a2 0x371c4e788a511a6 0xdec48f85cd0ba2)) (q (w 0x4fc238800b0d3a 0x2544b6447187e2 0x229645b869d92e2 0x1a762e685d10d39) (w 0x13041fb82e71805 0x1d8c4bb491f8e62 0x2b9c1138cea8ec7 0x3bc4bf891e9243)))) (q (q (q (w 0x202438d871901c6 0x31aa48fc12b1b32 0x247c4a689659b8e 0x24ec3fc890f115a) (w 0x27a46768029027e 0x854490491f837a 0x7e414c497d95ce 0xb9423e82ab055a)) (q (w 0x23742f786650cbe 0x261438487350f8a 0x1abc37f897d0e26 0x74c0e283c507e6) (w 0xb964008941122e 0x1d8c4bb814107dd 0xdf448f88b105ca 0x33b444942e586e2))) (q (q (w 0xa40de82e5111e 0x2b8411489e485cb 0x16042e884a3119e 0x22742ab85ef05ee) (w 0xb94464887f119a 0xb960148371037a 0x2264469869d116d 0x2292172c37105ca)) (q (w 0x2ac42e683710ba2 0x36645488ad687df 0xfbc676888e87e7 0x23944b343ef8052) (w 0xbdc62543ef87de 0x21fc46685570bde 0xfbc46488d3190a 0x6f401482e50016))))) (q (q (q (q (w 0x21bc676887285cb 0xa423881bd05ca 0x13e4506844285cb 0x31421f7c4c91bfa) (w 0x19442f289890a6e 0x38c342868f04e6 0x264446e8215044e 0x1ccc4bf89a915ce)) (q (w 0x2712238c1d50fce 0xc7c437838d0726 0xefc0058371073e 0xdc44374393877a) (w 0x90411d82a28d3b 0x8ee706831f073e 0x18d45338add10e1 0x17d4332865f0a52))) (q (q (w 0x45c1b8823b10ea 0x90632984e88477 0x26a434e823b0016 0xfe439887330e32) (w 0x8ee014839303aa 0x8ee11d837110f1 0x8ee11d837110b5 0x2482151ccd507dd)) (q (w 0x4a410a82f505ce 0x22b43d98ae708e2 0x25fc014893b121e 0x1cc438c894b0e66) (w 0x2dba173c1d507f2 0x14a454086610c56 0x1c6426484fd0546 0xfe439989a90e62)))) (q (q (q (w 0xbdc23842f583aa 0x6546cc893f1226 0xfe439887191296 0x174442e419583aa) (w 0x2c18c86531536 0x25fc0ca84c905ea 0x7541fc87331352 0x7d4053868e832b)) (q (w 0x37f43ac81250832 0x14ac16086311916 0x35d432f85290a6e 0x228c45985f50cca) (w 0x1c644a58a1b1152 0x1ccc4d488dd0e62 0x1eca053c4c909fa 0x1c6426480a7163e))) (q (q (w 0x17d40b940a78e62 0x256a092c8b3115e 0x4941888d991382 0x26a41738195014e) (w 0x1cc4399871912fe 0x29e0ea89e907f2 0x2b9c4c28735112d 0x17444b681258452)) (q (w 0x65609588ba82e7 0x29c43c8173116d 0x2232053c2e50476 0x13f415185610a9e) (w 0x1d9436141738992 0x7dc33f42e78fce 0x5cc285889083ef 0x29c1728029111e)))))) (q (q (q (q (q (w 0x1e120b9c3bf0016 0x1c5c4c88ae701de 0xf143b282e70f92 0x14dc4c442e7878e) (w 0x3bc07182190ca2 0x2b9c2f08ad70cca 0x1ccc4bf89a91322 0x5cc44a85e705ce)) (q (w 0x21f444588850fb2 0x29c44c82e50476 0x4ac4ed889082e7 0x21f40b988bb0242) (w 0xa411d80a7111e 0x217a053c2e503aa 0xa8c642417386e2 0xbdc6288aa30a52))) (q (q (w 0x23243f181d50bde 0x130211dc8d30052 0x1d4c151c33701c6 0x8ec28588ca85cf) (w 0x18d44e0423b90fe 0xbdc3998aa312fe 0x8ec46785f5112e 0xb9a11dc8d310fe)) (q (w 0x197c33286350a6e 0x8ec44e42e791ba 0x29e17280a702e6 0x1a720b9c22915cd) (w 0x253a11dca530ac6 0x5f41f889d30a02 0x4944a842e58052 0x21bc45682e50ba2)))) (q (q (q (w 0x49601480a70476 0x19a4172c5ab09d5 0xbd66d0832f0996 0x229c1c9c50d115d) (w 0x4fc352819307df 0x13242e98c5c8327 0x22bc17b8ae888e3 0x64c45881d508e2)) (q (w 0x298417a83f110ba 0x64e014823b0ac6 0x256c04a85cd12b9 0x1a94286893289d3) (w 0x366438d897f02e6 0x11c41f8813f09d2 0x366227ec3bf0ac6 0x13f41bd45018e32))) (q (q (w 0x298400582f50326 0xfc409f81250ac6 0x49601480a70476 0x265456085cd11a1) (w 0x233c11489930e26 0x2274530800b0ba2 0x8ec09288c910be 0x652092c029014e)) (q (w 0x1064557419383aa 0x2fd444941959542 0x37c50d8731032a 0x36646a4871b0e32) (w 0x225423888910256 0x2c2ed83bf0ba2 0x21f42b18a610cd2 0x494447887f10b6))))) (q (q (q (q (w 0x29e01480a70476 0x26a419b80ef05cd 0x1ccc31a865112fe 0x17bc17b88971546) (w 0xa8e3e982a2824b 0x9ce3a9865104e5 0xfdc15482cb1805 0x1f2439d870b07fe)) (q (w 0x8a42fa8d0719e2 0x15842a78dac85cf 0xb9e56482e685eb 0x326a238c369014d) (w 0x182425189e10c62 0xef40de86770b02 0x13f617b83f707fe 0x1cdc4d486e51bd1))) (q (q (w 0x10ec27e862b8e66 0x110c00385d510e2 0x1724434885d10ee 0x21bc2e7855706c2) (w 0x2f3227ec2f70052 0x21ac27e8873024a 0x4962f787d510ca 0x219443582f705cd)) (q (w 0x49443a85f50faa 0x21746d3836110ba 0x11c443c812506c2 0xda442d4125814e) (w 0x2b02092c125014e 0xb920acc22902b2 0x21bc6d083330996 0x1052172c6690052)))) (q (q (w 0x45431f864304da 0x172c0ca89d1020a 0xaa443b8873051a 0x1cd417b8ac1112e) (w 0x1c4c4c28709132a 0x21d41268da7066a 0xc4c33485db05ca 0x1f5c42d885d0ac6)) (w 0x8ec005836910de 0xa405381251642 0x14f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,974901),(5,1523770),(7,14631403653),(11,14631403667),(12,14631403683),(13,1008895386771816544),(17,1333091880732508165),(20,5704785945),(25,59243748495756043683463301),(27,125357748953229),(28,120960574963845),(41,15237506057472110420009),(47,9740205143287027277828),(48,1657384040728494127),(49,557129844091840538737673306140),(50,7859263337737592479878),(51,102815948365981),(53,66498742336053757865033852),(58,1441292072853569568),(64,544755279439118144216222564484),(65,226503757905961),(66,1711436583582408749),(71,14942214005766452543494),(73,463926290513543213),(74,463926290647785517),(77,105564995911839),(78,846779546229547167),(79,95668115996806),(83,9408614183043804233753),(85,237708063293524588113074257929),(88,435612606985355461058847905850421395300358),(90,128451320029296518781566984),(91,8117414155484147122321),(93,4612235516962333802532),(95,139103053308061),(98,8412670144302153113621),(103,124824616366432827151122451),(108,77076917049169904617586839),(110,304928395351236802528041623586290516787347),(114,4612140917727840100400),(120,529870376669163829950157144080),(126,77076953965175501088817286),(128,120960574496915),(135,1031445275242340485),(142,94569341976620),(143,139651399295001),(152,1744480358463926014094042604896262),(153,14429659283),(154,11068393247788337758237),(155,819742003801809042),(156,963857191877664914),(157,963870386419859607),(158,30528955996465791177760813),(164,3984960646211776692265),(165,175926222970927),(167,4612140932571649671200),(170,125358956970084),(172,463926290916220973),(173,3984960646212179370025),(185,1387164214258737197),(186,66801232054392092378579076),(188,65893393987040003075834002),(192,4612222000113721409565),(199,11437512780695071825939),(201,29319661151891647279570969),(219,1400688211777126492),(220,10256772556582583205911),(223,85837127659277656353087508),(225,10920801280799883427865),(231,15975173135896802664489),(236,87046201151925166585118744),(251,2028404381750012643538557139468292),(256,124825206662251983023669283),(257,90673421260580225223573545),(259,26296534919090384597655577),(260,1148521271623303343),(263,170978420703273),(270,15385147566807594008612),(277,17047134262),(279,435579043897361967706576557386363226660870),(280,11419197076555677939049360733958707010131013451780),(281,10920927384338228887560),(282,815242252061605928),(284,11437949708475619008550),(286,851283146057941036),(288,208915598368813),(289,208915598630997),(294,1026919682631073957),(295,1026915284316102803),(296,71334482607099957166186636),(297,3383639),(306,10846928735012546469922),(307,10847144912193109418018),(308,517249969381954759364457372192820938555398),(311,1035927981732987047),(313,980563363679048020811141709890),(314,25691703047370651400871958),(321,11437445230550092947478),(330,119860458881048),(337,983017480915911197966957854724),(345,71636086715060426458071173),(346,123616244075262640916799494),(349,11806353092075116109849),(352,97020909241572704186195990),(353,13208400238163494576175),(355,9335119975916029411356),(358,14631403606),(362,9335047913376606036052),(364,1076457628526428294),(366,16040902827),(367,1031427131153162388),(370,76473007690295335635451929),(376,10920675176161690656776),(378,1008927826861334624),(385,89464311135661043279568937),(387,1582206226354241226135316910358532),(388,105564995944616),(390,4612172462716038299684),(404,1657464857853296688),(407,981896881436541108),(409,119860459012136),(422,102266795630643),(423,1396149973036613654),(427,11806353092076055748637),(428,37782916814576383626223657),(433,1387137825308483604),(435,963884682957062280),(447,13208400238163696074790),(453,252563344060155608334577418256),(457,963869281203159065),(458,8412674679794329354372),(484,119686534117683002794442758),(485,8117553798961385881752),(487,85768752660508),(488,4058644019924580040736),(489,1013430874115612806),(490,170161455769596328516097280782108167839750),(495,846779546565206189),(496,8449568168491303059590),(500,13209017231312645709865),(501,17114259615),(503,963880283500085273),(505,309521885785477465060072136729),(515,7084410014100092207265),(518,1860053724232704050),(519,250093812170447533423001124868),(520,887298196832829572),(521,109412279795844),(522,950348591616016516),(523,1022406185653944452),(530,11953868503918762827780),(534,125908712857797),(537,1441187618846335017),(538,14647039066893768007684),(539,1026937276964839556),(542,179226167279687),(544,14362935495),(545,15436677319),(546,3800322047248498597929),(549,1582191373794258791636246970105860),(561,14942340130748496445506),(562,923326993851793540),(564,986377388634980484),(565,89070240825423),(566,1139532214645792832),(571,269896318663066720822047588356),(576,128452353245149422426816524),(582,959366238043398301),(588,7859128224800230776966),(590,114912656949392),(591,900808995714924616),(592,51177326554227825285614408649511403526),(599,262472608100405034160608231430),(600,12396644407632368042000),(601,123709823754441),(603,140200014372922),(604,123159329734800),(606,940928126220059082455077281833),(607,106114415247404),(608,983017480915911197966488092676),(617,144294678971646624732147990875790345551876),(618,5172571587842248366267507108110470),(620,3501383072076922303766703468608220092350824471),(622,69787005302761323715306171338552754182),(624,9335034389382376636596),(628,68916667685653030363373613),(634,176480005750876),(640,15237402452140222750745),(641,117661972889697),(656,128150638308093626264731674),(690,1139536613564973213),(691,9298226489421435977940),(694,1648378493627318318),(697,3456776132010745004018079223040450416768843780),(700,202864257908784),(702,107598382897332214319980589),(709,13208400242012389695558),(711,14647192232167689969698),(715,126459139874978),(717,208915598630941),(718,2398315445104255696916),(722,1876167),(724,140202162438296),(731,27404360062709763976092039114932252269254893764612),(734,729669461565677652),(736,119997251088368065889673222),(739,9924807708507631837218),(746,140202162569399),(751,119686534126683053747314694),(752,208915598762085),(754,123315045777652445849600045),(760,982944340424155119391730737158),(761,14020088513049668526157),(764,85837312243812533516058644),(771,138554371711148),(774,64079451774223907372023892),(776,139102919499930),(778,2150098839976533167856543420432388),(779,16040902830),(780,3800322043400073584676),(783,1139527816867717273),(786,9298154421375527026716),(789,1445779183833546800),(790,1703885825068828578299368362262532),(791,2531773935528423506101384423571959977234200415936241074182),(793,10920927381589718278182),(798,15938536383717355175986),(806,1441187617906696224),(813,1333101226581344292),(814,4624944015786798733757227559231510),(823,1139531665762648237),(830,14631403698),(832,402910274813403923555219794054312712437766),(833,14499438098204019703812),(834,14647012050793696116740),(835,1008898681950707761),(836,208915598516253),(837,14794766178158820032578),(838,14610172612439680614406),(839,15089733908562725355524),(840,15089787958356128956422),(841,13134568225872584024105),(842,11400650846886330859556),(843,3481897),(844,11400650838089163898900),(845,3547421),(846,116560379936808),(847,56826413320329801267052684),(849,3252489),(850,905329090433024152),(851,3219725),(853,3350797),(854,14351918195407746891782),(855,14462598659850004201478),(856,129660319644891343849947155),(857,208915598680155),(858,139102852186290),(859,208915598581837),(860,15385134061506068627506),(861,15532708014095745040434),(862,139103590260893),(863,3481959),(864,1703885825068828578298268649308164),(866,3252503),(867,1711436585126076507),(869,3449113),(870,3514649),(871,3219739),(872,1139533861563924524),(874,3416349),(876,3514653),(877,2531625),(878,1947304454500553425822304321011718),(879,208915598680141),(881,3434420939639644749683349256953638294986473476),(882,3481969),(883,66498779121444518171295876),(884,20771398447066532342024390612902699014),(886,3252519),(890,3449129),(891,16040444007),(893,3547433),(894,3186987),(895,3219755),(898,3416365),(900,3481901),(901,3547437),(903,32644576126734451198951449),(904,8264871014483444801632),(907,3547445),(908,3383607),(910,3449143),(912,584364524439560528934246506645),(913,3547447),(914,3383611),(917,2509093841803673842805686148230605094289309830),(918,9297978736455878959163),(919,774708206148550700),(924,13135225789351465885749),(925,3547457),(926,3219805),(928,3252549),(929,3318085),(930,77077323026162712849948806),(931,3252551),(935,14352044320389790793794),(936,14499618272979467206722),(937,14610298737421724516418),(938,2150173130585465956269840052797468),(939,756693807639068712),(940,15053020595190753755202),(941,139648849559684),(942,7464194158209324258287834796113936),(943,8264979114614571147327),(946,175928370536465),(947,11401236303289929605145),(948,196266382737444),(949,1387155418031357977),(951,1026909785281298532),(952,729668911339962396),(954,10920688689159931633669),(955,140202162692279),(956,8264983616569360810080),(958,589382020818824303714407374620712511971334),(959,963859390498111574),(960,954852191243370580),(963,3449189),(964,1387164214527172649),(966,35667370448773167937355846),(968,3449191),(969,810737003167514676),(972,864780198695960640),(973,37783285735956404582653972),(978,819744202422255670),(979,729666712316706840),(981,15237560108916392214578),(982,1134996176338190460),(983,4482954797575102453441908524089478),(984,119860996178004),(985,1396149973036736534),(986,8412471988114417819676),(987,990909029164671124),(988,119697676230353639839383581),(989,139102516519069),(990,1026913082406707240),(992,1396215947962236935),(993,124826092412248034099478578),(997,527425932905113608858195280020),(1001,14647012061241271173124),(1005,139102986395821),(1010,108210298332287599078989865),(1011,1441205211434975257),(1015,14631403655),(1019,202326179184688),(1021,2548021),(1022,16040665262),(1028,279253417023684628),(1041,66801010702470958015553683),(1058,76170185836009530773053573),(1061,119860458913820),(1075,2535571098588731946571302363709446),(1078,973128469002902271657532473380),(1091,10920657160113913798661),(1094,119860459044908),(1099,1441205211434950681),(1109,119860459110452),(1117,2398355982999265476630),(1120,13577938670708035428397),(1123,119860459126838),(1132,1042421682784182024677563334681),(1133,1013427028241064093),(1134,208915598762029),(1135,20771337609745775615846075549136060422),(1136,1582191373794627758048966672064521),(1141,77072231026665651255377945),(1145,415961757322706005379592093700),(1148,119860459208768),(1157,8449563617055335612444),(1158,2150098839976533167854894152990724),(1160,10920927381589718278152),(1162,139102919499924),(1164,139104060137645),(1166,13577258555143807836205),(1170,195720251220004),(1172,1139527265568399444),(1178,1139527264494059564),(1182,117111142907997),(1187,13134644787066249257001),(1189,170428463505415),(1202,140202162331800),(1211,175926223028269),(1212,1031445275242807497),(1213,1612345298024587311),(1215,3416373),(1216,1445687919536087081),(1217,208915598770235),(1218,3449141),(1219,139104060448981),(1220,2150158270771006118228631549427716),(1221,864796144299327633),(1223,77076068507949713904205980),(1224,169328482099220),(1225,169328750534692),(1226,3481957),(1227,1144053408404865052),(1228,8264965556533803196453),(1229,1582191371073917402547305542893572),(1230,139102986543277),(1231,17113669695),(1232,2398292924906760044552),(1233,2629943),(1234,1035945575461994521),(1235,3383655),(1236,3416445),(1237,3121473),(1238,1139532216055365696),(1239,139104060186811),(1240,4612235516959917588512),(1242,169328750534676),(1243,3514709),(1244,3121461),(1245,37783433354950488090910740),(1246,1387164214258737193),(1247,118211795796118),(1248,1387164214124494893),(1249,1387137825644060713),(1250,7859159751647963676829),(1251,1139514622123343916),(1252,139103322087597),(1253,3121467),(1254,17114341559),(1255,14430150854),(1256,9335079445721427624136),(1257,9335047913369357680668),(1258,1657439569220304944),(1259,124259512524978),(1260,1139540462392541341),(1261,14430150806),(1262,1441187617638162457),(1263,100065961246871),(1265,228702781046816),(1266,554002134572900388),(1268,2089023),(1269,139102516641949),(1270,1013427028240867476),(1271,11843341154166113714198),(1272,2150158270771006118235229424582662),(1273,1148524020670529670),(1274,1947304454500553425822304320987142),(1275,2548009),(1276,31132238197548901095252000),(1277,1139536614101590164),(1278,864790095777169463),(1279,37782658411531216999448588),(1280,7859128224799693914259),(1281,954858789118541908),(1282,1139536614571606189),(1283,2629941),(1284,139103590383789),(1285,1139540462862344365),(1287,2531629),(1288,1711436585125978141),(1289,4612149944717901447209),(1290,120960977641620),(1291,17114341563),(1292,125357278396474),(1293,3416421),(1294,3023205),(1295,13614183541548704366604),(1296,37783433354926297895436300),(1297,105015240040582),(1298,1396149973036736550),(1299,3726683693039898501156),(1300,30528992813381748808515604),(1301,1387138925356941332),(1302,9298149886439818182740),(1303,1387164214124453908),(1304,208915598639163),(1305,1711436583582261277),(1306,11806208973589176516640),(1307,88521357598816),(1308,16980222149),(1309,16979435613),(1310,2398355981898612973593),(1311,6936791021115491508372),(1312,139102986444973),(1313,1035944474742546516),(1314,56826413405900393277423750),(1315,1144053408338255930),(1316,139102986444957),(1317,139102516682909),(1318,1013427027905683616),(1319,13134568224770857803817),(1320,255032272778388115965983621140),(1321,139102986346653),(1324,6085460710890110692861538700902412),(1325,139103053717532),(1326,1711436584656273453),(1327,139102986395805),(1328,139102516633757),(1329,121510330073116),(1330,1582191373794443236556237485244420),(1331,120960709206164),(1332,1139528917520195732),(1333,93096659790488945385873428),(1334,1139536614571483293),(1335,15237708729900702588978),(1336,138550747037720),(1337,100615514914840),(1338,1148522920890466438),(1339,1387141124380196884),(1340,855786745685713050),(1341,11585104753182225391642),(1342,1031445275242733716),(1344,208915598639155),(1345,855787295844180131),(1346,553998284067610660),(1347,837765198806908986),(1348,8412674679794329493652),(1349,421967250557172199599835663569579493425156),(1350,1603340847884836900),(1351,1657385142790397997),(1353,120960977641668),(1354,14698602694),(1355,124259244089522),(1356,1139531116543770772),(1357,940927525004258135419468030002),(1358,193137688850243785514731831302),(1361,37783433354953237272592409),(1362,10920936392636995239944),(1363,170978420703280),(1364,10920936392637465042980),(1365,14021128846213328445476),(1366,4612172442925231693872),(1368,562985691509088301),(1369,11437445230550093021225),(1370,1387141124380270633),(1371,1603349094557589540),(1373,11437512782895236112425),(1374,71334187369106840803901597),(1375,175926222856224),(1376,1603338098971156525),(1377,13134568224771998818340),(1379,1337624621243465764),(1381,1441187619047448601),(1382,250085953230210760012963512345),(1383,8449455562006669402260),(1384,11400551744051941285924),(1385,71334187369105191335133341),(1386,11843273600171703156777),(1387,208915598884965),(1388,1603350193599430724),(1389,869292046472691846),(1390,11437373172956055093273),(1391,563009333223882800),(1392,563017030879019056),(1393,11363649243207575085076),(1394,23576378033474275484352518),(1395,169328482099236),(1396,26296534919090384597680153),(1397,4612172462718655553572),(1398,117111143162004),(1399,139652809531549),(1400,8301994199407341633693),(1401,7859195784293474664596),(1402,1657384041869320233),(1403,11437512780696078565398),(1404,32644797613767974040444964),(1405,824256598410518567),(1406,17047298148),(1407,10920927384338698674184),(1408,842272647731773588),(1409,26296534932601183614009369),(1410,17047232564),(1411,8412616112100734443564),(1412,1711436586065600541),(1413,1711436584387567645),(1414,13134536697925339521029),(1415,139103590375597),(1417,237708969987889299084955287558),(1418,1711436585126076501),(1419,2398315447853504561184),(1420,1603336998922854436),(1421,68311208692245968312369315),(1422,1387155418165714973),(1424,17114292407),(1425,1139533865859850336),(1426,1657384043010400304),(1427,208915598639149),(1428,169334790332466),(1429,1148522920622030982),(1430,1387138925357015081),(1431,1026913077574344741),(1432,4612172462718655569956),(1433,121510733471942),(1434,16020112000496532172603412),(1435,8154447273364238590130),(1436,11437445230550093045801),(1437,1026915276597567525),(1438,17047134272),(1440,127008023060630),(1441,4612235504314728464413),(1442,130854770163776),(1444,1657464863356223536),(1445,3121449),(1446,140203706032315),(1447,8412471985915394564120),(1448,1657385142790258733),(1450,855787295844049043),(1451,1603340847750209572),(1452,13135468944696331903012),(1453,126458199982199),(1454,119997251088368065889599494),(1455,68916889253817327128510664),(1456,13208364209366676987945),(1458,29319587364910404303454237),(1460,32644797613767974040477737),(1461,13134568225872583958569),(1462,1582191373794258791633498526580740),(1464,94912114086816707875545129),(1466,11400416626716331769881),(1467,12752158772),(1468,900825484295143449),(1469,138546787434568),(1470,175926223028265),(1471,15385147566806989709348),(1473,1441187619047579689),(1474,8782533445845597685855752194072582),(1475,6899897530218219479124),(1477,1441187619047546912),(1478,1134975282664087577),(1479,25692072022793869227982877),(1480,13134536690777708666916),(1482,1878030185027444777),(1483,1445684620799877161),(1484,2398355981899552628777),(1485,1603346895064113193),(1486,14430027799),(1487,17046241320),(1488,2941237),(1489,1013430327111540893),(1491,911234489611508778457467584558),(1493,90673421170501635002310673),(1495,2089135),(1496,1135023662652006425),(1497,1914170042116571184),(1498,1008892082800304153),(1499,13134536697925339783204),(1500,2089071),(1501,900819986736922649),(1502,202327253155888),(1503,1135017065582436377),(1504,2398342471100536193044),(1505,1387155418434150425),(1506,89463204114834492072730649),(1507,3726508044407623983112),(1508,105559961960512),(1509,4612172457770047873065),(1510,100616588656680),(1511,1603406818917769252),(1512,1139514620110077996),(1513,1441187618846269481),(1514,1441187618846138393),(1515,801729803912790148),(1516,1139514621720625180),(1517,24696709168),(1518,13208400238161615437859),(1519,71334666952927559860641949),(1520,1441205211435089949),(1521,1603340847750127651),(1523,10921089541413544525865),(1524,105564659392553),(1525,17114710079),(1528,1441292072853545001),(1529,56826413392396192471875724),(1530,1441205211435089945),(1531,138553096503420),(1532,1765472083938951214),(1533,11437512782895235981337),(1534,1148517970739388562),(1535,10920927381589449711621),(1536,1062975419295498403),(1538,421969742677092898114105378711087295365124),(1539,10920720216006859235363),(1540,124259512541362),(1541,11806690918673359806489),(1542,208915598860389),(1545,11363649259700249575429),(1547,1441187617638129681),(1549,11437445230550361497641),(1550,139104060350560),(1551,8782476496976976179004525519249414),(1553,11031504262140027600902),(1555,386269332112014665571836854288),(1556,23576857594766550171230217),(1557,96725650673923516201844767),(1558,229256563753019),(1561,1603340297994346537),(1562,37782658542144952981594137),(1563,9335047916675745185856),(1565,13134644785966536302633),(1566,169882935853115),(1567,4612235516959112183844),(1568,4612235513110821486633),(1570,10920801279150615986201),(1571,1148536115768508568),(1572,15101296673),(1574,886458769287655812822064316457),(1575,64383048193591433140936802),(1576,4612172457769041264672),(1577,9408875409972321951915),(1578,124808865546388),(1579,14499438109751106387972),(1580,463926290647719977),(1581,123709756711072),(1582,9335079442972648554696),(1583,30527775287741587044827177),(1585,819743653069250706),(1588,1607831799772512281),(1589,1148536115768402072),(1590,30528513220551081382453256),(1591,119997251088368065889640454),(1592,139102516584605),(1593,25942680003083386629978382538154258800297690316804),(1594,176480005865580),(1595,16624685590768289017266196),(1598,3023169),(1599,176478864670768),(1600,32644576126743798457171993),(1601,1441205211435032607),(1602,1135009372893569078),(1603,1657385142522028080),(1604,120960574709908),(1605,120960709206212),(1606,202864257794080),(1607,1139532212296941592),(1608,10920801290145732263961),(1610,255035295425001064963810598944),(1611,487301465229098890224713613853530280558596),(1612,124830999178612695540056105),(1614,176478999117872),(1616,32644797613773472068378665),(1617,3136225745947647483926),(1618,2089190),(1619,14315015690164528848900),(1620,15502737448),(1621,13171304057792448725017),(1622,13134581735571753148452),(1623,1582216129874555527191914881269764),(1624,17114644673),(1625,32644797613767974376046633),(1626,125357748715623),(1627,10920711208807604494344),(1628,990909029500035205),(1629,11806353092076257017881),(1630,16980222140),(1631,1441205211434917905),(1632,1603389776487817314),(1633,1139541013154988204),(1634,139103523274924),(1635,139102919499964),(1637,8377167543997992023902489911115814),(1638,954846687443263509),(1639,117112082825309),(1640,517249968732870609721648164368748143329286),(1641,176479871082532),(1643,4612235513112163786769),(1644,25502392427),(1645,63140865323836744350787136037151031302),(1646,207996898847158477818741964804),(1647,10920927384338698674214),(1648,1008916274136915993),(1649,13134644787066249322537),(1650,14647093138680357363716),(1651,13135468948546837192740),(1652,4612140911130032021512),(1653,419240837358325359305714266051415610802180),(1655,990909029499961477),(1656,119997251088368065554096134),(1657,175926222757905),(1658,2150185509078721673959301611405318),(1659,118477608307068424572575750),(1660,1603350193599184932),(1661,435579043897361967706576557386363226685446),(1662,10920936398135492943908),(1663,123158724780057),(1664,11068816619138860818468),(1665,20771378174561053910273186345859284998),(1666,9335119974268373672000),(1668,4612172462718655569965),(1669,107606942186586264648130580),(1670,11363649242107258019859),(1671,139103053717600),(1672,64382716332372881547886725),(1673,8043699249427864813717),(1674,120960977117331),(1675,1139514622123278364),(1678,963875879078330393),(1679,1603350193733672996),(1680,8117526774613701574790),(1681,954868685662224433),(1683,139654956810397),(1685,208922041360492),(1686,7859204771695882215448),(1688,17114259514),(1690,17114644654),(1691,139104060088493),(1692,139104060399829),(1694,9335119974267702583350),(1695,14430027955),(1697,1657385143259897873),(1698,17047437516),(1699,13134536697924534312965),(1700,2398342472200383283220),(1701,1955580078185611837476),(1702,8032626513990533241755717719015430),(1703,76774906955189633609343124),(1704,58035339221018021035573392),(1705,66499000599488434212601996),(1706,31133566412661804620914708),(1707,2924855),(1709,66800678661077631243796642),(1710,10920801280799883444249),(1711,139644688310297),(1712,1711436585126076493),(1713,1711436584656314445),(1715,983017481616946025062514106374),(1716,982944340645534065972954054660),(1717,68008977214817165452148883),(1718,9408708775686597656746),(1720,195720318328899),(1721,1878069770264682516),(1722,208915598860396),(1723,1445711009414553641),(1724,30527775301252385926938665),(1725,2398315446753187569689),(1726,14020912673431214268436),(1727,959382182841000069),(1728,1396170314471628838),(1729,1035933479626268736),(1730,1139532215987970132),(1731,56523960545023601475387420),(1732,6641530511650326749316),(1733,17047527496),(1734,32644797613773472068345892),(1737,175938973736992),(1738,139654957015228),(1739,85837127704314202382565381),(1740,11437373172956055117849),(1741,77072599961546025733398548),(1742,810740296265924657),(1743,1139536614571810964),(1744,139103590588621),(1745,981896882174345348),(1746,1914090322020401200),(1747,1026915284315185189),(1748,990911779084845257),(1749,1010196855010560369844457848877),(1750,123159933714528),(1751,842272647731642501),(1753,119861130395734),(1755,130307430383661),(1756,121510330343571),(1757,1148520721598955670),(1758,1387155418165714969),(1759,92918933520408),(1760,17047150616),(1761,13577299087540454170665),(1762,11341824024),(1763,1630377),(1764,7971754532725210340484412470247428),(1765,202326045212720),(1766,1441187618107924497),(1767,169328347611155),(1768,169330495365139),(1769,12544781312374891642900),(1770,12544231877068844466196),(1771,539798683541831706846969430162),(1772,11437535333329435811862),(1773,125908847075476),(1775,126459139874987),(1776,1612353544697692167),(1777,1441256888481456169),(1778,7859128216003466666008),(1779,11843264599019292565545),(1780,14021182944385579188272),(1781,7859042644861767557144),(1782,119997730703713982338015238),(1783,3800484176835083935785),(1784,421969743184182849975524084990973204103172),(1785,9335065928322455339048),(1786,887299847174111366),(1787,1441187617638162449),(1788,123159665246233),(1789,7859263334438519799848),(1790,8117526774612426465414),(1791,8301994215349521981574),(1792,2398279414107877933064),(1793,8265100700813488201824),(1794,1391679362986172466),(1795,66498779238544706290942085),(1796,2287643992258494275606),(1797,8265100711259184210016),(1798,959369537115160733),(1799,3726535061606871859208),(1800,8117553796211532824727),(1801,3726535066005186781209),(1802,963856087063429145),(1803,851283146057285660),(1804,255035295314320597772304359449),(1805,1391648022005620768),(1807,69219378954113222767190150),(1808,139102516641888),(1809,89070643503128),(1810,1387155418031357981),(1811,1387155418031431685),(1812,983017481616946023962465419270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a46ba8dd90cbd 0xfe439887330e32 0x20ec04a8852824b 0x17341b885d110aa) (w 0x225a0cac839107a 0x273a11dc5ef09ea 0x2ba4005426d9b8e 0x656053819485cf)) (q (w 0x13a2238c13f12c9 0x229a274c8af0ba2 0x25449944f58a1a 0x174427a850d134a) (w 0x13a627485d30b9a 0x13a4448850d0239 0x1744467411d88e2 0x47443f889d1c26))) (q (q (w 0x21ca08ec19506e2 0x1b94332853b1bd2 0x302c39987371352 0x20dc42d82f70bde) (w 0x19d20cac0a7023a 0x16a2238c4ab0fee 0x153435a44e9827e 0xe8418f84f58cda)) (q (w 0x21c417b82e706f6 0x7240ca887909d2 0x21bc42f883710b6 0xa41f8813f023a) (w 0x26e44da411d814e 0x263c33c41959462 0x13a61b4886e85cf 0x47227ec029023a)))) (q (q (q (w 0x3ac6be45a986d2 0x25fc4d4836110ba 0xbdc2f783ff0e66 0x29c41b81c9023a) (w 0xcca33fc5a910b6 0xb946d086b58a9a 0x1cd417b807485cb 0xb946d3833d130a)) (q (w 0x21e41b0885d01d6 0x20dc42d81c90cfe 0x13f408e80a70b52 0x2c2c4d58be0814f) (w 0x31f4238411d877e 0x264227ec7e705cb 0x2a0c24c45a981d6 0x2c1ce831f1602))) (q (q (w 0x8c233fc3bd077e 0x175c064851f01de 0x264c518865f03f2 0x26a41c18385136a) (w 0x1cc4399872512fe 0x8c6189865307f2 0x261429b852b09b9 0x175e4da81951782)) (q (w 0x1e6c1c381ff052d 0x1c0c43384c30a3e 0x1f140478cd90cbe 0x1c344c282ff0e4a) (w 0x1c4da81951782 0xf041e183130ca6 0xfdc374865e8d87 0x1c9439a87c5070a))))) (q (q (q (q (w 0x26d40ca870d130a 0x1aea374c3130ca6 0x219c67584c303f6 0x264c1fb865f05da) (w 0x1c944c287310f7e 0xc4c32980070e4e 0x5aa35dc6e901de 0x7e43d583870986)) (q (w 0x1abc67586cf03f6 0x1c5c1ff833505fe 0x1efc3e487250e76 0x13720b5c313000e) (w 0x2f044c285430a62 0x7ee4da83c3032a 0x2542261c3bf1175 0xdc445644dd8bce))) (q (q (w 0x13c07e46cf8052 0x4fc19883f118d6 0x1d8e014886f0d9e 0x25343b3c7671321) (w 0x21bc36788c90ec6 0xa427447638052 0x1b0e361823089d3 0x18323b1c4e90ec5)) (q (w 0xf941f3872b09aa 0x31ac33c804f1746 0x22ea26ac3a300ce 0x232436789e9028a) (w 0x7544a741458052 0x333442684d5028a 0xa409f80df0d9e 0x1c6c2948c2c828b)))) (q (q (q (w 0x5044a783530af6 0xefc11881bd03aa 0x1c18881450016 0x24ec05382a50d9e) (w 0x2554437890f0ff2 0x51601488c90ec6 0x135656e89a31595 0x1b3c01488eb1299)) (q (w 0x2411f872a8c1b 0x35ac1f283e70f02 0x6f40ea894f0cf2 0xa403383a30c1a) (w 0x5341df82308c1b 0x3334426860d0016 0x4fc46481450d9e 0x1fe449d80a7054a))) (q (q (w 0xa44aa886f121e 0x516274876301be 0x5362e685d10b2d 0x9b42e9837107dd) (w 0x145424f43ef828a 0x23142eb88d289d3 0xfe45ea83bf117e 0x261438c87350f82)) (q (w 0x75400383370e1a 0x8c407581fa8baf 0x1836136814483f7 0x1b3e082850b0efd) (w 0x4143bf87670f49 0x19da395c0df022a 0x67c15b86170712 0x1cac279803717e6)))))) (q (q (q (q (q (w 0x1a942e682870512 0xcc41f8813f0aae 0x67e2e883a300ce 0x8643188cd719d5) (w 0x1f241868c4f0e2e 0x35fc29489310cca 0x19400d84ed003a 0xef41e283c716aa)) (q (w 0xc4409585e70cba 0x20044ac8e0312c6 0x233440189171282 0xe261d1806712ce) (w 0x1dfa32ec1150d9d 0x1b3e1ca84cd11d6 0xe8c03e88450079 0x13343f184148e57))) (q (q (w 0xa2439583950d9e 0x75414585d3050e 0x17440cf83890cba 0x5141f7860d00ce) (w 0x153c6a9419f814e 0xe8c19680dc8517 0xcb40a6864481bb 0x4fc198811b099a)) (q (w 0x244c6f8895c829b 0x29d46cc80a1127e 0x740048007077a 0x26443fd83898622) (w 0x1bb417682648cbb 0x234c2f387b90c56 0x8643ca87c906fe 0x28f45c2843b07f2)))) (q (q (q (w 0x232c46188d10392 0x1f84462883d119e 0x19e41de865d117e 0x37c0cf860d000e) (w 0x4fc1f883310d4a 0x9961f785d10b9a 0x99408d80150299 0xfbc1988145027e)) (q (w 0x174c6fc414d833e 0x536306814d04cb 0xdfe321863f1635 0xdfc3b881c90d9d) (w 0x2b62315c395099a 0x21544298a1b0b0a 0x3ac38d841910ae 0x19741c480790066))) (q (q (w 0x18ac004867914ea 0x174414382850b9a 0xcc3c58cc08713 0xef453a8b8500f2) (w 0x13341bf87a50cf2 0x23442f38585189e 0x231441e88d3119e 0xe243f188bf0fc2)) (q (w 0x173414285d1050e 0xfc4198813f0d4a 0x18340a280a7029a 0x1ba2019c3ef033e) (w 0x4a44af893f1226 0xefc6a480430256 0x24fc489823080f3 0xefc45d80430256))))) (q (q (q (q (w 0x257c09584c2829b 0x155c2bd81bd029a 0x2f54307899a833f 0x1eac39d85b9098a) (w 0x8643df87c9134e 0x2b5c21d8585045a 0x23442f3830d19ae 0x233c64288cb1186)) (q (w 0x22fc3f088c511a6 0xfca142c34d000e 0x215c42788530ca6 0xefc03c819f01d6) (w 0x1a942e685d1050a 0x51405382a5027e 0xcc005860d0662 0x257a0cfc3ef07e2))) (q (q (w 0x18520c9c9670326 0x1cc419a8cd90296 0x1c641c1897f1352 0x25643d986bb0e36) (w 0x50448b89411002 0x74c0ea80ef01c6 0x194c0a68079038a 0x2d203cc3bf0326)) (q (w 0x1dc461873700b2 0x27c435585cf07fe 0x1d6425788cf10ce 0x2b5c32f85370a56) (w 0xf0c0b58a3119b2 0x3ac07780e30782 0x232c0ea85d70462 0x231446988cd190a)))) (q (q (q (w 0x67c03c88bf0fc2 0x1834019800b069a 0xda41f780a7054a 0xc7c70f82de8067) (w 0x8242e2861680b3 0x4fc18f8c470cea 0x275c6eb4077873a 0x16470681070932)) (q (w 0xc7c1ce824705be 0x361c03180dc80b3 0xe74152817d022e 0x8d406d8a8880c7) (w 0xef433f8a790686 0x4ac15287bd024a 0x20dc0e487d700b2 0x4fc1f880a700c6))) (q (q (w 0x1e60a2803310f2 0x4941de8c530719 0xe7403c85cb0f7a 0x1f5c02c812b063e) (w 0x51403188370392 0x21e409f83f1014e 0x29c03b88710066 0x4fc1bd803310be)) (q (w 0x18e590803307e2 0xe8c6fe85611ab5 0x311a03bc32500ce 0x3f203cc13f0b4a) (w 0x20dc0ea887311b6 0x1f2439d8acb07f2 0xefc03c887515ae 0x1f5c1f8813f10be))))))) (q (q (q (q (q (q (w 0x21e4031800b0ca6 0x1e60a284c90066 0x2d60a285a5139d 0x21cc6a687650dc5) (w 0x38c10c89ed0d0a 0x26d419a80df01de 0x21ac1b0885d0626 0x2f5438b87d510ca)) (q (w 0x194c56b87c90e76 0xbfc2508bcc81b7 0x72456583ff0782 0x1c5c5ea80db106e) (w 0x21d456b87c90e76 0x5142648079016a 0x194c3ea886510d6 0xcc43c80630016))) (q (q (w 0x2bc46fd89ec80f3 0x135205ac117054a 0xefc03c88710632 0xcc031800b10be) (w 0xdec05a883681b7 0x1cc45fa887301b6 0xc641df8add0e32 0x29c1f8813f10be)) (q (w 0x21c4031800b028a 0x2d61b0803300f2 0xa944f48c490461 0x1f54432886b014e) (w 0x2174031800b10f2 0x5142ab8033016a 0x13cc0fa83e081b7 0x14dc43a898909da)))) (q (q (q (w 0x2b5c66c85290a56 0x21ac3eb816b0cc2 0x5f432987d510ca 0x38c1e083c303aa) (w 0x1b0c11880df01de 0xa9406d887303aa 0x21944358145014e 0x21c4031800b0faa)) (q (w 0x21e405a885d00f2 0x7240fd40798066 0x2d442e8079106e 0x1f5443c80630016) (w 0xa94019886b10ca 0x13e42814033814e 0x1ec42a48523129e 0x18e1d28cbd0cda))) (q (q (w 0xefc51a82ff1be1 0x1cd46a380630016 0x1c4c4c28719132a 0x333418889910e1a) (w 0x22b449689510b0a 0x371c52189531192 0xda41b885d30ba2 0x243c49d813f0b9a)) (q (w 0xa4494884d0392 0x343c2858db280c7 0xe9465e866d0a9a 0x2744265832e80f3) (w 0x27244c386a50bfa 0xfc403c837104ca 0x29c031813f04da 0x19b2031c3690066))))) (q (q (q (q (w 0x2d665e80798d6a 0xfc406dc13f06f5 0x19e43a28c5a81fb 0x15544e48df31a26) (w 0x2d41da87bb0fae 0x5046cd88728283 0x2c07580fd0626 0x2d41da83a510ba)) (q (w 0x18c43787bb106e 0xa409f80a70066 0x3f623a875480c7 0x33c20a0c1c91b25) (w 0x29120a2c2a3044e 0x132c0bd414d816e 0x45c276416b899a 0x67e1df8c1a8327))) (q (q (w 0x2404441821f10c5 0x7ee2fa8aaa83a7 0x2c02104c27100c5 0x41406e4227820e) (w 0xcf426f8b5881bb 0x18ca118c7830e1a 0x119c302423585e6 0xa162f3830c84cb)) (q (w 0x2aa2143c9ad0cd9 0xdfe5b082a38c36 0xe2669c8da111f1 0xf8669c8c370cd1) (w 0xfbe4ab80291069 0xfce4418be91789 0x270223ac1d107fd 0x70466d44af8626)))) (q (q (q (w 0x130e2cd83f707f2 0x1b7226ac60b0b15 0x352a26fc2ff05da 0x140e10d831104be) (w 0x19da29bc067102d 0x32922c5c38d05ba 0x2a041a845a58b66 0x1cc439987191352)) (q (w 0x1d043b045d796fa 0xbf417589f08c17 0x18565f582828c1b 0x28fa069c0d3071d) (w 0x11242d1462b8642 0x88c2c28d55154a 0x2b8c38989950d2e 0xd5416988e08893))) (q (q (w 0x18ce12f828316c2 0x15ce18c8bfb0ae5 0x240232ec21b04f5 0x1aae45088bd1bde) (w 0x16ac3338a9311f1 0x1ad469c88f88d6b 0x9fa35acda1050e 0x1b0e02d86bb85fa)) (q (w 0xc344f286390175 0x235c1d388408177 0xcd419e831301d6 0x1b3e02e8bc6861b) (w 0x99c21287430ddd 0x2584136887a8dc7 0x1ba6014806312ae 0x17dc15684790b4d)))))) (q (q (q (q (q (w 0x1bb648a867c88f3 0x5c208841509d5 0x1bbe3f78019001e 0x345408d81e102ed) (w 0xe943dd8c5b0c22 0x261c3368605076a 0x132c4bc803908ce 0x12cc37741e18aaa)) (q (w 0x18fc6d444b38aaa 0x7860f084b28c0b 0x220a259ca4d0ddd 0xc9c10546119a0a) (w 0x17ec37743278c0a 0x1d0e1bc86a48e57 0x13cc32184270dd9 0x7862aa81e109da))) (q (q (w 0x20ba376c12b1c11 0x1d1640a88311bde 0x1d864ad86ed10a5 0x26f44ae85010e19) (w 0x1bb441b45019bde 0x14063b0850110e2 0x155c0cd816b13d9 0x1406280874482d7)) (q (w 0x234442f8a1311a5 0x14061a68501119e 0xc645598529036d 0x21742bd86530bce) (w 0x22dc459889d116a 0x115427741b78a02 0x6dc2648c470a03 0x173c1bb840302d6)))) (q (q (q (w 0x2c20085d30b96 0x5ae1de83d707ba 0x14064e784c90a01 0xd62355c6ab1205) (w 0x11144b543598bce 0xd663558359119e 0x199428e80b101f9 0x1ae4398859f0bc2)) (q (w 0x1c644bf8a1b1352 0x2a058c3110e36 0x28417f8a75155a 0x2c41a9812f1516) (w 0x2ec627822d0976 0x21dc3de83110b0a 0x1f54435886510c6 0x217c43887d710ea))) (q (q (w 0x2d6c1de84d706b2 0x21e46f789708163 0xef4058896d11a6 0x14a41f283d28163) (w 0x97c55685d7113e 0x22d442e8d9d0bce 0x22dc45988a1113a 0x15bc5ad80b10fbe)) (q (w 0x5ac1de85010d4a 0x7840b587430b96 0x368a058c6790b9e 0x52207ec42b084e) (w 0x318a097c5e70622 0x37320a9c15301a2 0x166c34489f119b6 0x179c6c6416b99b2))))) (q (q (q (q (w 0x1ed441e88551082 0x214c41b88571076 0xd664f4835887a7 0x1a243dc803119c9) (w 0x1ef42c2859f1a3e 0x21d4435886510ee 0x88c67e435986b2 0xd644b6887912e2)) (q (w 0x261434b89950f8a 0x22ac1e989910e26 0x2404097886286b3 0xd6448288a11206) (w 0x88c05d412f89ae 0x217c46983598bce 0x293409788cf113a 0xdec086815718b6))) (q (q (w 0x172c2e780df088e 0x13ec0688bfc825f 0x6dc00540d18992 0x19e41de83d70806) (w 0xddc06885cb0b9e 0x2c40f085d3025e 0x7ac62d84b281a3 0x174c09780d10aae)) (q (w 0xa62058c1e10162 0x162405480d19846 0x2a62d089250c46 0xab2097c53b164d) (w 0x86c179833b141e 0x2141218752836f 0x5bc0a6408591ba 0xf4e0718dce829b)))) (q (q (q (w 0x7ea0a6c32d0299 0x7ee4d48a1b043e 0x109e3308dab0cbd 0x13ac60084cb0e55) (w 0x10c454c800e8967 0x175e03e8e068a03 0x1a961c289cb0cbd 0x802355cca512e5)) (q (w 0x8062c482570522 0x2bd2376c2f30ee9 0xc8c500472b8bde 0xe1e18983868e87) (w 0x19b23a2cdb90335 0xbec3f347618736 0x1d9e2f78bca8ec7 0x28c23c2c2fb08e9))) (q (q (w 0x1e6e1e183c111be 0x26a41e982691325 0x2d5a134c65312fe 0xf4e4e082290bd6) (w 0x1d4a3d2cbb91b85 0x286c1e947c18b82 0x1f023fbc71707a7 0x166c66c868912fe)) (q (w 0x2df43e487330f83 0x36ec4084803839e 0x244026804b150e 0x20c63f18099012e) (w 0x2116027804b137d 0x9a242ac36b0fc5 0x9a63f687f5007e 0x20c413487330ec5)))))))) (q (q (q (q (q (q (q (w 0x1fd401f8c1e84d3 0x163414b48778fda 0x172435587ab070e 0x1514403851b0a3e) (w 0x1c944ee8c4119b2 0x31bc37f873d0e1a 0x305c5e9868d0d5e 0x1fb43fa803f17aa)) (q (w 0x9a40148313000e 0x1f2432f866108f6 0x194c0098e2310ee 0xef41c2458d9062) (w 0x190c2a2835d0a3e 0x31bc54d80eb0ee6 0x1ccc392897f136a 0x11ec120858d0e62))) (q (q (w 0x21dc3e4865f0cc2 0xcc3ef831304d2 0x1fb401f804b06c2 0x20c432987e3009a) (w 0x388c0148a03101a 0x24404c809710aa 0x4c00480110eb6 0x1fac1b287e2807f)) (q (w 0x1724652403f807e 0xbec5e38807009b 0x1d6c0f087f300ba 0x280c00980090022) (w 0x24404c80970052 0x90617d84fc83c3 0x388c3eb85cf0fe6 0x1cd455f42698026)))) (q (q (q (w 0x9a44038789130a 0x1f5c0f0801b03aa 0x1f7c1b583691c46 0x1e6441887e306c2) (w 0x4c00480110eb6 0xfe3f18365007e 0x78621b84b908b1 0x1fba134c4ad0c4d)) (q (w 0x13fa1aec5490ab2 0x1ffa21bc04f0096 0x151621b847b8a1a 0x204404c85cb1a69) (w 0x15162a287f30b1b 0x15162a283770f9d 0x4400485a50eb5 0x2fac222473d8026))) (q (q (w 0x26430b875b007e 0x15143cc87df0d56 0x185e00980110012 0x157c00d850f0f01) (w 0x24008866906ba 0x88c14247738026 0xa142e48806850b 0xc4430b8773101a)) (q (w 0xdcc3f9803f0fbe 0x26fc23d42858f9e 0x280c3f9804f0096 0x15143cc82850052) (w 0x25c00980110012 0xa162c680910132 0x2400880630eb5 0x173469a447b8026))))) (q (q (q (q (w 0x4414287d70eb6 0xa1604c80130012 0x1e122a2cd350eb5 0x1e6425582fb18fe) (w 0x4343f9877106ee 0x12464584f306ce 0x121c245848f0bb6 0x24008801b050a)) (q (w 0xd9e1bc87d70026 0x122c027804908b1 0x1fca30bc285090e 0xd9c3c086170a1e) (w 0x4c00480110036 0x4400d85150f9e 0x6a1b3c0130012 0x172c2a246178a1e))) (q (q (w 0x2400883670fe6 0x15da1b3c0990026 0xd9c1428487091e 0xd9e2d98442850b) (w 0x165a221c5910d55 0x170c35545458b66 0x165e2e586aa8b23 0x1aaa2e1c5cd0d55)) (q (w 0x171435545c98b92 0x16562ca86aa8b8b 0x1aaa2e5c6130d55 0x9ac355443f887e) (w 0x17362d98cb084d7 0x1aaa309cb410d55 0x16cc13746ab9952 0x1dce2d98d8284df)))) (q (q (q (w 0xb722c5c5b30b15 0x16cc6ef42dd8b66 0x1f3e2e488068b67 0xd740de814f0f59) (w 0x12742bb857f0a52 0xbec22382850122 0x4c00880090f32 0xd7439e87ce86bb)) (q (w 0xd742c6849e86bb 0x2400980110eae 0x9d412f859686bb 0x1dbc09582231406) (w 0x173c3bf87930162 0x25c048843706da 0x1d5c01f83470132 0x241ae83770f4e))) (q (q (w 0x443ad80130022 0x1dfa058c0090026 0x144c50189cf0a1a 0x26404b8091009e) (w 0xddc3d380b1093e 0x4c008800906ba 0x1e9a1aec3750163 0xd743cc847b06f2)) (q (w 0x2400880b104e2 0x4430b80b18026 0x25c50180130012 0x78204bc0910132) (w 0x4404b849f0b9e 0x13c02480130012 0x25e05882850122 0x12c28489bf0efd)))))) (q (q (q (q (q (w 0x44058801b009e 0x12e04b80130012 0x116467e8419158d 0x1dbc25c85850446) (w 0x13c02485970b9e 0x1d5c142803f0122 0x1e4c3cc804b093e 0x4c058837706e6)) (q (w 0x325201fc0110012 0x1e9a024c319077e 0x21143bf803f0a16 0x2404b80b10036) (w 0xde401fc0110026 0x6c2e984e88097 0xfc02587a70162 0x2600980110012))) (q (q (w 0x11a43c085070599 0x4600487a708ca 0x4e00484151bfd 0x44009833f0235) (w 0x6c277800917ae 0x104c27c877f0a16 0x1e0409f84150822 0x1b9a008c0090052)) (q (w 0x135c3b88a630b7a 0x10bc12840138012 0x12e21e8bdc807f 0x27a027c5551915) (w 0x2452240918012 0x26600482d8812f 0x27ca04fc0090f5d 0x2453a40b18012)))) (q (q (q (w 0x9460048b2a83c3 0x1192142c0091445 0x240ba42cd8012 0xb66004841482eb) (w 0x105a1aec00908d1 0x2420844158012 0x105e0048ada8823 0x1262217c00917ad)) (q (w 0x2437344378012 0x196004806488cb 0x37f2234c0091a41 0x2433f447b8012) (w 0x1de00480768933 0x37d202cc00900b1 0x2407e449f8012 0x26004814c81fb))) (q (q (w 0x5414f806702f1 0x8cc02b8690829b 0x269c34b87490586 0x4a43868713087a) (w 0x28ac6aa8b350256 0xc4400380f304ea 0xc1a0bcc25f0b0a 0x2aa411982c5015a)) (q (w 0x1c1aa8b39035a 0x12ba056c25f0622 0x11f415642758e2e 0x35ec38987550e12) (w 0x245c4a0821b1386 0x1de03280768587 0x1ee44ee8a0718dd 0xb0c449807710a2))))) (q (q (q (q (w 0x9c417d837b07c6 0x245c4a0882d00c6 0x33644a783311002 0x2c332851d0c6a) (w 0x177a161c65f0ca6 0xc1e38b877d0b82 0x1a240b58ded0ea5 0xc1c3e48cd90b36)) (q (w 0x12e640183c7078a 0x258a274cb230fb5 0x13a42e7875f1bde 0x250425c89670b2e) (w 0xddc47f8801122e 0xde4439836b119a 0x3072284c3731162 0x155665a851d8bfa))) (q (q (w 0x58c37f82970701 0x177c0e086850d5e 0x2aec4928a3504ae 0x1c944ca8735144a) (w 0x261402a805b0e32 0x88c5e3870d0e26 0x15542e489630f12 0x200448b894105f6)) (q (w 0x2334188837910e6 0x13a43af800b054a 0xdac1bb88ff000e 0x1eec42885091262) (w 0x2acc4fb865a8703 0x5fc36e44e984be 0x1ecc1568a350352 0x1c2439a83851576)))) (q (q (q (w 0x16c4f287190e4a 0x17ac3868713130a 0x24c44b18789178e 0x1d7c27485970b92) (w 0x1c40089410016 0x86c17788cd0622 0x96c0d280d082ff 0x80c5d5892507ea)) (q (w 0x1cd451287b3180e 0x1c6434b8709132a 0x17ac3868713130a 0x13a42e489631382) (w 0xbbc18888011282 0x2a415640d18436 0x1c244ca86e50406 0xbbc4e085eb0e26))) (q (q (w 0x2e5437940a98436 0x258c2e4825f0cb6 0xf1433b86090152 0x250406883bd078e) (w 0x214410d83111002 0x224c0bf837d14c2 0x23fc43988cd0702 0x4fc1bb837906d6)) (q (w 0x2b044b140a992d2 0x324449885970b9e 0xd8c3898697132a 0x3882068c0eb0436) (w 0x344053417f874a 0x2144054882d11fe 0x25a40bf889314c2 0x19e2068c969142e))))))) (q (q (q (q (q (q (w 0x24c20bfce210802 0x1bdc2e443818b2e 0x1ff449886cf12c6 0xbbc33a867905c2) (w 0x224c0bf88ff014e 0x2a441680d10016 0x31ca0bfc96912ce 0xa045ff825d0146)) (q (w 0x1a1c32d818507ea 0x14a41d788ff176a 0x19ac36c86970e6a 0x1c5438989850cd2) (w 0x88c19b85db0bd2 0x174c4b188730292 0x20044a085970b9e 0x20b407582a50626))) (q (q (w 0x2c3dd88510152 0x1a1c36744e981a2 0x3882284c93104e2 0x14744b14555875e) (w 0x155447f80630a12 0x344005817f09d2 0x259c4b480a9105a 0x17342cb8ce08153)) (q (w 0x25a447f894f105a 0x34647f83770152 0x5fe10d8ad11659 0x2332274c9931a61) (w 0x21cc0bf850986d6 0xa441685c906f2 0x2e441c0451d929e 0x265434b88cd0606)))) (q (q (q (w 0xa4416871306d6 0x13a446643038452 0x8a44b4830302e6 0xc0c1bc88728607) (w 0xa4416851d12c6 0xc0e054894f01a2 0x168c20e80ad0a11 0x20044a08585161a)) (q (w 0x19a2274c223105a 0x168c2ed86371ba6 0x165c498841d0b4e 0x26dc34b899509d2) (w 0x1c3438a87130e32 0x3e401482231c4a 0x23343af8b3889d3 0x1c3438c836b0a3b))) (q (q (w 0x2c3c2e4800b136a 0xde443984e912c6 0x224c368885101f2 0x344014882d0606) (w 0x2a6054894f12ce 0x1de2068c1d90c51 0xbcc32e41d98656 0x1cc35386a08607)) (q (w 0x108c05644e980be 0x6ec0d984048b1b 0xef42c54405826e 0x233459089688b7b) (w 0x250467586dc8c2f 0xfe232dc801122e 0x16e232ec3c30382 0x37c48a467f8872))))) (q (q (q (q (w 0xbb41e283fc8d4f 0x19142d9838c8da3 0x1cf61528cc48dcf 0x22c23b8ccab1585) (w 0x2e423bcc0a906da 0xdcc416477d843e 0x15344a780290eff 0xed43368cbd1b5a)) (q (w 0x23fc4b380a91162 0xdcc45847818ef2 0x23fc014882d0152 0x259a3c9c94f0ef2) (w 0xe023d6c7931c42 0x23343af89f9159a 0x2ed44b4820910e6 0xdcc416896718e2))) (q (q (w 0x1de447f80a91162 0x1eb41d083610016 0x22c43c088930f26 0x2a64b189670152) (w 0x136054804d12d1 0x173c054c367139d 0x1d7c2e78df88ebf 0x8244b4475f8b92)) (q (w 0x24440fd86f28ef3 0x16544eb814c8f03 0xb045ff84d28f27 0x166c2f08c0d0d12) (w 0x1ccc39a89a90dea 0x21445da849907f2 0x25040fa848d046e 0xbec0268801122e)))) (q (q (q (w 0x2ed42948c5083eb 0x6c26680dd08d2 0x7d47058b01048a 0xbec556800b027e) (w 0x37602685e711fe 0x1a04239846f13fd 0xffc5c189dd0c52 0x7ec39986f30f42)) (q (w 0xbec06e8893043e 0xd8447f88cd0bce 0x20041b8887306da 0x3763af8963009a) (w 0x167c3dc8bff19c9 0x150c50d89a90dea 0x277462887330e6a 0x23fa0fac2fb0bce))) (q (q (w 0x3744a7802906da 0x1a5419d40dd8efe 0x270c1ba88728583 0xc44449871b12fe) (w 0x12644bb88fe8933 0x126638c87311126 0x134e3bc83791059 0x134c2f0c37511fd)) (q (w 0x1d7e4e1887309a7 0xdd44398ab30b91 0x70c416477f8622 0x165c49882f306ee) (w 0x21cc4a382290d2e 0x1d7c3898995009a 0x12643bf89630622 0x25dc47f85e11126)))))) (q (q (q (q (q (w 0x224c3af89850e6a 0x2542e144998622 0x1dfe1bb88fe8ebf 0xf1c25c89f50c99) (w 0xaa415682cb0efe 0x1c4c4c287090e6a 0x21cc10d8b2d05e6 0x250448b880106f2)) (q (w 0x13444985ef0932 0x1de42f04499827e 0x20b410d88730ef3 0x70c2e789308f5b) (w 0x1a5c3bc887305e6 0xc443d683350e26 0x70c1c04779905a 0x18c2f0438185e6))) (q (q (w 0x2a344b4838110e6 0x27043898697132a 0x20b43bc89630452 0x13444985ef0932) (w 0x302421643818622 0x1342f780ba8933 0x173c4b145e18452 0x2d2c16145e18bc2)) (q (w 0x23fc0148c9112d2 0x26641b4836510e6 0x233402685ef105a 0x2ea161c5e11262) (w 0xb0c44945e18452 0xe04466836b0702 0xe062fa85e08587 0xb0c3bcc0dd1161)))) (q (q (q (w 0x1eb621f84f88587 0x11bc212860b0961 0x26c40d184de88df 0x68e3298aad0d4a) (w 0x66a258c9cf12b1 0x5bc6dc80b7012e 0xe8c03381d90036 0x5bc3a240978586)) (q (w 0x6c17a85d683b3 0xc14180809085eb 0xc1657582c08603 0x1614111841d144d) (w 0x182c2c68a268c17 0x1c3438c82230b0a 0x16364de87130d2e 0x31044b185cf19fd))) (q (q (w 0xc4c32984d310e6 0x1344a780dd1162 0x1c9426c8aac8c17 0x194c21983bf0e62) (w 0x10cc1df89ef0626 0x245c2848313000e 0x1dfc26988731282 0x194c5a1860b105a)) (q (w 0x253c06e88b10626 0x10cc2844745809a 0x21cc12187c90e76 0x182c416877f09a6) (w 0x2b823d7c04d129e 0x1cec6158bd31626 0x31443df87c90e4a 0x1d142f686b70a7a))))) (q (q (q (q (w 0x2d0c400877f0f5e 0xc4c2698873129e 0x13432980dd1162 0x1dfc343860b105a) (w 0x14f6269860b105a 0x182e4738a1712d1 0x142441647458a7a 0x1d1447f894f0052)) (q (w 0x90c35b8cd08a13 0x25fc4d48dd115ce 0xa742b38ad28eff 0x684048809f1b5a) (w 0x258c03e82490d3e 0x2d5457f80a10036 0xf1c0de80ab0dba 0x2df41ff814b077a))) (q (q (w 0x1c443bf87330de6 0x12e442880670746 0x20b406e88b10a12 0x1d1447f80290d0e) (w 0x20044a7853d11ce 0x13432c8941122e 0x6e26988730586 0x19c1d18b5505e9)) (q (w 0xffc47383bd037a 0x6c161843316fa 0x13425c88510d0e 0x245c40084d310e6) (w 0x14742e4409f9282 0x3761a384d310e6 0x10c42e48be70079 0x258c06e809700fa)))) (q (q (q (w 0x2b9c4de80df041a 0x1c644bf86f51322 0x27c39887330e6a 0x245c40084b910a2) (w 0x21cc161804d1282 0x1de426986870036 0x1f0204fc617012f 0x1f240b540dd9352)) (q (w 0x1ccc5e9865d060e 0x2004428877901ba 0x134c4398941122e 0x376026809f11ce) (w 0x926189865307a9 0xe1c27b80c71219 0x147c28d85190876 0x17243aa893112b2))) (q (q (w 0x14a42f685cf14ce 0x197c06f802d0422 0x26d44c98cd90cc2 0x1c94129897f1352) (w 0xb0c15287310e66 0x1c0be801b09ae 0x194c1898c4112c6 0xd8445882490782)) (q (w 0x21cc04b88cd01ba 0x245c4a0804d09a6 0x94e04f88e71002 0x196c60b836b1059) (w 0x26d44c9802d0422 0xf040be897f05eb 0xd8445882490786 0x21cc04b88cd01ba))))))))) (q (q (q (q (q (q (q (q (w 0xffc40089171282 0x239c269868704a6 0x13da183c04d013e 0x256421d8c170c5a) (w 0x84453385c90cb6 0x26d44c980df005a 0x134c43989171002 0x173c498800709ae)) (q (w 0x16d431343d58036 0x163c04780b30d86 0x7fc14b87010e06 0x1c3439287ab070e) (w 0x147c28d851907aa 0x17b42e787551262 0x3364330865f0a52 0x6c26b82c3054a))) (q (q (w 0x31044b1800702fa 0xf0c1e086530626 0x200448b89410492 0x1db4343825307fe) (w 0x22c418387a10de6 0x27c47380dd06c2 0x134c4398097119a 0x1c5c17a40b3809a)) (q (w 0x94c1ff80b30f92 0x22c412483c10786 0x239c06e817d06c2 0x1a1c04b88cd013e) (w 0x1344a089171002 0x20b204bc4d310e6 0x12c400d409f86ee 0x24c42e483670a1a)))) (q (q (q (w 0x31044b1809f0b9e 0x134c43986530626 0x182c026809711fe 0x36ba00dc09711fe) (w 0x286c55b404d8232 0x6e00d8778812f 0x3600a800d0235 0x1ba204fc35912e9)) (q (w 0x7542ce80b38a16 0x86c70040dd81d6 0x19c032847a83ff 0x21ec1ac896e80cb) (w 0x2522124c5c30b92 0x16143c642538b4a 0x32345ed42c38bce 0x2d82183c2fb05eb))) (q (q (w 0x170a1e0c9bd1742 0x17145ce43d584a6 0xef433a871906a6 0x141449f86790462) (w 0x250c1118311000e 0x21ac4a482530b92 0x3694389423187aa 0x12544c383350bb6)) (q (w 0xf5443582fb0936 0x12e6530800a8963 0x1c5c23a87891092 0x6c6e187a90e76) (w 0x88c118893b0962 0x24ac17d85c91286 0x21ac129849b0b2e 0xdac462831107aa))))) (q (q (q (q (w 0x21aa118c37711ee 0x250a258c3d506b2 0x8c44a284b10b92 0x94c2cb423184a6) (w 0x12c4286892a8963 0x2512269c231104e 0x212420c8a6919f2 0x2b8c06f80eb09de)) (q (w 0x1d343a587171436 0x13244628231104e 0x24fc2e489430446 0xf54435825309a6) (w 0x37c2f382c089ef 0x322c27789450a52 0x114400d8419009e 0x250c11184f70a2a))) (q (q (w 0x125c24a84c90b92 0x174462831104a6 0xf5443584b11256 0x134c49f8231104e) (w 0x144c49d404f86ca 0x8c4413892b009e 0x1ddc49f404f8962 0x2524198837b0a1a)) (q (w 0xa449d85971256 0xf54129804f11ee 0x1eb2027c231104e 0x3c23542318992) (w 0xb062a68019002e 0x6a1eac2fb0c4d 0x157400d41eb83d6 0x7a60f4801a88a3)))) (q (q (q (w 0x6a0f2c1e50035 0x156400d446b8aae 0x134e2ad801a8963 0x6a27bc5530035) (w 0x151c00d44b5896a 0x14662a4801a8a13 0x6a28dc54b0035 0x7bc00d41df83be)) (q (w 0x7b60f6801a83df 0x6a28ec5810035 0x15ec00d453d8aee 0x6e2bf801a8a8f) (w 0x7ca2a4c56f0ad1 0x343c4e941f38ade 0x154e2f5857c8a97 0x3102100c2170401))) (q (q (w 0x194c35242178ca6 0x18616280608aaf 0x13ba162c6490c65 0x209a2acc4c901fa) (w 0x22a4289855b86e6 0x19b4160893b009e 0xb062cb892b197a 0x157647b8029104d)) (q (w 0x2524104830710d5 0x117c1db8c270392 0x224046808b08b6 0xb041d588f708c2) (w 0x22a2160c04f1152 0xb04413804f06e6 0xdb4454425384a6 0xc1e17086f68583)))))) (q (q (q (q (q (w 0x7242a3846b1091 0x30429e4567837a 0x125416145698a8e 0x94c4a2849b092e) (w 0xbec2b382f48587 0x21ac1b988f7104e 0x13c454837106da 0x12562648b5e85eb)) (q (w 0x7c404882a11ad9 0x45c1a081b102ee 0x149c00a83210222 0x151c23484ed0ad2) (w 0x126200ac4cb0a12 0x13c16041778886 0x7c632385968363 0x45c533854f0ab1))) (q (q (w 0x23dc17d81811092 0x21ac0f880f10362 0x23404580890ba6 0x2514230845f08b6) (w 0x13c45482f504a6 0x173c16189428113 0xbd2044c0890462 0x156c044893f0a16)) (q (w 0x209a044c04f1152 0x22a417a83730a2a 0x226044892b009e 0x24ec1b683730ab9) (w 0x13e02788a90112 0x22640b80291105 0x20e1c187250105 0xd8440d83bf0632)))) (q (q (q (w 0x20cc3298371102a 0xafc14681970ce2 0x207411b83b30572 0x44c08187a700ce) (w 0xc2a045c10b0052 0x62046c26f04d6 0x234105863f0a4e 0xabc0c6807f00f6)) (q (w 0xefc1468082811b 0x232041c6530632 0x205404182bd032e 0xa4033881d1036) (w 0x20cc05f8a52811b 0xecc1b0808d017f 0xa43d38321046e 0x22c08981030216))) (q (q (w 0x4c2045c08b0512 0x6a406682f905d2 0xc641df8557155a 0xd441a7864b009e) (w 0x2acc2ca820b04aa 0x206c18c83bf0f9a 0x206c1df8083041e 0x20542ed8321046e)) (q (w 0x19c40e837106c2 0xa408981030f4e 0x1e9c05f808b0216 0x22408181130052) (w 0x141c40f40838216 0xc84604408b8216 0x23f408181130f32 0x149c3018720811b))))) (q (q (q (q (w 0x2342c985950b66 0x44c3cc82370766 0x146c26784670206 0xecc28d866d11fa) (w 0x22c085881f0a22 0xa1404c8b448117 0x7a4048829b056e 0x1e6411b83b303be)) (q (w 0x14440c881030226 0x23e2046c10b103e 0x5ec0ce409989a6 0x3134483409b8136) (w 0x18f435c87230f1e 0x22f418c85850ee6 0x64243851c817f 0x2f7c03f809a81e3))) (q (q (w 0x3c403383b30032 0x1e64046808b0132 0x207c28881030226 0x22404183710216) (w 0x2dd41b140838216 0x46a045c2f30436 0x2dd419d408d82fa 0x13c54e409981e6)) (q (w 0x3c60278a648137 0x219a081c04f15c9 0x13c3464113809e 0x4c602787528237) (w 0x1ab20bdc04f16d9 0x13c0474181809e 0x63602786ae811f 0x1d620c8c04f0d21)))) (q (q (q (w 0x13c3a84197809e 0x6c6027868a8353 0x118a0f8c04f0e9d 0x13c2db420b809e) (w 0x94e027886c841f 0x27c2135c04f0ea9 0x13c602426f809e 0xa2602783c8850b)) (q (w 0x136214dc04f192d 0x13c67d42a1809e 0xae60278cae855f 0x112a15fc04f19d5) (w 0x13c68142c1809e 0xbd60278cda8587 0x1b7217cc04f19e9 0x13c2ef430b809e))) (q (q (w 0xf26027862e8677 0x103a15ac04f0569 0x13c614440f809e 0x8be027822e8887) (w 0x2aa225c04f0941 0x13c67b40ab809e 0x117e0278b8488b7 0x1792230c04f1311)) (q (w 0x13c2614463809e 0x5ae027816a88cf 0xb1224bc04f0ae5 0x13c30642c5809e) (w 0x21602780848933 0xe2a24dc04f09bd 0x13c3cd438b809e 0x109e02784268943))))))) (q (q (q (q (q (q (w 0x2b20bcc04f02f1 0x13c0fa40ad809e 0x68e02781a283eb 0x1dfa261c04f0b19) (w 0x13c13944cf809e 0x143c25888f8809f 0xd9c28288fd1666 0x19a447d85cf11ea)) (q (w 0x1722139c3890b92 0x118403682891672 0xab414882930d0a 0x1c4c38c87090552) (w 0x2ad45f4821b0e1a 0xdac0058863117a 0x207c2368a5f06f2 0x3e407d80f31082))) (q (q (w 0x176c47887e901d2 0x23e428b85fd1106 0x2a52036c2730bf6 0x23e42e785c906ce) (w 0x3a668e82730bf6 0x97c5f4821b18ed 0xdac2e48863117a 0x1b4074881f06f2)) (q (w 0x228413985fd1106 0x3a635a88fa80db 0x18c44d406d80da 0x21ea139c2fb05ee) (w 0x362a144c0630ba2 0x18a21c4c6fb0386 0x226c10d83890f52 0x24b21c4c28904e6)))) (q (q (q (w 0x9cc194446d8b9e 0x70c23643298712 0x9cc014888f0436 0x343c06f8d9e8713) (w 0x136610d87e7067a 0x222428689cf1121 0x173c1b384d909bf 0x1cec38b86fb0712)) (q (w 0x9cc14483290f52 0x343c29e432980da 0x173c44484ab0713 0x37c4fd44d98946) (w 0x12ac2ce8d7b108e 0x86c251838903aa 0xa2413984d90b9e 0x1aa46b4800a8513))) (q (q (w 0x152c426807314be 0xcf401380eb01c6 0x1c144bf8203055a 0x12ac25681c30de6) (w 0x86c2e7892d094e 0x1fe4487888f00c6 0xa4194828912ae 0x2162013c06d04e6)) (q (w 0x19a42b18d0f01ba 0xb9a06ec5db1136 0x19a4335837b0ac6 0x176c09f80dd0412) (w 0x231a013c06d004e 0x4c206ec4f70a12 0x5a071c4250e82 0x3ac04542738aca))))) (q (q (q (q (w 0xa26102849e8117 0xf0c10781690709 0x9414784430146 0xaa41568a4f08f2) (w 0x1a5c384899515fe 0xc4c38687130e4a 0x9611189e50f12 0x26ea0b4c91912a9)) (q (w 0x78433c420f8ca6 0x255465e87b085cf 0x179c64e4329873a 0x25441e1c2fb16fa) (w 0x19b41588174894f 0x129c4aa832902d2 0x19d43048245048e 0xdc44378679077a))) (q (q (w 0xac61ce836d11f6 0x176c28c8c9d1975 0x255419481690cda 0x19e41de86750c12) (w 0x23ec17d83731052 0xdc4437839d06da 0xef433a86090786 0x23ec1b8886f0cf2)) (q (w 0x1f942e4416986da 0xfe43988719134e 0x21340e4816912a2 0xd141b98829170e) (w 0xef41f188c90562 0x19d433c88fb0c12 0xe741b8836d10de 0x14643364169863e)))) (q (q (q (w 0x5a60b489568563 0x19d2194c43f1665 0x2df434e43e38dee 0x1cec1b088c9077e) (w 0x238c329865f0f92 0x165c496443f82d2 0x13661b688fa894f 0x32042534527887e)) (q (w 0x21bc1df82fb0092 0xd841b888fb1192 0x72c0b488e306da 0x19b428c83731052) (w 0x1ec4494884d076a 0x129e29389550c02 0x129c69b843f12a9 0x2b545be443f89b2))) (q (q (w 0x149e18c83bf094f 0x21bc29383611191 0x17241b688fb06e2 0x238c69b895509ba) (w 0x5a621f85db02d2 0x118221fc2510cf1 0x6a26ec16302ca 0xdbc41445598946)) (q (w 0xfea1b7c9570412 0xc7414243fb98fa 0xa040e18cdd0146 0x2e6c2d38c070eea) (w 0x286c37a82ad08f2 0x1ccc39a87190e0a 0x2df410f85eb0e62 0x27a417b87f9121e)))))) (q (q (q (q (q (w 0x5a41b088c9111e 0xdbc43783731052 0xc7626c895112ae 0xdbe28c84b10f61) (w 0xa6a231c4631ac1 0x269c37a834f0046 0xc6c39887350e32 0x325465d80a10c72)) (q (w 0x75412f83bd03c2 0x1c644f482388047 0x14346ae894d0de2 0x97c2e7892d06ce) (w 0x21bc4ab81691a46 0xd84464831d06e2 0x17241b9882906da 0x11bc3144169863a))) (q (q (w 0x8e637289950b4e 0xfda14dcb330795 0x32fc08d82e9078a 0x3fc3ad42e99906) (w 0x374471440ff8212 0xc4017833c863b 0xc66388974805f 0xf2e1df83191605)) (q (w 0x1aea26cc0e705f1 0x88c582455b80ae 0x159e0038af68abb 0x22e41a783c71679) (w 0x1d6a2b7c1290ace 0x12342eb847b099a 0xdcc41a45738766 0x15ca2bdc1d50aef)))) (q (q (q (w 0xfbc0e4885908d6 0x6f42bd8373106a 0x15ee11288868ae7 0x165a2bec5971271) (w 0x1dac3898995151a 0x143c49c8377106a 0x28244b785db0446 0x19ac65e8d450a32)) (q (w 0x255c58289750cda 0x25d42238b9f1b2a 0xbcc65988b88aff 0x25bc1b2836d11aa) (w 0x111c5cf85cf0b2e 0x19ac2ed857f1136 0x24c4b7457f92ea 0x226c18985cf0b2e))) (q (q (w 0xeac1d788ef1172 0x15fe4ba857f0736 0x25822c0c6951379 0x163e41a858d8a1a) (w 0x3dc2118dd51619 0x164e06f8b0081ef 0x46c07887470095 0x28aa025c12b0252)) (q (w 0x2d62077c22101de 0x3232094c97f1436 0x132c6a245b385f6 0xe2462e8669090e) (w 0x25d468784470b32 0x34e06a80d28713 0x37aa06ac1190a01 0x14de40e88130a6e))))) (q (q (q (q (w 0x242080cd0f0201 0x151c2b48a37175e 0x6d60da80908b6b 0x35422dbc3070cf1) (w 0xfc5698abd017a 0xf4145800f0bfe 0xfe1d1843100fa 0x6a05ec1e50a8d)) (q (w 0x101a145c1ed096a 0x19e412881e105c2 0x9462b485470cea 0x2121ddc2a50775) (w 0xb62042c9a9063a 0x28dc048431d899a 0x343c33941ed83da 0xb342a486ee880f))) (q (q (w 0x16145db44b586ba 0x17964e689568bbf 0x17fe4b787391171 0x180e48e8a1d1581) (w 0x57e0b2815f04dd 0x182e27b8509001d 0x17ac5468a1d151d 0x185e2e286748c1b)) (q (w 0x151a316cbd910ad 0x3624276462f8a52 0xdac40b46338072 0x2cec19e80eb0c8f) (w 0x192e44a89bd10fe 0x192c68b815b1101 0x176c349878b0e2e 0x3244444465b912a)))) (q (q (q (w 0x197644188170b2e 0x1064583861f111d 0x265432e8597149e 0xec43c487130d2e) (w 0x176c68b88391102 0x187e32d8b3b112a 0x55c5f48b250a8d 0x1064583888f09e6)) (q (w 0x19742cb8889149e 0x197659d88950bb6 0x19ce3898995149d 0x322c343c50d1121) (w 0x165c4448b07111e 0xddc40b86730832 0x1a5c4ca86e50cba 0x196c30f864b0e26))) (q (q (w 0x187e44a86670bb6 0x205c325c2091135 0x196e1ba83791106 0x205c32583751105) (w 0x317232ec61f10b6 0x17c45ae46739a1e 0x1cec38b856705d2 0x370c3cf87a90e32)) (q (w 0x17244f484448be3 0x21f41ac88950d17 0xde442d889b06e6 0x1a3640b836b10fe) (w 0x205c34683771105 0x16b4259872e8d1b 0x388430f810f0b56 0x216c6878101183a)))))))) (q (q (q (q (q (q (w 0x1534549410186f2 0x3252087c5ab111a 0x158c41c81d113d2 0x36842e4810f0cd2) (w 0x2232259c3111136 0x16ae3348d390abe 0x12cc2d5861f1985 0x2fa41b9887d0202)) (q (w 0x1a3444c83771106 0xdac43f837910b6 0x132c62e4101902e 0xd6443e44b38a9a) (w 0xde442d83730b57 0x226a2d6c8171132 0x2254346c5c90b4a 0x114405e45ad8b5a))) (q (q (w 0x1c6c4bf8b1d1072 0x216c2e489e91672 0x226c1b5887f06f2 0x205c1b9887d0b5a) (w 0x223205ec101111e 0x1a4633485190962 0x114438b8b1d1071 0x187c561866d0f16)) (q (w 0x165c44486910bb6 0x2f444a8da70986 0xdac1b9887f10fa 0x223c1bc885b0fb2) (w 0x2f640b85ad0202 0x16b64c287350f09 0x173c2cb84c31129 0xdcc43e850f1112)))) (q (q (q (w 0x1f6405e864710fe 0x223c40b837910b6 0xd9c26f40bd8202 0x223c44a85c90b9e) (w 0x40605e813f0112 0x299c4488be9040d 0xd045ec888110fe 0x187c43e89c706c2)) (q (w 0x216c6878e21183a 0x4fc044888f0c96 0x4042cc8883017a 0x1cdc1de8bb289bf) (w 0x191e0e489dd024a 0x165c67c8cab1111 0x8342798af90832 0x20e4706846b022e))) (q (q (w 0x2ab4095800b0c8e 0x224447836110fe 0x216c5f4889b027e 0x179c44180bd0c96) (w 0x1a7626f88990202 0x2da2d5c5ab1131 0x385c0f0846b022e 0x277c32386791072)) (q (w 0x132400584fb0242 0x1a7443f8891155a 0x2fa42f385ab06c2 0x224447864b10b6) (w 0x220c44d80bd027e 0x2de08084df1132 0x273c080c513111d 0x147226fc891017a))))) (q (q (q (q (w 0x11ac64584950906 0x18cc27d449583d6 0x3ac57186950a52 0x4fc26484951072) (w 0x1a1c44a85e710fa 0x21f46d38513111e 0x172224ac85b088e 0x143444884470152)) (q (w 0xdd443f836d092a 0x40405e80b706ca 0x32643c14495817a 0x22542c28ce31136) (w 0x125444485cf0b2e 0x21f4188837510b6 0x2dc1b2887f06da 0x388432e8c1c892b))) (q (q (w 0x1f642238179111e 0x125444c80bd027e 0xdb443e82230b32 0x18ce05b837510b6) (w 0x22241b3850d09bd 0x43a26fc0bd0c66 0x22240808c1d0bf6 0x2f426f88950b9e)) (q (w 0x125444c836510fe 0x1a4444c4101816e 0x3884447410f892a 0xdb443e861f0a26) (w 0x196c42d80bd0b92 0x226408085971112 0x2de08780b7092a 0x2d84554861b0d25)))) (q (q (q (w 0x265428a88890b2e 0x1c3438989a70d2e 0xdd442d8da715c6 0x1a3444a80b701d6) (w 0x292c4474101817a 0x20e405e80b70a22 0x3312080c4bf0202 0x21f41d5810f8d1a)) (q (w 0x12443f41018202 0x7542cb836117d2 0x220c325885b016e 0x8f444080bd0202) (w 0x13f2087c659021e 0x43c444823d97d2 0x192c42d889b016e 0x43e0808883017a))) (q (q (w 0x1ea41d5c73b0ec5 0x1974334449588e2 0x12fe41c89eb0ac6 0x216c44d823d016d) (w 0x2f408088830c96 0x369c6bd84be847b 0x8f444485cf17d2 0x223c42d810f10fa)) (q (w 0x40444180890c96 0x162a044c0bd027e 0x21fc70b831f0046 0x30d41b081f50016) (w 0x165c44a85ab0b0a 0x226444288890b9e 0x226c05b81d50112 0x192c42d82fb0052)))))) (q (q (q (w 0x226c42d8241017a 0x8e05b80bd0c96 0x2da080c25f0acd 0x159a05bc0bd0a2a) (w 0x225412f8ce31aae 0x22444c85cf0b2e 0xdd442d80b71112 0xdb443e836510fe)) (q (w 0x12a087c0231106 0x269c38b810f01de 0x1e0c3c582eb05fa 0x97c67185e715f2) (w 0x173c2cb88951b4e 0x216c43f887d000e 0x22241ba836506da 0x1f640118883016e))) (w 0x22444c80bd110a 0x1334144838c8047 0x19b2044c4ed09e6 0x2de26484ed0682)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,974901),(4,66497856896837970941870227),(5,1523770),(6,810737553594581141),(7,14631403653),(8,729663412841750553),(9,64381277328689901643726876),(10,1148538315798388832),(11,14631403667),(12,14631403683),(13,13959954528),(17,1409068),(18,17946626629894065510107665866214940700),(19,5132016670644249576370364234506265),(20,5704785945),(23,169329421623301),(24,1144031415488454780),(25,1148556447806980121),(27,125357748953229),(28,120960574963845),(31,38053472008014293418654931751623884933),(36,31132238197548901296578592),(37,32702415019453965663736731078552021874792435073028),(38,959369537115234437),(39,119697676230352541602906178),(41,15237506057472110420009),(44,1031441425207042221),(47,9740205143287027277828),(48,202317387784239),(49,140192094945305),(50,990909028560642205),(51,102815948365981),(53,66498742336053757865033852),(54,1139536612692492352),(58,1441292072853569568),(59,7859168762146088919197),(60,9335011880180466909224),(64,544755279439118144216222564484),(65,7084364962158684577836),(66,1032535084664186336395477229574),(68,544757999596071327515026956436),(69,2693463350283608498201),(70,6641512495602214141981),(71,1823983139865886726),(72,11678236816),(73,463926290513543213),(74,463926290647785517),(75,1878068671827189796),(76,210471871530302691900901326873),(77,19042721724462630468452358),(78,846779546229547167),(79,1144052850595635241),(83,1148512467341869081),(84,118211795812455),(85,29015916919841163728584713),(86,3457018417210540125459527992799029747859374084),(88,140200686117008),(89,53330676351001),(90,1139527816330936360),(91,1139531666433941685),(93,563009333827641380),(95,3894673290951458582251956160913449),(98,8412670144302153113621),(103,124824616366432827151122451),(104,7464639820250982215698996388921368),(105,855787295843983507),(106,9335083942723381010565),(108,77076917049169904617586839),(109,864791196094234649),(110,995412627851837494),(113,262470492258837264976979705860),(114,4612140917727840100400),(116,1139536612691705920),(120,163424709612943488351884935172),(123,881516070392514679995069865989),(126,119861063262405),(127,1144003376331301013),(128,11437445226701668032534),(129,2324550989006577582086),(137,309517956370640773950334025734),(141,1783450743219552262),(142,4612122903329330618397),(143,139651399295001),(146,37782916652445147303510038),(148,1878056574514536484),(151,1711436584387452957),(152,1783483732595408962),(153,14429659283),(154,11068393247788337758237),(155,819742003801809042),(156,963857191877664914),(157,963870386419859607),(158,30528955996465791177760813),(160,1441292072853413913),(162,119997251088368066158075910),(164,3984960646211776692265),(165,175926222970927),(166,8043627195683594150051),(167,4612140932571649671200),(169,100066363891861),(170,125358956970084),(172,463926290916220973),(173,3984960646212179370025),(175,2150123604822501389363800002658310),(180,14228562004),(181,7708107968794144530410048858595334),(185,1387164214258737197),(186,8154447272264659714180),(187,8449577176790069559398),(188,17115859179572330054997606062190960646),(189,163424709428498565612926271492),(191,3800322043400073617449),(192,1751925545827958790),(198,1765436344710070278),(199,11437512780695071825939),(200,1841997538375368710),(201,990909030104211613),(202,563000534916046868),(203,1837526928123854914),(207,11437445232199628939305),(209,170159129985684600992166132798790010339334),(212,1769972933713297474),(216,1806001730732261442),(218,105015038714000),(219,32642952709671524061315084),(220,10256772556582583205911),(223,85837127659277656353087508),(225,10920801280799883427865),(231,15975173135896802664489),(233,8412580083309285474341),(236,64382236712511820130320531),(239,88521357631584),(240,140200551866512),(242,88521223381088),(244,88521223315552),(245,106113677893728),(246,95668317397088),(247,106113677795424),(248,1751958535203815490),(249,7084274890716094791777),(250,170157966951800153142146375750606544674841),(251,2028404381750012643538557139468292),(253,1878069770868596777),(255,2398315445104255696904),(256,1022569000003632902621381337123),(257,90673421260580225223573545),(259,26296534919090384597655577),(260,140199074471961),(261,1824016129241743426),(263,4612172457768638652436),(267,4612140914428902522921),(270,15385147566807594008612),(275,7859155248048000762003),(277,17047134262),(279,53171270007002193249724695823788646406),(280,118211795820646),(281,10920927384338228887560),(282,1333121018059104294),(284,70617428026403755383115392957418700804),(285,4612122918173140164633),(289,208915598630997),(292,139646366171189),(294,1026919682631073957),(295,1026915284316102803),(296,140202498064480),(297,118790096313830843708096548),(306,130307430506668),(307,10847144912193109418018),(308,1657385140911210513),(309,262472305979671137239836409884),(310,14430150825),(311,262470491963644309505084358662),(313,9335083945471086141587),(314,1950114167948484653),(321,11437445230550092947478),(322,51509978324425546537373823031492870148),(323,1139527816599535680),(325,110511187435616),(330,119860458881048),(333,986406529183170712),(336,427414925790639929054189556803002207272983),(337,89464606319615910372253732),(343,53171270007002193249724695823788670982),(344,139102919295072),(345,71636086715060426458071173),(346,15089873537195483340806),(348,188180789725234124029280960516),(349,11806353092075116109849),(351,51176616607988650182734148460234194948),(352,163424709428498568361369796612),(353,2535568624824347347112648862203910),(354,487335859104958818182990511001542955548681),(355,9335119975916029411356),(358,112710814679172),(362,9335047913376606036052),(364,116009349562500),(366,16040419431),(367,1031427131153162388),(370,1445795674628628528),(371,17114292368),(372,119695462494940364083109894),(376,10920675176161690656776),(378,7707625161601091249870353375412230),(380,262473817026188621641226010630),(384,97318390276254),(385,1333094629780037670),(386,37782916814591226429079572),(387,16040583271),(388,105564995944616),(389,237698391407338813264566026246),(390,762647535842285814455130685465),(398,117112149655684),(403,4462669919043212228917087532515491),(404,995415928602173542),(407,981896881436541108),(409,119860459012136),(413,14610114065644726231046),(422,102266795630643),(423,1396149973036613654),(427,11806353092076055748637),(428,68726255165481),(430,120407396073604),(433,1387137825308483604),(435,13423403111),(439,1139532215987470420),(447,886454532660837893746031140900),(448,68726255165485),(451,11585104749883287748634),(452,9371905324341581840457),(453,30829600855720030204313616),(457,963869281203159065),(458,8412674679794329354372),(469,1950111969327783961),(477,7084401006900703100973),(480,4058747622506749141033),(481,4612181469916098445353),(484,309054435489309510021877967085213273018297121681571846),(485,3210026235240525332505),(487,85768752660508),(488,4058644019924580040736),(489,1878170376182603821),(490,1657385141381111849),(495,846779546565206189),(496,1139540462392574016),(497,17114185831),(500,13209017231312645709865),(501,17114259615),(503,139652205051969),(505,732918538042295384257480433689),(509,1661864000788758560),(514,58337607591929471877439634),(515,1139540462392541280),(518,1860053724232704050),(519,30529029805961730265759748),(520,108312768168068),(521,109412279795844),(522,124805442584708),(523,106114751766686),(530,11953868503918762827780),(531,123324453689205225219964973),(534,125908712857797),(535,97867407704196),(537,1441187618846335017),(538,14647039066893768007684),(539,959366238378934421),(542,179226167279687),(543,17114259600),(544,14362935495),(545,2804112281281264459785),(546,3800322047248498597929),(548,31133566426172603503026196),(549,6247232241761881723086555094056966),(552,139103053258848),(557,14462540113055049785350),(559,1072086601833347573243160272902),(560,262470491963644302907209203716),(561,1010273924621856611163716468781),(562,8117526748223207784580),(563,7708107968794513469805570184945670),(564,990909030104211618),(565,121510330343520),(566,125908309147720),(567,29017319088586640263872516),(568,1657464857115041840),(570,1441205211434975261),(571,269896318663066720822047588356),(572,107605466447052119063502884),(573,990909030104055965),(576,128452353245149422426816524),(582,959366238043398301),(586,77072599997581419688042521),(587,421969742433686649593598532539770254524420),(588,262470491963644311155090112518),(589,237704134395291305010513772550),(590,114912656949392),(591,108312969625746),(592,63140865363456567636623088149843804166),(595,3800322047248498573353),(599,1387164214527172653),(600,139103053652064),(601,1139536064748888264),(602,76170185678365949615439969),(603,140200014372922),(604,139102516387898),(606,940928126220059082455077281833),(608,983017480915911197966488092676),(609,255046176605927825665819869190),(615,1032479774832113866773736267782),(617,121509793472608),(618,1612353544966168646),(620,17614319690371376648154070331187961862),(622,2150123604822501335320604474130436),(624,9335034389382376636596),(628,188188647669256628425568886788),(634,139102516641970),(635,121510330736736),(640,9335083942723380740229),(641,3800277006303952740393),(644,121510733455456),(652,139103053766752),(653,121510732996704),(654,120960239009888),(656,128150638308093626264731674),(659,463906499706937385),(667,64380908375745644525223960),(670,14765654112),(674,125359560605799),(675,14765260896),(676,9298154428527721807969),(677,1139532208202743836),(681,13134536690777708732461),(682,1139527816666521696),(683,4612172441275964211226),(684,10738204753),(685,1333088032240377873),(686,1144020415002517541),(690,1139536613564973213),(691,1396146124611698710),(692,14765138016),(694,1648378493627318318),(695,11438125270244394262553),(697,1144013822764785697),(699,17047134232),(700,202864257908784),(701,10920927377740957687813),(702,17046487112),(703,139651467190396),(704,309517654545131328007672504356),(709,9408695264887715545191),(710,139652338622489),(711,139652339269705),(712,15235342438),(713,842272647731773461),(714,15235047526),(715,1646694),(717,208915598630941),(718,2398315445104255696916),(722,2089063),(724,1387138925356883993),(726,1391665615533842461),(729,202864257736736),(730,140202497744992),(731,17114718311),(734,9408686257138100396095),(736,119997251088368065889673222),(737,1384550),(738,16040648806),(739,9924807708507631837218),(740,1876070),(741,140203772993638),(742,17114341479),(746,140202162569399),(747,66498779238551853317988485),(751,13134545706773861965860),(752,563009333827641389),(754,116561186054228),(760,149740359815441144827675346374174869594118),(761,14020088513049668526157),(764,85837312243812533516058644),(767,13135225820142959427687),(769,31133566534268890969972781),(770,1022438076323635401),(771,138554371711148),(773,121510330146912),(774,4058747622507420164132),(776,9335119974268372779052),(777,118210990096486),(778,93701159931524692765384726),(779,17114390630),(780,3800322043400073584676),(786,9298154421375527026716),(789,846776247359135892),(790,6973684497164993396764),(791,10738204765),(798,15938536383717355175986),(806,1441187617906696224),(823,1139531665762648237),(825,9335079439124156448864),(830,14631403698),(831,13208765037980454543458),(832,402910274813403923555219794054312712437766),(833,14499438098204019703812),(834,14647012050793696116740),(836,208915598516253),(837,9408870837644358492201),(839,15089733908562725355524),(841,13134568225872584024105),(842,11400650846886330859556),(843,3481897),(844,11400650838089163898900),(845,3547421),(849,3252489),(851,139102919499797),(853,6845693992),(856,129660319644891343849947155),(857,208915598680155),(858,1139536614101876800),(859,208915598581837),(860,15385134061506068627506),(862,139103590260893),(863,3481959),(864,1703885825068828578298268649308164),(865,1333105624627855377),(866,3252503),(867,1711436585126076507),(869,3449113),(870,3514649),(871,30528070435645666550423577),(872,1441187618577834016),(874,3416349),(876,3514653),(877,2531625),(879,208915598680141),(881,16949360856853033301863918540675104772),(882,3481969),(883,68916520206332116814151783),(884,47283362398233),(886,1333090231464960005),(890,3449129),(893,3547433),(894,3186987),(895,3219755),(898,3416365),(900,3481901),(901,3547437),(903,32644576126734451198951449),(907,3547445),(908,3383607),(910,3449143),(913,3547447),(914,3383611),(917,1657393387718156329),(918,9297978736455878959163),(925,3547457),(926,139103523274797),(929,959366236768223379),(939,756693807639068712),(941,139648849559684),(942,7464194158209324258287834796113936),(943,761163866054238253),(944,139102986444987),(945,1441205211434917913),(946,175928370536465),(947,563000536325267497),(948,196266382737444),(949,1387155418031357977),(951,1026909785281298532),(952,267425576998862690459324809241),(953,864791192000061504),(954,10920688689159931633669),(958,13134536690777708666921),(960,4612140908381051625480),(962,1441205211434917917),(963,3449189),(964,1387164214527172649),(968,3449191),(969,64382236712521716808835174),(972,864780198695960640),(978,13577952109486422892585),(979,729666712316706840),(982,118211594494054),(984,119860996178004),(985,1396149973036736534),(986,8412471988114417819676),(987,990909029164671124),(989,139102516519069),(990,1026913082406707240),(993,124826092412248034099478578),(997,527425932905113608858195280020),(1001,14647012061241271173124),(1005,139102986395821),(1011,1441205211434975257),(1019,1950287893604245549),(1021,2548021),(1028,279253417023684628),(1041,66801010702470958015553683),(1061,119860458913820),(1099,1441205211434950681),(1109,119860459110452),(1120,13577938670708035428397),(1132,1042421682784182024677563334681),(1134,208915598762029),(1145,415961757322706005379592093700),(1148,119860459208768),(1157,8449563617055335612444),(1160,10920927381589718278152),(1162,139102919499924),(1164,139104060137645),(1166,13577258555143807836205),(1170,195720251220004),(1178,1139527264494059564),(1182,117111142907997),(1187,13134644787066249257001),(1189,170428463505415),(1211,175926223028269),(1213,1612345298024587311),(1215,3416373),(1216,1445687919536087081),(1217,208915598770235),(1218,3449141),(1221,864796144299327633),(1224,169328482099220),(1225,169328750534692),(1226,3481957),(1227,1144053408404865052),(1230,139102986543277),(1231,17113669695),(1232,2398292924906760044552),(1235,3383655),(1236,3416445),(1237,3121473),(1238,1139532216055365696),(1239,139104060186811),(1240,4612235516959917588512),(1242,169328750534676),(1243,3514709),(1244,3121461),(1246,1387164214258737193),(1248,1387164214124494893),(1249,1387137825644060713),(1250,7859159751647963676829),(1251,1139514622123343916),(1254,17114341559),(1255,14430150854),(1258,1657439569220304944),(1260,1139540462392541341),(1261,14430150806),(1262,1441187617638162457),(1265,228702781046816),(1266,554002134572900388),(1268,2089023),(1269,139102516641949),(1275,2548009),(1276,31132238197548901095252000),(1278,864790095777169463),(1279,37782658411531216999448588),(1282,1139536614571606189),(1285,1139540462862344365),(1288,1711436585125978141),(1289,4612149944717901447209),(1290,120960977641620),(1291,17114341563),(1292,125357278396474),(1293,3416421),(1295,13614183541548704366604),(1296,37783433354926297895436300),(1298,1396149973036736550),(1299,3726683693039898501156),(1300,30528992813381748808515604),(1302,9298149886439818182740),(1303,1387164214124453908),(1304,208915598639163),(1305,1711436583582261277),(1306,11806208973589176516640),(1308,16980222149),(1309,16979435613),(1312,139102986444973),(1315,1144053408338255930),(1316,139102986444957),(1317,139102516682909),(1319,13134568224770857803817),(1320,255032272778388115965983621140),(1324,6085460710890110692861538700902412),(1325,139103053717532),(1326,1711436584656273453),(1327,139102986395805),(1329,121510330073116),(1331,120960709206164),(1333,93096659790488945385873428),(1334,1139536614571483293),(1335,15237708729900702588978),(1336,138550747037720),(1337,100615514914840),(1339,1387141124380196884),(1341,11585104753182225391642),(1342,1031445275242733716),(1344,208915598639155),(1345,855787295844180131),(1346,553998284067610660),(1348,8412674679794329493652),(1350,1603340847884836900),(1355,124259244089522),(1356,1139531116543770772),(1361,37783433354953237272592409),(1363,170978420703280),(1366,4612172442925231693872),(1368,562985691509088301),(1369,11437445230550093021225),(1370,1387141124380270633),(1373,11437512782895236112425),(1376,1603338098971156525),(1377,13134568224771998818340),(1382,250085953230210760012963512345),(1383,8449455562006669402260),(1387,208915598884965),(1388,1603350193599430724),(1390,11437373172956055093273),(1391,563009333223882800),(1393,11363649243207575085076),(1395,169328482099236),(1398,117111143162004),(1399,139652809531549),(1401,7859195784293474664596),(1402,1657384041869320233),(1404,32644797613767974040444964),(1405,824256598410518567),(1406,17047298148),(1407,10920927384338698674184),(1408,842272647731773588),(1412,1711436586065600541),(1415,139103590375597),(1417,237708969987889299084955287558),(1418,1711436585126076501),(1419,2398315447853504561184),(1420,1603336998922854436),(1422,1387155418165714973),(1424,17114292407),(1426,1657384043010400304),(1427,208915598639149),(1428,169334790332466),(1430,1387138925357015081),(1431,1026913077574344741),(1432,4612172462718655569956),(1434,16020112000496532172603412),(1435,8154447273364238590130),(1436,11437445230550093045801),(1438,17047134272),(1444,1657464863356223536),(1446,140203706032315),(1447,8412471985915394564120),(1448,1657385142790258733),(1451,1603340847750209572),(1452,13135468944696331903012),(1456,13208364209366676987945),(1458,29319587364910404303454237),(1460,32644797613767974040477737),(1461,13134568225872583958569),(1464,94912114086816707875545129),(1467,12752158772),(1468,900825484295143449),(1469,138546787434568),(1470,175926223028265),(1471,15385147566806989709348),(1473,1441187619047579689),(1477,1441187619047546912),(1478,1134975282664087577),(1479,25692072022793869227982877),(1483,1445684620799877161),(1484,2398355981899552628777),(1485,1603346895064113193),(1487,17046241320),(1491,911234489611508778457467584558),(1493,90673421170501635002310673),(1496,1135023662652006425),(1500,2089071),(1501,900819986736922649),(1502,202327253155888),(1503,1135017065582436377),(1505,1387155418434150425),(1508,105559961960512),(1511,1603406818917769252),(1512,1139514620110077996),(1513,1441187618846269481),(1514,1441187618846138393),(1520,1441205211435089949),(1521,1603340847750127651),(1524,105564659392553),(1528,1441292072853545001),(1530,1441205211435089945),(1531,138553096503420),(1532,1765472083938951214),(1533,11437512782895235981337),(1534,1148517970739388562),(1535,10920927381589449711621),(1539,10920720216006859235363),(1540,124259512541362),(1545,11363649259700249575429),(1547,1441187617638129681),(1550,139104060350560),(1557,96725650673923516201844767),(1561,1603340297994346537),(1562,37782658542144952981594137),(1565,13134644785966536302633),(1566,169882935853115),(1567,4612235516959112183844),(1570,10920801279150615986201),(1574,886458769287655812822064316457),(1575,64383048193591433140936802),(1576,4612172457769041264672),(1578,124808865546388),(1579,14499438109751106387972),(1580,463926290647719977),(1582,9335079442972648554696),(1583,30527775287741587044827177),(1588,1607831799772512281),(1590,30528513220551081382453256),(1591,119997251088368065889640454),(1592,139102516584605),(1594,176480005865580),(1598,3023169),(1601,1441205211435032607),(1602,1135009372893569078),(1603,1657385142522028080),(1604,120960574709908),(1605,120960709206212),(1607,1139532212296941592),(1608,10920801290145732263961),(1614,176478999117872),(1616,32644797613773472068378665),(1617,3136225745947647483926),(1619,14315015690164528848900),(1622,13134581735571753148452),(1626,125357748715623),(1627,10920711208807604494344),(1628,990909029500035205),(1629,11806353092076257017881),(1630,16980222140),(1631,1441205211434917905),(1632,1603389776487817314),(1635,139102919499964),(1637,8377167543997992023902489911115814),(1638,954846687443263509),(1639,117112082825309),(1641,176479871082532),(1644,25502392427),(1646,207996898847158477818741964804),(1647,10920927384338698674214),(1649,13134644787066249322537),(1651,13135468948546837192740),(1652,4612140911130032021512),(1655,990909029499961477),(1657,175926222757905),(1660,1603350193599184932),(1662,10920936398135492943908),(1664,11068816619138860818468),(1666,9335119974268373672000),(1668,4612172462718655569965),(1669,107606942186586264648130580),(1670,11363649242107258019859),(1671,139103053717600),(1672,64382716332372881547886725),(1674,120960977117331),(1678,963875879078330393),(1679,1603350193733672996),(1681,954868685662224433),(1683,139654956810397),(1685,208922041360492),(1686,7859204771695882215448),(1688,17114259514),(1691,139104060088493),(1692,139104060399829),(1694,9335119974267702583350),(1695,14430027955),(1697,1657385143259897873),(1698,17047437516),(1700,2398342472200383283220),(1703,76774906955189633609343124),(1706,31133566412661804620914708),(1711,139644688310297),(1713,1711436584656314445),(1715,983017481616946025062514106374),(1720,195720318328899),(1721,1878069770264682516),(1723,1445711009414553641),(1724,30527775301252385926938665),(1725,2398315446753187569689),(1728,1396170314471628838),(1730,1139532215987970132),(1738,139654957015228),(1739,85837127704314202382565381),(1742,810740296265924657),(1744,139103590588621),(1755,130307430383661),(1756,121510330343571),(1757,1148520721598955670),(1758,1387155418165714969),(1759,92918933520408),(1760,17047150616),(1761,13577299087540454170665),(1762,11341824024),(1764,7971754532725210340484412470247428),(1765,202326045212720),(1768,169330495365139),(1773,125908847075476),(1776,1612353544697692167),(1777,1441256888481456169),(1778,7859128216003466666008),(1779,11843264599019292565545),(1783,3800484176835083935785),(1787,1441187617638162449),(1794,1391679362986172466),(1799,3726535061606871859208),(1800,8117553796211532824727),(1802,963856087063429145),(1804,255035295314320597772304359449),(1805,1391648022005620768),(1808,139102516641888),(1810,1387155418031357981),(1811,1387155418031431685)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5418b802f08ed 0xbe19a8b5919ce 0x4c205ecc17057d 0x1a242cd85c119b2) (w 0x84016827c81df 0x193c3288130805b 0x4c670884fa821f 0x3f211eca1b005d)) (q (w 0xf1c2254241942a 0x1cec22f8cf30296 0xf146c042898e2e 0x269c38c897b04c6) (w 0x10ac08c84ee84c7 0xc56235851c857f 0xb62225c2290b4d 0x2a6427882730032))) (q (q (w 0x1192139c5630a02 0x16bc0b889c50642 0x3541398081085a 0x27642b18565022e) (w 0x218c34b83f28103 0x24c25785c30e26 0x235c18986b51202 0xec41db88a1074e)) (q (w 0x112a06ac02313d6 0x1ad448041718bd6 0x1c4c4ca817104e7 0x12bc216890085b3) (w 0x13cc20c891505b2 0x35440f8563021a 0xedc1d888d71142 0x35601189eb074e)))) (q (q (q (w 0xb5216cc5e51191 0x292216ac66d0aca 0x354232c8fb1b0a 0x45c12084f281ab) (w 0x35452588f51142 0x165a120c4650ac6 0xe9c46b83130126 0x23d4036890113d6)) (q (w 0x3540118a4b0662 0x1e2a036c24108ca 0x1144536409384ea 0x71c0eb818c81ab) (w 0x9061d08e2083af 0x19b213ac0eb145d 0xebc011446594b6 0x1824025861488ef))) (q (q (w 0x2d844bd855b0af6 0x192438d878f0de6 0x2df2025c58504be 0x74462844bf9356) (w 0x13f61f2838c89bf 0x137a280c6751171 0x98c39844df8a76 0x246401142638296)) (q (w 0x16ae2ed85eb0acb 0x140645c85b70a01 0x19e430483bd0785 0x14042cb43c38cea) (w 0x128c28e4501914e 0x2c94314852903da 0x26a437283e50cca 0x2ab439987370016))))) (q (q (q (q (w 0x371442e8d9d16fa 0x22e41de813f0a02 0x12f22d7c89d0bce 0x1cc439987191352) (w 0x16be2d788b2897b 0x16be2d783771141 0x19b42dbc5191155 0x14f22f2c9c7197a)) (q (w 0x127624e88ab0a32 0x262c24e84b11339 0x8c28084470bca 0x7445dc83d0893b) (w 0x2c921e8cbd11076 0xf4433585db0af2 0xef4280849d0956 0x379c1fb43d19142))) (q (q (w 0x15e625885b6893b 0x21746ce849d07a1 0x22e41bb8dc51142 0x14041de85af116e) (w 0xdac5bb813f1166 0x156c2bd80f087a3 0xe5c011434b8696 0x12762bc88b6872f)) (q (w 0x217402e82f318d9 0x20641d7802306ea 0x22dc456859907a2 0xebe45b849d0cda) (w 0x125c25d80df019d 0x137407884eb09e6 0x169c149802b0832 0x2eac15482ad1736)))) (q (q (q (w 0x1c1450d8b7108f2 0x1bcc38c87250402 0x87c41d89110de2 0x8c03685eb05e6) (w 0x343c26b88a30fba 0x2172015c05d0632 0x227c2aa802b06ea 0x22741d78d0f0ec2)) (q (w 0x22dc1e883651032 0x8a015c3f10b32 0x13241c942019482 0x206401488ad0ce6) (w 0x111c01588a107a2 0x11c2015c599116e 0x7546ce83af8b66 0x15a421f447190ba))) (q (q (w 0x1004202443f8a12 0x13e4268867909fe 0x20641b3850d115e 0x10161b28501088e) (w 0x22cc01583c310b9 0x11c428088a10412 0xae28088a10412 0x17241b389cf0725)) (q (w 0x228401488ad0056 0x2c92015c501088e 0x143428043938bce 0x171414d88aa8787) (w 0xf6433a813f080a 0x6c0618569090a 0x22bc33c80b103de 0x140428a802b0786)))))) (q (q (q (q (q (w 0x189c029879e8057 0x18240f6801b0946 0x19e433a89e905c2 0x2c62e483d080a7) (w 0x2c2061c6e50f49 0xae01588190b4a 0x114c29e40b19172 0x7be6878c8b139e)) (q (w 0xa6e5fb84511095 0xa6e14d84b10c49 0xb36166835d0a91 0xf2c427811d12bd) (w 0xdcc40f435d83aa 0x24042f38c4e8787 0x30d446743d1920a 0x234a202c85f11a6))) (q (q (w 0x1012228c83306ba 0x47440d440586ba 0x1144202881308a7 0x6ec59b800b07a2) (w 0x160c2a283290276 0x152429286450e86 0x133427783950912 0x273c47e42cd859a)) (q (w 0x23d41b383298a1a 0x5321e8c373103e 0x13421b829f02ea 0x101618f839d1602) (w 0x24ca238c0631029 0x149c2e444858a2a 0x11440248230893b 0xbec09f836111a6)))) (q (q (q (w 0x1260ea8515126e 0x152424784910579 0x89c25a829f02ea 0x19820bac39d009a) (w 0xa7e32983bf097e 0x20941c9821d0f41 0xbec2f38af90b2e 0x127400542bd9036)) (q (w 0x1d9c0118247080a 0x173c41285290956 0x8a1c9c8331036 0x83410f800b080a) (w 0xe4c41782bd053e 0xa7e419881b0a52 0xa7e14f83711029 0x1b9a1c9c6491995))) (q (q (w 0x2c0118405873a 0xc3c18c83bd18b2 0x159c1aa82830162 0x19242cc895f0256) (w 0x3652247c25f0e32 0x23f2248c3b50cea 0x32d2255c2fb06da 0x1a3c3a4843d088e)) (q (w 0x12ac57c82250426 0x9c41a48a130056 0x378438c818f0b32 0x161432485bf0816) (w 0x4ac2f3825f134e 0xc64202800a8693 0x2ce4559802b061e 0x8c38c85990692))))) (q (q (q (q (w 0x89457c440598b2 0x23f405082fb01e2 0xc6c00583d703c2 0x10141de8ab30632) (w 0x102c4bd87190256 0x192412f89a70b7e 0x1c6430a85e70b0a 0x7864d38b610c12)) (q (w 0x1b3406f845b02a1 0x1be45808c57120e 0x9fc10682250aba 0xc64005810315f2) (w 0x159c1aa82830162 0x25842b7812b058a 0x25ec6f0871903c2 0x97c4d385bf0816))) (q (q (w 0x8c2f385850c92 0xa40b4410398b2 0xf5c24888fd03c3 0xc64188800b0056) (w 0x316433b8023189a 0x18244b085850e32 0xc72141c9a716c2 0x253402684cb029a)) (q (w 0xe741b688fd0052 0xc64188800b0056 0xd241a842c58c86 0x40c62c8023058a) (w 0x1c644b0828312be 0x40e12f86490256 0x3c4175860f0c41 0x15ec2ad85e717c6)))) (q (q (q (w 0x1b4447e428384be 0x9fc457814706da 0x97c39882eb19be 0x51e09581030de2) (w 0x50c571836d115d 0x84c67e827d11fa 0x156c2bd814701e2 0x97c08186f10e1a)) (q (w 0x13a2078c12b1226 0xa9c154801f08fe 0x296446e84a08207 0x1c4c4c287090f8a) (w 0x4010801f067a 0x1282000c0410006 0x264c32983131c0a 0xae452c4003800e))) (q (q (w 0x63437f800508ba 0x194423182ae800b 0x26c0028021884e 0xad423a88dd0006) (w 0x1040c686ff0002 0xe1fb83ff038e 0x1c4c57389930135 0x71c020821b07ee)) (q (w 0x51e65f82ef07fe 0xe4c287c50005 0x400287d3066a 0x63408d87090dfe) (w 0xfdc23a821b028e 0xbbc1ff81c7197e 0x321c08140018082 0x1610d87090dca))))))) (q (q (q (q (q (q (w 0x1c4c19a85711501 0xb2c16980050f8e 0x32fc1fb84750436 0x1617783ff0fce) (w 0x438480031325 0x86c1778005028e 0x11404d4001997e 0x86c0008b2d04f2)) (q (w 0xfdc37d8717156a 0x1cec1ff81c7197e 0x165420a400385de 0x8646e8020800b) (w 0x264a04dc029105d 0x5c2094103987a 0x30fa0a3c019001e 0x146c14d42138bde))) (q (q (w 0x9f628c815484f3 0xa5a153c4751025 0xe1c19e81f983f2 0x1b4c36b8725130a) (w 0x14b40b286570306 0x23e047826f0e06 0xae629d84bd17c1 0x37141b482891035)) (q (w 0x31443e482fb102a 0x1f3441085e70cca 0x20941b38d2c858b 0x2092175c5cf0b92) (w 0xd26287831b8b9e 0xbae1a482eb1051 0x8a1a4ca050045 0x12c414a4247848e)))) (q (q (q (w 0x25fc59644058a32 0x102e12f83030de6 0x6d2049c0930aa5 0x19d42a3856905c2) (w 0x6d641a84050cf2 0x2bd2202c9cd1069 0xbcc5a844138bd6 0x109e1da8022882b)) (q (w 0xbec1de82e516f9 0x207c41a8369102a 0x8a172c1b506ca 0x2c8435e881d156a) (w 0x1cec38b84751026 0x19dc3048dc30f52 0x205417d81b505ca 0x20d41b0881906d2))) (q (q (w 0xb9618d8365103e 0x19ac39a83b9054d 0x56c3c485db130a 0xd8440c8b21103a) (w 0xda440a82fb036a 0xa9e1b2881f106a 0x17ac306815b096d 0x20bc5a782a70046)) (q (w 0xd8440c8369102a 0xb941b2881f106a 0x8c2f58024854f 0x204c59087bb103a) (w 0xb9617d88351042 0x30e3c280c30e6d 0x30c17285c9105d 0x20540da8597104a))))) (q (q (q (q (w 0xb9641a82a706d2 0x6f401189810c99 0x1964336806b0772 0x204c590881d191e) (w 0x2092035c815106a 0x1ac061831b8b2e 0xa9c1b4881505ca 0x207c53981b5106a)) (q (w 0x26a4077406b880a 0xb601680ac81df 0x2b8a153c1691159 0x1c5c39186fb005a) (w 0x97c5b082230f2a 0xb962358064805b 0x34dc33685191a09 0xd9c27f43b5876a))) (q (q (w 0x10f61df8906880b 0x117647d89db11f9 0x8a231c9971491 0xadc01142e585ca) (w 0xa7614e8022856f 0x8a178c05705e1 0xecc01143a98752 0xe8e1d180228767)) (q (w 0x8a1d6c3ad0045 0x8dc0114245848a 0x8fe11f8022846f 0x8a1cec39d0045) (w 0x17f401143a5874a 0x936152824c88ff 0x8a248c6010045 0xee4011407f80fe)))) (q (q (q (w 0x1f603e80228773 0x8a03dc07b0045 0x282c01143df87be 0x12ae58080228943) (w 0x8a25ac7cb0045 0xacc0114417882e 0x12de1528be88567 0x8a184c2a50611)) (q (w 0x353c01144bf9506 0x1236246802289a3 0x8a274cacf0045 0x19c01142df85be) (w 0x14063dd802280cf 0x29a292cb0f0045 0x16401140a7854a 0x74e15281d280b3))) (q (q (w 0x8a2a2c62b0045 0xa941f94227844e 0x93e152824e87e7 0x8a2a4c2a50c0d) (w 0x1f6c01145538bae 0xc0618080228aab 0x8a2aec2a51a45 0x534011407780ee)) (q (w 0x15be3c98022829b 0x8a026c04d0045 0x194011403f807e 0x15c62c9802280cb) (w 0x8a2bcc66f0045 0x34dc01145738ae6 0x165669e80228b27 0x17fa013c2a5004d)))))) (q (q (q (q (q (w 0xa9404045af854a 0x35606a80228103 0x992036c2a500d9 0x5d40114265854a) (w 0x8e1da802282eb 0xd120c9c46b0325 0x190c26684f3093e 0x64c2358117091a)) (q (w 0x13dc47c41938766 0x13a41b38d3e854b 0x109c71043b58b92 0x25bc2c281f512ea) (w 0x15cc22385cf0b2e 0x20d41b8887b124e 0xfbc0c9885909ae 0x5ea0facb3d06e6))) (q (q (w 0x9fc3148151095a 0x1b2c37a86e50ae2 0x1cdc005820d044a 0x277455689a10e6a) (w 0x17449382fb0bce 0x14344e7896082f7 0x20d449c83ef06ce 0x25bc0bd8388844b)) (q (w 0x7d449c82250b92 0x235441a819310b2 0x2cf42b983ef10f6 0x5ee1b0837106e6) (w 0x2ef204dc09b1201 0x209456187870f46 0x179c17d8af90b2e 0x5ec10682470136)))) (q (q (q (w 0xdc440a836d103e 0xdcc41983611036 0x2b7c0de855883eb 0x20c4098541058a) (w 0xbec556800b0956 0x20541b6881f0bce 0xdcc1b0881b06e2 0x7d60fa83731066)) (q (w 0x204c5be85410979 0xb7c2c58083077a 0x1724293800b063e 0x207c0bd81f5105e) (w 0x20cc1b8881506da 0x7d61b983611036 0x2de2112c6171a7d 0xdb4014827f8b2e))) (q (q (w 0xd3c2de800a85bf 0x156c2bd8283092e 0x1bec3cf818f1436 0x1e543c789a70e46) (w 0x63e12f864907d2 0x13e427f80d717f9 0xd842e783b506ce 0xd5206bc17b06e6)) (q (w 0x286c3cf82838506 0x269c18787230df6 0xfa40c787950f1e 0xdcc0bd80d70136) (w 0xb7c12f864911e2 0xa44318361117a 0x12a0c7c37106da 0x63c68e42df9436))))) (q (q (q (q (w 0xdb40fa8029120a 0x2c32980be831f 0x2fe25d84cb029a 0x13ac28484f70cf9) (w 0x4640838799017e 0x83420c8af3067e 0x218c1b08d1f0b3e 0x16141b685e706e2)) (q (w 0x7d64d383e8817f 0x218c0bd80bf0f06 0xdb41b088bd06e2 0xd3e28688fc817f) (w 0x24042e780d711ea 0x2fe1b683c3017e 0x333a1dac2450639 0x194c35c86630976))) (q (q (w 0x143447a43e98632 0xf0c05f8597092f 0x89432244ad86da 0x12ee4e784c90b22) (w 0x241405f84ad11fa 0x5ec0c7816906da 0x41c25a8016817f 0xfb409b82db05ae)) (q (w 0x302433d84fb0376 0x179c4d841378992 0x213c4ad81c9077e 0x6ee329882b1196) (w 0x17142c88225026d 0xdb400581bb139e 0x2fc0c9837306c2 0x5ec0c781690b92)))) (q (q (q (w 0x10dc18e8394826f 0xc7c16bc04d0ade 0x5a42cb85c9026e 0xf941f14137831e) (w 0x4dc0bd831f0b16 0x13ec0a984ee85b7 0x132422b84550036 0xd8465a81bb139e)) (q (w 0x232a1f1c37306e2 0xf8c06b88710a4e 0xd8409b82db0016 0x63c0b4819306e2) (w 0x149c23840d7817e 0x8dc18e8a88826f 0x230a16dc343048a 0x233c2e783e38a1a))) (q (q (w 0x277439989a915ae 0xd8409b881b107a 0x11c40c781690326 0x35c0bd837106e6) (w 0x27721f6c0bf0ca6 0x20f44678ad71356 0x2b5c41744ad9036 0x1ccc38c89a915ba)) (q (w 0xefc25acb7d0e62 0x172425684bd8632 0x64c1b0865307da 0x2fc238818f02d2) (w 0x35c0bd837106e6 0xc7c2cb82d681af 0x13dc00b42d780b2 0x53418e8469085e)))))))) (q (q (q (q (q (q (q (w 0x35c005831f009a 0x5ec0c78169002a 0x33f424786f081af 0xe5422a820d139e) (w 0xc744b684ef068a 0xb5c0a68059086e 0x2fc238831f009a 0x63c0b4801506e2)) (q (w 0x20cc1b088d302f6 0x2e2a16bc37301ae 0xefc0cf87190e62 0x81c25d895e87db) (w 0xb5c00583ed05f6 0xd84469837108e2 0x5a40c988570392 0x35c419817b031e))) (q (q (w 0x8a05fc0bf06e6 0x2fc71081b503c2 0x392011c36d06e6 0x172404d80bf85f6) (w 0xa41b0881b1066 0x129c1b8847102d2 0xefc18c837108e2 0x5a401483611036)) (q (w 0xe74005842706da 0x35e0bd83730046 0x179c33181f50f7d 0x22f45bc85cf1202) (w 0xd841b8886304fe 0x241442086530a82 0x5ec0b480d70786 0x2c1d9842706da)))) (q (q (q (w 0x117206bc023073a 0x299a072c1210256 0x165c47a834f054a 0xfa20c7c3c3002a) (w 0x286c2c285e71982 0x173c1e841939352 0xd5438d81931202 0x3940c7877304be)) (q (w 0x241445e88630632 0xdc41b084d70786 0x206c1f188ca81cb 0x173c1b389cf0a4e) (w 0x4dc256418f88e2 0x11c41b08653031e 0xe74005834101ca 0xdb401184270766))) (q (q (w 0x5ec06b837106e6 0x20cc0e483ec826f 0x11c41b0813711a6 0xe74005834101ca) (w 0xdcc1b68023084e 0x4de0bd80d706e2 0xd8409b85271079 0x2c1a080e508e2)) (q (w 0x8c21383b3073a 0x35c1b8837306da 0x2fc429413782f6 0x2fe1d9883d0c5a) (w 0x299c56b84f702a9 0x12d439981bb1352 0x12b41df831916fa 0x3c1ca418f8ca6))))) (q (q (q (q (w 0x257c51684c909ee 0x234c41982fb040e 0x165c2e480bf031e 0x540728471026e) (w 0x135c1b083710682 0xecc005837301ae 0xdb4011839d084e 0x124419401582f6)) (q (w 0x3a011c015084e 0x12241128451122a 0x2bcc3218c89072a 0x172416d8015068a) (w 0x139c32240498b2e 0x2efc41940d78cda 0x464083800501ae 0x540118049067e))) (q (q (w 0x125449b40058b2e 0xbec0028c711066 0x21e4002c0150b2e 0x1405a402386e6) (w 0x161b9842706e2 0x1441982090045 0xbec1d7400586e6 0xdc42388597126e)) (q (w 0x541b9883303aa 0x2c18f839d09ea 0x10dc6774005800a 0x8e2348643063a) (w 0xd1400585c9017d 0xc7421b8245009a 0x1432c80330c86 0x240ec404988d2)))) (q (q (q (w 0x10bc1b984371026 0x2618f839d009a 0xefc27484b51029 0x20ac1d983710632) (w 0xdcc32988131036 0x124004800b000a 0x3792004cc8914ce 0x2602480090222)) (q (w 0x126190839d0add 0x1eb40bb8c350909 0xf2c42784c91916 0x75401980490016) (w 0x123441e83731026 0x1432c80090642 0x4742564009802a 0x194c0be8c8b02ee))) (q (q (w 0xd7205ac6590066 0x12b206bc17d0cb2 0x1964019865302fa 0x172422980b501ae) (w 0x541908373016b 0x205206bc009000a 0x22072c82f057a 0xdcc0028015016a)) (q (w 0x44600887a6816b 0x35c05a864308d1 0x1e2c39d8140816b 0x35c2d1848481af) (w 0x160c106841901ca 0x1914011822709e2 0xdcc18e842f086e 0xdc402680590092)))))) (q (q (q (q (q (w 0x14ec05a800b063e 0x2600280150012 0x1214011c2fb029d 0xcc0ea85970a52) (w 0x540048373053e 0x552002c0050cb2 0x26429854f0ac2 0x161b085c90009)) (q (w 0x13e41b381310c09 0x385440940338c7e 0x16940024049908e 0x234c6428b08800b) (w 0x1ccc38c89a9033e 0x109c27a40598e62 0x5c0078110816b 0x15141da834481af))) (q (q (w 0x1340a6831c81cb 0x15340074131873a 0x4641228d10826f 0x142138d948233) (w 0xd841e588d48283 0x132409889610016 0x20d42b986430996 0x47a098c00506e6)) (q (w 0x1cc438c819f0462 0xf2c21e896117ea 0x20d400a857307e2 0x141b8887b06e6) (w 0x41c6dc82cc829f 0x91c11b801108d2 0x20d400a814107e2 0x4c4002837106e6)))) (q (q (q (w 0x1d6a083c04d06c2 0x1340838227029a 0xd8446a814f0016 0xafc08f404d800a) (w 0x20d419083230eb6 0x2a2421582cc820f 0x10dc62a834509d2 0xfc4234854f0c8a)) (q (w 0xd84083804d06e2 0x140a083730262 0xef415c404d802a 0x2a0a7c56f097e) (w 0x123442c814f023a 0x5044ba8107009a 0xdc443d8373002a 0x141b088d50262))) (q (q (w 0x8ac08e8014809b 0xe741d9800b10b2 0x140a08975009a 0x26b2026cb3d000b) (w 0xc842344107800a 0xcc54b41318c86 0x142c47e84c90f5a 0xf0c1b0851511ea)) (q (w 0x1400a813106da 0xb7c67c403386e6 0x111c05a89050b2e 0x127c54489010646) (w 0x139420c820d048e 0xdb43f488f10786 0x23d205ac005009a 0x1e6408c81318a2a))))) (q (q (q (q (w 0x22f405a83450646 0x541b683c310c6 0xdc42a28033000a 0x46657680b586c2) (w 0x2d408c80e509dd 0x24040c9804a816b 0x23d42cb85cf0ee6 0x22f400588630a2a)) (q (w 0xd840ba890506e2 0x23c43f48343020e 0x2d408b836d0786 0x13400280150066) (w 0x1dcc12f82828067 0xd8445e83190b2e 0x174c43188f10786 0x1f2437d87bf0e32))) (q (q (w 0x1f1c37287c50f0e 0x194c2e7890115ae 0x109c482839d0016 0x4c400280330752) (w 0x1401983a90786 0x144447d4005802a 0xce00a83c3000a 0x12e002837307dd)) (q (w 0xd1c00a811d017d 0x24da026c39d0016 0xd5a05ac5970a1e 0x13431680b500b2) (w 0xe7421383b30016 0x1361a38599002a 0x182402ccc9d07f9 0x204c33a89e903a2)))) (q (q (q (w 0x19ac2ed82fb191e 0x541b988330cda 0x12e026804b0052 0xc6a026c1d10589) (w 0x179c57c80290a1e 0x2c255820d05f6 0x12c17d85e7155a 0x2052025c373002a)) (q (w 0x2fe1b880b586e6 0x2fa083c50f10d1 0x12e01980290096 0xdcc01483611035) (w 0x1cca025c0330096 0xbec3b18aa3012e 0x140258168812f 0x46600281688097))) (q (q (w 0xcc08c8029017d 0xa424e881a817f 0x2fc019800502d2 0x2fe255800b06c2) (w 0x2fa04dc09b12a1 0x12c002809b048e 0x20ba025c36d06e6 0x46601480bf86e6)) (q (w 0x14cc01483730099 0x4641b982ea809b 0x140b48029009a 0xdcc409404d802a) (w 0x13400281690052 0x140b4804b0106 0x205417d8058809b 0x19d44f4860906e2))))))) (q (q (q (q (q (q (w 0x20cc2c981d10bb6 0x12c04183ef1026 0x5400281690052 0x160198373009a) (w 0x1200ac50f11e9 0x1b4280400586da 0x6406b403389ae 0x136288882e8097)) (q (w 0x3554023822302f1 0x55c28e405981e6 0xac0ad8d3080db 0xa44aa408386c2) (w 0x414040d79066 0x261434b87350003 0x86c17783350e26 0x98412c885e8233))) (q (q (w 0x4c61658202823b 0xa6a010c2b50041 0x143449c41418a32 0x22e4535875a829f) (w 0x37c08a8117020a 0x87c2fa821c82b7 0x2104104885882eb 0x5de1bc83751026)) (q (w 0x5e620c8c8b1c29 0x5ee25084911095 0xbcc55a86db1221 0x12cc3b0800b02f6) (w 0x214c0bb88371a1e 0xcc42e6837a82f7 0x1220c7c85902ee 0x316442985cf0152)))) (q (q (q (w 0x1441e8177106e 0xdb44208029109a 0x2164409818f0056 0xf3a024c5c90057) (w 0x2a601588130a26 0x5e427b85091095 0x26f43898995149e 0x214c0bd88570bce)) (q (w 0x20dc2cb884700ba 0x2c41bd851502ee 0x165c4238049107a 0x204c01580a9109a) (w 0xd04279417982ee 0x215a0bdce210a96 0x247420c817b03f6 0x1bd450d87a30b4e))) (q (q (w 0x87c42081c30de6 0x141b682f30bd6 0x21342cb884702f2 0x214c01588130152) (w 0xae0bb88370092 0x1262f3821f012d 0x5dc41b835910ad 0x1744bf823c812f)) (q (w 0xbec3b189a10e66 0x2a611181d50052 0x2c40bb88370fa2 0x145442341799082) (w 0x204c0bc88530b9e 0xd9c4e78e1482f3 0x21342e785c9108e 0xac1b288410052))))) (q (q (q (q (w 0x25fc1e9417b9026 0x1b3c590883e831f 0x64e0bb883705f6 0x64c42380830b2d) (w 0x214c04b8c1d0bb6 0x2c40bb883702f6 0x213442c836102f2 0xac1b288410052)) (q (w 0x504336402b9026 0xb840f640838cb2 0x216433385b482f3 0x19a2041c0830056) (w 0x20e32c80830282 0x20c04b868b10a5 0xdac41e8177106e 0x210442c83730162))) (q (q (w 0x17c2041c02b06ee 0x97c30c8445133e 0x173c42385c902f7 0x210c3e8809710a6) (w 0xdac41e8177106e 0x210442c83730162 0x25e041802b06ee 0x2c1df8aa7033d)) (q (w 0x20f42e4817f0a4a 0xbec1b980b106d6 0x210404b8177106e 0x20f20c9c02b06ee) (w 0xddc420836b0c32 0x64c0bb87b5106e 0x6ee01583730162 0x15520eccc5f0015)))) (q (q (q (w 0x143c0b9884d14c6 0x16ac59287a90e2e 0x6ec2cb884703b2 0x25c32c819310a6) (w 0xbec1b5883d0106 0xdcc0588177106e 0x20e01583771082 0x50204bccbd1b6d)) (q (w 0x19543e141418cb2 0x5de2d585a082e7 0x51618581450235 0x2f2009c0170025) (w 0x8841088bd317aa 0xe5c1c740bd9326 0x6ee23b84648327 0xa620ecc7890015))) (q (q (w 0x604070852d037e 0x1cfc66e80e30dfa 0x109416881fd0bb2 0x8d420a82a91756) (w 0x24745ff84790b4e 0x1b54014821f0bd6 0x1bd43998a1b0e0a 0x11d439b86e50e6a)) (q (w 0x173c08f40e185e6 0x203c070896f023f 0xdc443d8005124e 0x2020dfc36d120e) (w 0x31f45924081876e 0x2044ba85ef0576 0x21ec17985cf1272 0xc2040c00506e2)))))) (q (q (q (q (q (w 0x20c040896f0092 0xdb448383ef037e 0x4fc002837110f6 0x165c70c88d48063) (w 0xd8449c802b0016 0x19641c4824118e2 0x4fc002837110f6 0x11bc23989fe8057)) (q (w 0x32443ba872b0d02 0x305c5be83ff13ba 0x7ec39986f30f42 0xa41f7802b12ea) (w 0xc409f82f3101e 0xdc443d8005043e 0x53c4b0402b967a 0x1724018c367139e))) (q (q (w 0x25bc59e83ef0b9e 0xae2bb813f0056 0x20a040c4b10af1 0x86c09a414f83d6) (w 0x11342be413585e6 0x16bc225841315fe 0x22e44b782f30bd6 0x7442ce41bf8056)) (q (w 0x3be4bf80ee83c3 0x7d62a080f90609 0x7f601583591171 0x3bc39989dd1b81) (w 0x8861b28906843b 0x22e4493880f043a 0x20d210ec8d50056 0xdac2e4847f004e)))) (q (q (q (w 0x9e01588b9183a 0x22e41118d7b1b81 0x9a112c2fb0056 0xdac41a83ef023e) (w 0x8944b783f112ea 0x15fc0458938823f 0x882112c02b1172 0x47e46a821d023e)) (q (w 0x87617985ef1649 0x89e269851b1a89 0x2352110c22111a9 0x140404f422b86d6) (w 0x20c01588b90463 0xee42b18348846f 0xa45778956847b 0x336436f804e848b))) (q (q (w 0x1ccc4bf89a918de 0x23ba027c2fb0fce 0x1c5c05e815b09a2 0x31443e481bd0e76) (w 0xbec493880f0cca 0xa44ab823d12ea 0x91e122802b1172 0xffc47781bd09a1)) (q (w 0x19843e4873b017a 0x203c637815b021e 0xac45c82fb124e 0x25d412385ed048a) (w 0x2f60148957047a 0x1f14518806511dd 0x25d412280bd130a 0x2f60148957047a))))) (q (q (q (q (w 0x24e41c381f91921 0x9bc2e786ff0a3e 0x260c5e985ed08b6 0x69c03b88ef0ca6) (w 0x2df41ff8cd9077a 0x1a5c39a87c5182e 0x1c3438989850e4a 0x255c11e897505f6)) (q (w 0x249c01588b90052 0x376a03bc0bd101e 0xa44ab824502b6 0x2f403b8082817b) (w 0x8c44b740778106 0xac45c808300ee 0x291a03bc02912ae 0x27c2f58563004a))) (q (q (w 0xa44ab8083124e 0x8ac41a807705f6 0x22e411088d5023e 0x754013409f8056) (w 0x24e402e81ff004f 0xa44ab83f114fa 0x167205ec02b1172 0x158c05e80df004e)) (q (w 0x20d4014895707e2 0x84a013c02b1172 0x9aa05ec3130ca6 0x1f14156866508fa) (w 0x2614328864f0e12 0x17bc19a82130e26 0x7141658144821f 0x25dc3268c170406)))) (q (q (q (w 0x1f2439d87170e16 0x13c08786350cbe 0x25bc01389750bde 0xbec03b821b013e) (w 0x88411588350052 0x249c407811f0106 0x9e46a802b1172 0x9c43d836911a9)) (q (w 0x1de2358082804f 0x15fa04fc3b91a4d 0x11dc6ca410f8cb2 0x5160338082823f) (w 0x151a0adc25f0605 0x140404141c58a32 0x88c1ba887a83f3 0x43c4ba85e703ea))) (q (q (w 0xac45c85131272 0x43e6af8029120e 0x4ac4b085cf0809 0x22e42e481010242) (w 0x21ec38c80270056 0x88c317830483ff 0x21ec0ff896f0bce 0xa448381eb01e6)) (q (w 0x36f4386810f0106 0xdd4013802b1172 0x25d20f5c029120e 0xa448381eb08c6) (w 0x43e288810f0106 0x4f40bf85c912dd 0x21ec013802b1172 0x20c04f817f0afa))))))))) (q (q (q (q (q (q (q (q (w 0xde443d82fb16ca 0xac45c80270622 0x28944fb8cde827b 0x7ae17d825b078a) (w 0x25d41bb813d120d 0x21ea09ec10f106a 0x25bc1ac81ff86f2 0x4f428789390b9e)) (q (w 0x43c41a802b1172 0x84e0a48596827b 0x24e40138311173e 0x8862f3802b1172) (w 0xde42cb84c310f5 0x9c01588b9101e 0x8ae49c810f106a 0x8c658e89b902d5))) (q (q (w 0x8ae49c822b15f9 0x19c07f822709a1 0x18a421e85ef11de 0x203c24d8b1307ee) (w 0x20d404181e507e2 0x9c399814b0f42 0xffc17d81fe81ff 0xf1c0d287b2844f)) (q (w 0x1ccc38d822701fe 0xac45c8835004e 0x203c26781fe81ff 0xac45c8027124e) (w 0x7041e38b8e83ff 0x1ccc07f814b0462 0x9c493880f03fe 0x22e409e810f106a)))) (q (q (q (w 0xeb404140ff8056 0x89e1bb890683ff 0x3fe087883501fe 0x23bc04184dd14f5) (w 0x1542f485ab013e 0x265457f8ac30efa 0x16242c387250d2e 0x289c542870d0e26)) (q (w 0x203c20e8223137a 0x9c01588b9124e 0x1fec0cf405585f6 0x149404188ef163a) (w 0x22e42e4817f01aa 0xddc48380270056 0x25ba04fc37910f6 0x241c43d809f00aa))) (q (q (w 0x3fc4ba837706f2 0x43c41a813d0456 0xe240a4857c80ab 0xac45c80270622) (w 0x27e4ba8c1d0bb6 0x12cc04a84910095 0x21ec1bc85d30b86 0xac45c896f013e)) (q (w 0x27e4ba8c1d004e 0x172423f817f10f5 0xac45c809f0ba2 0x27e4ba8c1d004e) (w 0x20c41a822510f5 0xcc1bb837508ee 0x25d4710809f120e 0x1064645858c813f))))) (q (q (q (q (w 0x1c4c294899519f2 0x179c11189bd0d2a 0x165c2e4893912de 0x35601588b9004e) (w 0x25ba07fc0311069 0x3fc22385cf0442 0x255c04f883501aa 0x1c5c2e040d580aa)) (q (w 0x37dc0b5811b0f92 0xb9404180ef0e66 0x149c22288ef078e 0x241c124826302fe) (w 0x249c40780d506ee 0xac45c809f004e 0x163a04fc05512ae 0x21ec5cf837904da))) (q (q (w 0x27e02a8957013e 0x1a240b583c708cd 0x35639a87c50296 0x8da07fc33b07fd) (w 0x1b944ca8697037e 0x25bc01389bd0e26 0x1e12087c02b1172 0x21ec113810f1aee)) (q (w 0xac45c896f06f2 0x27c02a8957004e 0x1b0c1e3818c821f 0x24e412f8b3904c6) (w 0x8442e786830b92 0x264419a80f501ce 0x1cd438c897f0dea 0x89c3c287310e66)))) (q (q (q (w 0x9c1888927101e 0x4f604f802b1172 0x194411803f0eb5 0xef410680670746) (w 0x149c222861911de 0xddc48381190b92 0x22e4013831112ea 0x20c086809f0056)) (q (w 0x43c1bc887b027a 0x172201fc05512ae 0xfc113823d02fe 0xac45c813d0106) (w 0x21ec02a8957004e 0x47a01fc10f06f2 0x19640198083044a 0x173c0184033920e))) (q (q (w 0x25d40fe824912de 0x22e41ba887b0066 0xfc48388350056 0x2cc018c05512ae) (w 0xce01f8835013e 0xfc4019827106f5 0x9c1a3803f0062 0xc7423d40278056)) (q (w 0xc608680828057 0x11dc040827d0cd9 0xfe0f280828067 0x15611187690ef9) (w 0x19b428c86110cd5 0x27e105870280cb 0x9a059c0290169 0xdb405ac86308e2)))))) (q (q (q (q (q (w 0xcca087c373021b 0x45c04141198a32 0x41e083886e822f 0x47e43c8d1f10e9) (w 0x254417d84cf13c5 0x233c402891b12da 0x5ae1c986f0827b 0x9a0bfce1b1385)) (q (w 0x8fc15b41bf85ce 0x19dc01341e58602 0x2bfc6e1843483fb 0xf1c34b86e50236) (w 0x26f46bc880b0e26 0x9a0f5c1eb06b2 0x32dc43c420b8cf2 0x5f413c4211916e))) (q (q (w 0x89623584f28443 0x1c2c001813107ed 0x19945bf87c90e66 0x86c2f782f70a66) (w 0x350c0528a1e8007 0x31d2098c1a70616 0x5fe0bf83ff0c6a 0x342042c97f0109)) (q (w 0x28440d885330dc2 0x336433286b70486 0xffc0d387a10bde 0x2084042873307ee) (w 0x206a068c2f70f9a 0xa6455881b186d2 0xab415582150bb2 0x17bc0438d43014a)))) (q (q (q (w 0x21439983ff0f42 0x1304380870b05ee 0x389c41087cd1ba2 0x85606887c90e2e) (w 0x17bc10a80610235 0xfdc1ff81a70f42 0x130417b80850e66 0x389c41087cd1ba2)) (q (w 0x20cc06887c90e2e 0x18240984061902a 0x389410186770596 0xfdc38b870b077a) (w 0x21406887330f92 0x18410d800302fe 0x1f3401382f70bde 0x1bca001c8331042))) (q (q (w 0xa443740618252 0xa3c0af408590c6 0xdba068c383070a 0x178c2d041299a1e) (w 0x299c09d41318b0e 0x22b209dc1b302a6 0x942076c0ed01d6 0x59404f41538a12)) (q (w 0x27e1c18385052e 0x260c0d1845f0f91 0x20ba0afc311077e 0x5962e4882903ea) (w 0x14f20d9c0d71209 0x27a401342158906 0x8ae2e58026844f 0x20a118c54f0105))))) (q (q (q (q (w 0x154404142218442 0x6860d08082846f 0x8f6265850909d9 0x3962768c8901c9) (w 0xbbc0fd873307ed 0x916258827c847f 0x9a123cb4d004d 0x3ac1b14249942e)) (q (w 0x126c295811284a3 0xfe41fb86611306 0x44e32987310f7e 0x3b619880ed0679) (w 0x3b44c2873500e9 0x255449a80830392 0x11c417d822306b2 0x4fc10480050162))) (q (q (w 0x9a03ac951004e 0xde443742618cea 0x20a44a8835904c7 0x9ae00280b100ea) (w 0x4a437289d50a39 0x26f42e5871303da 0xde44378cb505f6 0x2544013836b1192)) (q (w 0x30c13142798c12 0x9c223827904c7 0x4a4131802684ff 0x20c13f85db0cd2) (w 0x9841358955126a 0x1405880751052 0x232411186188253 0xde42cb836b10de)))) (q (q (q (w 0x4a4135c92d04c7 0x2c403a882912a2 0xa7427e4075800a 0xd642e1886e8253) (w 0x9fe4a88955054e 0x1fe441480a9014d 0x29e03a8951004e 0x24743d487f70f41)) (q (w 0x25440538263125a 0x982131c2a700ea 0xa9c03a85eb04f2 0x254413f82630b2e) (w 0x152c52f800a84f3 0x22c012c083004a 0x24b413c882900c6 0x9fc15382630b2e))) (q (q (w 0xfc42ae8027121e 0x98e03a89510bd6 0x254403a838112a9 0x21bc076802484f3) (w 0x9e41b583691052 0xfc42f5855d121e 0x1c5c04a88c90452 0x98c4a88ac10f16)) (q (w 0x180c135402580ea 0x98c03a8025014e 0x20a2012c2a712a2 0x9c03ac20906f2) (w 0x3b62e78024814f 0xdcc456821b0001 0x20a437d83f10aba 0x8743d4873b0576))))))) (q (q (q (q (q (q (w 0x29c43780ed125a 0x2e5c5f880268003 0xb541d3800b0626 0xa9c4aa80250106) (w 0x30c23640018002 0x601380250002 0x9c000807510dd 0x1d61b588c88003)) (q (w 0x9c48787f902f6 0x21bc0008005115a 0x242a076c92d014e 0x401380250186) (w 0x3b2061c0a710de 0x11b2076c0250b9e 0x243c3fc804f0186 0x400288ad004a))) (q (q (w 0x1722000c0a710de 0x94000882901da 0x232417d80528003 0xde443785c906d6) (w 0x60138001004a 0x24b2029c16913f9 0x20a401285cf0a1a 0x1752053c94d0002)) (q (w 0x14c46480a706ce 0x441483f10412 0x172401280270b9e 0xe7c0414001804a) (w 0x14e1d18082804b 0x1f82053c3bf06a1 0x10e02180450ace 0x1372061c9cd004d)))) (q (q (q (w 0x3b60c1818500de 0x3d607a80e708c1 0x244094c129004d 0x5ee2af857882d3) (w 0x12c248855f0cd1 0x25fc3538990830b 0x20c40e83570e66 0x1ac1dc83a51036)) (q (w 0x6142a681b50cda 0x32445ff82388413 0x305c34b82fb0ec6 0x1c4c4c28735043b) (w 0x18c26b87890446 0xdea11cc5db004e 0x34543b74263887e 0xee448a8039001a))) (q (q (w 0x132c19882390cda 0x11fc10481850a9a 0x342aa800a801b 0x61469c81850a9a) (w 0x61627b804a801b 0x32104c50917ed 0x360148001027e 0x24da11cc60903f9)) (q (w 0x257c286826b8b9e 0x9e601480011916 0x428a84f70411 0x82613c826b0052) (w 0x145401381530859 0xfc41048429126e 0x2104c0290002 0x3242135c02901fa))))) (q (q (q (q (w 0x54c135893700c2 0x411183f10832 0x8244b680a90052 0x186405802700c6) (w 0x1cd466f8afb07e9 0xcf438989850d2e 0x20c09c80eb0392 0xfac32184cd0992)) (q (w 0x4fc27984ef08d6 0x88c17d80290002 0x1ac209cc02700c6 0x131c0c0812302ce) (w 0x3374071873f062e 0x9642d185e9084a 0x165c2c28a8d04ba 0x2ffc492893700ae))) (q (q (w 0x265466f8c910502 0xcf438a87130d2e 0xdec030813901be 0x8244b680a90446) (w 0xfc4405892305f6 0x9c4014813f0662 0x2d22030c02700c6 0x20c0de83150946)) (q (w 0x2df44ee83ff077a 0x261437287350ec6 0xa400082fb0e26 0x2a44da8d308153) (w 0x4fc19883f106f6 0x37c013806304e2 0x1ccc49e8d728153 0x2a401480010ec6)))) (q (q (q (w 0x612091c02700c6 0x9c1f884f302a6 0xa4000813f0246 0x89400041238152) (w 0x4e604180a90052 0x5fa0a9c12301d6 0x9c03182ef0bde 0x124c025416783aa)) (q (w 0x2fd466989b082ff 0x176c159838d077a 0x30401e820d02fe 0x154c04e81f30172) (w 0xfc4265831d00fa 0xe8c03381d5027e 0x2c3db80eb0106 0xa400080a902ce))) (q (q (w 0x4278812302a6 0x12a01ec0a90052 0x42a7813f0ac2 0x3ac041803d0052) (w 0xeac3e4403d8246 0x28c2033c02700c6 0xa40008067127a 0x19e09c803d0152)) (q (w 0x4075893d0329 0x19c01e80a90052 0x12c2448214807b 0x4fc19883f104c6) (w 0x18c13880290002 0x19e030803d004e 0x9c031835900c1 0x201448d804e813b)))))) (q (q (q (q (q (w 0x1840138063013a 0x1fc4027409d80ce 0x9c03185151212 0x4214806100ce) (w 0x274030803d0052 0x20c07581e0807b 0x9c031803d001a 0x297c4c9800a809f)) (q (w 0xa4000804f0ac6 0x1934399897f0436 0x9c01e800d00c6 0xb24371404f83aa) (w 0x11e45b58a4f17c6 0x2ffc13d8c910406 0x86c34b8709132a 0x30742ed800d05de))) (q (q (w 0xa4000837b068e 0x18c138804f007a 0xfc409f8331004e 0x1e2425c808280c3) (w 0x4030871304a2 0x9c00680630052 0x28e40254061807a 0x343c1b180df09e6)) (q (w 0x460e800d04ca 0x18c027803d0052 0xaa033c13f004e 0x3646dd402b9972) (w 0x7bc193802b0776 0x80c12a8933051a 0x1a5c384827b1922 0xdec03080670e26)))) (q (q (q (w 0x343c177821b027e 0x9c412685db1c42 0x34132833100c6 0x9c0148001183a) (w 0x361f8803d009e 0x346d082630095 0x18c138803d009e 0x4fc0148001004e)) (q (w 0xaba006c33107e2 0x90c36f8cd905ea 0xdac42f402b9906 0x13e1b588d2807b) (w 0x261434c840901a9 0x1862a080f9163a 0x18e0538ab103ed 0xd4c28f85ed0541))) (q (q (w 0x194c0818a7b1306 0x1c641888007077e 0x26143e2870d0e4a 0x84185406795ce) (w 0xab458b83c7014a 0xc4400682f712ee 0x52c3e287130e12 0x8657389850e6a)) (q (w 0x18c1a980cd14f5 0xc4400387190e4a 0xd4a031c653077e 0x30ac0d287270e3a) (w 0x18c398811307f2 0x3400383bf0ca6 0x12c419740638622 0x23ea04ec6690aca))))) (q (q (q (q (w 0xdc408640a58002 0x2a6195814c814f 0x16205cc2010149 0x102407140598a26) (w 0x33618982168183 0x372206cc00d07e5 0x3418640e39296 0x22664480888207)) (q (w 0x9a056c2230159 0xf5c013410d87b2 0x48e1ed80268227 0x9a09cc3dd004d) (w 0xf94013414d87ce 0x54e0b78082804f 0x20a0b3c1890105 0x62c041416d82da))) (q (q (w 0x5fe2b0808282df 0x20a03fc07f0105 0x414041410b8216 0x6061d88082820b) (w 0x20a0c2c3b70105 0xe9c04141898732 0x78e0f180828317 0x20a0f3c1e70105)) (q (w 0x4540414187830e 0x4260848082822b 0x20a03ec07d0105 0x774041407b80f6) (w 0x76e0ed808283bb 0x20a0f7c51b0105 0x7a404141f389a6 0x77e0ef808283d3)))) (q (q (q (w 0x20a0fbc3b90105 0x66c04142018766 0x6760ce80828337 0xeea041c1990105) (w 0x1824130417d82fa 0x15a40ef80908333 0xc1c10542038a8e 0x12dc3b8420984c2)) (q (w 0xf0c1b8886303a6 0x2f2400289010bd6 0x8242e441d38412 0x207a0e9c1d3042b) (w 0x85e2e98b7906f2 0x218c450822318d1 0x165a112c1d3042e 0x144c47a82250d26))) (q (q (w 0x74c10b88a110c6 0x182433f84fe844b 0x3474105826106b6 0x269c2cb858506f6) (w 0x235c18983390e1a 0x8942f389050b56 0x4fc079851311ea 0x74c4508223000e)) (q (w 0x2cd2112c21710c6 0xf040a480f90c36 0x316412f806503ee 0x138a121c3110446) (w 0x265431b8ac31476 0x1c543898a29136e 0x1940fb89bd01f2 0x165c47a841d00aa)))))))) (q (q (q (q (q (q (w 0xdac45e83110486 0x218c0e988a10446 0x156112881f042e 0x22f44de862f0d29) (w 0x88c0fa803f06d6 0x24142f381d31142 0x207c10b886300aa 0xef40fe4055844a)) (q (w 0x22f40168def0c12 0x88c3f485df06d6 0x89440f821710c6 0x22f2016c1d31142) (w 0x1e2c38b89bd06d6 0x218c0e988a1005a 0xb6112881f042e 0x52032c3591141))) (q (q (w 0x5602a802d0b2e 0x54016c5c91201 0x1b6c08140158412 0xa1a02ac21b01b2) (w 0x1e2c38b81d9074a 0x2943d084150d26 0x6bc04740d9802a 0x14a446b81510aea)) (q (w 0x307433485650396 0x5405288f10fd2 0x9dc075877b0d92 0x1e8420a861d05fa) (w 0x17a42ee85db04ba 0x161400385bb01b2 0x2d8445e836b103e 0x14b4290408f8f1e)))) (q (q (q (w 0x18ec08d81610ad6 0x1a1423084070c6a 0x1c5c68681030672 0x10642d1878b132a) (w 0x14402b88f508b2 0x2bfc5ff81c30946 0x207c075808f0c4e 0xdac2ed85dd0bd2)) (q (w 0x96412e88bd01b2 0x16e42dd8b610872 0x5405288f10fd2 0x1e3c11180070b0a) (w 0x1460cc87a10de6 0x176c2f581f70ce1 0x23e00a80a514b6 0x7dc0c584af11ad))) (q (q (w 0x5423280a481b3 0x1a4c3c5871701b2 0x5dc0ec408f811e 0x23c028897f1436) (w 0x292028c2230b0a 0x125a047c015050e 0x207c13688fd0ba6 0x36600a80a506f2)) (q (w 0x3641a3833101b5 0x13cc20c817081b7 0x29452d803103ee 0x1bfc5fc4103802a) (w 0x96c22682990c46 0xc0c14082a906fa 0x5c425b8c0702fa 0x1c2434b83310bd6))))) (q (q (q (q (w 0x1c4c4ca89250dca 0xf8208dc223137a 0x2654081811b0c22 0x12cc47a89bd0e26) (w 0x165c2cc80db103e 0x29406c886300a2 0x294139808f002a 0x5407440db802a)) (q (w 0x132428a867281d3 0x294223850d11fa 0x2c407483c3002a 0x2da42cb410381b6) (w 0x24042f5810311ea 0x2c400284b701d2 0x36e06c886301b6 0xd8448080511141))) (q (q (w 0x36443185970b9e 0x1842028c0db117a 0x15428a8c1d0966 0xdac40f8863011e) (w 0x14447a80db117a 0x1ad400a80a501b2 0xd8400a80a51142 0xb2028c0db117a)) (q (w 0x12dc02889050f02 0x1745e4402d800a 0x292016c3c3005a 0x23d41e180150652) (w 0x5601685cf06ce 0x24041b08c591179 0x56002802d002a 0x54016c373014d)))) (q (q (q (w 0x1561188a14802b 0x218a047c2230b01 0x1da452740d98b86 0x5403240db8446) (w 0x82406c8051120a 0x151a00ac2151202 0x1ec0ce405182ae 0x1c420d848080cb)) (q (w 0x23e2038c5f70a72 0x148c27d40d98096 0x242074c1470882 0x13e2081c1390246) (w 0x1e1c673411b828e 0x1f243e287170247 0x48e4c281228273 0x45c100807701c9))) (q (q (w 0x4de2af813681cb 0xe20a3c00d0161 0xc8419181110c86 0xfc401480a5027e) (w 0x4dc0524039828e 0xc8c08883f10052 0x51c01c813f0642 0x92c2a485b0826f)) (q (w 0x25b20a8c6410862 0x54405241578476 0xc8419181110052 0x51c1f88039027e) (w 0xafc49b4151826e 0x225c39b86e5123a 0xfc401480a50476 0x444321815102ae)))))) (q (q (q (w 0x14a409f83210646 0x182c09b81470072 0x4441f88029014a 0xe409f83210646) (w 0xe60a38005028e 0x1c2088c72d11d9 0x5b41c74071894a 0x8dc0aa413780a6)) (q (w 0x26a0a8c66d197a 0x4da085c10b022e 0xe405f4137829a 0xb6138802c817f) (w 0xbbc1b98aa3105d 0x142f7802d10ea 0x12f446741578ca6 0x1dc533836112b6))) (q (q (w 0x26c085865302ae 0xb443a83f106e6 0x224013820282af 0x2261f8809b00ee) (w 0x33f40b0c5971265 0xaec39a86f51922 0xd14467820d0112 0x55c005802506c2)) (w 0x20bc1f880bf0216 0x14016887506e6 0x5b 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14227767361),(1,76167934828761751721713688),(2,1482796),(3,974901),(4,1026942225370349596),(5,1523770),(6,4362510361),(7,14631403653),(8,729663412841750553),(9,539806239955321528194201255964),(10,1572928),(11,14631403667),(12,14631403683),(13,13959954528),(16,20771378097804237154147269260521734150),(17,4612140932571649613856),(18,103916399665180),(19,12819325103),(20,5704785945),(21,7708107968795288318625608863506438),(22,8412530517870297751580),(23,881506398985921727018633035782),(24,117108257234972),(25,9335079428121657344044),(27,125357748953229),(28,12013019161),(30,92369244831784),(31,88520954478620),(33,170436516552711),(36,37782658542144952042070041),(37,119860458881089),(38,1026904284635865173),(39,138548733771830),(40,120956547932256),(41,103916398542876),(42,120410818641948),(44,31133566480215799031472153),(47,9740205143287027277828),(48,37782068102213908239196166),(49,1393932698822381789674710373147069850455162884),(50,66497856775236931906011164),(51,309504959495711182306547105820),(53,139100503080984),(54,990906277499674720),(56,128452095013248739093880861),(58,116558500888630),(59,121510329843740),(60,9335011880180466909224),(61,79724055724060),(62,77524495597596),(63,112709404557340),(64,1139523418283835436),(65,6936696432327499284508),(66,954868685393428505),(69,2693463350283608498201),(70,6641512495602214141981),(71,37782916814591226563436585),(72,11678236816),(73,3726625148993790189613),(74,463926290647785517),(75,1139541013154988077),(76,210471871530302691900901326873),(77,1026937276159164516),(78,76473265935712872613806124),(79,3501383071578177821898116451357112008846884893),(82,14228652116),(83,12147949608),(84,981888085410471980),(85,29015916919841163728584713),(86,421999318507146011408633788183474505564164),(88,1474612),(89,815243897235578920),(90,105564391800872),(91,1139531666433941685),(92,1139531666231558188),(93,563009333827641380),(94,562982392571469860),(96,32039855012065095822385156),(97,1581239),(98,8412670144302153113621),(102,563005482718371881),(103,124824616366432827151122451),(104,3501383071578177821898116451357111458084290566),(105,855787295843983507),(106,126941823042827803957633030),(107,1135023664531472449),(108,119860459208856),(109,3984951620870580092969),(110,995412627851837494),(112,2048763550286114379647491600752646),(113,973114566983057902891163631620),(114,959366232875040796),(116,995407681258315926),(118,3166850113202586542088909032765238270226497542),(119,126035128678110234067312646),(120,64681331833555646700265495),(122,2150158270166174214993048353546246),(123,881516070392514679995069865989),(126,119861063262405),(127,119695462350815829554339846),(128,11437445226701668032534),(129,12953575568),(130,117107988783132),(131,954873083440406568),(132,84122639835164),(134,12953575607),(135,12148080680),(136,9297996782744185086015),(137,12953575611),(138,117107988668444),(139,117110136283164),(140,9335047908976143106088),(141,119861197553868),(142,819747498070695971),(143,107603696131628227092611108),(145,1896074823529308196),(146,37782916652445147303510038),(148,846779546229661740),(151,1711436584387452957),(152,1603340297994346532),(153,14429659283),(154,11068393250537116868637),(155,842270997523824668),(156,1715930838434488356),(157,8117526759219196526743),(158,5111731784857918585053938282995744),(160,139103052759068),(162,102815276302364),(163,12080128025),(164,3984960646211776692265),(165,175926222970927),(166,12819325087),(167,106113677393948),(168,1139536062667587612),(169,102814740275228),(170,125358956970084),(172,463926290916220973),(173,10920936392637800620073),(175,170159130087173402502007377056232668069894),(176,125351171489864),(178,4300247207529013704553771045199896),(179,88521089064988),(180,6936818042712248942636),(181,735401370846416605207612244006),(183,121506840666140),(185,124825944788752548711850034),(186,15385147562958698946601),(188,1076465325107781728),(189,1139527817471950892),(190,7084401006900702191645),(191,121510330736668),(192,139101174472732),(194,139100905971740),(195,88521089130524),(196,106115557187612),(197,139100906020892),(198,1765436344710070278),(199,229254952820781),(200,1841997538375368710),(201,7121298999197371154476),(202,563000534916046868),(203,1837526928123854914),(204,111),(205,8117414157133414563868),(207,11437445232199628939305),(208,8117414157133011845148),(209,170159129985684600992166132798790010339334),(212,1769972933713297474),(216,92918933536792),(217,1135023667216056444),(218,139098422247448),(219,32642952709671524061315084),(220,10256772556582583205911),(221,1139527816665464860),(223,1532048),(225,10920801280799883427865),(226,139102919065696),(231,15975173135896802664489),(235,14462684238689358585862),(236,1387210946589925417),(237,88521357598748),(238,106113677910044),(239,88521357131804),(240,29318849441099861742297108),(241,88520954880028),(242,56825786176067840299278380),(243,106113677795356),(244,88520417607708),(245,2810043636039774730222371287312854572144394244),(246,95668317397088),(247,121510732496924),(248,1751958535203815490),(249,121509792972828),(250,37782916814587378138382365),(251,139100904849436),(252,139102515462172),(253,1878069770868596777),(254,1949886),(255,106115556016156),(259,26296534919090384597655577),(260,103),(261,190),(263,4612172457768638652436),(264,732936672225165383824067371016),(265,7416077561919890145321),(270,8620816395821826323789499861336089),(272,121504357154844),(275,63),(277,16040452198),(279,53171270007002193249724695823788646406),(280,121510733455388),(281,10920927384338228887560),(282,1333121018059104294),(283,139103053766684),(284,1556591),(286,120410818642016),(287,4612140917728041345065),(288,1139527816263934048),(290,1139536064882180192),(291,15973490875),(292,1581243),(295,1026913085091373101),(296,11363433064927097757721),(297,118790096313830843708096548),(304,238),(307,10847144912193109418018),(308,1657385140911210513),(310,14430150825),(311,262470491963644309505084358662),(314,11363649242107526488089),(318,9335079443521799487584),(322,51509978324425546537373823031492870148),(324,1072086601833347569394869575686),(325,110511187435616),(330,119860458881048),(334,102816082649132),(336,427414925790639929054189556803002207272983),(337,89464606319615910372253732),(344,139102919295072),(347,6936768498718703976492),(352,163424709428498568361369796612),(353,2535568624824347347112648862203910),(355,9335119975916029411356),(364,116561185243190),(366,16040419431),(372,119695462494940364083109894),(376,10920675176161690722321),(380,262473817026188621641226010630),(385,1333094629780037670),(388,105564995911725),(389,237698391407338813264566026246),(398,117112149655684),(409,119860459012136),(413,14610114065644726231046),(421,49183484530838983912831842832118652951),(422,102266795630643),(427,11806353092076055748637),(428,68726255165481),(447,886454532660837893746031140900),(448,68726255165485),(453,30829600855720030204313616),(466,139100906020908),(480,4058747622506749141033),(484,309054435489309510021877967085213273018297121681571846),(490,1657385141381111849),(495,846779546565206060),(509,1661864000788758560),(517,463901001746063401),(518,1860053724232704050),(519,30529029805961730265759748),(520,108312768168068),(521,1657380193578623017),(522,1657385142790234153),(523,106114751643692),(537,1441187618846335017),(545,2804112281281264459785),(548,31133566426172603503026196),(549,13134568224770857803821),(562,139102516641820),(570,1441205211434975261),(571,139101174472748),(572,107605466447052119063502884),(584,139104127393836),(588,262470491963644311155090112518),(599,1387164214527172653),(607,855787295844098092),(615,1032479774832113866773736267782),(618,1612353544966168646),(620,17614319690371376648154070331187961862),(622,2150123604822501335320604474130436),(623,4612172460517820334109),(624,9335034389382376636596),(634,139102516641970),(635,121510330736736),(641,3800277006303952740393),(654,120960239009888),(667,64380908375745644525223960),(675,14765260896),(682,139102986395692),(683,4612172441275964211226),(690,139104060137516),(691,1396146124611698710),(692,14765138016),(694,1648378493627318318),(714,9335119974267701608492),(715,1646694),(717,208915598630941),(724,1387138925356883993),(726,1391665615533842461),(736,119997251088368065889673222),(737,1384550),(738,16040648806),(739,9924807708507631837218),(740,1876070),(752,563009333827641389),(761,14020088513049668526157),(764,85837312243812533516058644),(777,118210990096486),(780,3800322043400073584676),(791,10738204765),(798,15938536383717355175986),(825,9335079439124156448864),(833,14499438098204019703812),(836,208915598516253),(841,13134568225872584024105),(842,11400650846886330859556),(843,3481897),(845,3547421),(849,3252489),(853,6845693992),(857,208915598680155),(863,3481959),(864,1703885825068828578298268649308164),(866,3252503),(867,1711436585126076507),(876,3514653),(882,3481969),(884,47283362398233),(886,1333090231464960005),(893,3547433),(898,3416365),(900,3481901),(901,3547437),(903,32644576126734451198951449),(907,3547445),(908,3383607),(914,3383611),(917,1657393387718156329),(925,3547457),(926,139103523274797),(939,756693807639068712),(942,7464194158209324258287834796113936),(943,761163866054238253),(946,175928370536465),(947,563000536325267497),(949,1387155418031357977),(951,1026909785281298532),(958,13134536690777708666921),(962,1441205211434917917),(963,3449189),(968,3449191),(984,119860996178004),(985,1396149973036736534),(987,990909029164671124),(990,1026913082406707240),(1028,279253417023684628),(1120,13577938670708035428397),(1132,1042421682784182024677563334681),(1134,208915598762029),(1145,415961757322706005379592093700),(1162,139102919499924),(1166,13577258555143807836205),(1170,195720251220004),(1187,13134644787066249257001),(1213,1612345298024587311),(1215,3416373),(1217,208915598770235),(1218,3449141),(1224,169328482099220),(1226,3481957),(1232,2398292924906760044552),(1235,3383655),(1236,3416445),(1239,139104060186811),(1240,4612235516959917588512),(1242,169328750534676),(1243,3514709),(1246,1387164214258737193),(1248,1387164214124494893),(1249,1387137825644060713),(1255,14430150854),(1261,14430150806),(1266,554002134572900388),(1276,31132238197548901095252000),(1288,1711436585125978141),(1292,125357278396474),(1293,3416421),(1296,37783433354926297895436300),(1298,1396149973036736550),(1305,1711436583582261277),(1306,11806208973589176516640),(1308,16980222149),(1319,13134568224770857803817),(1320,255032272778388115965983621140),(1326,1711436584656273453),(1329,121510330073116),(1335,15237708729900702588978),(1336,138550747037720),(1339,1387141124380196884),(1366,4612172442925231693872),(1373,11437512782895236112425),(1382,250085953230210760012963512345),(1388,1603350193599430724),(1393,11363649243207575085076),(1407,10920927384338698674184),(1418,1711436585126076501),(1420,1603336998922854436),(1422,1387155418165714973),(1427,208915598639149),(1428,169334790332466),(1430,1387138925357015081),(1431,1026913077574344741),(1432,4612172462718655569956),(1434,16020112000496532172603412),(1436,11437445230550093045801),(1447,8412471985915394564120),(1451,1603340847750209572),(1452,13135468944696331903012),(1456,13208364209366676987945),(1458,29319587364910404303454237),(1461,13134568225872583958569),(1464,94912114086816707875545129),(1469,138546787434568),(1470,175926223028265),(1473,1441187619047579689),(1478,1134975282664087577),(1479,25692072022793869227982877),(1484,2398355981899552628777),(1491,911234489611508778457467584558),(1493,90673421170501635002310673),(1496,1135023662652006425),(1501,900819986736922649),(1505,1387155418434150425),(1511,1603406818917769252),(1521,1603340847750127651),(1533,11437512782895235981337),(1545,11363649259700249575429),(1550,139104060350560),(1557,96725650673923516201844767),(1561,1603340297994346537),(1565,13134644785966536302633),(1570,10920801279150615986201),(1580,463926290647719977),(1582,9335079442972648554696),(1601,1441205211435032607),(1603,1657385142522028080),(1604,120960574709908),(1605,120960709206212),(1616,32644797613773472068378665),(1617,3136225745947647483926),(1619,14315015690164528848900),(1622,13134581735571753148452),(1626,125357748715623),(1629,11806353092076257017881),(1630,16980222140),(1631,1441205211434917905),(1635,139102919499964),(1638,954846687443263509),(1644,25502392427),(1646,207996898847158477818741964804),(1649,13134644787066249322537),(1652,4612140911130032021512),(1660,1603350193599184932),(1662,10920936398135492943908),(1664,11068816619138860818468),(1668,4612172462718655569965),(1669,107606942186586264648130580),(1671,139103053717600),(1679,1603350193733672996),(1685,208922041360492),(1700,2398342472200383283220),(1706,31133566412661804620914708),(1713,1711436584656314445),(1715,983017481616946025062514106374),(1720,195720318328899),(1724,30527775301252385926938665),(1739,85837127704314202382565381),(1755,130307430383661),(1759,92918933520408),(1765,202326045212720),(1768,169330495365139),(1777,1441256888481456169),(1799,3726535061606871859208),(1808,139102516641888),(1810,1387155418031357981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x25b4044c18508c9 0xfc41b9809b005a 0x2fe09d851c805b 0x18240fe83bd0249) (w 0x1b944b685ef1182 0x72417b83ff0e6e 0xe8427a410b8256 0xe41f8809b0216)) (q (w 0xd8446782070016 0x1417b8373105e 0x128c05f410b805a 0x4bc39589db1a56) (w 0x115c28e40bf8bde 0x273c68786730276 0x25b2092c4c913b6 0x256c37480bf016e))) (q (q (w 0x26a439b86e50216 0x72417b83ff0e66 0xdcc1f8809b105e 0x2de002802d06c2) (w 0x2dc2a6855f01b1 0x256c37480bf12da 0x1cdc4d486e50216 0x26c0e483ff0e66)) (q (w 0xfc41b08373105e 0xb600282f7005a 0x26e6638cbd02a9 0xb6016836d1201) (w 0x68205bc07d0edd 0x82a03fc17f00fe 0x13205fc66b0802 0x102c43a40d986ee)))) (q (q (q (w 0x165c01688b30ba6 0x2a085c365119e 0x40c10541578492 0x2544288803282db) (w 0x2fc2488155198e 0xce1bb882f08ee 0x165a05fc365119d 0x31404c893314a2)) (q (w 0xc4443a882f12a2 0x24ca04cc02d1166 0x38840c0808b0216 0xb44598b2f0132) (w 0xcc1798377105e 0x165a062c0bf10ea 0x1c4c499869702b6 0xb445982510a2a))) (q (q (w 0x1344a884650217 0x602026c875105e 0xddc417804d0216 0x2fc06288750066) (w 0x7dc0a8403386ea 0x18246e58564809b 0xef41df81fd0016 0x2614372873516fa)) (q (w 0x8f205fc2fb0e26 0x3074248815500a2 0x2404006882f1a1e 0x31601688b30066) (w 0x1554085ccbd04f9 0x42c3364151874a 0x6f412285468217 0x1cd40a888e9146a))))) (q (q (q (q (w 0x3140008b1d130a 0xdac43a88cf05f6 0x22cc006882f06f2 0xcc480804d005a) (w 0x5461b588ce818b 0x20bc17d8b650622 0x56e01688b3001a 0x56c0b8c37910e9)) (q (w 0xb4459800d105e 0x26a0adc0331202 0x3140ad8951074a 0x664643409b809a) (w 0x23a40cf85971266 0x1cdc38c86e50136 0x21d43c282fb0e62 0x3141b58379119e))) (q (q (w 0xb4459800d105e 0x13602680331202 0x122c243806d09e5 0x9c11582e280db) (w 0x121c146851d03da 0x19a42ed8db70552 0x1c241818255048a 0x270c30c87130d2e)) (q (w 0x2cbc184887505ee 0x233c188804d06f2 0x2404006882f06d6 0x26e01688b30066) (w 0x42a036c06d1b6d 0x16c0d2830b02fa 0x2dc43d98281146a 0x1a5c39a8933077e)))) (q (q (q (w 0x165c47487190e4a 0x26c3868713130a 0x233c18889c30c32 0xde41b58875165e) (w 0x22cc006882f100a 0x240402682f7005a 0x62c39e405b8066 0xde44e188748137)) (q (w 0x20bc23a873312fe 0xbdc01688b3001a 0xcc480805b009a 0xefc5cc817080b7) (w 0xc4402d809b11d2 0xb4459800d105e 0x5440198901009a 0xb4459800d105e))) (q (q (w 0x2402019c0331202 0x133c399404d8492 0xef40b8805b96fa 0xcc4b6891b100a) (w 0xb4459800d105e 0x26e02680010416 0x684054807d0639 0x1dc018823d09da)) (q (w 0x54203ec03f00a6 0x34417807d0136 0x13601688b3009a 0x151c27f81f301d1) (w 0x48438c8b390c26 0x141c651870d12b6 0xdd441788751786 0x233c01688b306ee)))))) (q (q (q (q (q (w 0x25441de814f06ca 0x1dc2a3407d8416 0x23a40a7807d0137 0x14bc39282a080fb) (w 0x26d46a481950e1a 0x68c03185ed01f6 0x194c189805b00ce 0x40a883bf001a)) (q (w 0xcc4b6891b100a 0xb4459800d105e 0x34417803f0136 0x134474807d1202) (w 0x2da026c02d1166 0x14c0cd81a102a6 0x34c084876e80b7 0x41408a876e80c7))) (q (q (w 0x3644a8405b80b6 0x16a03ec901009a 0xada004c07d0012 0x61c3b787b70076) (w 0xe44196816f02ce 0x105c048829d0252 0x12fc00481e703ba 0x1f448081ff0226)) (q (w 0x68411881548013 0x1f448081ff00fe 0x1c3453780648077 0x37c0ca89b50a52) (w 0xef4081807b0076 0x2447486530626 0xcc4b6802d1166 0x26105890103fe)))) (q (q (q (w 0x240400481e702d9 0x1f2438b8d668013 0x133c39982e90056 0xdac1bc88cf10ea) (w 0xcc4b6891b100a 0xb4459800d105e 0x6004804d0002 0x154029807f02a9)) (q (w 0x3441780010062 0x601688b30012 0x17b435982a10f65 0x2ab43e487190e4a) (w 0x10cc17d81cf0e62 0xde44678875077e 0x20bc026891b06d6 0x22cc1898009001a))) (q (q (w 0xcc4b68653005a 0x6000802b91d2 0x79443a84ed0279 0xcb43b7816f02ce) (w 0xf7c03183910c86 0x9c14e8129028a 0x2440de803300a6 0x20bc00081e303b6)) (q (w 0xb44598009001a 0x2cbc01040018056 0x246c40285ef06f2 0xcc4b6802d1166) (w 0x233c1bb89010002 0x44c0c4838c8013 0x2cbc17980988043 0x401688b310ea))))) (q (q (q (q (w 0x22cc006890106ea 0x582015c82f005a 0x53c2a3403b8a06 0x34480804d80ee) (w 0x20bc015802d1166 0xbcc387803a8057 0x20bc2f78875165e 0xcc4b6802d1166)) (q (w 0x34480802b06ea 0x22cc0008009105e 0x20ba000c8cf005a 0x2404004c00d06d6) (w 0xd94000802d1166 0x52c07f40018002 0x3bc4c287330b82 0x201446782fb01aa))) (q (q (w 0x22cc019896d1236 0x240443a8001005a 0xb400488b28057 0x642004c9010056) (w 0x2fec2b6849904d2 0x32d412488e91576 0x1e8438d80071266 0x65c43a880501de)) (q (w 0x246c34481a90f2e 0x26143e28cd90b36 0x241bb882f0b52 0xb44598001119e) (w 0x2862015c03312da 0x16a44c287c51466 0x22cc019800112da 0x276c4ad403b805a)))) (q (q (q (w 0x165c08081210256 0x20bc015803b12a2 0x1c6c467800906ee 0x246c019896d01de) (w 0x401688b3100a 0x30c004400190ea 0xde441740018002 0x2601688b3001a)) (q (w 0x400483751201 0x7bc0f9800e8003 0x21c409985470eae 0x57c43081450a0a) (w 0x179c43287d510d2 0xfc09f800106b2 0xb840a680908013 0x2184130820b0516))) (q (q (w 0x179c43287d502be 0x4004813f06b2 0xae01f809a8013 0x4004835910bd) (w 0x5401580a506d6 0xfc3178d088013 0x2600480010bea 0xa0413d825b0885)) (q (w 0x69c16880aa8057 0xffc11a82810c42 0x8fc39986f30f42 0xbbc10f85f503f6) (w 0x241b980b0805b 0xce11085468013 0x19b2004c009007e 0x18241ea403b830a))))))) (q (q (q (q (q (q (w 0x6e00d82610946 0x1401fc3590161 0x29202dc4d70366 0x18e000805b01ca) (w 0x2c400683591065 0x18e00a800100c6 0x5040da803b028d 0x2400a80630077)) (q (w 0x1960da883280c7 0x1f600080290059 0xe32016c02d0001 0x814399800b1bc6) (w 0x288400887050ca6 0x1a41278035055a 0xbbc10f81a1068a 0x4601c80010bea))) (q (q (w 0x1f243e3873b0439 0xd62fa821f1306 0x9c3828d010719 0x7a41ff80910e66) (w 0x9400881bd03be 0xbbc10f80350016 0x45c03b80010bea 0x1f4052802d0072)) (q (w 0x541ac80b100c6 0x33f45bd40118002 0x169c3c586fb0386 0xd8427988d30832) (w 0x3405885eb022e 0x4406b806500ee 0x2400a82ef0076 0x460008063043e)))) (q (q (q (w 0x96006810f10b9 0x2600480110169 0x9842a381790415 0x21c0578ba68023) (w 0x9e350879700be 0x2016c2231c49 0x14a40084035807e 0x1d72008c63709c6)) (q (w 0x1e1c13d84790efa 0x1f1437987a10e16 0x5d40e681c10f92 0x87c2a08023164e) (w 0x6a01cc5f505de 0xfdc0f687370dca 0x98410583bd05c2 0x16a00dc01505f6))) (q (q (w 0xa403281b50072 0x2400080a50036 0x39c0674039802a 0xfc0a380648077) (w 0xef411c8414807f 0x7ec11f87a100b7 0x13ca031c03f000a 0x8f402580fd09ee)) (q (w 0x400d80628097 0x236439a4063802a 0x87c65083f50b2e 0x89c034c5eb05de) (w 0x24ba03ec24111a6 0x81c5668069024a 0x1940e48001077e 0x28e4279406985de))))) (q (q (q (q (w 0x30747108db70682 0x165c03480dd11a6 0x38841a0804a80d3 0x1a44fc8cb511a6) (w 0x140e4807d0016 0x401f806300ca 0x5400480390036 0x6c000803f06c2)) (q (w 0xa2401e401b802a 0x1ef450880398f92 0x205400087d510ca 0xfe08780b1001a) (w 0xe942aa80810231 0x1074008859e8097 0x1c4c4ca8715136e 0xefc5c740119322))) (q (q (w 0xdac42f804b0016 0x43c058800d102a 0x176c0e2809c80c7 0x43c05886ab0022) (w 0x342a034c36b10be 0x5cc32b826f0a7e 0xcec36281b90c7a 0x704034858512f6)) (q (w 0x352403181bd039a 0x26dc4ca804b0016 0x1c543898717134e 0x217c4c883110e1a) (w 0x3e401f887906d6 0x1c3ea88650012 0x2c400688150002 0xfe00d8863021e)))) (q (q (q (w 0x1a2466c859b01e9 0x261410c87c91322 0x1ef406a81230512 0x12e00087d510ca) (w 0x124419980511229 0x12c43c8d0f183a 0xfc052836b10be 0x43c058800d102a)) (q (w 0xfe00d88630012 0x17d408785e10161 0x12e000803f0036 0x217c04a80110d55) (w 0x2cc058836b01f2 0x205405285eb10c6 0x400d8009010a 0x1b440a4009807e))) (q (q (w 0x3074087885d001a 0x12c43c80091a1e 0x2600d8863007e 0x46029813702d1) (w 0xa5200dc3790011 0x6fc2b481ef03e6 0x206c0af80610016 0x1942f387cd1042)) (q (w 0xda405880a50052 0x540008009000a 0xa46df403f8036 0x2401f801b0006) (w 0xe00a80a50052 0x29401483790369 0xe0048003002a 0xdc00881e90341)))))) (q (q (q (q (q (w 0x1dc29b84f31912 0x166c26c403780a6 0x1f2419b8ad909aa 0xa244c287870f22) (w 0x2ec10c803701aa 0x57c2c2843b0016 0x174c2f385c3104a 0x19441087cd1056)) (q (w 0x4003800d0622 0x6c00180150012 0xfe00280b0806f 0xc004826d006e) (w 0xde006803e8007 0x5400480030362 0x29c05840038036 0x9c4000875f007f))) (q (q (w 0xe001801b0012 0xc0d8800d007d 0x5400482710036 0x263178b308007) (w 0x2200dc3770005 0x6c5a788330bce 0xc0a780010162 0x18bc0474009800a)) (q (w 0x18bc107403f90de 0x179c000803f01e6 0x92400580b10002 0x2dea01fc003029e) (w 0x21e44aa80591762 0x2400080b1007e 0xd945dd403f800a 0x179c1a682128097)))) (q (q (q (w 0x12c1b2885f0492 0x2401f82d90162 0x234a004c0010006 0x14004404b86ca) (w 0x26001803f0096 0x26004804d0005 0x20a4412841d01b5 0xc1bb8311102a)) (q (w 0xfe00085f50162 0x26541298c33004d 0x14bc67484230f46 0x316406d81230e26) (w 0x20a4596808f05e6 0x111c00d88151042 0x411485f5007e 0x192013c0b10622))) (q (q (w 0x24001802706ee 0xbc465381b6804f 0x14bc211886903e2 0x112c34b80f30a26) (w 0x17d46848b190262 0x8a44e08713132a 0x21bc622892c807f 0x26545e78697007e)) (q (w 0x17d411489c10e26 0x136c225403f8002 0x1c4c4ca85f51a12 0x400483111382) (w 0x134109886e809b 0x400485f5007e 0xcc05880270622 0xc1b68003029e))))) (q (q (q (q (w 0x2c1878020804f 0x17c20e809301b6 0xa3403986a90d46 0xab415480a3003e) (w 0x48c4f285f30e0e 0x17d4114813919d2 0x13c032401f85e6 0xce03a88288043)) (q (w 0xcc00f803d1029 0x2400180010042 0xfa00fc0b1004e 0x42fa822916ae) (w 0x1c4c4ca89470b2e 0x12c00082290ed6 0x7c01380090006 0x9c00182d90162))) (q (q (w 0x7e1b2885e8013 0xdb401380030012 0xc0a7809b0006 0x347c1bb81648013) (w 0x265411180030bce 0x2c400089bd0e26 0x126402b8ce88043 0x6a455d8bfb031a)) (q (w 0x2c6412485310016 0x179c5988d71124a 0x1c4c4ca8223000e 0x26f438687190086) (w 0x40108027868e 0x55a010c0b10006 0x150407c8033841e 0xc010886f0f7a)))) (q (q (q (w 0x179c0fa40218162 0x7c05882d90446 0x7e00180010042 0x2e3200dc01b1065) (w 0x400d802180b2 0x7c4aa804b10f2 0xdb405880090006 0x96c1e6401b8006)) (q (w 0x20242b381630356 0x6a409680cf0e52 0x18dc207882b01be 0x322c2798925083e) (w 0x1c644ca88250b42 0x14c42a185970832 0x36c38687130a52 0x26f42f38b310292))) (q (q (w 0x1f3440a8b4f0622 0xddc1f8881b1042 0xdb4058800106ca 0x9c000401f8006) (w 0xc1b680b1003e 0x49c0b180ce804f 0x2c64582f91196 0x92429485311186)) (q (w 0x106431c86370b2e 0x2494671869517c6 0x9c2f38cf90b42 0x1c640218713132a) (w 0x4111833d0e1a 0xdb4058801f01d6 0xe42013c00306ca 0xcc058403d82ba)))))))) (q (q (q (q (q (q (q (w 0x276c09d85468067 0x193c262863c807f 0x167c11680c119ba 0x1aac2c2811f023a) (w 0x21c409585670a1a 0x14a42988543007e 0x1f54003837709ae 0x1c6438b83110f7a)) (q (w 0x16a438989950e1a 0x7c1b2802710be 0x6c1b680b10012 0x1ef401980010006) (w 0x2400f80eb004e 0xc00d836d0162 0xd2c06782c0803f 0x8cc17e84dd013e))) (q (q (w 0x70c20f8bfb1576 0x24dc005805d0836 0x18c431b85970492 0x16843498a4f17c6) (w 0xc44491880b000e 0x1a5c38687250e32 0x2b8c3898995124a 0x194075836511a6)) (q (w 0xdb4058822306ee 0x145c27b811a804f 0x257c24c84c9007e 0x202c49b850d0386) (w 0x265449286971246 0x9c2f482230e26 0x1c64124800b17f6 0x1940758ae30e1a)))) (q (q (q (w 0x443c800906ee 0x234c1b680b1000e 0x6c0018365003e 0x165c15183c08037) (w 0x1a5c11180270036 0xd944698ae30e26 0x241bb806501d6 0x21e4001836d0162)) (q (w 0x2dea00dc001003e 0x6c2f58b6b0116 0x3ac5718713132a 0x7c43c806511a6) (w 0xddc1b2836d0162 0x2600480030002 0xe0c09a829301a1 0x48c4f287270e0e))) (q (q (w 0x2200dc5eb043e 0x1382004c00306ea 0x1420081130562 0x7c200873c803f) (w 0x26ba004c0030012 0x24105401f812e 0x234a001c0030186 0x261ac82fb1af2)) (q (w 0x304c6e8811d11e5 0x165c641814b0eca 0x1c6439d871706a2 0x2c5418887bf0f92) (w 0x41c43c87bd10be 0x2c400380010012 0x29400a8003044e 0xb3c22182ac804f))))) (q (q (q (q (w 0x12a411a82810e16 0x1d9c37987c9038e 0x8fc52e802309be 0x87c2f5853303f6) (w 0x8c1b981b28047 0x294087800505ee 0xbec01180048067 0x9c01980148047)) (q (w 0x6ca013c0010006 0x9c000835906d6 0x8c1af81b28067 0xc00080330162) (w 0x8e0138015014a 0x9c011836b1029 0x460f180108047 0x8bc3998a1b1875))) (q (q (w 0x197c3638d630c62 0xd2013c5f511ba 0xac156403386e6 0x12a438586fb078e) (w 0xb0c26f87c9047e 0xbbc10f85f5004e 0x206c3e68821000a 0x5400180010066)) (q (w 0x9e01a8361006a 0x51403f801d0025 0x15b420a81eb00a6 0xc402a879d037a) (w 0x52c0c8811107fe 0xbec3c28619124a 0x202c6418cbf0012 0x1b944ca82231066)))) (q (q (q (w 0x26f44c287350e26 0xba004c8b711a6 0x25fc50d8b59089e 0xc53880088027) (w 0x8c00a83730002 0xcca004c0271066 0xc4008c01100fe 0x32240bf8332803b)) (q (w 0x760188055003a 0x23cc07180c71321 0x71c0eb87190e2e 0x8b410c87bf0f92) (w 0x260c4d882ed05fe 0x194c1df8aad00ce 0x9e00387d510ca 0x9c43080530039))) (q (q (w 0x2174001800110be 0xc94008401d8f7a 0x3241e440118062 0x1d9419b86c10196) (w 0x1c9439d87171856 0x194c4c187bf0f92 0x42013c0070626 0x864013401180a6)) (q (w 0x4400580bb045a 0x1f5443284d7003a 0x217400a80030002 0xc402a88790f7a) (w 0xe040118009102a 0x2443c885d0002 0x14ec01c86648023 0x219400087bd0022)))))) (q (q (q (q (q (w 0xc43c88150faa 0x43c004885d002a 0x12401b40098012 0x2400a80030002) (w 0x3400288b68023 0x16c65d401d920a 0x1e2c3c3873b0f46 0x298c279402385de)) (q (w 0x8c2d340278832 0x3445b8117004e 0x400e821f0bd6 0x2414001813f0366) (w 0x22011c0110012 0x8c0708011003a 0x44482880b1246 0x4600480030002))) (q (q (w 0x24008802510c5 0x165405f89bc8013 0x7dc335866d046e 0xdac03540118162) (w 0x5400480010022 0x442d6802c8023 0x5400180010162 0x1040094011800a)) (q (w 0xbec3c289a10e66 0x2c4009c22303a2 0x540fc80030002 0x140048011014a) (w 0x2bfc0c786f28023 0x71c25482d30886 0xffc2098415055a 0x1cd43d187071706)))) (q (q (q (w 0x87c17785eb0246 0x400880030162 0x3e40f0401d802a 0xc00080b10026) (w 0x4e00a8011003a 0x4c00881850e79 0xfec20a40138012 0x9841058609077a)) (q (w 0x5400981d105de 0x4600180110002 0x2c2009c015006e 0xa4052800d0112) (w 0x10242d3400d802a 0x1ccc0208a1b01c2 0x17ac00684751c1e 0x417d8013043e))) (q (q (w 0x5400181d50012 0xb1c336400d8022 0xf2008c1f70cd6 0x21842fc82dd074a) (w 0xef41df86d903fa 0x217c58e8b8f0e2a 0x3e4434859706d6 0x74408780b10a1e)) (q (w 0x5ec03c40138022 0x762488332802b 0x74334855f0665 0x25fc19b80df122a) (w 0x2c18883570e66 0xdac42f8015074a 0x4440a8013014a 0x2c443180030012))))) (q (q (q (q (w 0x217a004c00d021e 0x2c42cb836b012a 0x48c3d14013821e 0x17ac0098869123a) (w 0x43c05880090452 0x205443180030002 0x344318025001a 0xddc004c2090b86)) (q (w 0x9240ac800a801b 0xdb400080090162 0x60439e40138012 0xe6c00f40158012) (w 0x3b4123800a803b 0x24942c485290b8a 0x21a42d08c5d00e2 0x21bc2cb89cf0992))) (q (q (w 0x144436c899510e2 0x9d438a87130a16 0x219400085eb0452 0x3ac00181cb0faa) (w 0x240098375102a 0x7e058800d002a 0x2a011c3750011 0x8c43c8249017a)) (q (w 0x405882290012 0x2fec2e3401f803e 0xbc4147844300e6 0x11e410882350dda) (w 0x26545f182ad0552 0x1c4c38387190d2e 0x20cc25781230e1a 0x17ac1388229000e)))) (q (q (q (w 0x5400680cd05e6 0x400980b1003e 0x6a00ac00902ae 0x48c3838bab044e) (w 0x8e2f582290622 0x1a0a00ec01d0011 0x99c0d686eb0076 0x8c00d84dd0716)) (q (w 0x8d42d080450c6e 0x1c4c2068697132a 0xa44149828f0e1a 0x7400581d90626) (w 0x2eac15682a900de 0x48c4f28707026a 0x1c00985eb05e6 0x5400f80010452))) (q (q (w 0x14545bd401b8162 0x4e40978833003b 0x6c00685eb0452 0xc00080b1002a) (w 0xdb400440138026 0xdd400840138026 0x561ba88788023 0x4600480130022)) (q (w 0x8dc14a85110f61 0x3433584910cda 0x4c00481ff0006 0xddc01088328037) (w 0x4400d89550096 0x4600480010162 0x1a5c4ca80f70159 0x1c4c0238719136e))))))) (q (q (q (q (w 0x11246aa870d0e2a 0x205200dc0f915c6 0x21ba00fc3750a22 0x27a00fc01f06ea) (w 0x16844f284210b0e 0x289455d825701b6 0x2eea010c223000e 0x2f3c010881b0b2e)) (q (w 0x1c4c38c8725132a 0x2c1a68a770e1a 0x176c10583bd0226 0x333400984770cd6) (w 0x2410480010446 0xa12010c0090186 0x1c6436c80db1b2e 0x2b8c050870d0e2a))) (q (q (w 0x23241de81030622 0x2e429480c30416 0x243c0e5866b0bb6 0x333400f80211052) (w 0xc00080b1000e 0x4c00484770022 0x6c4694007801a 0x143c49b85970186)) (q (w 0x4fc29a837910f2 0x1444001401b916e 0x1c4aa801b1066 0x2400180010022) (w 0x3404684ee800f 0x5c00c831d0822 0x6ec0bd8cc7001e 0x36009800908ee)))) (q (q (q (w 0x269c4ca8cad16c1 0x2b8c59a870d0e26 0x97c2c283110446 0x1afc1bf85a0801f) (w 0x1c6c38f8a1b0d2e 0x13240b540118b0a 0x4040a180f10466 0x161412f800f0022)) (q (w 0x12c00e83110446 0x20cc0008003002a 0x3445b800906ee 0x1e0098005000e) (w 0x241bb83751029 0x240668156801b 0x2c40068001000e 0x1c5c5948082801b))) (q (q (w 0x260c2ab87c902ba 0x100c005834d00f6 0xef4089810d0206 0x1c2f3820b03fe) (w 0x3e00980090002 0x2c18781130325 0x60c0ae820f066e 0x19943e487170d36)) (q (w 0x3ac0e5853b0bce 0x240018001001e 0x2c400680070026 0x8242e48013000a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h52 h56 h58 h60 h63 h64 h111 h117 h120 h122 h123 h124 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u116 := (R (R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3925,(R u1 Z6 1),(R u1 Z6 1)⟩,Z833,(R u92 Z1633 92),Z2799⟩,⟨⟨(R Z296 u69 69),Z4001,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z996 u28 28) u52 52),Z1931,Z3318⟩,⟨⟨Z470,Z4073,Z470,Z470⟩,Z1209,(R (R Z2222 u111 111) u123 123),Z3521⟩,⟨Z659,(R Z1468 u30 30),(R (R Z2487 u108 108) u128 128),Z3769⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3946,(R u1 Z37 1),(R u1 Z37 1)⟩,Z878,Z1729,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z334,Z4019,Z334,Z334⟩,Z1060,(R u101 (R u71 Z2000 71) 101),Z3352⟩,⟨⟨Z493,Z4094,Z493,Z493⟩,(R u121 Z1270 121),Z2299,Z3578⟩,⟨Z704,Z1533,(R (R Z2563 u52 52) u58 58),Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3965,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z904,Z1813,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z369 71),Z4037,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1129,(R u57 Z2074 57),Z3412⟩,⟨⟨Z547,Z4118,Z547,Z547⟩,(R u92 Z1326 92),Z2348,Z3635⟩,⟨Z761,Z1555,(R u116 Z2621 116),Z3874⟩⟩,⟨⟨⟨Z164,Z3983,Z164,Z164⟩,Z932,(R u37 Z1880 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z441,Z4055,Z441,Z441⟩,(R u71 Z1175 71),Z2135,Z3472⟩,⟨⟨Z603,(R Z4146 u63 63),Z603,Z603⟩,(R u124 (R u92 Z1424 92) 124),Z2373,Z3691⟩,⟨Z791,Z1591,Z2758,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3930,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z856 65),(R u37 (R u1 Z1666 1) 37),Z2806⟩,⟨⟨(R u7 Z306 7),Z4005,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u116 (R u92 Z1014 92) 116),(R u101 Z1936 101),Z3323⟩,⟨⟨Z477,Z4079,Z477,Z477⟩,(R Z1230 u120 120),(R u44 Z2228 44),Z3531⟩,⟨Z680,Z1487,(R u57 Z2497 57),Z3780⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3951,(R u1 Z41 1),(R u1 Z41 1)⟩,Z882,Z1752,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4023,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1098 u30 30),(R u56 Z2025 56),Z3375⟩,⟨⟨Z499,(R Z4102 u63 63),Z499,Z499⟩,(R u121 Z1277 121),Z2329,Z3608⟩,⟨(R u7 Z716 7),Z1537,(R u116 Z2570 116),Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3969,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z909,Z1822,(R u57 Z3014 57)⟩,⟨⟨(R u1 Z392 1),Z4041,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1141 7),(R u121 Z2093 121),Z3433⟩,⟨⟨(R u44 Z555 44),(R Z4130 u63 63),(R u44 Z555 44),(R u44 Z555 44)⟩,Z1353,Z2358,Z3651⟩,⟨Z770,Z1564,(R u124 (R u116 Z2675 116) 124),Z3879⟩⟩,⟨⟨⟨Z247,Z3987,Z247,Z247⟩,Z947,(R u101 Z1898 101),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z450,Z4059,Z450,Z450⟩,Z1187,Z2152,Z3496⟩,⟨⟨Z615,(R Z4152 u63 63),Z615,Z615⟩,(R u124 (R u92 Z1429 92) 124),Z2379,Z3713⟩,⟨Z799,Z1597,(R u56 Z2765 56),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3938 u63 63),(R u65 Z25 65),(R u65 Z25 65)⟩,Z866,(R u101 (R u65 Z1692 65) 101),(R Z2832 u63 63)⟩,⟨⟨(R u71 Z319 71),Z4009,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1028,(R u101 Z1940 101),Z3328⟩,⟨⟨Z482,Z4086,Z482,Z482⟩,(R u57 Z1239 57),(R u44 Z2236 44),Z3566⟩,⟨Z689,(R Z1497 u125 125),(R u121 Z2516 121),Z3787⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3955,(R u1 Z45 1),(R u1 Z45 1)⟩,Z887,Z1758,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z342 7),Z4027,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1109,Z2033,Z3385⟩,⟨⟨Z515,Z4107,Z515,Z515⟩,Z1288,Z2339,Z3614⟩,⟨(R u71 Z733 71),Z1542,(R Z2592 u122 122),Z3841⟩⟩,⟨⟨⟨Z141,Z3973,Z141,Z141⟩,Z914,(R Z1841 u52 52),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z415 65),Z4045,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1148 7),(R u121 Z2106 121),Z3449⟩,⟨⟨(R Z567 u28 28),Z4134,(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1363 u28 28),Z2365,Z3663⟩,⟨Z774,Z1580,(R u124 (R u116 Z2688 116) 124),Z3897⟩⟩,⟨⟨⟨Z267,Z3991,Z267,Z267⟩,Z970,(R u37 Z1907 37),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z455,Z4065,Z455,Z455⟩,Z1194,(R Z2168 u122 122),Z3508⟩,⟨⟨Z632,Z4160,Z632,Z632⟩,(R u124 (R u92 Z1435 92) 124),(R u44 Z2448 44),Z3743⟩,⟨Z805,Z1606,(R u56 Z2769 56),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3942,(R u65 Z33 65),(R u65 Z33 65)⟩,Z873,Z1712,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u71 Z328 71),Z4015,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1973 7) 37),Z3337⟩,⟨⟨Z486,Z4090,Z486,Z486⟩,(R u57 Z1248 57),(R u37 Z2278 37),Z3572⟩,⟨Z699,Z1529,Z2541,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3961,(R u65 Z70 65),(R u65 Z70 65)⟩,Z897,Z1765,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z365 71),(R Z4033 u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1124,(R Z2061 u120 120),Z3395⟩,⟨⟨Z541,(R Z4113 u63 63),Z541,Z541⟩,(R (R Z1312 u28 28) u58 58),Z2344,Z3618⟩,⟨(R u71 Z745 71),Z1546,(R Z2615 u52 52),Z3861⟩⟩,⟨⟨⟨Z159,(R Z3979 u63 63),Z159,Z159⟩,Z921,(R Z1866 u108 108),Z3158⟩,⟨⟨(R u65 Z424 65),Z4051,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1165 71),Z2122,Z3456⟩,⟨⟨(R u92 Z586 92),Z4140,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u92 Z1372 92),Z2369,Z3670⟩,⟨Z780,Z1586,(R u37 Z2716 37),Z3901⟩⟩,⟨⟨⟨Z285,Z3997,Z285,Z285⟩,(R Z991 u28 28),(R u37 Z1912 37),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z459,Z4069,Z459,Z459⟩,Z1199,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3514⟩,⟨(R Z647 u69 69),(R u124 (R u92 Z1440 92) 124),(R (R Z2483 u108 108) u111 111),Z3757⟩,⟨(R u1 Z817 1),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2773,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3926,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u65 Z840 65),(R u92 Z1638 92),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u7 Z303 7),Z4002,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u92 Z1001 92),(R u101 Z1932 101),Z3319⟩,⟨⟨Z472,Z4074,Z472,Z472⟩,Z1210,(R u44 Z2224 44),Z3524⟩,⟨(R Z675 u30 30),(R Z1469 u30 30),Z2488,Z3775⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3947,(R u1 Z38 1),(R u1 Z38 1)⟩,Z879,Z1732,(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u7 Z335 7),Z4020,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1072 u69 69) u117 117),Z2011,Z3353⟩,⟨⟨Z494,Z4099,Z494,Z494⟩,(R u121 Z1271 121),(R u101 Z2307 101),Z3579⟩,⟨(R u7 Z707 7),Z1534,(R (R Z2565 u52 52) u58 58),Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3966,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z905,Z1814,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z370 71),Z4038,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1135 7),(R u57 Z2076 57),Z3417⟩,⟨⟨Z548,Z4120,Z548,Z548⟩,(R u92 Z1328 92),Z2349,Z3639⟩,⟨Z762,Z1556,(R u116 Z2623 116),Z3875⟩⟩,⟨⟨⟨Z179,Z3984,Z179,Z179⟩,Z935,(R u37 (R Z1888 u5 5) 37),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z443,Z4056,Z443,Z443⟩,Z1177,(R Z2142 u58 58),Z3475⟩,⟨⟨Z605,Z4147,Z605,Z605⟩,(R u92 Z1426 92),Z2374,Z3696⟩,⟨Z795,Z1592,Z2760,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3935,(R u65 Z21 65),(R u65 Z21 65)⟩,Z859,(R u37 (R u1 Z1672 1) 37),(R u56 Z2807 56)⟩,⟨⟨(R u7 Z315 7),Z4006,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u116 (R u92 Z1016 92) 116),(R u101 Z1937 101),Z3324⟩,⟨⟨Z478,Z4080,Z478,Z478⟩,(R Z1233 u120 120),(R u44 Z2230 44),Z3534⟩,⟨Z682,Z1490,(R u57 Z2499 57),Z3783⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3952,(R u1 Z42 1),(R u1 Z42 1)⟩,Z883,Z1753,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z339 7),Z4024,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1100 u30 30),(R u56 Z2028 56),Z3380⟩,⟨⟨Z503,Z4103,Z503,Z503⟩,(R u121 Z1279 121),Z2332,Z3610⟩,⟨(R u7 Z719 7),Z1539,(R u116 Z2579 116),Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3970,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z910,Z1825,(R u57 Z3015 57)⟩,⟨⟨(R u1 Z396 1),Z4042,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1143 7),(R u121 Z2096 121),Z3434⟩,⟨⟨Z557,(R Z4131 u63 63),Z557,Z557⟩,Z1358,Z2359,Z3653⟩,⟨Z771,Z1565,(R u124 (R u116 Z2681 116) 124),Z3881⟩⟩,⟨⟨⟨Z261,Z3988,Z261,Z261⟩,Z956,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z452,Z4060,Z452,Z452⟩,(R u56 Z1189 56),(R (R Z2164 u108 108) u122 122),Z3500⟩,⟨⟨(R Z621 u5 5),Z4153,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u124 (R u92 Z1430 92) 124),Z2386,Z3716⟩,⟨Z800,Z1598,(R u56 Z2766 56),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3939,(R u65 Z26 65),(R u65 Z26 65)⟩,Z868,(R u101 (R u65 Z1698 65) 101),Z2850⟩,⟨⟨(R u71 Z320 71),Z4010,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1032,Z1957,Z3331⟩,⟨⟨Z483,Z4087,Z483,Z483⟩,(R u57 Z1242 57),(R u44 Z2238 44),Z3568⟩,⟨Z690,(R Z1498 u125 125),(R u121 Z2523 121),Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3958,(R u65 Z66 65),(R u65 Z66 65)⟩,Z891,Z1761,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z343 7),Z4028,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1112,Z2048,Z3386⟩,⟨⟨Z523,Z4108,Z523,Z523⟩,(R (R Z1309 u28 28) u30 30),Z2341,Z3615⟩,⟨(R u71 Z736 71),Z1543,Z2594,Z3853⟩⟩,⟨⟨⟨Z155,Z3974,Z155,Z155⟩,Z916,Z1845,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z418 65),Z4048,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1149 7),(R u121 Z2109 121),Z3451⟩,⟨⟨Z573,Z4135,Z573,Z573⟩,(R Z1364 u28 28),Z2366,Z3665⟩,⟨Z775,Z1581,(R u124 (R u116 Z2693 116) 124),Z3898⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3992,(R Z269 u5 5),(R Z269 u5 5)⟩,Z971,(R u37 Z1909 37),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z456,Z4066,Z456,Z456⟩,(R u56 Z1195 56),(R (R Z2169 u108 108) u122 122),Z3509⟩,⟨⟨Z635,(R Z4161 u63 63),Z635,Z635⟩,(R u124 (R u92 Z1436 92) 124),(R u44 Z2453 44),Z3745⟩,⟨Z809,Z1614,Z2770,Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3943,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z875,Z1724,(R u56 Z2863 56)⟩,⟨⟨(R u71 Z330 71),(R Z4016 u63 63),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1050,(R u37 (R u7 Z1974 7) 37),Z3339⟩,⟨⟨Z487,Z4091,Z487,Z487⟩,(R u57 Z1250 57),(R u37 Z2281 37),Z3574⟩,⟨Z701,Z1530,Z2547,Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3962,(R u65 Z71 65),(R u65 Z71 65)⟩,Z899,Z1773,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z366 71),Z4034,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1126,Z2064,Z3401⟩,⟨⟨Z544,Z4114,Z544,Z544⟩,(R (R Z1313 u30 30) u58 58),Z2345,Z3619⟩,⟨(R u71 Z748 71),Z1547,(R Z2616 u52 52),Z3866⟩⟩,⟨⟨⟨Z160,Z3980,Z160,Z160⟩,Z922,(R u37 Z1873 37),Z3166⟩,⟨⟨(R u65 Z431 65),Z4052,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1169 71),(R u44 Z2128 44),Z3458⟩,⟨⟨(R Z594 u108 108),Z4141,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u92 Z1373 92),Z2370,Z3675⟩,⟨Z785,Z1588,Z2753,Z3902⟩⟩,⟨⟨⟨Z287,(R Z3998 u63 63),Z287,Z287⟩,(R (R Z992 u28 28) u52 52),(R u37 Z1913 37),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z460,Z4070,Z460,Z460⟩,(R u56 Z1200 56),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3515⟩,⟨(R Z651 u69 69),(R u92 Z1441 92),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3759⟩,⟨(R u1 Z821 1),(R (R Z1630 u30 30) u64 64),Z2796,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3927,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u65 Z843 65),(R Z1656 u128 128),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u7 Z304 7),Z4003,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u116 (R u92 Z1005 92) 116),(R u101 Z1933 101),Z3321⟩,⟨⟨Z473,Z4077,Z473,Z473⟩,Z1220,(R u44 Z2225 44),Z3528⟩,⟨(R Z678 u30 30),(R Z1470 u30 30),(R u57 Z2490 57),Z3776⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3948,(R u1 Z39 1),(R u1 Z39 1)⟩,Z880,Z1734,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u7 Z336 7),Z4021,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1076,Z2022,Z3372⟩,⟨⟨Z496,Z4100,Z496,Z496⟩,(R u121 Z1274 121),(R u101 Z2311 101),Z3589⟩,⟨(R u7 Z710 7),Z1535,(R Z2566 u58 58),Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3967,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z907,Z1817,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z386,Z4039,Z386,Z386⟩,(R u7 Z1137 7),(R u57 Z2080 57),Z3425⟩,⟨⟨(R u44 Z550 44),Z4128,(R u44 Z550 44),(R u44 Z550 44)⟩,(R Z1339 u122 122),Z2351,Z3644⟩,⟨Z764,Z1558,(R u116 Z2626 116),Z3876⟩⟩,⟨⟨⟨Z185,Z3985,Z185,Z185⟩,Z938,(R u101 Z1890 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z444,Z4057,Z444,Z444⟩,Z1182,Z2148,Z3477⟩,⟨⟨Z609,Z4148,Z609,Z609⟩,(R u124 (R u92 Z1427 92) 124),Z2375,Z3708⟩,⟨Z797,Z1594,Z2762,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3936,(R u65 Z22 65),(R u65 Z22 65)⟩,Z864,(R u37 (R u1 Z1677 1) 37),(R u56 Z2810 56)⟩,⟨⟨(R u7 Z316 7),Z4007,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1023,(R u101 Z1938 101),Z3325⟩,⟨⟨Z479,Z4083,Z479,Z479⟩,(R Z1234 u120 120),(R u44 Z2232 44),Z3563⟩,⟨Z683,(R Z1495 u125 125),(R u57 Z2503 57),Z3784⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3953,(R u1 Z43 1),(R u1 Z43 1)⟩,Z884,Z1755,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z340 7),Z4025,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1102 u30 30),(R u56 Z2030 56),Z3382⟩,⟨⟨Z509,Z4105,Z509,Z509⟩,(R u121 Z1280 121),Z2333,Z3612⟩,⟨(R u7 Z722 7),Z1540,(R u116 Z2580 116),Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3971,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z912,Z1831,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨(R u1 Z398 1),Z4043,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1145 7),(R u121 Z2100 121),Z3437⟩,⟨⟨(R u44 Z559 44),Z4132,(R u44 Z559 44),(R u44 Z559 44)⟩,Z1359,Z2361,Z3660⟩,⟨Z772,(R Z1577 u63 63),(R u124 (R u116 Z2682 116) 124),Z3895⟩⟩,⟨⟨⟨Z263,Z3989,Z263,Z263⟩,Z958,Z1905,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z453,Z4063,Z453,Z453⟩,(R u56 Z1191 56),(R (R Z2166 u108 108) u122 122),Z3501⟩,⟨⟨Z628,Z4156,Z628,Z628⟩,(R u124 (R u92 Z1433 92) 124),(R Z2408 u63 63),Z3718⟩,⟨Z802,Z1600,(R u56 Z2767 56),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3940,(R u65 Z31 65),(R u65 Z31 65)⟩,Z869,(R u101 (R u65 Z1703 65) 101),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u71 Z321 71),Z4011,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1038,(R u37 (R u7 Z1962 7) 37),Z3333⟩,⟨⟨Z484,Z4088,Z484,Z484⟩,(R u57 Z1244 57),(R u44 Z2241 44),Z3569⟩,⟨Z691,(R Z1499 u125 125),(R u121 Z2529 121),Z3792⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3959 u63 63),(R u65 Z67 65),(R u65 Z67 65)⟩,Z892,Z1762,(R u57 Z2925 57)⟩,⟨⟨Z360,Z4029,Z360,Z360⟩,Z1115,Z2055,Z3388⟩,⟨⟨Z526,Z4109,Z526,Z526⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2342,Z3616⟩,⟨(R u71 Z739 71),Z1544,Z2607,Z3854⟩⟩,⟨⟨⟨Z157,Z3975,Z157,Z157⟩,Z917,(R u116 Z1847 116),(R u57 Z3123 57)⟩,⟨⟨(R u65 Z421 65),(R Z4049 u63 63),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1161 71),Z2112,Z3452⟩,⟨⟨(R u92 Z578 92),Z4138,(R u92 Z578 92),(R u92 Z578 92)⟩,(R Z1365 u28 28),Z2367,Z3666⟩,⟨Z777,Z1582,(R (R u116 Z2696 116) u120 120),Z3899⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3993,(R Z270 u5 5),(R Z270 u5 5)⟩,Z973,(R u37 Z1910 37),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z457,Z4067,Z457,Z457⟩,Z1196,Z2170,Z3510⟩,⟨⟨Z644,(R Z4167 u63 63),Z644,Z644⟩,(R u124 (R u92 Z1438 92) 124),(R Z2459 u64 64),Z3746⟩,⟨Z811,(R (R Z1627 u28 28) u30 30),Z2771,Z3919⟩⟩⟩,⟨⟨⟨⟨Z35,Z3944,Z35,Z35⟩,Z876,Z1726,(R u56 Z2875 56)⟩,⟨⟨(R u71 Z331 71),Z4017,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1051,(R u101 (R u71 Z1988 71) 101),Z3341⟩,⟨⟨Z488,Z4092,Z488,Z488⟩,(R u57 Z1251 57),(R u37 Z2284 37),Z3575⟩,⟨Z702,Z1531,Z2560,Z3825⟩⟩,⟨⟨⟨Z87,Z3963,Z87,Z87⟩,Z901,Z1787,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z367 71),Z4035,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1127,(R u57 Z2067 57),Z3405⟩,⟨⟨Z545,Z4115,Z545,Z545⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2346,Z3620⟩,⟨Z758,Z1553,(R Z2617 u52 52),Z3868⟩⟩,⟨⟨⟨Z161,Z3981,Z161,Z161⟩,Z924,(R u37 Z1874 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z436,Z4053,Z436,Z436⟩,(R u71 Z1171 71),(R u44 Z2130 44),Z3469⟩,⟨⟨Z599,Z4142,Z599,Z599⟩,(R Z1393 u123 123),Z2371,Z3689⟩,⟨Z787,Z1589,(R u56 Z2754 56),Z3903⟩⟩,⟨⟨⟨Z290,Z3999,Z290,Z290⟩,(R (R Z994 u28 28) u52 52),(R u37 Z1914 37),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z462,Z4071,Z462,Z462⟩,(R u56 Z1201 56),(R (R Z2220 u108 108) u123 123),Z3517⟩,⟨Z652,Z1447,(R (R Z2485 u111 111) u128 128),Z3762⟩,⟨(R u1 Z823 1),(R (R Z1631 u28 28) u64 64),Z2797,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3928,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z847 65),Z1659,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u7 Z305 7),Z4004,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u116 (R u92 Z1011 92) 116),(R u101 Z1934 101),Z3322⟩,⟨⟨Z476,(R Z4078 u63 63),Z476,Z476⟩,Z1222,(R u44 Z2227 44),Z3530⟩,⟨Z679,(R Z1472 u30 30),(R u57 Z2493 57),Z3778⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3949,(R u1 Z40 1),(R u1 Z40 1)⟩,Z881,Z1749,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z337 7),Z4022,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1097 u30 30),(R u56 Z2023 56),Z3373⟩,⟨⟨Z497,(R Z4101 u63 63),Z497,Z497⟩,(R u121 Z1276 121),(R (R Z2325 u111 111) u125 125),Z3593⟩,⟨(R u7 Z713 7),Z1536,(R (R Z2567 u52 52) u58 58),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3968,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z908,Z1818,(R u57 Z3013 57)⟩,⟨⟨(R u1 Z389 1),Z4040,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1139 7),(R u57 Z2083 57),Z3427⟩,⟨⟨Z551,Z4129,Z551,Z551⟩,Z1341,Z2356,Z3645⟩,⟨Z768,Z1559,(R Z2646 u123 123),Z3877⟩⟩,⟨⟨⟨Z191,Z3986,Z191,Z191⟩,Z943,(R u101 Z1891 101),Z3204⟩,⟨⟨Z446,Z4058,Z446,Z446⟩,Z1184,Z2150,Z3488⟩,⟨⟨Z612,Z4151,Z612,Z612⟩,(R u92 Z1428 92),Z2376,Z3710⟩,⟨Z798,Z1595,(R u56 Z2764 56),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3937 u63 63),(R u65 Z23 65),(R u65 Z23 65)⟩,Z865,(R u37 (R u1 Z1678 1) 37),(R u56 Z2813 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4008,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1025,(R u101 Z1939 101),Z3327⟩,⟨⟨Z481,Z4085,Z481,Z481⟩,Z1235,(R u44 Z2234 44),Z3564⟩,⟨Z685,(R Z1496 u125 125),Z2511,Z3786⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3954,(R u1 Z44 1),(R u1 Z44 1)⟩,Z885,Z1756,(R u57 Z2922 57)⟩,⟨⟨(R u7 Z341 7),Z4026,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1105,(R u56 Z2031 56),Z3384⟩,⟨⟨Z512,Z4106,Z512,Z512⟩,Z1282,Z2335,Z3613⟩,⟨(R u7 Z723 7),Z1541,Z2586,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3972,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z913,(R u44 Z1833 44),(R u57 Z3110 57)⟩,⟨⟨Z410,Z4044,Z410,Z410⟩,(R u7 Z1146 7),(R u121 Z2102 121),Z3443⟩,⟨⟨(R u44 Z564 44),Z4133,(R u44 Z564 44),(R u44 Z564 44)⟩,(R Z1362 u28 28),Z2362,Z3661⟩,⟨Z773,(R Z1579 u63 63),(R u124 (R u116 Z2687 116) 124),Z3896⟩⟩,⟨⟨⟨Z264,Z3990,Z264,Z264⟩,Z968,(R u37 Z1906 37),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z454,(R Z4064 u63 63),Z454,Z454⟩,Z1193,(R (R Z2167 u108 108) u122 122),Z3505⟩,⟨⟨Z631,(R Z4157 u63 63),Z631,Z631⟩,(R u92 Z1434 92),Z2435,Z3738⟩,⟨Z804,Z1604,(R u56 Z2768 56),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3941,(R u65 Z32 65),(R u65 Z32 65)⟩,Z871,(R u101 (R u65 Z1704 65) 101),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u71 Z327 71),Z4012,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1971 7) 37),Z3335⟩,⟨⟨Z485,Z4089,Z485,Z485⟩,(R u57 Z1245 57),Z2276,Z3570⟩,⟨Z696,Z1528,(R Z2537 u117 117),Z3820⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3960,(R u65 Z68 65),(R u65 Z68 65)⟩,Z895,Z1763,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z362 71),Z4032,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1123,(R Z2060 u120 120),Z3390⟩,⟨⟨Z540,Z4112,Z540,Z540⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2343,Z3617⟩,⟨(R u71 Z742 71),Z1545,Z2612,Z3857⟩⟩,⟨⟨⟨Z158,Z3978,Z158,Z158⟩,Z919,(R u116 Z1850 116),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z422 65),Z4050,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1163 71),Z2117,Z3454⟩,⟨⟨(R u92 Z584 92),(R Z4139 u63 63),(R u92 Z584 92),(R u92 Z584 92)⟩,(R Z1366 u28 28),Z2368,Z3668⟩,⟨Z778,Z1583,(R u37 Z2710 37),Z3900⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3994,(R Z272 u5 5),(R Z272 u5 5)⟩,Z976,(R u37 Z1911 37),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z458,Z4068,Z458,Z458⟩,(R u56 Z1197 56),Z2196,Z3512⟩,⟨(R Z646 u69 69),(R u124 (R u92 Z1439 92) 124),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3756⟩,⟨(R u1 Z814 1),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2772,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3945,(R u1 Z36 1),(R u1 Z36 1)⟩,Z877,Z1728,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4018,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1054,(R u101 (R u71 Z1997 71) 101),Z3351⟩,⟨⟨Z490,Z4093,Z490,Z490⟩,(R u121 Z1268 121),(R u37 Z2285 37),Z3577⟩,⟨Z703,Z1532,(R (R Z2562 u52 52) u58 58),Z3826⟩⟩,⟨⟨⟨Z88,Z3964,Z88,Z88⟩,Z902,Z1799,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z368 71),Z4036,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1128,(R u57 Z2070 57),Z3408⟩,⟨⟨Z546,Z4116,Z546,Z546⟩,(R u92 Z1317 92),Z2347,Z3632⟩,⟨Z759,Z1554,(R Z2618 u52 52),Z3873⟩⟩,⟨⟨⟨Z163,Z3982,Z163,Z163⟩,Z926,(R u37 Z1879 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z440,Z4054,Z440,Z440⟩,(R u71 Z1172 71),(R u44 Z2132 44),Z3471⟩,⟨⟨Z602,Z4145,Z602,Z602⟩,(R u92 Z1423 92),Z2372,Z3690⟩,⟨Z788,Z1590,(R u56 Z2755 56),Z3904⟩⟩,⟨⟨⟨Z293,Z4000,Z293,Z293⟩,(R (R Z995 u28 28) u52 52),(R u37 Z1915 37),Z3317⟩,⟨⟨Z467,Z4072,Z467,Z467⟩,(R u56 Z1202 56),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3519⟩,⟨Z654,Z1461,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3763⟩,⟨(R u1 Z830 1),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2798,Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
