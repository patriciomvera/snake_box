import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 116560715481146) (lf 548869) (lf 548869)) (lf 55528894341157) (lf 630851) (lf 140203773386943)) (node (lf 1187975) (lf 130303739125901) (lf 48934106603545) (lf 3457325)) (node (lf 7822230218758660702340) (lf 846776247694688404) (lf 6913040483) (lf 3342703)) (node (lf 4228112411) (lf 140200686117039) (lf 7315497005) (lf 116558433779736))) (node (node (node (lf 4630683653) (lf 17047224384) (lf 4630683653) (lf 4630683653)) (lf 125905692565637) (lf 909391) (lf 3449251)) (node (lf 10805715085) (lf 11879702695) (lf 119311307448473) (lf 3440961)) (node (lf 1253401) (lf 1531963) (lf 1603336999258325028) (lf 3375485)) (node (lf 18143888220177) (lf 869299194305052832) (lf 17047609518) (lf 117658213859356))) (node (node (node (lf 1368199) (lf 14227767375) (lf 1368199) (lf 1368199)) (lf 8486285992611741450374) (lf 1728659) (lf 3178773)) (node (lf 7748434236364146507923) (lf 35737416572945) (lf 15101305045) (lf 3260747)) (node (lf 32437539397651) (lf 106115557187741) (lf 13208400238163494748198) (lf 12080021511)) (node (lf 106113677861009) (lf 125907571875973) (lf 811091) (lf 125355600674856))) (node (node (node (lf 110512261177481) (lf 17047404630) (lf 110512261177481) (lf 110512261177481)) (lf 102815948431523) (lf 990909030104334484) (lf 3211553)) (node (lf 117108257235091) (lf 12550840499) (lf 140202833862871) (lf 3211615)) (node (lf 51129237020685) (lf 139100905971869) (lf 128108541313192) (lf 1835143)) (node (lf 15235080355) (lf 44535120453641) (lf 8389615723) (lf 102266661453876)))) (node (node (node (node (lf 1204357) (lf 126456320278586) (lf 1204357) (lf 1204357)) (lf 88255274414894044026257412) (lf 1486246156383649858) (lf 140203706269886)) (node (lf 1433735) (lf 8707709976289488486540) (lf 5973385289) (lf 3424565)) (node (lf 17044108140563) (lf 12819161239) (lf 6913024035) (lf 3482023)) (node (lf 10805829783) (lf 17114325179) (lf 68726792233005) (lf 126454038577176))) (node (node (node (lf 13221601413) (lf 14362001475) (lf 13221601413) (lf 13221601413)) (lf 56628003282983) (lf 12396576851988690042896) (lf 3211529)) (node (lf 11879587985) (lf 16040452267) (lf 1827037) (lf 3178821)) (node (lf 18143619751945) (lf 11585104751532957843482) (lf 125909316706469) (lf 3473789)) (node (lf 10625473221738958618640) (lf 811075) (lf 202317522370608) (lf 138548935098396))) (node (node (node (lf 40133852209157) (lf 15435874383) (lf 40133852209157) (lf 40133852209157)) (lf 1333088032240467976) (lf 51133264076821) (lf 3375385)) (node (lf 29139004465171) (lf 97318524526761) (lf 14832803997) (lf 3211601)) (node (lf 10671595675) (lf 139100906021045) (lf 131407143526567) (lf 12885426183)) (node (lf 7084274890716363292816) (lf 125357748953220) (lf 1859795) (lf 98967589650476))) (node (node (node (lf 24740957888517) (lf 2080992) (lf 24740957888517) (lf 24740957888517)) (lf 102266259726498) (lf 103367511432038939215151126) (lf 3195173)) (node (lf 86321931657349) (lf 1466531) (lf 17114587295) (lf 3514795)) (node (lf 88521223348365) (lf 9298023808194401632412) (lf 1941613) (lf 16912539772)) (node (lf 24741763391523) (lf 12101460473106039095364) (lf 68727732019293) (lf 12080242740)))) (node (node (node (node (lf 1335443) (lf 109964048269376) (lf 1335443) (lf 1335443)) (lf 125906229436579) (lf 6241755205) (lf 3195139)) (node (lf 2214731789) (lf 3288719403) (lf 123709622509781) (lf 3359035)) (node (lf 10256777031044682629126) (lf 1482905) (lf 15504007331) (lf 3408249)) (node (lf 12819095707) (lf 17114325151) (lf 16913375404) (lf 94568469331996))) (node (node (node (lf 7231862348606289805445) (lf 2080835) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11342766243) (lf 5839167571) (lf 3326221)) (node (lf 5570207763) (lf 35737416622125) (lf 1728667) (lf 3211591)) (node (lf 10330573015638421454868) (lf 7010609527555859234970) (lf 8707908163813707907236) (lf 10200743943)) (node (lf 123705863954585) (lf 55530236715013) (lf 202317387923504) (lf 102265856147496))) (node (node (node (lf 40134926082057) (lf 15034122324) (lf 40134926082057) (lf 40134926082057)) (lf 8560081976655523119240) (lf 12544182333624451366932) (lf 3490073)) (node (lf 29138736029701) (lf 106114751766673) (lf 139103322218653) (lf 3424597)) (node (lf 12550660251) (lf 106115557138605) (lf 1044962122311188646) (lf 13422878792)) (node (lf 2617548835) (lf 98531217785703672605851654) (lf 974951) (lf 109962706092076))) (node (node (node (lf 95118293049477) (lf 17047715964) (lf 95118293049477) (lf 95118293049477)) (lf 11068532859376786292748) (lf 999917878962176198) (lf 3309863)) (node (lf 117110136316053) (lf 1482805) (lf 123710025179297) (lf 3424613)) (node (lf 6936696433977169445004) (lf 1432179320012783646) (lf 68726792478821) (lf 92369177608216)) (node (lf 55528894275619) (lf 12101460473106039078920) (lf 1711436586065690716) (lf 125356405981236)))) (node (node (node (node (lf 2483101701) (lf 15033958464) (lf 2483101701) (lf 2483101701)) (lf 125906229469349) (lf 6241755149) (lf 3293443)) (node (lf 5435957257) (lf 4228243499) (lf 123709622509721) (lf 3326271)) (node (lf 14429659287) (lf 12953493673) (lf 59930162520101) (lf 3506553)) (node (lf 1318945) (lf 175926223028272) (lf 7449927727) (lf 10469531676))) (node (node (node (lf 319495) (lf 15034024008) (lf 319495) (lf 319495)) (lf 15503532199) (lf 1745107) (lf 3260687)) (node (lf 12013707411) (lf 35737416605737) (lf 68725718556701) (lf 3490121)) (node (lf 10805780629) (lf 846779546229620890) (lf 1892455) (lf 11274616839)) (node (lf 123705863938201) (lf 97926681079912863791333380) (lf 974899) (lf 11274936360))) (node (node (node (lf 84122371432581) (lf 15034138710) (lf 84122371432581) (lf 84122371432581)) (lf 58827831894059) (lf 119311307415701) (lf 3277083)) (node (lf 46732801187861) (lf 3557187619) (lf 192420910841886) (lf 3408215)) (node (lf 18143888236565) (lf 139101174472877) (lf 128108608659625) (lf 14228185172)) (node (lf 2886000675) (lf 126457260597382) (lf 3080310) (lf 15033794604))) (node (node (lf 647185) (lf 130304007577771) (lf 999917328870719638) (lf 3457321)) (node (lf 117110136283269) (lf 1387137825643986964) (lf 1013431976714698912) (lf 3211631)) (node (lf 8117414155484147122316) (lf 140200686117051) (lf 7315693645) (lf 105563317338136)) (node (lf 29139809902597) (lf 7969930299079227113608) (lf 16980345020) (lf 105565599039546))))) (node (node (node (node (node (lf 548899) (lf 117660227125306) (lf 548899) (lf 548899)) (lf 55528894275589) (lf 876621) (lf 17114710238)) (node (lf 1302673) (lf 130304007577741) (lf 5973401673) (lf 3522861)) (node (lf 7822230220957683957892) (lf 1564851) (lf 7181475939) (lf 3408241)) (node (lf 4228112407) (lf 140200686117023) (lf 68726792429645) (lf 117657945423896))) (node (node (node (lf 4630814725) (lf 13422362691) (lf 4630814725) (lf 4630814725)) (lf 125906229436549) (lf 1712209) (lf 3482023)) (node (lf 14026940557) (lf 12819243183) (lf 123709622395033) (lf 3473729)) (node (lf 18143619768341) (lf 11584834533905444192282) (lf 13134568224772871192612) (lf 3391869)) (node (lf 35736342732825) (lf 565315) (lf 7449976881) (lf 15033663516))) (node (node (node (lf 1630343) (lf 14362001487) (lf 1630343) (lf 1630343)) (lf 1384489) (lf 1744981) (lf 3211543)) (node (lf 1220629) (lf 4362477609) (lf 16980386013) (lf 3293515)) (node (lf 1270031589472165906) (lf 139101174472891) (lf 13208400242012120989734) (lf 12080701492)) (node (lf 123705863905425) (lf 125908377182341) (lf 811059) (lf 126455112319016))) (node (node (node (lf 6198790635083801870468) (lf 15302656100) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102816082649251) (lf 990910679573102740) (lf 3244321)) (node (lf 99516339626131) (lf 12148170915) (lf 123710025162911) (lf 3277151)) (node (lf 10477894764999764770828) (lf 139100905906333) (lf 7449976939) (lf 15301640199)) (node (lf 15235113123) (lf 48933703852101) (lf 8389615675) (lf 105565196386356)))) (node (node (node (node (lf 1335429) (lf 138550948364346) (lf 1335429) (lf 1335429)) (lf 99517145063587) (lf 5436448837) (lf 140203706269886)) (node (lf 95668115996806) (lf 8707709974640019669132) (lf 48933972287513) (lf 3473717)) (node (lf 47830433718291) (lf 104465551376534) (lf 106993846205060452603936802) (lf 3359091)) (node (lf 12819112095) (lf 140200551866543) (lf 139104127590573) (lf 138548666662936))) (node (node (node (lf 11074183301) (lf 1835075) (lf 11074183301) (lf 11074183301)) (lf 10846892702916925472774) (lf 123709085524113) (lf 3227913)) (node (lf 14027071633) (lf 16040452263) (lf 1810587) (lf 3195205)) (node (lf 48930482233365) (lf 11585104749883086422042) (lf 130307497435301) (lf 3506557)) (node (lf 106113677910173) (lf 1613893) (lf 1657385143260282928) (lf 17046929436))) (node (node (node (lf 40134925950981) (lf 16912449615) (lf 40134925950981) (lf 40134925950981)) (lf 1333091880732508168) (lf 51132995510293) (lf 3408153)) (node (lf 46732801122323) (lf 106114751783085) (lf 16980353181) (lf 3244369)) (node (lf 102814874558611) (lf 103916399599773) (lf 131407143297191) (lf 12886007872)) (node (lf 8264866511433774596240) (lf 1630279) (lf 1859763) (lf 102266124582956))) (node (node (node (lf 42334217805837) (lf 138553766936676) (lf 42334217805837) (lf 42334217805837)) (lf 1417261) (lf 103367511405016791359471638) (lf 3227941)) (node (lf 99516339658901) (lf 1466515) (lf 140202699579551) (lf 3309923)) (node (lf 103914654638229) (lf 1564735) (lf 7315742821) (lf 2080775)) (node (lf 29139809902627) (lf 12101424440460528091144) (lf 1711436586065690716) (lf 116560312827956)))) (node (node (node (node (lf 89070240841860) (lf 12885549120) (lf 89070240841860) (lf 89070240841860)) (lf 99517413531813) (lf 7315497029) (lf 3227907)) (node (lf 3288473613) (lf 3288719399) (lf 119311441764553) (lf 3391803)) (node (lf 87421443301523) (lf 1581225) (lf 126459139874978) (lf 3424633)) (node (lf 14966579355) (lf 9371810785588751483038) (lf 1957999) (lf 98966515908636))) (node (node (node (lf 1105927) (lf 13422420040) (lf 1105927) (lf 1105927)) (lf 127004935774371) (lf 5704933395) (lf 3162383)) (node (lf 82814444134824463330082835) (lf 35737416622121) (lf 122060556353690) (lf 3227975)) (node (lf 10330573011789929414664) (lf 855787295844221098) (lf 1044961022799544484) (lf 10201653272)) (node (lf 123708011454623) (lf 55531042086981) (lf 1007735) (lf 105564391079976))) (node (node (node (lf 79790579942186610048679940) (lf 125358553464916) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1400875) (lf 12544200349672429617172) (lf 3522841)) (node (lf 46730922074117) (lf 864788446912512144) (lf 139103053717661) (lf 3473749)) (node (lf 12550627475) (lf 106115557138589) (lf 1071984270166769830) (lf 647175)) (node (lf 2885984291) (lf 98531217821735768159698950) (lf 974935) (lf 11543371820))) (node (node (lf 94567664820356) (lf 11068532859376786243596) (lf 999917878962176150) (lf 3326247)) (node (lf 99516339626117) (lf 169328347856932) (lf 1013431976714764496) (lf 3457381)) (node (lf 8117288054694580748428) (lf 12953575611) (lf 59930565189677) (lf 94568200896536)) (node (lf 29140078370853) (lf 114912455614661) (lf 208915598770268) (lf 126455917625396)))) (node (node (node (node (lf 4630585349) (lf 125357211287616) (lf 4630585349) (lf 4630585349)) (lf 125905424130181) (lf 663631) (lf 3326211)) (node (lf 3288604689) (lf 4228243495) (lf 119311441666201) (lf 3350935)) (node (lf 14429642899) (lf 12148088985) (lf 59930162274341) (lf 3539321)) (node (lf 18144022470681) (lf 175926223028256) (lf 13503516619794991923246) (lf 109961632350236))) (node (node (node (lf 581639) (lf 125357748158536) (lf 581639) (lf 581639)) (lf 11745419427) (lf 14295916691) (lf 3293455)) (node (lf 10403111059) (lf 3288703017) (lf 68725718491165) (lf 3162443)) (node (lf 7969714099905612644488) (lf 855786745484361882) (lf 61029808136231) (lf 11275395112)) (node (lf 106113677893777) (lf 97926681115943859833552900) (lf 1007715) (lf 116559507521576))) (node (node (node (lf 110510650499205) (lf 125358687682646) (lf 110510650499205) (lf 110510650499205)) (lf 10994736874783114616866) (lf 990910679573217476) (lf 3326235)) (node (lf 46732801122309) (lf 3557187603) (lf 15101321431) (lf 3244381)) (node (lf 51129237069837) (lf 139101174472861) (lf 128108608430249) (lf 14362001415)) (node (lf 11476967587) (lf 126458200121478) (lf 25233899608) (lf 125355869110316))) (node (node (lf 647199) (lf 103915460059301) (lf 1777753) (lf 3522857)) (node (lf 6641530511650192507012) (lf 169328347742228) (lf 1013431976446263456) (lf 3244399)) (node (lf 8117414157133615890572) (lf 12953575599) (lf 7315693613) (lf 10201096216)) (node (lf 55528894308389) (lf 8560262138234951729288) (lf 139104060407996) (lf 12482797626))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033909306) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88253503491431971867082756) (lf 876623) (lf 17114710206)) (node (lf 1433745) (lf 6936768500368374268044) (lf 48934106505241) (lf 3375413)) (node (lf 7822230220957885309060) (lf 1564839) (lf 6778806307) (lf 3441009)) (node (lf 6375596055) (lf 12819325103) (lf 68726792429613) (lf 15033630744))) (node (node (node (lf 10000343173) (lf 647235) (lf 10000343173) (lf 10000343173)) (lf 8412490009117514285188) (lf 5436448841) (lf 3514795)) (node (lf 10805715081) (lf 11745452199) (lf 977398781112287384) (lf 3522881)) (node (lf 13745439023113) (lf 11585104751532957909034) (lf 1603340847750348836) (lf 3416479)) (node (lf 35736342732817) (lf 581699) (lf 7315529777) (lf 125354795368476))) (node (node (node (lf 1122313) (lf 1835087) (lf 1122313) (lf 1122313)) (lf 26940786663461) (lf 51132995624981) (lf 3227927)) (node (lf 29138736029715) (lf 3288670225) (lf 15101304989) (lf 3342667)) (node (lf 1270046982769172498) (lf 103916399665325) (lf 131407277777063) (lf 12482723847)) (node (lf 123708011454617) (lf 125358554284229) (lf 679987) (lf 138549740404776))) (node (node (node (lf 1155085) (lf 15436873830) (lf 1155085) (lf 1155085)) (lf 95669055742114) (lf 1761367) (lf 3277089)) (node (lf 117108525670547) (lf 12148170899) (lf 140202833862815) (lf 3318163)) (node (lf 88521223397517) (lf 7084401006900703232156) (lf 7315742819) (lf 15301927012)) (node (lf 8338730055520019054755) (lf 44535120437257) (lf 8255266875) (lf 12080144436)))) (node (node (node (node (lf 1204359) (lf 17047175226) (lf 1204359) (lf 1204359)) (lf 125905424130211) (lf 6241787981) (lf 3162371)) (node (lf 1187857) (lf 8707709976289488437388) (lf 5973385241) (lf 3506485)) (node (lf 47830836387863) (lf 1581237) (lf 15504023779) (lf 3252619)) (node (lf 14966595743) (lf 140200551866527) (lf 16913375460) (lf 17046896664))) (node (node (node (lf 13221666949) (lf 15301640259) (lf 13221666949) (lf 13221666949)) (lf 10847144907794593103878) (lf 14027391120) (lf 3326217)) (node (lf 1204243) (lf 16040583343) (lf 1827027) (lf 3227973)) (node (lf 48930482233353) (lf 105016045559987) (lf 1062977070778040516) (lf 3539325)) (node (lf 123705863954589) (lf 55530505183301) (lf 1657385143260282928) (lf 94569274638376))) (node (node (node (lf 22541666230281) (lf 2080847) (lf 22541666230281) (lf 22541666230281)) (lf 1333091880732491784) (lf 12544200349672429731908) (lf 3424537)) (node (lf 29139004497941) (lf 106114751766697) (lf 139103322218709) (lf 3342673)) (node (lf 10537361555) (lf 139100906021037) (lf 1071984270166999238) (lf 548871)) (node (lf 8265006124671624741008) (lf 56630687899719) (lf 1728691) (lf 105564659515436))) (node (node (node (lf 9887797112474236461060) (lf 17047519332) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11068262641749675245580) (lf 103367511432038939215052822) (lf 3211559)) (node (lf 117108525703317) (lf 12550824099) (lf 123710025212113) (lf 3342691)) (node (lf 121508719763613) (lf 35738356244527) (lf 8389501035) (lf 2080903)) (node (lf 55528088969251) (lf 12101460469257547055112) (lf 208915598884972) (lf 117659824472116)))) (node (node (node (node (lf 1089541) (lf 116561118134336) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 5167947789) (lf 3252619)) (node (lf 2214731785) (lf 4228259887) (lf 119311441764505) (lf 3211583)) (node (lf 118207768879251) (lf 1581209) (lf 1876069) (lf 3449251)) (node (lf 12819095703) (lf 1581121) (lf 7449960551) (lf 102265050841116))) (node (node (node (lf 73735) (lf 116561655005256) (lf 73735) (lf 73735)) (lf 11745435815) (lf 5839151123) (lf 3211535)) (node (lf 10134659219) (lf 3288719401) (lf 1810525) (lf 3342663)) (node (lf 10330573015638421454856) (lf 855787295844221082) (lf 1062975421309026468) (lf 10469212167)) (node (lf 88521223381137) (lf 55531042021381) (lf 974947) (lf 11274838056))) (node (node (node (lf 79791760533807327459983364) (lf 138552693194836) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 32438613270563) (lf 119311307530437) (lf 3195163)) (node (lf 46732801155093) (lf 1466419) (lf 1135030266232471708) (lf 3490133)) (node (lf 837756402579759250) (lf 139101174472885) (lf 1071983720075411622) (lf 1105999)) (node (lf 3422855203) (lf 127008023060679) (lf 7986798679) (lf 116559775957036))) (node (node (lf 253969) (lf 97318390292645) (lf 972895731106496662) (lf 3408169)) (node (lf 117108525670533) (lf 169328347856916) (lf 8302034753247350751392) (lf 3539301)) (node (lf 8117414157133615939732) (lf 106115691405487) (lf 68726792478765) (lf 98966247473176)) (node (lf 24741763391493) (lf 114912455614601) (lf 16980476124) (lf 138550545711156)))) (node (node (node (node (lf 2483134469) (lf 126456722931776) (lf 2483134469) (lf 2483134469)) (lf 99517413499013) (lf 647239) (lf 3350935)) (node (lf 5436088337) (lf 7449468967) (lf 123709622493385) (lf 3375425)) (node (lf 14429708439) (lf 12953395353) (lf 1603340847750594628) (lf 3187075)) (node (lf 35736342749213) (lf 1441187619047604256) (lf 140203773452463) (lf 10469629980))) (node (node (node (lf 1122439) (lf 138551887888456) (lf 1122439) (lf 1122439)) (lf 15503515811) (lf 1761491) (lf 3326223)) (node (lf 12013756563) (lf 35737416605713) (lf 1567303803253391388) (lf 3195211)) (node (lf 1269787) (lf 106115557187765) (lf 13208400242012121219142) (lf 11543085063)) (node (lf 123705863938193) (lf 125908377215173) (lf 1007699) (lf 117659019165736))) (node (node (node (lf 110511187370117) (lf 126458199326806) (lf 110511187370117) (lf 110511187370117)) (lf 96218878664867) (lf 990910679573217428) (lf 3522845)) (node (lf 83418980732527781374738436) (lf 3959840803) (lf 17114603743) (lf 3277149)) (node (lf 18143888187405) (lf 103915996946589) (lf 128108474212521) (lf 14362402902)) (node (lf 15235063971) (lf 1646665) (lf 25233899608) (lf 138550008840236))) (node (node (lf 647215) (lf 95119232770189) (lf 48934106603593) (lf 3326251)) (node (lf 7822122132367603810436) (lf 12685058197) (lf 1013430876934635680) (lf 3285391)) (node (lf 2214846491) (lf 12953575583) (lf 8389501005) (lf 109961363914776)) (node (lf 55528088969221) (lf 8560262142083443769480) (lf 139104060407996) (lf 109963645616186))))) (node (node (node (node (node (lf 1106053) (lf 125356808634426) (lf 1106053) (lf 1106053)) (lf 88255274378863047984037892) (lf 876611) (lf 17114579134)) (node (lf 1302663) (lf 8707709976289488486564) (lf 5973401625) (lf 3391797)) (node (lf 1237015) (lf 1564823) (lf 7181492323) (lf 3457393)) (node (lf 6375858207) (lf 12819325087) (lf 59930162339885) (lf 125354526933016))) (node (node (node (lf 11074084997) (lf 14227767363) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 5436416017) (lf 3547567)) (node (lf 14026940553) (lf 12819226795) (lf 1008925627905540248) (lf 3547567)) (node (lf 18143619768329) (lf 11585104751532957909018) (lf 130307497681093) (lf 3441021)) (node (lf 35736342700049) (lf 680003) (lf 202317522370640) (lf 126454307012636))) (node (node (node (lf 22541666164741) (lf 15301640271) (lf 22541666164741) (lf 22541666164741)) (lf 1333091880732508196) (lf 46734814781461) (lf 3277079)) (node (lf 46730922074131) (lf 4362477585) (lf 16980353237) (lf 3178833)) (node (lf 102815008792731) (lf 103916399665309) (lf 131407143526599) (lf 12483354682)) (node (lf 123708011454609) (lf 116561655931012) (lf 13651140118577370775602) (lf 17047027752))) (node (node (node (lf 24740957921293) (lf 16913268860) (lf 24740957921293) (lf 24740957921293)) (lf 102266259734699) (lf 103367511432038939215151174) (lf 3178789)) (node (lf 117110136283283) (lf 1532083) (lf 17114587351) (lf 3342687)) (node (lf 86322065875085) (lf 9298023808194401697964) (lf 7449960491) (lf 16912449543)) (node (lf 1351717) (lf 48933703852041) (lf 2072701) (lf 109963242962996)))) (node (node (node (node (lf 1335431) (lf 12885450816) (lf 1335431) (lf 1335431)) (lf 99517413499043) (lf 7315529805) (lf 3187075)) (node (lf 1140957193) (lf 1433647) (lf 5973286937) (lf 3522869)) (node (lf 10256524826167014998022) (lf 1482921) (lf 15369789603) (lf 3375481)) (node (lf 10671579287) (lf 17114325167) (lf 15906668716) (lf 92369446043676))) (node (node (node (lf 13221798021) (lf 16912449603) (lf 13221798021) (lf 13221798021)) (lf 96218610196643) (lf 1728595) (lf 3178765)) (node (lf 1543675923) (lf 1450033) (lf 1826971) (lf 3342661)) (node (lf 10330320810210796666888) (lf 105015911211163) (lf 1062977070778040484) (lf 3383707)) (node (lf 106113677910169) (lf 55531042054213) (lf 202317522141232) (lf 98967321215016))) (node (node (node (lf 40134926016521) (lf 117661971955796) (lf 40134926016521) (lf 40134926016521)) (lf 15637749927) (lf 12544200349672429731860) (lf 3473689)) (node (lf 46731190542357) (lf 97318390276241) (lf 123709890928797) (lf 3391829)) (node (lf 12550643867) (lf 139100906021021) (lf 1071984270166999206) (lf 1105987)) (node (lf 1335331) (lf 98530627489893313900199942) (lf 15168323762) (lf 11543273516))) (node (node (node (lf 95118293082253) (lf 17047535718) (lf 95118293082253) (lf 95118293082253)) (lf 11068532859376786292772) (lf 122610110881943) (lf 3227943)) (node (lf 117108257235077) (lf 12550824083) (lf 123710025212065) (lf 3391845)) (node (lf 121506572181645) (lf 35738356244511) (lf 7315742765) (lf 85772107743256)) (node (lf 29140078338083) (lf 12101460473106039095304) (lf 208915598884956) (lf 15033860148)))) (node (node (node (node (lf 1409359877) (lf 117660629778496) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 7315628109) (lf 3285391)) (node (lf 3288473609) (lf 7449485359) (lf 123709622509769) (lf 3277119)) (node (lf 10671562903) (lf 1384601) (lf 59930162520133) (lf 3473785)) (node (lf 14966579351) (lf 35738356162593) (lf 7449960495) (lf 105563585773596))) (node (node (node (lf 188423) (lf 117661166649416) (lf 188423) (lf 188423)) (lf 127005338443943) (lf 14430150867) (lf 3244303)) (node (lf 10403094675) (lf 4362477615) (lf 68725718556749) (lf 3457353)) (node (lf 10330573015638421438472) (lf 855787295844155546) (lf 1062977070777794724) (lf 10470088732)) (node (lf 106113677893785) (lf 97926090784102505085681668) (lf 974931) (lf 109962437656616))) (node (node (node (lf 79791760605864921497911300) (lf 17047388244) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 58827831877675) (lf 121510330785989) (lf 3244315)) (node (lf 29139004465157) (lf 3959857203) (lf 1826911) (lf 3359063)) (node (lf 1286173) (lf 106115557073053) (lf 128108608659657) (lf 14227767303)) (node (lf 6644080675) (lf 117661167575174) (lf 25233899608) (lf 117659287601196))) (node (node (lf 385041) (lf 97318390292621) (lf 999917878962077846) (lf 3424553)) (node (lf 117110136348821) (lf 1387137825643986964) (lf 1013431976714764448) (lf 3359079)) (node (lf 8117414157133615939724) (lf 106115691405471) (lf 8389501029) (lf 102264782405656)) (node (lf 55528357437477) (lf 8560262142083443769540) (lf 16980476092) (lf 17047126068)))) (node (node (node (node (lf 2483200005) (lf 138551351017536) (lf 2483200005) (lf 2483200005)) (lf 125906229502117) (lf 778319) (lf 3416479)) (node (lf 5436219409) (lf 7449600047) (lf 123709622493337) (lf 3408193)) (node (lf 7895918115861830975622) (lf 105565197238424) (lf 1603340847750594596) (lf 3219847)) (node (lf 35736342749209) (lf 175926222913568) (lf 16040902830) (lf 116558702215196))) (node (node (node (lf 1237127) (lf 17047289928) (lf 1237127) (lf 1237127)) (lf 15503581351) (lf 14430134419) (lf 3391763)) (node (lf 14161240211) (lf 4362477613) (lf 1567320846287601692) (lf 3244363)) (node (lf 32437673631771) (lf 106115557187757) (lf 13208400242012121219110) (lf 11543830572)) (node (lf 123708011454621) (lf 117111478853765) (lf 1007667) (lf 15033761832))) (node (node (node (lf 110511187435657) (lf 138552827412566) (lf 110511187435657) (lf 110511187435657)) (lf 102816082665643) (lf 972894631594852500) (lf 3178785)) (node (lf 86321931657363) (lf 1482931) (lf 15101321375) (lf 3342685)) (node (lf 51129505521677) (lf 139100905971885) (lf 128108541542568) (lf 1835015)) (node (lf 11476983971) (lf 40136939708425) (lf 3080280) (lf 17047060524))) (node (node (lf 9961593105864873607174) (lf 130303739125925) (lf 5973401685) (lf 3440941)) (node (lf 7822230220957885309074) (lf 12148056213) (lf 1859683) (lf 3309935)) (node (lf 4228128799) (lf 17114341567) (lf 8389500973) (lf 10201194520)) (node (lf 29140078338053) (lf 647245) (lf 139104060407996) (lf 12482895930))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116a439c2bf0731 0xef441c4875877a 0x2164428848308b6 0x120c41c487788f6) (w 0x6fc1d0487990b2 0x6b4045487b86ae 0x1c94343487d837a 0x1c42440c71110ff)) (q (w 0x221639188838e4a 0x22262f688878bb2 0x1a22445c5e30bd9 0x13342fa488d8c42) (w 0x184c38686be911f 0x1b3a448c0050812 0x189c35248938e4a 0x225e21e8478912b))) (q (q (w 0x1a2c44cc7090de5 0x184a44ec51f1137 0x185600286138c2a 0x1fc308871f0c69) (w 0x1c54350489f800a 0xe6c451c7131143 0x1bde39786f6914b 0x1c8a453c4410b9d)) (q (w 0x22ae34f88a98e4a 0xb5c17a48ad8bde 0x189631286d4915f 0x1142458c88d0e4d) (w 0x189c38d48b38756 0x22de34785dd116b 0x22e60d981c70115 0xbca45dc20105e5)))) (q (q (q (w 0x70404548bd83e6 0x187431e41af835e 0x1bc14641c180fe 0x18f607b83008c3b) (w 0x22a45fc70b0b8d 0x12e42f748c18386 0x38421d845c9187 0x231e312868c918b)) (q (w 0x192a464c5690bd9 0x1a1e34388cb8e4a 0x1a3a466c43708e1 0x234617a88cf8c4e) (w 0x17da469c487106d 0x10e42e748d58ad2 0x236615685a091af 0x4a46dc4d30bf9))) (q (q (w 0x3e400948dd85d6 0x88c00948df81ce 0x68c1cf48e18422 0x14342ac854e91c7) (w 0x239e38a871291cb 0x1c0a474c0e70025 0x10dc23a48eb9152 0x23be455839e91db)) (q (w 0x17e2478c4cd08b9 0x131c2fc48f389a6 0x23de267845c91eb 0x11562e484550a65) (w 0x102431a871f0d79 0x143c2e748f980fe 0x23f626e860291f7 0x4a47fc3550bf1))))) (q (q (q (q (w 0x1c5437849018e8e 0x240e21d80c08de3 0x176a482c7590115 0x162c2fe490788fe) (w 0x242e44987109213 0x21fc34f490d88a2 0x24462c585f6921f 0x19522ffc3590bfd)) (q (w 0x22d42ec46558e3e 0x228c1ce46a58d4a 0x244e25c85f2916b 0x245623f843108a1) (w 0x245e2c583590bed 0xcd248cc43908b9 0x1c94377491b86f2 0x220e44186ee923b))) (q (q (w 0x1ca4340c7090d01 0x1976313865c923f 0x22a490c6230d15 0x1caa151c2a30316) (w 0x1c24369472b8dd2 0xddc04546d38de6 0x248e44d852086ef 0xdfc302492585ee)) (q (w 0x24a62808520924f 0x14ca495c8cf05ed 0x1c24394492d877a 0x9cc48f85ec925f) (w 0x152e2a5860a923f 0x12e4498c5e30bdd 0x24d6352839e9267 0x11d249bc8a3073d)))) (q (q (q (w 0x1c442eb447587aa 0x188c38b49398c3e 0x24f637985d91277 0xd3447a49299252) (w 0x25060c68606927f 0x174c3c483d50f05 0x243c17d49438ba2 0x1f0c1ea87bc928b)) (q (w 0x14ba3e1c5d10ba6 0x83c18049478b16 0x252e1ac85f89293 0x1bcc311868b05f5) (w 0x22042ec494d8a42 0x25462708476929f 0x4a153c2a70115 0x13da4a9c2ef05da))) (q (q (w 0x231c228495589ba 0xe041c1808a92af 0x256e47a87a892b3 0x17e24aec1b91031) (w 0x21624afc4d306b6 0x172422e49618ba6 0x25961b085f892c7 0x1e143c5896789a2)) (q (w 0x25ae26885f892d3 0xa9a4b6c34f0bf1 0xa9e19a83390316 0x11721bbc37506ed) (w 0x3b44b7c4d3086e 0x25ce130833892e3 0x22a4bac4e109ed 0xba446e4977828e)))))) (q (q (q (q (q (w 0x25e6270860691bb 0x25ee1c5838d0115 0x6340c5860710d1 0x24dc2ed418b8362) (w 0x6de0db895c831b 0xcca4aec4e50c0d 0xd1419a497d870a 0x1af635e840892ff)) (q (w 0x14b24c0c5690bf9 0x97c4bb452d877a 0x25f612f897c92ef 0x22c0a383870669) (w 0x13ac045498392fa 0x26162df85ee89d7 0x1b424c3c2610665 0x262639386d18e2a))) (q (q (w 0x262e290889b05e5 0x263617a85c508a1 0x263e1f6809907d1 0x5524c8c43108d1) (w 0x1c5439349938322 0x265e38f8610932b 0xbca4ccc5010a3d 0x46423a499b85ae)) (q (w 0x183c35d8408933b 0x1e7c1ea88cc8d77 0x11ec247848d0f36 0x1e7c244879a933f) (w 0x11cc23b843707aa 0x11ec4cf876f0232 0x26861bf8606933f 0x1e84270899f0bbd)))) (q (q (q (w 0x1eac2e885d30f4e 0x117a3d3c7a30bb2 0x13b41fb499f81de 0x10dc46683bd08b6) (w 0x268e21e847089db 0xf0c29949a589b6 0x10dc2e749a78436 0xef42ab85329353)) (q (w 0x10e423049ab8a1a 0x1c7432049ad898e 0x37600280dd0c1a 0x175c320c8850bd9) (w 0x18e437e8696935f 0x10a24d8c07f06e2 0x197c36381a900a2 0xa6c03f86330c1e))) (q (q (w 0x183e04e8247049a 0x26ce17383730669 0xbea36bc72f0dad 0x220417949b581aa) (w 0x147c2dd85ec936f 0x17b445583989373 0x26f644082f49377 0x155c2a849bf8bae)) (q (w 0x177a4e0c50d07aa 0x6c446049c3891e 0x271616b88bc9183 0x1bcc2f885bb0a3d) (w 0x1a2c31086230e4e 0xf0429946218d12 0x272626185f4938f 0x1c644e5c6e90ca1))))) (q (q (q (q (w 0x273e2ef8131139b 0x123c4e189cd0265 0x185c36049cd80a2 0x1b0636e86178812) (w 0x177a4e8c1f50499 0x267443749bd937a 0x12242ee49d38ba2 0x266a4ebc5d113ab)) (q (w 0x35422849239246 0x276e2ac852e93b3 0x4da4eec5d110dd 0xafc1cf49df80a2) (w 0x14842e0845093c3 0x14042bd851e93c7 0x279e1d7852493cb 0x278a465c8cb0d9d))) (q (q (w 0xe6a377c6cf0dde 0x1afc20449e38346 0x148436984508d7f 0x1c442ee85b50b6e) (w 0x19da30fc6ef0c3e 0x24dc2ef46779142 0x19de33b824c8da7 0x10c42ee890b089d)) (q (w 0x1c7431946ef8ba6 0x19e2450c07f0d8e 0x24ec33c46238c46 0x27a64db85dc9277) (w 0x1fa4f5c5010a79 0xafc36946358c6a 0x189e313865293db 0x194e17b88810bbd)))) (q (q (q (w 0x17b2326c7150c99 0x1cac32849ef8aee 0x1bce49786f28ca3 0x22a497c5770a39) (w 0x15024f8c2d10596 0x23ac2d849f3879a 0x113a4fbc5ed13eb 0x27e62f889899312)) (q (w 0x113a33cc9210cf1 0x15a429a49218b8a 0x16f422749fb8756 0x27fe1ea89a493fb) (w 0x141e28385091121 0x170c2f886f30a3d 0x35409b45f18b7e 0x280e1b5830a9403))) (q (q (w 0x177a452c8a50bb5 0x281e2bb8a058c82 0x118a49cc9390e45 0x12ca504c4cf093a) (w 0x124c22e4a0b898e 0x1a1c17a4a0d886e 0x89c1854687826e 0x28460fd824c941f)) (q (w 0x284e17083450601 0x129a362c6c50811 0x28562308463086e 0x24844df4a1789a6) (w 0x1c4439286cf01b2 0x22541cd4a198bb6 0xbd4463844e9437 0x287628885ce918f))))))) (q (q (q (q (q (q (w 0x18aa485c90b0899 0x1c54382462b8e1a 0x174c2eb4a1f8e26 0x1ab638686ac9443) (w 0x288e38e860d0009 0x289603781b502f5 0x187a513c985137d 0x26542f74a298912)) (q (w 0xbd42d989958d12 0x1c9c2db8a269457 0x1b5422786890e2a 0x123406a868d0dd2) (w 0x15fc4fc4689896a 0x1a2417a85bf0b8a 0x1a2625a848d01aa 0x17ba516c7470115))) (q (q (w 0x22145134a2f9272 0x265417a4a278bb6 0x289c2dc8a2a9463 0x16e42db88c6944f) (w 0x28ce25486069457 0x26544e24a3586fe 0x1c442ec49958bc6 0x28e618a8784946f)) (q (w 0x28ee11b859d0a9d 0x177a51ec43108d5 0x29063928a3f8e22 0x16f42264a438e46) (w 0x1c9c3678a458bde 0x1c4c38887150e4a 0x1b5439585f2948f 0xb9c1a083348dab)))) (q (q (q (w 0x1cae44385f28683 0x1c3a49cc9390be5 0xe440454a498dae 0xc4c3bc4a4b871e) (w 0x1de2526c689062e 0x1fe251ac689146a 0x12d45198389132a 0x293451a83150f66)) (q (w 0x17c431082f2932b 0xdf41bd808a8be3 0x28d618a882086fb 0x1a264ca86890f1a) (w 0x14c24caca430be5 0x11ca298c2150a1a 0x111c2904115822a 0x19e412344478b82))) (q (q (w 0x242c2ed4a4d85ee 0xe82485c43108fe 0x293e4ac808b0596 0x294619f83790741) (w 0xcd2529c06f02e1 0x1c44a94a558956 0x25de4bb828894af 0x1e1252cc47f10b1)) (q (w 0x16740454a5b891a 0x1bf431c4a5d8c16 0x1bf61ea84768c73 0x17ba334c71f0cd1) (w 0x3644574a5f910a 0x1a9c388868f0f4e 0x24c4391872d0e4a 0x108c2c985ae8e47))))) (q (q (q (q (w 0x28c606c8a3094c3 0x197a531c37912f1 0x20e2532c6330e3a 0x299403f4a678912) (w 0x29a606c8a2694cb 0x4a535c0d5144d 0xb9c4c14a6d84c2 0xb9c52a49838696)) (q (w 0x29c61ab837314df 0x26f2539c31514b5 0x1e1416b8a7581aa 0x29c45398315100a) (w 0x7ec3c34a719032 0x292c4104a738ee2 0x29c62628a7094ef 0x208253cc11908ed))) (q (q (w 0x178c5184a7b8712 0x12d453d87f905ae 0x17ba53eca710f2e 0x123451349899312) (w 0xf54155859e94ff 0x46430584770616 0xb9c408881709c2 0x1fe423d848908fe)) (q (w 0x13544108723144e 0x36453e85e70886 0x135625a8a710f2e 0x12d426a8a7f0ef1) (w 0x1356538879701b2 0x203253ec4e10c15 0x12d41bf83730e46 0xfc020830a9503)))) (q (q (q (w 0x2a0419f8a6e9507 0x1ddc06c8a7e94df 0x12d453787230f2a 0x248417a4a6f862a) (w 0x1a9c392868f0d9e 0x40a367c71b0e22 0x12343c149218016 0x29bc26a4a7f88fe)) (q (w 0x123453544d594e2 0x1f3425a83150ee6 0xa1226ac68909aa 0xcbe1a58177065e) (w 0x50c00286130cad 0x1a260a781768c27 0x302535c3ab0899 0x37c0898a6f8882))) (q (q (w 0x254c0458013028e 0xa1c038825f04c2 0xa34037834b051a 0x254c19941138696) (w 0xa06038828114e3 0xa2406f80e914d9 0x29b61a5806f144a 0x25de1a5897702ed)) (q (w 0x25dc038827d14e1 0x44e1a5811314da 0x122427e842b1021 0x253c457497788f6) (w 0x2a06443893094db 0x29c2542c1430655 0x9de1a5827700e2 0xcd245fc72f117d)))))) (q (q (q (q (q (w 0x4c4a98a718296 0xa1c146826100e2 0xd2c3444a878696 0xa061a582809513) (w 0xbda545c14f066d 0x1a22546c51f0b86 0x135453d81130502 0x22a089c34b0e96)) (q (w 0x1d2c1c2838712ee 0x248409d4a8f9032 0xf541fa82ab0482 0x11cc23b860b087e) (w 0xc5c41084e109ea 0x205c08c8a8f0616 0x122423f88111032 0x110c1788a2708f6))) (q (q (w 0x364173874b09aa 0x44c1fac7970972 0xaac53e88208227 0x230408c83850616) (w 0x289c23f8819102e 0x6dc3cb84b901b2 0x44e08982e70e96 0x4f41938a410d25)) (q (w 0xb5c4de80c302e6 0xdac3fc806f12ee 0x178c3a584d514ee 0x44c3fc88190d27) (w 0x75c2b288909243 0x1a3c2e385ed05e6 0x1c54353870b0e4e 0x1c3c389871b0e5e)))) (q (q (q (w 0x171e2f182d70bb6 0x17342a5c54b0615 0x1264270847308ee 0x208440b881d0232) (w 0x171a385c5d30ba2 0x26fc06d80cb088a 0x29b22e3c4b705ae 0x203c3a485c70892)) (q (w 0x171e3858a811026 0x44c3fc88191242 0x1e5c25c87228e17 0x44c3fc870b0e27) (w 0x183438e86668e17 0x1c4a306c005040e 0x1fe438581b7836e 0x52c08041138226))) (q (q (w 0x1c2e0bd81770056 0x22c197c06f065e 0xe1e1c283870696 0x1fe4389c2d71379) (w 0x110c17883870e2b 0x354246874b09aa 0x289a1c3c1130ef2 0x248606a848d0972)) (q (w 0xa0654382811511 0x1c2c13e814f0661 0x1c54173834b0502 0xbc44908797070e) (w 0x12343a584d50886 0x9f6089877901aa 0x1d2c40c81bd14ed 0x1de4490879704fa))))) (q (q (q (q (w 0x53c19a42818226 0xa041a582e70663 0x44c3bc89210f2e 0x1c2e2e1851e870f) (w 0x2074270859d0c15 0x174443e8821102e 0xb5c4df88190ba6 0x1e5c14083870ff2)) (q (w 0x354246874b1242 0x44e13e81130ef2 0x1de413ec48d14e9 0x29ec34987f88503) (w 0x143c0f243879032 0x24841fa87788d27 0x1fe24bbc3870f2e 0x1e5c25c89770e46))) (q (q (w 0x9dc3444387870e 0x13541a5874b0226 0x171c1404277870e 0x1fe416b83871032) (w 0xfd43fc427784ee 0x24843bc84b90e46 0x1fe213bc2770f2e 0x2a43a581b71306)) (q (w 0xa8a0dbc11304ee 0x2a44c142818152 0x1de424680d50e2a 0x9dc089874b036e) (w 0x464150830a836f 0x206440b82e71182 0x289c391847f0ff2 0x36425c874b0502)))) (q (q (q (w 0x6dc3cb89210ef2 0x1a42089c11304ee 0xc9c34281b78e5e 0x22642924277915e) (w 0x135c30542818e2e 0xe1e18a81128547 0xcbe1ab832f06ed 0xe82134c2690509)) (q (w 0x135422182f1065e 0xcbe1c3811306ae 0x9a21fac6110009 0x2dc080800b0056) (w 0xdf4037817702f6 0x1852080c35706f6 0x9a616d82d903f2 0xbc419781010741))) (q (q (w 0x44c1ab84d50886 0x12e45184101870e 0x144cb8642865f 0xdf631c807e86f7) (w 0x12e453443878c8e 0xcfc1b983a08b8f 0xc543b746118226 0x1a3c45780d50c73)) (q (w 0x1e9c3ca871b0d4e 0x1a3c45746858b8e 0x1c6c39186a70892 0x2032344c7a70f2a) (w 0x1c8c402880312ea 0x11ec23f86890972 0x27f42f746858d0a 0x1a3e280853e8d13)))))))) (q (q (q (q (q (q (q (w 0x1a12348c42b0115 0x44c26a81010c22 0x182453084f88203 0x18464ac84e50227) (w 0x47a120c0410481 0xf4031411f807e 0x1a161c4860a80c7 0x10a2088c0370221)) (q (w 0xec1e744298836 0xf4601d83d0879f 0x14a1e9c03b07a5 0xd402a4053806a) (w 0x15e01a805680ab 0xeea1dbc3a3076d 0x107c26c43bb8746 0x166e210859a89b3))) (q (q (w 0x142a1dcc3a30771 0xdc087450b8752 0x8ae01c822a821f 0x25f2116c0390459) (w 0x10e4505471585ce 0x14c62ac85308e47 0x241a1a0c3730681 0x1234500472f8ba6)) (q (w 0x24861c8895c920f 0x13b243bca5910ed 0x11fc37744ed892e 0x141e1d485068ddf) (w 0x12307c41b0c1d 0x1864002461b8c36 0x186631b807e800b 0x1fa319c63300fd)))) (q (q (q (w 0x18fc059407f8c76 0x102636184088167 0x142a31bc6ed0a15 0x1c2435b450b8dd6) (w 0x18fe38487068c77 0x2ca35bc6e90d71 0x1a9c34140b38e4a 0x19ee353867a8d07)) (q (w 0x1aaa319c71d0c65 0x1c7c1fa46a78e3e 0x1aae38f86bc87eb 0x1912359c70d0d65) (w 0x1c3433546458e1a 0x19be386866e8cd7 0x1fa002c6e50009 0x1b94204407f8dca))) (q (q (w 0x18b634d862c8813 0x196a318c69b0c61 0x1a6c339465b8d36 0x19f634d867c8ce7) (w 0x186a34cc69b0d31 0xe941e7461b8d36 0xf461d283d0879f 0xf3a1e9c3a507a5)) (q (w 0x10741e843cf883a 0xf4e20e83d287a3 0x4a34dc74f0025 0x1d5400946b98086) (w 0x1b0e3a880128d7b 0x4a372c73f0025 0x1db400946e98e76 0x1bb63b280128dd7))))) (q (q (q (q (w 0x4a383c7370025 0x1d6400947098eba 0x1c763a180128e1b 0x4a38fc74b0025) (w 0x1da400947258e66 0x1d663b080128e6f 0x183a4aec49b13a5 0x160c103460f82fe)) (q (w 0x288c30a86670d7e 0x54e0a9801292ef 0x25f63c781fb0f49 0x1afa4cbc5cd08c1) (w 0x17cc2f684bb0bc2 0x22c0a3833693a7 0x15dc3e04a0186ee 0xb2c1688a009417))) (q (q (w 0xe241994a01867e 0xb6c30a4a3185ce 0x53c1a04a4185b2 0xb9c1c4833a8683) (w 0x1e14247883894b3 0x120c247878294c3 0x29a4469877c94d3 0x1e34247883e91a7)) (q (w 0x2164243878494d3 0x1c94243870894ef 0xadc2b688f894f7 0x21143af889e94fb) (w 0x218c0f88a819056 0x2a260fb824c950f 0x16c2547c1f713c9 0x7dc4cc4a918576)))) (q (q (q (w 0x2a561ea83f89527 0x11c254bc2b90731 0x18ec3274a998b92 0x2a6e16183988c9f) (w 0xbd254ec0d505e9 0x10cc2274a9f819a 0x2a8e028824c9543 0x922552c1dd0b9d)) (q (w 0x1acc1e84249844e 0xaac2d04aa78c32 0x1922155c54d0aa2 0x68c3d1454d8dae) (w 0x19260fb851e8b43 0x2a8a554c4dd0c0d 0xd40994aab83e6 0x41c1854aad806e))) (q (q (w 0x1aec3174aaf844e 0x9cc137806d04ae 0xdac2c986049563 0xe6455ac5a91567) (w 0x243e48782f2956f 0x4c255cc4ff0a3d 0x140c28f4abb820e 0xb5c54e4abd8ad6)) (q (w 0x2ade15f8ab6957f 0x1aaa560c5790d7d 0x2b0e55e85250766 0x7b42828447117d) (w 0x2b160f4824c888f 0x22fa16ec2dd088d 0x442223c3a70752 0x10c42198ac786f6)))))) (q (q (q (q (q (w 0xb040d3839c9593 0xacc1b683989597 0x67c1b7839a959b 0xe9c1d18450959f) (w 0x113c208845095a3 0x11c011824c95a7 0x2b5e14e85ae95ab 0x2b6621884330221)) (q (w 0xa7c123851b0b51 0x177a15ac2b50536 0x1b4a45ac2c3116a 0x2b762468adb8586) (w 0x1b741be85970c2d 0x2b341be4adf897e 0x1e4236ec4bf0dba 0x17f4570c35f06c2))) (q (q (w 0x10a42d885690af6 0x2b8e36386a90772 0x2b960d186dd089d 0x2b8c3238ad91399) (w 0x1c5c31f863306fa 0x2b740d18627155a 0x177c38d867b15aa 0x114c56682c3091a)) (q (w 0x2b740d18ae50dba 0x1c6c3138aad112a 0x2b6236ec48d0bbe 0x4c445a836d070e) (w 0x177c38d8627155a 0x7641234387891a 0x4cc02383f503a6 0x191c0a181110656)))) (q (q (q (w 0xdb431a837d0caa 0x114a0ecc1a3155a 0x16c4323c40d0816 0xe1c0ec839895b3) (w 0x17142de84310866 0xb0c56886dd15a6 0x19ec44a870f036e 0x12342ef871b0c4e)) (q (w 0xdbc0cf88b483b3 0x106c21085ae870f 0x18fc1c381d90dbb 0x123416185df0e2e) (w 0x22d616f830083b3 0x2b761aa83610f2d 0x2b8e01b80350269 0x218a572c1290499))) (q (q (w 0x1afa573c7d9043e 0xfd430a86350b2e 0x38c07987248b2f 0x91c00c824a95d3) (w 0x1340d3813695d7 0x91c1b58a0e95db 0x38c0798900941f 0x2bc60f6851e95df)) (q (w 0x2a32579ca410d7d 0x15a42c5880703f6 0xaec16187cc951b 0x189c57681d895eb) (w 0x177c38888930e36 0x95413741d9891a 0x292c046859703d2 0x42c0868ad50c0a))))) (q (q (q (q (w 0x205c2e98991122a 0x1f3427c84d709c2 0x7643a588211032 0x106c21185930c8e) (w 0x15a457a85b10b52 0x17e42fa835506be 0x19ec341870f0dae 0x189c55687170c7e)) (q (w 0x1c444498ad10e36 0x18120ecc48d0bbe 0x137427c425586d6 0x2afc2d887ef0846) (w 0x249a57bc5690586 0x1f2415d85a90b26 0x15a457b87e306b2 0x1fdc493c5f5157e))) (q (q (w 0x233c0ec85f9157e 0x177c38b863f0e36 0x7a41fa41d9891a 0x69c0948635049a) (w 0x1e741c38acd0da6 0x2b8457a87350f32 0xd541af836115ba 0x1c6c33d88950bf2)) (q (w 0x249c2fc4af78bbe 0x31c0698af70fee 0x233c0ec80d5019e 0x177c38b863f0e36) (w 0x174c4c841d9891a 0x264624b8974924f 0x68602681a1026d 0x1e5457bc1a30da5)))) (q (q (q (w 0xd7c1b087f915ea 0x2a344e44af986aa 0x26d40f987cb100a 0x17e457c87e101aa) (w 0x1c6c38888cf123a 0x7660ec848d0bbe 0x272628f85b50bb1 0x57c4bc86ef0f05)) (q (w 0xe7c139836b02ba 0x1e1444a8683152e 0x1c6c4e4415f8572 0x15a40fb815f0dea) (w 0x17d43bc87730ede 0x57e1aa835f06c2 0x11ec52d897514fd 0xb5c53982f2951b))) (q (q (w 0x57e28a815f0eea 0xd543bc8255152d 0x27142d487750b26 0x15a42c587730576) (w 0x18fc0af87870bea 0x1c6c38b8895119e 0x1e342fc8a8d0bbe 0x177a0afc1d90eee)) (q (w 0x28440ecc39f025a 0x21fc311869f0e22 0x7ec161899b0d16 0x13dc270884e84ab) (w 0x21444f6847b090e 0x20543ea879f0346 0x29ce1aa835f06c2 0x1a7c38881d90499))))))) (q (q (q (q (q (q (w 0x7cc345887f0c46 0x17d42c587d5138a 0x766161825510a6 0xdfc4288979109d) (w 0x1e7c06689bd090e 0xb5c0ec881506b6 0x17e442b8a730fd6 0x57e0af88010f02)) (q (w 0x191c56f8aa10b2d 0x18d20ecc5a90b62 0x9562d48ac3053a 0x1b2431a842915ad) (w 0x95612a85790d56 0x16c414e88a10851 0x31c22845978b52 0x146c362861b0866))) (q (q (w 0x762323c5790ad6 0xeac56a85350ad2 0x143c2e7842f08a2 0x228639b81cf05c6) (w 0x2af456185790d55 0x29ce2e8853c8af3 0x9bc13881f500d9 0xaec201856f04ae)) (q (w 0x2b0e2c08ad89543 0x1b12557caaf0495 0x18fc0e088931586 0x18bc55087110e2e) (w 0x225456683870c66 0xaec57b86d3034e 0x12342ef871b0d06 0x22d40f3824c9543)))) (q (q (q (w 0x165a561c0c30252 0x934292804d0766 0x15ec0fb8aa3048e 0x8b412545978576) (w 0x17941d986c495af 0x14140f682dd0a42 0xb760e086190c2a 0x92a565ca031595)) (q (w 0x76256cc24d03a2 0x76616181ed0c8e 0x76455e8255048d 0x1c4448e88930cf6) (w 0x2bdc1c387170c7e 0x1c6c3138aed0586 0x11420ecc48d0bbe 0x2a8c1d781ed1592))) (q (q (w 0x1c6c33d81d9139a 0xe1c2ef87111126 0x9320ecc2c3091a 0x19ec0ec804703fa) (w 0xb0c24685df0e36 0x20bc3b38aa083b3 0x38c45041ed9096 0x1f7410f88b501e6)) (q (w 0x1d9c0ec886b03da 0x224c33d884b105e 0x1fd438b863f0e22 0x1ea41c388cf157e) (w 0x2bb440582c315ee 0x12342ef871b0c4e 0x125c21641d98f16 0x219c27084f909ee))))) (q (q (q (q (w 0x1d9c2cb87dd00de 0x1c4448e867b1096 0x1ea41c387170c7e 0x217c43882c315ee) (w 0x12342ef871b0ba6 0x1f7409489ec84ab 0x22d40f3821f049a 0x191e06182c30f16)) (q (w 0x44e27281910225 0x89c08382df1595 0x1340d3824b026a 0x44c045828f05ba) (w 0x1da4425882f0ece 0x1e2c06980c70586 0x1f74037886710e2 0x191c435859704aa))) (q (q (w 0x764061817502f6 0x2254387884b0ece 0x1c4448e86270cf6 0x2afc3fa87170c7e) (w 0xe1c2ef871b119e 0x12341618af70f52 0x1852089c78b1016 0x31c0698129158a)) (q (w 0x1f740d3861903da 0x44c1ae8acd073e 0xe1c1618af70f52 0x2254425882f0ece) (w 0x202c55f87f50cf6 0x12342ef871b119e 0x69c30c41138f16 0x57c089885483b3)))) (q (q (q (w 0x7b655f87f48227 0x207a12ac611149d 0x1c6c46781ed061a 0x21543c5848d0bbe) (w 0xb7602389d083db 0x57c405811303d9 0x57e0d189ec8227 0xd7c1b087ad0f1e)) (q (w 0x233c55f87af0bf2 0x7b624685df0e36 0x1dc447f8abf0f5d 0x1f140f687b30f76) (w 0x12342ef871b119e 0x173a0f6c7bb0ee2 0xafc3d64597887a 0x191e45183988c23))) (q (q (w 0x1ec2450c37f12f1 0x23e2089c11303da 0x7b6423882d0ec6 0x22d429a80c31165) (w 0x1cf43e788f89167 0x2b4447c49cd8fa6 0x19ac10449d1955a 0x93401c81d10c32)) (q (w 0x274406981290496 0x15fc2be856d0dba 0x22a431f8acd0bda 0x225433d86271126) (w 0x1c6c3888717034e 0x177c50383870da6 0x34e16185e3091a 0x18d42be856d0d55)))))) (q (q (q (q (q (w 0x22544548acd0bda 0x1b4c38d8711034e 0xb0c2f185df070e 0x34c42088270eae) (w 0x155c297438785e2 0x14145784a4f8a1a 0x106c21085a69543 0x2b1656a83b8957b)) (q (w 0x2b261d383a30899 0x2b2e25b857d0bd5 0x173a56ac12915b1 0xb8c28788b3085e) (w 0x38c079875895bf 0x1b0425e4aed8f46 0x2bc624788348d83 0x2be63d1835d0fb1))) (q (q (w 0xb0457dc1a7073d 0x1d7c41588f895fb 0x2c0610f88b495ff 0x233c55f80d30fc5) (w 0x2c0e24685df0e36 0x344582c1eb07e9 0x22bc1798635018a 0x233c5668acf15fa)) (q (w 0x2242583c2d7112a 0x31406881eb082e 0x22bc17989310bda 0x1c6c38888cf1152) (w 0x2972584c2d70bc6 0x11dc215811d1496 0x1e244a184e109ea 0x29fc2e8877d0f1a)))) (q (q (q (w 0x176423d848914b6 0xc024a1c7330bbe 0x29762e5850f15d2 0x12dc0cf829f11f1) (w 0x17cc1cf83990bc2 0x1afa574cafd0bda 0x12dc2f68b0b8ada 0x289c0fc85bf1482)) (q (w 0x44a586c2fb153a 0x177c38888a91116 0x2b7c38f4b0f891a 0xd7445a80e301e6) (w 0x1c4444984b90f2e 0x87c2b4848d0bbe 0x15fc3e685771036 0x178c2f782f101a6))) (q (q (w 0x12342ef87111152 0x17142198a8481a7 0x1cd43cc88f8950b 0x1434539884895bf) (w 0x2126210841d09fe 0x34e08980d3161d 0x1472539c5c10a81 0x5f41934b0f8a06)) (q (w 0x2c4610f853482fb 0x2c4e14e8297048d 0x215a069c30d01a5 0x2c5642784f709c2) (w 0x2c5e23d848710a2 0x34c0898815070e 0xe1e20686c081a7 0xc340694b198b62))))) (q (q (q (q (w 0x2b6412d8a8481a7 0xd7452e80951166 0x87c32d867d0382 0x1e1c362877306de) (w 0x15b42bf839f0732 0x1dec2f182c3140e 0x1de4566877f0e62 0xe6a12dc5690ede)) (q (w 0x96a0bec36f02fa 0x19ec44a870f036e 0x24cc2f688930e36 0x1c4445485ef096e) (w 0x96e3c085e31286 0x1e0412d8a8d0f19 0xabc168825484b7 0x34c186825a84ab))) (q (q (w 0x121c58a40d38226 0x214438d85df08f6 0x21043f58815160e 0x96e5818757104e) (w 0x21ea104c209048d 0xd5c3fb837f04aa 0x1c5c31f857f0f92 0x24cc3c987430bda)) (q (w 0x1c4445485e30fde 0x177c38d88cf157e 0x44c069825b091a 0x22a42b685ec84ab) (w 0x96e2f187111612 0x1d5c12d8b170bbd 0x9543f58841104e 0x2c2a12ac0d30226)))) (q (q (q (w 0x36c0f584b70c2a 0xbcc49885ed0196 0x1c4446788a9115e 0x1dd416b89430e36) (w 0x1e043bd87310efe 0x44c2f180d304aa 0x956281864881a7 0xa6c0e78aeb0411)) (q (w 0x67c58088f915de 0x281c3698399100e 0x15b435d86670586 0x1ffc3fd874504d6) (w 0x1fe457e82f10cf6 0x12dc2f6871b112a 0x22a42f784b90f2a 0x1ddc24685df0e22))) (q (q (w 0x82606981131002 0x2b1430d843308a1 0x91c02881e983d2 0x23e4561829b0496) (w 0x1aec362819f0d52 0x1614369839905ba 0x8243e582b90aea 0x19ec3ff87fb0e8a)) (q (w 0x22543fc8afd1126 0x17bc25b85ed0e36 0x12342ef87111152 0x34c40081130eee) (w 0x14409481e88413 0x23e414d824b048e 0x1aec362819f0d52 0x1614369839905ba))))))))) (q (q (q (q (q (q (q (q (w 0xd743e582b90aea 0x12e425b87950412 0x1d1408985ef0bda 0x224c33d87ff0ff6) (w 0x1fe457e87111152 0x12342ef871b112a 0x7a606987771002 0x8261618ae90b51)) (q (w 0x1b447c829904e1 0x1b4c1cc82dd033e 0x82212dc7cb0572 0x22a43ff87fb0e8a) (w 0x1fe438b863f0e22 0x12342ef871b112a 0x34c08987771002 0x2c042bb88068413))) (q (q (w 0x8242f4844f0186 0x1c4444981e90b7a 0x44c3bb848d0bbe 0x1b4a219c0d31002) (w 0x19f63e582b915aa 0x31c362861b0866 0x291c22784130042 0x1fec3a282090bd2)) (q (w 0x224c38d867b0ffe 0x200424685df0e22 0x16f406987f90eee 0x82608981e90bc2) (w 0x1aec1ae862f04b5 0x17cc25c84b70f2a 0x1a0c3ff87fb0e8a 0x2bf438888a90cf6)))) (q (q (q (w 0x12342ef871b112a 0x186c1ae867c84b7 0x33c06386c50f2a 0x291c22784130042) (w 0x1784104825b0bd2 0x44c3fc81e90b7a 0x19ec3ff87fb0e8a 0x177c38888930e36)) (q (w 0x34c3bb8801091a 0x7a6168861c818f 0x2c32063c30d018d 0x12343ff87fb0e8a) (w 0x22a406387e101aa 0x177c38d8711119e 0x34c4008777091a 0xf5442c40c78226))) (q (q (w 0x211457f40d39072 0x96e24b89fe8413 0x10ce39386d108a5 0x114e2c485750d89) (w 0x17a622082e50b9d 0x11d230ec2c311c5 0x27da23ac11b087e 0x1922317c57f0576)) (q (w 0x10cc499467d8b0a 0xbca219c0cf0972 0x7ec43dc5ed1162 0x23ac2d348b38aee) (w 0x1ca42f648e38bda 0x19f633e85851132 0x2032394c5930a79 0x23ac2d4494389c2))))) (q (q (q (q (w 0x29761a9879491d7 0x117a542c8ef0be5 0x13844664a8d8b92 0x14ca562c49f1587) (w 0x284a56ac3bd151a 0x42c44f4ae981e2 0x464476489f821a 0x2bfe21a889095df)) (q (w 0x255212ac57304a9 0x139434845738982 0xf22348c4f709fa 0x116c4aac45d005a) (w 0x2c0e4a782f49603 0x992584c8cf05f5 0xbbc5384b0b83be 0x261e176898694e3))) (q (q (w 0xbda586ca710e6e 0xa945854b158406 0x22ae45585ec9617 0x26b258bc63f0d45) (w 0x131c22e4b1b8786 0x2c7e2e6845c963b 0x154233bc677073d 0x1ca43014b218a1a)) (q (w 0x2c8e26688048e53 0x200a592c4c30bf1 0x131c2fa4b27879a 0x2cae4bc88029653) (w 0x68c22788cb0261 0x1bd433d8aa29197 0x180c156859e965b 0x2cc626e8607165f)))) (q (q (q (w 0x1b62599c4c31295 0x10c422784671126 0x2cd626585f88db3 0x3fe07f80090209) (w 0x1aba082c57b0b51 0x7ec4cc4b378c36 0x2cee37b853c9673 0x2b0259ec43708b5)) (q (w 0x10c4233456b8ad6 0xe7458b85ac9583 0xba411e830a873b 0x2d061d5851c967f) (w 0x43a5a1c3cd07dd 0x9a417a4b45815e 0x17842f6426985f6 0xadc53e88f9168f))) (q (q (w 0x2d1e2b68b4694fb 0x20125a4c1fb048d 0x15c435f4b4b92f2 0x27d64fa85f2969b) (w 0xbd25a7c70b05e5 0x18641fa8a41018a 0x133c27b4b518c6a 0xbcc0688a4096a7)) (q (w 0x12d422e4b5585f6 0x16ec28e4b578186 0x1ca626b872896b3 0x18825adc5770a49) (w 0x8043e546218aee 0x2d7e2df85ec96bb 0x2d8607b843911ed 0x116a5b1c0f711ed)))))) (q (q (q (q (q (w 0x2d5c2f74b658756 0x1b8426c4b5785ea 0x1f2c2c288068dc3 0x17842ba85ec96cf) (w 0x2da60e882f28aeb 0x12ca5b5c8830bb9 0x17442ec41498292 0x1ff44e1877696db)) (q (w 0x11c423983d50232 0x11ec21b880509c2 0x20342e988030bbe 0x2d642f64b6f8bb2) (w 0x25c04c85b096e3 0x6ec0d5808a96e7 0x2dd60fd85248377 0x80c4de80c907e9))) (q (q (w 0x147429285c303ae 0x16942ef8711123a 0x2de60f8861496ef 0x27c1d58b770c69) (w 0xbcc2e18520813f 0x11a4595880c96ef 0x60c0c385b50b82 0x24741cd851d06d6)) (q (w 0x1c6c38886d7112a 0x6742d285df0e1e 0x1d143fd87ff013e 0x185204fc3ab100a) (w 0x141417a80c901ae 0x32417a45058b86 0x80c52083f516f7 0xadc04f4b7d83e2)))) (q (q (q (w 0xbcc28c8b70813f 0x1c44467891d1152 0x20242e18b6f0e36 0x239c2ec4b7f8a02) (w 0x221e2da88869703 0x221c2f6851716fd 0x16ec2e1832f1002 0x16a414f859a8a2f)) (q (w 0x200c241809f0732 0x127c22e8463086e 0x140c2808805099a 0x1bec38b863f112a) (w 0x141417985190186 0x3343bb87fb0e8a 0x233c17a80d91002 0x170c2da85d90e36))) (q (q (w 0x117204fc5171016 0x1ff425084391646 0x3344008777013e 0x233c17a80c301b2) (w 0x16d42e185d90e36 0x166a04fc5171016 0x14642d385b1052e 0x18fc28282f30df6)) (q (w 0x176438d8717119e 0x16d42e187450ff6 0x27e04f85010a06 0x170c0fd89b70bb1) (w 0xc5c3bb45038b6a 0x280a28bc9c30a0b 0x123c4e7839b020e 0x8e418b87770346))))) (q (q (q (q (w 0x233c44a82f505aa 0x1ec228bc5170e36 0x202428b80cd0a0a 0x145e0fd87b10ffa) (w 0xa4e14b82930a7d 0x186430a8a4116f5 0xe6c0ce81a50526 0x1c6c37b8895119e)) (q (w 0x14662e885d90e1e 0x1c4446788931319 0xebc24488878e36 0x14724c6c9d701b2) (w 0x5140b149b78b46 0x1d603a81a50126 0x26dc1d685950d7d 0x14338822b0a7e))) (q (q (w 0x7ec17a82db1482 0x247443f820303e2 0x2b1459340938526 0x203411588050a82) (w 0x263440081f103f6 0x177438786f70526 0x1ddc338809f0ba2 0x24c06480cd000a)) (q (w 0x1ffc2ee870f0dee 0x7c404f87450ff6 0x2032049c5d10406 0x20140a2c777158a) (w 0x58e241848f1006 0x58c2ee80930e21 0x24e4c688010ba2 0xa7c115866f0c31)))) (q (q (q (w 0x200c1e6853d0a82 0x6943bb849f15de 0x6341cc819d0346 0x1c3c38d86f7112a) (w 0x17443a287ff0bba 0x5144014163900a 0x20140b18483091e 0xf644c688010126)) (q (w 0x7ec0f885170a72 0x24e3fe809f0e8e 0x201408c894308e5 0x10dc247877708f6) (w 0x122440084831006 0x261440541458ffa 0x127c23184b5099a 0xeac400877702c7))) (q (q (w 0x148406180d9019a 0x247445482f305f6 0x177c38d8711119e 0x24c04f8805028a) (w 0x30c1d5894c8127 0x13340a2c45d08b6 0x17445b788088a2f 0x165643f894f0e22)) (q (w 0x22a429083ab02c5 0x16e42ec8711123a 0x30c0668777100a 0x58e04f82f305f6) (w 0x58a4a1c0971361 0xb1c1cf41638b2a 0xe624a6c1a50b2b 0x176438d88950a32))))))) (q (q (q (q (q (q (w 0x60c09745198ba2 0x18a403a805716a2 0x290414983f50cae 0x68c17a839f05b6) (w 0x146418b8777019a 0x225446786270cba 0x1764387871b0dee 0x1d143fd87ff0ba2)) (q (w 0x7c404983dd013e 0x58c0fd87b10406 0x272c38c85d880eb 0x9440838045025e) (w 0x79c16a82390616 0xdac06680930ab6 0x68c1cd839f055e 0x7ec3d880751012))) (q (q (w 0x27e0668b0302c6 0x200c40683d51585 0x27a28cc49d0ba6 0x202404985190d4a) (w 0x16e42ed407580ea 0x1a8443f88e705ea 0x1d4402409f8d3e 0x58c0fd87b10a0a)) (q (w 0x125c2708a9880eb 0xf5411c88050aa2 0x156c2e98803101a 0x8e455d830a82c7) (w 0xe6c38d836b0c4e 0x26fc04f85db05aa 0x1ddc0d1848d02c6 0x200406c8093062e)))) (q (q (q (w 0x2544406416380ea 0x200c3bb83d50232 0x11ec23f848d100a 0xbec43f87110bbe) (w 0x24c0b187b103f6 0x58e03a880101b2 0x15a282c48d0a09 0x68c09b839f012e)) (q (w 0x18a428283170eee 0x80c16d87b107ea 0xbec17a81fb03e2 0x1c6c44a88cf0c4e) (w 0xf743a287fb0bb2 0x20242e880d90126 0x15e03a880102c6 0x1d62ce83810c09))) (q (q (w 0x24e02b83150ff1 0xeda0b1c8830a3d 0x28a2282ca230d52 0x24ec2ee4657875e) (w 0x1a96584871a8cbb 0x3343d881fb1386 0x20024a8c0930eee 0x2db424688090a32)) (q (w 0x1ff435285df0bb2 0x3343d881fb12a2 0x146640280930eee 0x174c40188a11019) (w 0x80459987ca9143 0x15c3fc80cd0d4a 0xbca049c0930eee 0x2546100858516be))))) (q (q (q (q (w 0x26362f684bb1699 0x16fc16c89850c2a 0xbec17980c901ae 0x2614520898c936f) (w 0x160c5a6498d8b7e 0xbd4064861513a6 0x26dc0f88203131a 0x233c45480931016)) (q (w 0x1fec3ff871b0e22 0x2dbc40040938e8a 0x16cc2e8832f1012 0x202c2ec85b90bb2) (w 0x120c401498d8126 0x11ec34889750ffa 0x1dda3a3c7471172 0x20042468975863a))) (q (q (w 0x203403a8747099a 0x145a3a3c8a10bba 0x133421b894b16ba 0x123424388011006) (w 0x228404985dd08f6 0x25d402b87f9131a 0x14643a388090a02 0x15c3fc898d0126)) (q (w 0x46424a88ec80af 0x15e02b88048127 0x16e42e181630bb9 0x17842b885ec8a2f) (w 0x1d1e1ae863c8a33 0x12ca404c9fd0bd5 0x225a450c441016e 0x4c38486b9007e)))) (q (q (q (w 0x225e170897e8e13 0x86c10686b90aa1 0x3343c049758a1a 0xba435c497f81b2) (w 0x23c624888f0931b 0x96635f82590c31 0x275e0688049026d 0x27f607684a108c5)) (q (w 0x11720c7c18f023d 0xafc3ea48e991d2 0xafc3eb4a03902a 0x12e44c44a29902e) (w 0x12e436a844e9313 0x164c2d646d5819e 0x63e05d818e958b 0x1182539ca7308d5))) (q (q (w 0x269c07a8aef8b92 0x2c8e28985ce9613 0x12d428e86f30be5 0x1bce22f845d0756) (w 0x2c261e184c91611 0x291644988a91489 0x1f32593c4c50965 0x1e5c17c820106c6)) (q (w 0xe2430242f98fc6 0xeb41d888909667 0x2d7628089f2969b 0x2dbe21f811b08f1) (w 0x27925bfc8a90be5 0x2d400949e58402 0x2e0e22d845d005a 0x169a1ebc04307ad)))))) (q (q (q (q (q (w 0x15645904b858ad2 0xba4175871c9643 0x2e2611c8b20970f 0x26e04e809b0b59) (w 0x13625c5c6270261 0x14825c6c1c10dce 0x117a5c7c3b10406 0x29c0314b91877a)) (q (w 0xfbc32781349727 0x19e633c82f28c9f 0x902465c4b91195 0x52c3754b9583be) (w 0xd2c0bd817500e2 0xf6602183d8972f 0x249a1edc04307b5 0xd5c0f4492788fe))) (q (q (w 0x2a7e16b8a9e83d3 0x26724bac55912e9 0x1e7456f499d8936 0x2bfe1d38afe95bf) (w 0x1412586c34b1619 0x17245c145058746 0x2e6620f86be9707 0x2d3244fc037113d)) (q (w 0x2b7417c4b4d8746 0x29f61638a7c85f3 0x154e02080430aa5 0x242a478c43711e1) (w 0x33c465490b8ba6 0x2e6e042859e9197 0x5e25cec14f0965 0x135c3424b9f829e)))) (q (q (q (w 0x299653281a89743 0x2e8e270849909ed 0x2dae2808b6b0c91 0x2e960fc81eb0c29) (w 0x4525d3c1fb12ed 0xa1208ac4e1087e 0x22a44044ba984be 0x7dc48f48099126)) (q (w 0x12242ef491f8b0a 0x24ae495871a9757 0x265a5d6c21f0e8d 0xdd419b4baf8786) (w 0x2ec61bc833286eb 0x272637888e71391 0x2a8a5d9c66d0459 0x1c425dac9c31276))) (q (q (w 0x113a404c5df1012 0x254c4b94bb781aa 0x29024b9c34b029e 0x261417a4bb981ae) (w 0xd925ddc87f1152 0x2ef62fc85f50b16 0x5d40bc80a100e5 0x2f062d985ec977f)) (q (w 0x25ca5e1c20f0e8d 0x1efa4b9c00f0016 0xb0c3d74bc58586 0x2f264518a9a978f) (w 0x2f2e00d83e50a09 0x2f3648e88a91371 0x20fa5e7c6c90851 0x218423d8489152a))))) (q (q (q (q (w 0x2d1254ac72f0bbe 0xdee06d80cb06f6 0xb4a5a2c4d51029 0xa8614281e50542) (w 0x7f60fe83b516b5 0x1e1a169c1270495 0x4c25e8c85301aa 0x163c2fb4bd38306)) (q (w 0x2f5e1a78b3497ab 0x266a5ecc64116d9 0x7cc1374bdb9136 0x121c0c64bdd8572) (w 0x24f44cc4bdf8346 0xebc14085dc927b 0x87c50942818912 0x15431586189333))) (q (q (w 0x2f8e114824a97c3 0x5d25f2c1f305f5 0x10ec0094be7896a 0xbea5f4c2110446) (w 0x15fc2f64bb99772 0x15f425d85f297d7 0x2fbe0f5889097db 0x119a5f8c57d0be5)) (q (w 0x5f453e4bf3879a 0x6dc44a88a90732 0x59e0b3828a97eb 0x1ad2166c2cd0201) (w 0x74c1914bf78c36 0x2fee04c85ae97f3 0x27625fec34d0bf9 0x13243d44bff875e)))) (q (q (q (w 0x162c3eb4c0190aa 0xef42314c0390b6 0x16cc2dc88b2980b 0x16e4487839e9167) (w 0x117401688dc921f 0x16e433c824c980f 0x30262bd86488cf3 0x3022605c029078d)) (q (w 0x227417b4c098b6a 0x16d42dc81fb0aee 0x7cc15d8678981b 0x30462498874981f) (w 0x117406183ab1249 0x24962da85b908b6 0x1172609c48b1071 0x23ca60ac45b005a))) (q (q (w 0xeac2314c17869e 0xe245194c198a46 0x132c3d14a338bf2 0xe241984c1b8986) (w 0x303606a8c0c983b 0x5ea60fc4e70c0d 0x219a255c1710956 0x22741794c2192f2)) (q (w 0x21b4611c1fb113b 0x16e42fb89110ad2 0x10dc6084c258b6a 0x309e4548bc09823) (w 0x1b02612c3591849 0x17bc5a38c298afa 0x15a42974c2b8bda 0x30be1778758985b)))))))) (q (q (q (q (q (q (q (w 0x115e2e484570a69 0x2aa2618c36311e5 0x2acc1cc4c3386d6 0x223431f86a10b5e) (w 0x22a45ab4c358d16 0x2d5e2d985b910fe 0x1bcc39680c311a1 0x234627384708de7)) (q (w 0xd8c4884c37886e 0x21543ea879f1873 0x3086610885e9877 0x30f62708b2f12f1) (w 0x25e43018b9b1495 0x2ffa5cdc04309c2 0x79c616448b8916 0x30b60c1813497ff))) (q (q (w 0x1eaa61fc3631669 0x1e7a620c86909a2 0x215a621c85109a2 0x16cc4f74c0d981a) (w 0x16e40fd8652988b 0x3542dc89bc8ca7 0xbc418f4c47891a 0x30da625c1211893)) (q (w 0x2602626c49307aa 0xd8c4844c4f86c6 0x79c2b4887a98a3 0x155c28689ab0a5a) (w 0x289a629c5b30b72 0xb9c2e74c558186 0x3166623885098af 0x3ea62dc0b501f5)))) (q (q (q (w 0x17e427b80b502d6 0x13344788473182a 0x5ae27084370922 0x216a25fc6db097d) (w 0xdfc60f4c5d9166 0x21a42e98c4b10b2 0x31861ad8b3498bf 0x231a2ffc5690bfd)) (q (w 0x301c59e48c78972 0x133421b84910b9e 0x155c1ea82aa980f 0x277428685d310c2) (w 0x309460787de8557 0x21c4155883f00a2 0x30961bf8aa8981f 0x12444924c0f981e))) (q (q (w 0x1f7a492c4cd086e 0x302428f84b50bfe 0x1a2c3128899176e 0x35424682f70d1a) (w 0x7ec430892510ae 0x16e4438886d0ba6 0x317c60785b70b6a 0x317c6258c251896)) (q (w 0x12d45348c5485ef 0xf0c60a8c5308be 0x173c17582e90dd6 0x143409084370922) (w 0x17fe2e9886113ba 0x2704215823f0115 0x4841a080c6976f 0xbdc2ff885709aa))))) (q (q (q (q (w 0x312c62f81bf072a 0x16dc2dc88c689ab 0x231c26a87aa918f 0x17fc42b80d5091a) (w 0x13b226ac2f718be 0x1352276c55707aa 0x13566258c5f184a 0x13cc0cc84230c9d)) (q (w 0x20fc534805109ee 0x11cc1e583d5020e 0x10dc24884db134a 0x174c43089dd0242) (w 0x21b460682f68c9f 0x130432742f789aa 0x2aa417bcc5f05ee 0x312c17b837f18be))) (q (q (w 0xdfc5548c5e85ef 0xbde62582f70f8e 0xcd226ac2eb1319 0x2840e6464f869e) (w 0x6260ba81790312 0x26b2463c4e716dd 0x15a428e498d8756 0x110c2638c00934b)) (q (w 0x8e426a8b2096df 0xe24173830a9803 0x303e20883e8981b 0xe24173814f0c9d) (w 0x309626a85ce8c9f 0x15642868b211612 0x313c3ec4c4b8472 0x312c43182010a3a)))) (q (q (q (w 0xbcc2698a170756 0x334467891d0f46 0x26f438d87110186 0x313453088391386) (w 0x4842da85b910ce 0x219421b886905ee 0x173a50bc5d112c2 0x156428689a71802)) (q (w 0x314c1eb8b209803 0x281c60088629897 0x298421b8a170b66 0xbdc4348961189a) (w 0x285e2e888650242 0x17b2627c31305ed 0x233c45482f317fe 0x16cc2dc871b0e22))) (q (q (w 0x17442e9885c97ff 0x314e24689bc90bb 0x2e0a50bca1718b1 0x124421b85cf0a22) (w 0x25b43d54b83899a 0x12d44e581310346 0x123454e8a2b0d1a 0x41c5c1885701aa)) (q (w 0x285c2dc82e70616 0x21843b682f70472 0x2e0c1854c558ba6 0x2ef25c1cc070b96) (w 0x136c21e84b3029a 0x1564286853312ea 0x96c41f848b10da 0x12d431289d90756)))))) (q (q (q (q (q (w 0x123454e8a2b0d1a 0x31545c1885701aa 0x285c17885b70b72 0x20843b682f70472) (w 0x2c02515c5d310c2 0x3004288801308ea 0x124421b8c07182a 0x1db450b82f7099a)) (q (w 0x153a580c5d310c2 0x21b42ac850d11b2 0x189412d883f0916 0x2c0442b8a9d0d1a) (w 0x285c2db85b91456 0x174c43082f70472 0x122e5548a1684b7 0xe740e483631451))) (q (q (w 0x13cc0cc84230856 0x23f42c9860109ee 0x17e440b836b093a 0xe764478569099a) (w 0x1e8443983630fad 0x26f438d80cd112a 0xe7446988371386 0x5ac26688170bf2)) (q (w 0x285c09082f10b72 0xe76245836b0ba6 0x174c2dc827d109d 0xf5454c855091fb) (w 0x5d2515c4970ab6 0x6f409e87d506c6 0x310c3cf832710e6 0x30c06681b7112a)))) (q (q (q (w 0x270c4de870f0e36 0x200440a8835091e 0x285c2d985b9120a 0x23f42708a2b188e) (w 0xe441c4838f073a 0x285c12d848b06d6 0x27fa12dc2f70472 0x281c436439d8922)) (q (w 0xe7453485ff0b66 0x174c4308a170242 0xe7413e8856873b 0xe7612d85b910e2) (w 0x16e462285770de5 0x127421c848b8b6a 0x17fe2e98c4b10b6 0x216c2ff88d3140d))) (q (q (w 0x174c2d9885f1896 0x33447b87a88bff 0x1bce21b84910186 0x6640d18b530f51) (w 0xbd434689cb0262 0x16e441e848f0de6 0x124421b8473020e 0x20ea379ca1709c2)) (q (w 0x3002245c9c30916 0x1c4424588f7886e 0x313421b86f316ae 0x285c09085ff0922) (w 0x206a245c2f70472 0x204424788f7140e 0x122c40b881f189a 0xe7412d82f70b66))))) (q (q (q (q (w 0x123c503448b8ba6 0x2f4462945ff9022 0x281a379c12110a6 0x123457848f78b66) (w 0x1bce47b86f29397 0x27fe4e58a7510a9 0x15a42bf85310fa1 0x1c9c4ec8bc10756)) (q (w 0x2a74346888d0c4a 0xbdc2db85b9106a 0x4a42d2839e8c4b 0x14dc1d583ed07d2) (w 0xbcc5e081e70ad2 0x225446788a90d6e 0x26f438d87110e32 0x272c2dc86250bbe))) (q (q (w 0x2c841e582f70ab2 0x27fc37982f70472 0x23f42708a2b1396 0xbdc11c8a170b72) (w 0xbdc13e881485ef 0x16e412d839d0916 0x277461e885c84b7 0x96e627825b142e)) (q (w 0x1e1217bca251305 0x29c216439d84b6 0x189647585ec8917 0x262a02fc05f0115) (w 0xebc346c5b50b72 0x1bce428883903f6 0x2c12475c5770f49 0xbd4179801f0196)))) (q (q (q (w 0x137427d48fd8b72 0x2b2c5a386be9317 0xbde1a582f693ff 0xa6c0bf857d11f1) (w 0x91c54d85ed168e 0x13c31186a10e4e 0x19e4487868b111a 0xb0c2d985b905e6)) (q (w 0x27fe2d989fe942f 0x2b12512c58b0a69 0xad45f04a758846 0x243c54d809502fe) (w 0x1a2c31f862304b6 0x16e4179888d0d42 0x19e616186790d1a 0x126454cc43d08e5))) (q (q (w 0x2e6c23b4ac589c2 0x2b2e08c849909c2 0x50409f861504b1 0x16cc2dc8327064a) (w 0x5061a685f6827f 0xbd212cc4b51159 0x22b62db85b912ae 0x25c24abc2b70731)) (q (w 0x8544a34971892a 0x2bc62738602928f 0x2c0646084c31745 0x14d21f8c42307e1) (w 0x182a582c3c30442 0x1ac1394b2189ce 0x139c239406b8b02 0x1eac61c87de96a7))))))) (q (q (q (q (q (q (w 0x1c6c06c88cf117a 0x215c24485df137a 0x16e41558c07107e 0x21a42e988610eda) (w 0x1745db8a948557 0x215c2718bff0782 0x11d437e85570026 0x218408c876d09da)) (q (w 0x143412d878d0ba6 0x13b61e1899e89c7 0x46421b84db08e5 0x2a565d289fe933f) (w 0x26f438880cb1152 0x267c42b84890bbe 0x21c4271883f142e 0x16e428688690556))) (q (q (w 0x208442688310ed6 0x174c4308119167e 0x2842271c25b0f1a 0x30c33d813b008a) (w 0x4642ef86530e36 0x96c3c685d310c2 0x4ec0618a4c8ca7 0x4c185805d044e)) (q (w 0x20fc4ae84750b9a 0x21a449288570912 0x22cc0fd88710ca6 0x16e416184e310da) (w 0x46459f88210eda 0x96c3c685d310c2 0x267e24c886889c7 0x218418b87c709c6)))) (q (q (q (w 0x138e12d878d0ba6 0x2d5a50bc3170f8d 0x177c2248857086e 0x22a447382f50bde) (w 0x2a6c34f86a110fe 0x16cc2dc82ab10e2 0x285c41085d310c2 0xdac12d878d0a1a)) (q (w 0xc142aa42ab89c6 0x25741ea85c911b2 0x249442b8489107e 0x22cc0fd865310e2) (w 0x1e342e988610586 0x285c436886904b6 0x208412d878d0556 0x96c3c6899f09c6))) (q (q (w 0x1e3418a85d310c2 0x4e422e42ab84b6 0x46421b847309de 0x26f2182c5d310c2) (w 0xc1442b80d90912 0x21842dc89c1107e 0x1db4460823f0ba6 0xaac43481b90f56)) (q (w 0x118a182c25b0f1a 0x10dc23984ef0272 0x4e62e988610232 0x17342aa82ad0615) (w 0x20fc4ae83d50b92 0xeac09c8857075e 0xc1443681fb0d1a 0x1db443488c1047e))))) (q (q (q (q (w 0x1e342e988610232 0x21844cf82ab04b6 0x285c12d878d0ba6 0xfba09cc25b0f1a) (w 0xf4c0d4809d009e 0xaae0bf86b10cc2 0x19e2182c2431891 0x309404944e3876a)) (q (w 0x24e21b84ed0a1a 0x2eca277c43d1339 0x23f456c824b0536 0x233c33d80451536) (w 0x1c6c061813b112a 0x2b6c2ef89bd0332 0x194e2e885b90586 0x20ac3af84ef14ce))) (q (q (w 0x19e64b083050232 0x29aa459c4cb1211 0x10dc5a948d9896a 0xc1409c811910a2) (w 0xdac09f492592c2 0xebc271413f80ae 0x2492271c1fb0d1a 0x243a33cc8190cf2)) (q (w 0x28a40f985730332 0x174c28a858b1806 0x1a3633c8139111e 0x15a43468c2310b5) (w 0x174c2da85b9111e 0x108c4c5468d8cf2 0xbcc4878c350332 0x249616181390b72)))) (q (q (q (w 0xeac06c84891159 0x293c29a87a1106e 0x1f5c601891106c6 0x143449281e703e6) (w 0x216a456c5d30a2a 0x1a3442788ad09c6 0x19e42e9875b1086 0x1a362708a9889c7)) (q (w 0x1674346803f1601 0x4e427184e10c06 0x1c22271c679060a 0x13b42e782e905d6) (w 0x4e428684dd0872 0x1a362e98c5d0ba6 0x154c2a7823f0d21 0x243c30785ae8aa7))) (q (q (w 0x1d6c2c982c31536 0x1a2c31f86230ba6 0x16e4179888d0d42 0x14342ab85528c1f) (w 0x154c5d588368aa7 0x17bc25a84b70c1e 0x223443f87270e22 0xcbc09c85d305e6)) (q (w 0x13d22a9c5b30b72 0x15a44fb842309ba 0x6e41618a4f0b66 0x18544ff460f898a) (w 0x26f438880cb1152 0x183c41b84890bbe 0x154c0f381f903d6 0x20a4421875b0272)))))) (q (q (q (w 0x213c19787a10372 0x174c2d985b90d1a 0xcbe2e9885f18ba 0x1a841618a0f1535) (w 0xbcc345888d0c46 0xf1c29a45538b72 0x4ec2b480e9078f 0x13d4211848b13ee)) (q (w 0x14d2307c5b30372 0x4ec2b48103005a 0x13d4211848b13ee 0x182a016c60f0b66) (w 0xb2081c59d071e 0x21541618a9b04b2 0x20f2016c2f10b66 0x177c22484890bde))) (q (q (w 0x21fc45488e705ea 0x16cc2dc869f0d42 0x152c1b5802d1536 0x154c0f381031182) (w 0x11cc23b85cd0086 0x138408c809309de 0x143409c832f022a 0xb618284e30cf2)) (q (w 0x214c41d84890ca5 0x154c0fd8763105a 0x11cc37e85cd086e 0x4e419784e10232) (w 0x19e418284e3005a 0x138408c8a98805b 0xc1433c802d102e 0x16c1390ba6))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(22,8523368645134427529257),(41,9740061028098951421956),(42,9740205143287027277828),(43,837725059920863261),(47,7416374830838089588870),(49,756688309946753156),(53,11068393247788337758237),(58,140203236270255),(63,14942214005766452543494),(77,1657385143259897873),(79,176477522272276),(89,126033542186047456325828627),(99,66498742336053757865033769),(105,1040454672580264008),(110,1703885825068828578298268649308164),(127,954862087519273109),(128,435807185773713844138603446325),(130,1657385142790258733),(135,1252017190694215698),(136,1252047977422446610),(137,66498742336053757865033852),(143,963857191877664914),(156,139653479850037),(159,234980143980341532660444041465735233415112579713384452),(160,139104060137645),(162,544758907139085297784979890212),(164,999920077649469597),(169,842262201163104388),(175,396352504356642841),(177,1697916439925375012),(179,584364524439560528934246506645),(181,77078356066362034874646680),(190,96725650673923516201844767),(196,4543804502870635766708869174321300),(197,10805829785),(198,531473138903810080),(199,117658147291287),(208,84628054184644544429195281),(215,869290396399902854),(219,3383611),(221,869290396399935622),(224,15089787958356128956422),(236,980472087565787576298069237766),(244,8707732492637753811089),(246,68912682878179236649353232),(254,13134644785965663854597),(260,8264618768366909505552),(277,1324083581899038754),(278,1324114368627269666),(288,1035923583082487970),(292,1333157301674344456),(298,1603340297994346537),(301,7986389017),(308,119997251088368065889599494),(315,36874525160252848241590292),(318,46732801359897),(320,4353918045686252249124),(329,13208400238163494576175),(336,307647164981960973384654319580393866657932),(337,140203706007647),(339,56826413405900393277423750),(341,533617251748882375275343680812093504978968),(346,111232096331939019871346729),(358,3914933431841384573769679532195893),(361,89462281723582112703127575),(366,10920688689159931633669),(379,66497819940297229447889030),(380,6247608613620005558655665041539092),(408,855787295844221085),(416,12953542813),(442,7121289991997915218074),(443,869299743993495686),(445,1724168240415099279843836362399750),(446,14794640053176776130566),(451,32039965692532287261392924),(462,123155503833141),(475,11953868503918762827780),(476,11953940561512800755716),(477,11953940565911115702276),(483,71335072983978957723697284),(487,179226167279687),(488,179227241021511),(489,179227241136199),(491,14362935495),(492,15436677319),(493,15436792007),(504,12102005413058997420040),(506,14499438098204019703812),(516,1824016128436437058),(532,1513254010118275088),(537,37782178872757490272149529),(547,1860053724232704050),(553,15053106174029034176557),(554,8560320693827207323812),(555,8707894648615906992292),(570,1040450275608436883),(597,846764701413179532),(607,1783493628401385500),(618,13356130436),(620,23488880670),(629,9408843898517953052806),(630,8449581680390569140357),(631,127008023060633),(641,55531981414441),(642,207996898847158477818741964804),(643,31133492661725849324666884),(645,14905446649199623692322),(651,486444290999214116),(652,208915598762085),(662,8707908163813708046537),(664,8707903660212067082409),(678,2810137),(693,1783485382601064514),(697,1148541614534860960),(698,208915598762029),(700,118790096313828094459265060),(714,175926222782481),(715,15168364722),(717,1648378493627318318),(720,1008892082800304153),(739,562998337637621789),(756,15168086163),(760,4612172462718655569956),(767,60453375093472793612255257),(774,2028404381750012634529708617285636),(776,774711499246936104),(777,163418362162067680691423854596),(778,14647012050793696116740),(779,1806001729926955074),(780,14610172612439680614406),(781,15089733908562725355524),(782,1441187617638162457),(783,3726638666390345908244),(784,1391681011112968228),(785,3481897),(786,563017031013466160),(787,3547417),(789,3252489),(790,3350793),(791,563017028999684137),(792,3350797),(793,14351918195407746891782),(794,14462598659850004201478),(795,15053020601789300105250),(796,106113341292568),(797,3481929),(798,7859159751647963676829),(799,3481969),(800,207266331443308),(802,3252503),(803,207262304419888),(804,13134568224772871004201),(806,3449113),(807,140204712616093),(808,3121433),(810,3219739),(811,454910296507842580),(813,3350811),(814,19932299352),(820,3219749),(821,3252517),(823,3252519),(825,3350823),(827,2398292924906760044552),(829,3547433),(830,4612235513113841344553),(832,3481901),(833,3547437),(834,140203706269883),(835,26598323611591230288461832),(836,114860497212360430954651668),(839,13208400242012121243686),(840,631417430230437543553942159494),(841,8449410519962276364451),(844,3350847),(845,89070240825411),(850,207261498900500),(851,3219781),(853,1769972932907991106),(854,3252549),(857,3252551),(859,3514697),(860,109412279795844),(861,1751958534398509122),(862,89070240825423),(863,1783483731790102594),(864,32039965692530637859733532),(865,900808995714924616),(866,1837526927318548546),(871,13909259411126936313876),(872,3449173),(873,48382874091552),(874,37782916756040584928665625),(875,3383639),(876,292182262422707962826025648148),(878,24696709168),(880,26307452958),(882,774708206148550700),(884,756693807639068712),(885,139648849559684),(886,1026909785281298532),(887,50583374045204),(888,3449189),(889,67707668218691839827812393),(891,3383655),(894,8523395679932774949014),(899,729668911339962396),(901,1603340847750209572),(902,954852191243370580),(905,48382471479316),(906,103366643802285),(910,810737003167514676),(911,864780198695960640),(913,139103120826522),(914,729666712316706840),(916,108208269226468290463522886),(917,68727396466780),(919,25233645653),(923,1134996176338190460),(931,7859128224800969097373),(940,123156175143044),(979,25234210844),(993,905332937783697448),(1028,4612172457770585071636),(1060,196827951161423),(1070,15436791927),(1081,175926223028269),(1082,8449599696438547857609),(1083,8449617713036147703897),(1084,123159665246297),(1085,4612235516959112183844),(1086,1013405584475791494),(1087,3416373),(1088,3088693),(1089,3088741),(1090,3121529),(1091,13909241395078018539540),(1092,68727664984172),(1093,208915598770235),(1094,3449141),(1095,139104060448981),(1096,262466865186185459019685085188),(1097,3416405),(1098,3547457),(1099,855786745685713050),(1100,3481957),(1101,2924853),(1102,3984951637363254509604),(1103,1764762774112797123438590556241924),(1104,122060555853971),(1105,3088705),(1106,531473138903924768),(1107,15168061587),(1108,3416445),(1109,176480005865580),(1111,169328750534676),(1112,3121461),(1113,1139536612423999645),(1114,103366241058964),(1115,20737605720),(1116,1013416030708703366),(1117,1387164214124494893),(1118,1387137825644060713),(1119,15237560108916392214578),(1121,1711436586065502237),(1122,990910679572750483),(1123,140202162569363),(1124,208923115102330),(1125,309511609325692414002767011862),(1126,999917878962200774),(1127,3547445),(1128,1148536666665402566),(1129,117661167190105),(1130,16980082797),(1131,15168348338),(1132,12544781373947945590866),(1133,1139540462392541341),(1134,12013584516),(1135,959366237305086086),(1136,1031423831544316038),(1137,563017031013466192),(1138,1071983720276500646),(1139,3449209),(1140,544758907139085341769740632196),(1141,1026906485336940572),(1142,972895731307823254),(1143,209461327560736),(1144,1139534415213011092),(1145,139102516641949),(1146,16980287676),(1147,68727463518296),(1148,262466865186185465617560240134),(1149,125908175700131),(1150,973113962557127154315804614662),(1151,139102986444981),(1152,837758600931737658),(1153,7859114700806403817619),(1154,954858789118541908),(1155,10330559516384881221640),(1156,1139536614571606189),(1157,50583374045252),(1158,13909241395078958186516),(1160,139103590383789),(1161,1711436585125978141),(1162,1531271707766587412),(1163,139103590424749),(1164,120960776315028),(1165,9408708775686597656730),(1166,3416421),(1167,37783433323401100503883788),(1168,17114603679),(1169,3726683693040166936612),(1171,1540282755446382614),(1172,531481387657101348),(1173,1697886199932551188),(1174,8560320698775009566884),(1175,1603350193599430724),(1176,208915598639163),(1177,1711436583582261277),(1178,64875548508192),(1179,207262304305184),(1180,563014831855861848),(1181,3088681),(1182,531484136570658852),(1183,139102516633773),(1184,140200484544671),(1185,193137688850221267516594921478),(1186,176475173322772),(1187,9335097462319832473769),(1188,6936791021115491508372),(1189,139102986444973),(1190,175926222757905),(1191,2531446),(1192,14020912673430744506413),(1193,102816350781572),(1194,68916889258320926755848389),(1195,175926223028271),(1196,1148524020670529670),(1197,959370085192925212),(1199,139102516682909),(1200,15034138743),(1201,1022438076189417620),(1202,139102986346653),(1203,139103321890973),(1204,815237854418403352),(1205,139103321948317),(1206,139102986395805),(1207,9335025397028340605076),(1208,1139528917520195737),(1209,102815948365981),(1210,8523427179288354660498),(1211,1393944955633994611036657415230009262867529732),(1212,140202833797310),(1213,1148522920890466438),(1214,8412471988114417819676),(1215,954846687443263509),(1216,139102986403949),(1217,842268248611356806),(1218,208915598639155),(1219,855787295844180131),(1220,37783433264874648796110868),(1222,139102516314181),(1223,12101460469257547055121),(1224,9408852908468738793632),(1225,860289793879400594),(1226,68726725247064),(1227,990909029164671124),(1228,1031427131153162388),(1229,169328750534692),(1232,17114579137),(1233,122060287959238),(1234,1603411766250586180),(1235,8560320698775009304709),(1236,124259244089522),(1237,1040457422299799716),(1238,139102516707476),(1239,563017031550337112),(1240,23576378033472625478598662),(1241,106115490078874),(1242,1387155418031357977),(1243,63144577091456966753701091441725644806),(1244,14021128846213328445476),(1245,4612235516959917588528),(1246,48382068801556),(1247,531473138098520084),(1248,1040457422434017446),(1249,25233530905),(1250,1387141124380270633),(1251,8560320698774203957381),(1252,231454446231588),(1253,116561655046169),(1254,51987721295471544337940496),(1255,396334361072549908),(1256,3791507817615213391808791284992709226062315536),(1257,119697676230353639839383581),(1258,206716105564233),(1259,84628054328772927114387461),(1260,102761941677051505598177305),(1261,8707903660214080315556),(1262,17047535735),(1263,84628054328766330044620820),(1264,175926222888992),(1265,1441187619047448601),(1266,1603338098971156525),(1267,13134568224771998818340),(1268,531473138098520100),(1269,13208400242012121243718),(1270,48382874066976),(1271,208915598884965),(1272,869292046472691846),(1273,108203214751035350118375462),(1274,563009333223882800),(1275,563017030879019056),(1276,309521886043754414385807376404),(1277,1031448570488528965),(1278,8117526769666905841817),(1280,58337570675921678262050950),(1281,954868685662224433),(1282,68727664902232),(1283,68727664844888),(1284,8301994210404001357972),(1285,1026913082406707240),(1286,990910129817329812),(1288,10920927384338698674184),(1289,842272647731773588),(1290,67707963425188350933532820),(1291,17046904872),(1292,4353845980945388576797),(1293,238048629997600),(1294,127007687327907),(1295,3088753),(1296,25233653847),(1297,14351864145614343290884),(1298,9335083949869669654692),(1299,563000536862203924),(1301,69823768117495332404011174),(1302,837765198806908986),(1303,563017031550206040),(1304,140200350539946),(1305,140204712624315),(1306,17046904896),(1307,3407990),(1308,15033966616),(1309,9408884439714182324393),(1310,103367511405016791560798230),(1311,3407960),(1312,14647012061241271173124),(1313,3121240),(1314,15385147558010628513860),(1315,13909408032113864384580),(1316,3088727),(1317,140200551514246),(1319,1062976521022021796),(1320,9408708775136103604384),(1321,56825896815999337094086801),(1322,995399983871516850),(1323,6899888523018964672646),(1324,140200283291802),(1325,123155503587413),(1326,7121294495048188510236),(1327,207266331443292),(1328,123158725328985),(1329,1148541614467588283),(1330,193132549993065123368197554182),(1331,123158724812885),(1332,139651399745625),(1334,64875145895956),(1335,801725406134829203),(1336,855787295844049043),(1337,7261949424761281316156492445171734),(1338,1657456068538499120),(1339,123159664853081),(1340,999917878962077849),(1341,7895936130260004798553),(1342,7707625157974313791026465851293702),(1343,117657945448533),(1344,67701543152012896275398660),(1345,12752142471),(1346,4612172457769041264672),(1347,4624944002790145084021426039685124),(1348,10920927381589718278152),(1349,855787295844155549),(1350,1022435876964696212),(1351,1603338098971090985),(1352,1657384041869320233),(1353,13134568225872583958569),(1354,517249969321077819992559511794381605715974),(1355,1441187619047579689),(1357,175926223028265),(1358,1387155418031472665),(1359,1387141124380139545),(1360,1603340847750127651),(1361,10920801280799883427865),(1362,115460667646115),(1363,252563344724350988826827685894),(1364,17114603710),(1365,89463204114834492072730649),(1366,1261056275853246471),(1367,89467521215897693260537864),(1368,3345258794723617902105299819091628498043928580),(1369,17113669695),(1370,1657464857853157424),(1371,13578244930325969379373),(1372,1603406269162233892),(1373,10330856773201741160468),(1374,24696946767),(1375,1387155418434150425),(1376,103367511432038939215175750),(1377,9408852906269715636422),(1378,1148541614467260566),(1379,212945635287622766310694371332),(1380,1531274456747122755),(1381,1148544363917926553),(1382,1441187618846269481),(1383,1441187618846138393),(1384,1531272257522393108),(1385,12544182333624451440660),(1386,70126147119328882098208916),(1387,732949363068038787095003938824),(1388,1333091880732483592),(1389,48382874034208),(1390,1139514621720789020),(1391,47152018017013026699575312),(1392,1139514621720625180),(1393,1261056276323049479),(1394,89462281723581013191499797),(1395,1008905833407086636),(1396,7859155248048000762009),(1397,1333091880732508165),(1398,1008905833206161436),(1399,1022438075987951764),(1400,17114710231),(1401,262466865186185469467260141572),(1402,105564659392553),(1403,396352504557969433),(1404,1008910232526880796),(1405,1441187618107891729),(1406,1441187617638129681),(1407,262469585527588075253608267780),(1409,64874743218196),(1410,8707894651364685750405),(1411,8782476496976976179004525519249414),(1412,8560320691625230835845),(1413,11544125607),(1414,76169337240737896247361660),(1415,1603340848153272388),(1416,8707894651363544965293),(1417,1333126515751460900),(1418,11363649242107861958661),(1419,3023169),(1420,7464194161232266050682603872583708),(1421,1139536614101516421),(1422,1139529467276443796),(1423,990910679572963476),(1424,140203706212542),(1425,1035953272715100322),(1426,16980385980),(1427,1013431976043192474),(1428,16980476117),(1429,9408852891974117277754),(1430,13171304057792448725017),(1431,140203169398975),(1432,17114644705),(1433,17114710203),(1434,16980082845),(1435,11990680904179520684036),(1436,13134568225872584024105),(1437,15237542090120171896902),(1438,990910679707459780),(1440,1603389776487817314),(1441,99135717634043377827258376),(1442,8154415749262129758261),(1443,25502392427),(1444,10920927384338698674214),(1445,1148536115231670330),(1446,262473816583466763872196771846),(1447,13135468948546837192740),(1448,419240837358325359305714266051415610802180),(1450,119997251088368065554096134),(1452,1603349094557589572),(1453,1603350193599184932),(1454,108203214751036999385817126),(1455,208915598770227),(1456,1013428677709832349),(1457,8302007727800892956829),(1458,990910679573217349),(1459,8412553061708635938874),(1460,1387137825644011555),(1461,35667296639277774779293737),(1462,3080295),(1463,121510330073116),(1464,14021128846213328445508),(1465,202317387407369),(1466,13134568224770857803817),(1467,13135468944696331903012),(1468,982954919004746136508650536964),(1469,1387137825643929619),(1470,8053089726611606117099180201844742),(1471,229256563884124),(1472,3448950),(1474,202326045212752),(1475,98968060067892),(1476,127008962560169),(1477,15975276702193544249364),(1478,3505232680066530541574),(1479,13134536697924534312965),(1480,8449581680390569533588),(1481,941344691298836612),(1482,1035923583283822759),(1483,628940037776913479627451900052),(1484,1783483732930953282),(1486,999920077649698973),(1487,8117414171977022865548),(1488,140203705983071),(1490,119988322805682997972582406),(1491,11419197076557505627543567713514617830344218427396),(1492,56826413396900891879309452),(1494,8449568151997353664669),(1495,8449599694786998206597),(1496,9408708775686597656746),(1498,328789163828871193),(1500,983017480915911201266231123974),(1501,1878069770264682516),(1503,66497856829281777306730628),(1504,208915598860396),(1505,7859128224800969089181),(1506,123156577132593),(1507,810740296265924657),(1508,207262304419881),(1509,207998410152006948694886785030),(1510,1878069771338817572),(1511,1765455589251022864),(1513,84628054283725385901482004),(1514,139103523274924),(1515,16980074653),(1516,68727664902247),(1517,196266785415204),(1518,90673421260580225223573545),(1519,4353823450300384780313),(1521,10920936388789107236872),(1522,1387137825308483604),(1523,6936696433977169444957),(1524,8449568168490229342342),(1525,208915598884909),(1526,208915598516253),(1527,17613853160286055349209494340472193028),(1528,208915598639181),(1529,846786653983331405525146026057),(1530,39556538327808695674283825198311376573608136949766),(1531,12064467880474358890500),(1532,94902964501753398487703578),(1533,1657385139233234953),(1534,1139540462862295213),(1536,1040457422299873449),(1537,9335119972063175688236),(1538,8449599696438547783828),(1540,1603346895064113193),(1541,116561655931021),(1542,140200283259030),(1543,99135348699158055144202310),(1544,1031445275377049801),(1545,1008916273667153945),(1546,990910679573217413),(1547,139102516633757),(1548,7221082577807133477003678033133604),(1549,16980353052),(1550,1148521271623303325),(1551,17114521790),(1552,1148556456196276310),(1555,229256563974252),(1556,309517956961058191946285596700),(1557,114852565098893538247589916),(1558,84628054283725385901481992),(1559,1008909132882002052),(1560,139102516519069),(1561,17114603583),(1563,1148536666665427142),(1564,139103590260893),(1565,8449563617055335612444),(1567,16979959965),(1568,139654957080604),(1569,1139532215987372060),(1570,208915598860389),(1572,105564391800885),(1576,1139536614571483293),(1579,15168323771),(1581,6641530511650326749316),(1584,16980123805)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1adc54d88fd0555 0x1c6406c8895119e 0x2b6c2ef89bd0e36 0x127c251884f106e) (w 0x1e0c3ad882912c2 0x174412d85b9102e 0x24e016847b0ba6 0xf4c0d483ab131d)) (q (w 0x162c35886610a6a 0x1d7c3ec883911fa 0x5fc42880d91056 0x174412d8adb1536) (w 0x1adc44a89bd0ba6 0xbcc0f388bd0e32 0x16e42ef871b119e 0x11ec1ce84950936))) (q (q (w 0x40e2868093005a 0x218c24a849b0de5 0xb4081825b0f0a 0x2a5417941038126) (w 0x1c4406588cf1152 0x219c2ef89bd0e36 0x2144422882b0ebe 0x11ec2dc839d092a)) (q (w 0x20640818093005a 0x4565e485de8207 0x12643bc897906d6 0xb423d80930206) (w 0xc54016c13904b6 0x177a049c25b0f0a 0xc543c1410394be 0x174c12d837f12f2)))) (q (q (q (w 0xb601680930272 0xb4049c3170f7d 0x139c4d14259873a 0xc1627586068557) (w 0x14e1f6898f00a5 0x1ef4197c1191589 0x4e42e9825b0ee2 0x1e0a016c259005a)) (q (w 0xb42e9825b062e 0x181c1818596873b 0xe7409c850d09c2 0x6645f343d384b2) (w 0x11343b78363027a 0x25fc3b983270736 0x6dc44a88930186 0x1c6c38889bd0402))) (q (q (w 0x1ddc2ef89230e1e 0xdac1c48489075e 0x16e40b589790f02 0xbc42db85b50b66) (w 0x4e42708a2b0efa 0xb411c8259073a 0x1a1409f416b84b6 0xb1c2c9876f0c16)) (q (w 0x118c4fb88e3099e 0x7c41d583ad07c6 0xbcc5c7851d0186 0x233c378878105ea) (w 0x1c9c23d8489036e 0x311450387210e5a 0x1e1c0b5878b0aee 0x16d42d985b907a6))))) (q (q (q (q (w 0x1df4398877b0efe 0xe7409c84e11456 0x1de4016823904b2 0xe7427089a104b6) (w 0xb418b813904b2 0x1e245658864805b 0x1744016885d13ba 0xe14185402d84b6)) (q (w 0x228c2ef4139847e 0x5ae5dc82f2827f 0xdc01d8a3d0eb5 0x96e20e8aa684b3) (w 0x26fa1c2c34d1211 0x5aa1cec2db0192 0x69430c43d3974a 0x15c4034449833a))) (q (q (w 0x122e15c839e889b 0xc2c19982a50481 0xc2c0ef83328483 0x52c529808a83bf) (w 0xf402f449b801a 0xdc01d846c80bf 0x13ae1e6879a89c7 0x2992120c1df0481)) (q (w 0xa945ca454b812a 0x88c1088758854b 0x183e04f83988aa7 0x249c329ca490bb5) (w 0x19e606f87588cc3 0x1a361fa866d0455 0x1d6233cc0e90cf1 0x1502358c20b042e)))) (q (q (q (w 0x2bc23546f383a2 0xb9c1204709886a 0x1c8616086188483 0x14123c4c4c70f3d) (w 0x22bc3fc48378826 0xf4c16d8b7a90bb 0x7cc4a28a9687a7 0x16fc2dd889c9147)) (q (w 0x18ee31d8716913b 0xafc0c648ad87da 0x25cc5f287de9183 0x502471c8af101a) (w 0xb842e748fd8b16 0x248e54b8af8921f 0xf42492c09d14c9 0xa41e4492797ee))) (q (q (w 0x25162dd81628053 0x22ca4aecaeb00a9 0xd8c3e448b3869e 0xbbc453497f86c2) (w 0x17602e8030914f 0x14924c5c2ed0b9d 0x5aa4c7c3ab123a 0x5ae31a861916fa)) (q (w 0x14ca4aac9551679 0x10e458e499d8ab2 0x268e0ce816a933f 0x233c1cf83d30e41) (w 0x2fa422f4721912a 0x14924eec3bd1356 0x1dea4fbc411082e 0xe9c1d1882713b2)))))) (q (q (q (q (q (w 0x27fe52082f293b3 0xbd2507c6ad076d 0x1b32514c87f15e6 0x46c2394a2b8c5a) (w 0xc3c3e24a4d887e 0x52c0c48a6e94a7 0x297e0d386348313 0x1eb410e820f0dd1)) (q (w 0x82c10b86e48dd3 0x113a105c6e90426 0xcea109c43108fe 0x11f45f9444f816e) (w 0x126453c447d8862 0x243c25883388dd3 0x29ae0ee8012921f 0x412537c09d0351))) (q (q (w 0x22a44614105857e 0x22a45a38a28952b 0x194632881309453 0x2a660ba806f054d) (w 0x92a553c0231481 0xea428e4ac580a2 0x2b6456b4acb8746 0x7660cf81d895af)) (q (w 0x68c06786511185 0x230e10e8a128ca3 0x10a2268c4d112d9 0x268a579c0551456) (w 0xe641cd82c7056e 0x16524d1c895119e 0x16565208b5103b2 0x152a52fc19f14bd)))) (q (q (q (w 0xb84198454b806a 0x1ea4580c34715f3 0x2cfe24685da963b 0x16525a9c1a70319) (w 0x8c228459585b2 0x26fc4da85c50b2a 0x224c38d88cf112a 0x35424685db0e22)) (q (w 0x22960d188a48b2b 0x22a5abc1a5073d 0x10a208ec03f023a 0x103e2d485af081e) (w 0xe439c82c30495 0xb6c17a4b7b806a 0x251a5c1c0cb16fb 0xb8c5e149478a1a))) (q (q (w 0x4e61738138971f 0x2d725cac02d0bb1 0xec12d4b5d8baa 0x96e2ea847c8077) (w 0x24f223ec50d1339 0xb44f4493d8ba2 0x31e12180c6933b 0x126a4f4c973172d)) (q (w 0xba40ef449b8696 0xe76016839c83bf 0x2862492c41b1249 0x174c5ef4a19805a) (w 0x243e170890e972f 0x2722452c02d1149 0x17445b549c98aee 0x243e1a4890e96d7))))) (q (q (q (q (w 0x1fcc3f381190df9 0xd343c84b9b8fda 0x15644a34ba3869e 0x2eae49285b0928f) (w 0x2b825d9c1e30a25 0x18441cf4bb790e6 0x1e2a308c1a30c3a 0x1c025dcc85f0232)) (q (w 0x13240c447018ce6 0x39407a87248313 0x2f0e0178012977b 0x4a5e8c2c116ad) (w 0x23a25efcc1501ca 0xae433b48e9982a 0x39407a87588cef 0x2f9e07a817a97c3))) (q (q (w 0x9a25efcbdf08b9 0x2d545f4cba5018a 0x248e491830097ef 0x2ffe07c80e70eb1) (w 0x19da603c3470c79 0x2abc099467783ee 0x1b02557c6270cf6 0xb7c5d64c23882e)) (q (w 0x301e1708c06975b 0x2c92612c1fb1335 0xd143c84c358692 0xd2c3e44c3d868e) (w 0x23a2623cc3d0f26 0x2b52625c5c90a22 0x29c0318027004a 0x961de83fb07ee)))) (q (q (q (w 0x1c3a013c1a31435 0xc3c3d840639676 0x7ec28185209437 0x11442e289bc8a43) (w 0xebc44385d89677 0x6641cf48878912 0x340038724989b 0x314e06c82fa989f)) (q (w 0x1fce3f983d50fd9 0x185452081ef05e5 0x36c0ff82fa98ab 0x5e262ecc5518b3) (w 0x8bc0f24a999532 0x317e198878e845f 0x632553caa71369 0x12dc5f84c63858e))) (q (q (w 0x12dc1d98a4497e3 0x30f41708c5e98cb 0xdac246830f15b6 0x1784209861698bf) (w 0x17bc2f98a451592 0x29f2522c8a91126 0x25c1be4c6797e2 0x29143258ae3026e)) (q (w 0x12e406783710d2e 0x19442de88ca8c97 0xe7c522869e8ca3 0x12e41b8864b0d2e) (w 0x192e24686510306 0x63434f85b31529 0x12343258295073e 0x1982325cc5f0642))))))) (q (q (q (q (q (q (w 0xafc32546518ba6 0x16cc4548bea8cc3 0x19841cf818d0d3e 0x173a325c48d0c96) (w 0x16242f946618962 0x232e14f85a88d2f 0x1b2522c4af0c0d 0x76138826f003a)) (q (w 0x1a5a036c3310f55 0x1d6c47c4697896e 0xdac1984a959052 0x18c400e4c5f85c2) (w 0x25e43d04c698d8a 0x68c62f8c6b8b42 0xc0262fc36b0c96 0x1b2636c0f30446))) (q (q (w 0x68c170836b18be 0x1a5c6344c5f8c96 0xa6434188a90aea 0x15fc4d8871b0e22) (w 0xd1c3cc87350f4e 0x67c0d1832118be 0x317e3258397034e 0x1b14318857f0039)) (q (w 0x9ac0ef8264803b 0x484232818f0666 0x720efc2e1066a 0xa640ef83470f32) (w 0x15d434b89b1051e 0x1b5c34188a904b2 0x176c387871b0e22 0xdac62f84650ba6)))) (q (q (q (w 0x69c0cf81a30642 0x76246864b072e 0x31ac1708c3d0661 0x152462b41df8346) (w 0x48c0938aae8c63 0xa943188604824f 0x63c2588c0d061e 0xcd409081df08ca)) (q (w 0x68c00e8c3d0666 0x1b4170836b0c96 0x192c0d1801d187a 0xcd200ec2e106d6) (w 0x12b42e7406d948a 0x174c3298ac083bf 0x239c5e085da8c63 0x16cc36c464b9152))) (q (q (w 0x1e7406784b91312 0x210c21884811602 0x213420f841d12f2 0x761b5801d108a) (w 0x2fc447c8a7d15f5 0x1c4444a88a9168e 0x2b6c50d46d98e36 0x1d144d881a7091a)) (q (w 0x2caa4c4c01d0ffe 0xdac0c181870ca2 0x1ec250dc48d003a 0x1b24214830f158a) (w 0x2d1c5f885af0d56 0x1c5c33d88a90c7e 0x12342ef871b0e22 0xa6c14a87fb0ffe))))) (q (q (q (q (w 0x286c4c48077053e 0x262600e8805003a 0x286e20e8ac11085 0x2abe1878adb0f79) (w 0x1ee44e84afb8ba6 0xd74180830f0186 0x2b7c4e689d1843e 0xafc503856d03da)) (q (w 0x17b425b82c715b6 0x224c45489330bde 0x176c38d87110c4e 0xb7c246897915f6) (w 0x2bee24686d30bc6 0x2742580c48d0bbd 0x15fc56f89cd018e 0x2d1c5f881ed096a))) (q (q (w 0x224c45485ef0bda 0x2c0438d87110c4e 0x6640d181a7140e 0x1234221812115f6) (w 0x177a4e6c5e305be 0x2114415875f0db2 0x26241b6836f139a 0x2626246801d06d6)) (q (w 0x20c4426876b0db1 0x20341b6836f0bbe 0x7600e848d1312 0x1f042e98585135d) (w 0x1b624c4c7bd0f5a 0x19ec5bd87b90f6a 0x210c54a46d98e36 0x2cec0118a28935f)))) (q (q (q (w 0x1c444678893136a 0x289c2ed84b70e36 0x60c0c38650939b 0x27460bf8bd2830f) (w 0x119412c854d1559 0x107c50d454d8902 0x2a5661987ee9453 0x12344e64afb803a)) (q (w 0x211406a802d139b 0x30cc57d875f1056 0x21343b589cc95f7 0x1fdc06a802d1062) (w 0x7657d801d139b 0x2c7257dcc3510bd 0xc3c3e28adb0346 0xdac4bc8afa9603))) (q (q (w 0xdac60f4afb803a 0x1efa57dcafb10b2 0x2d2c4014b1d95b6 0x1fba57dc36b15f6) (w 0xdac57d87ed12f2 0x741b58c2095f7 0x2d2e0fb82469657 0x25e45e9c30f1639)) (q (w 0x132c0894c2186d6 0x30840cc85a1061e 0xc8400e84430242 0x25e43f7836b12f2) (w 0x44e5958afb06d6 0x2bee1b0896b10b1 0x2bec3d081a3155d 0x123459581130fda)))))) (q (q (q (q (q (w 0xb0c1698ada8227 0x41c1858a53044e 0x2c0440542d385be 0x2bee0d38c62955f) (w 0x2abc580c36d1719 0x74425876706d6 0x19ec169865115f6 0x174c397871b030e)) (q (w 0x120400e836b0fea 0x132c4b242d38226 0x24461af8910955f 0x2be2595c2a90b3d) (w 0x2f140934af986c2 0xdac18787bf163a 0x174c2ed871b05be 0x2c044024b8d8902))) (q (q (w 0x2e343288af9083e 0x1c3c36b825915f6 0xd844b585db030e 0xdac2e9848108ca) (w 0x2aa42d08bd2830f 0x2a54240836b030e 0x173a089c11305a6 0x4120c3c57b1572)) (q (w 0x250c48342d38e0a 0xb5c14a862713a2 0x2a9c25f44658e36 0x219a25fcb3b15a6) (w 0x19461b5801d1552 0x26f404f8465073d 0x119606a802d0bb6 0x25e4422875f0226)))) (q (q (q (w 0x2aa442c490786d6 0x232a483c90706d6 0x20144d8834f1302 0x1b3c16b863f096a) (w 0x21142ed89bd0e2e 0x35401685a10ebe 0xe5c0d3819f0226 0x2aa4328848d120e)) (q (w 0x107c318465186d6 0x15342408465083a 0x2672483c02d01aa 0x2a5610089438a2e) (w 0x241e32889070225 0x233c44989d9097d 0x176c38d87110d9e 0x153448381a3137a))) (q (q (w 0x48432884310902 0x354016801d0886 0x2b6c3e341138226 0x1eac0d1848d061e) (w 0x44c00e887112ce 0x203225fc11310d2 0x15363d584d10e26 0x123406a801d10e2)) (q (w 0x119200ec11310d2 0x21343b5801d0346 0x44c24684bf0fee 0x44e1b085fc803b) (w 0xe6434f864b0d41 0x319a232c2bf0afe 0x22a41cd8399033e 0x12fe38d8711112a))))) (q (q (q (q (w 0x1cea325c43d164d 0x4fc1cc4651861e 0xc3c08a87bc8e27 0xf140798030920f) (w 0x4c05180a70416 0x264427c814d0a1a 0x13143258597143a 0x292c43e859f087a)) (q (w 0x1384301838f05be 0x25e408a84650ca2 0x123400e8443120e 0x1e7425f87a6814f) (w 0x7405387990e6a 0x45418787be814f 0x29e246801d014e 0xe6415b830f0db1))) (q (q (w 0x1c6c44a839b033e 0x7424685d30bb6 0x29c00e848d022a 0x7408a8a52814f) (w 0x22aa053c0a7091a 0xf162f18a970afe 0x12fa232c18509b1 0x1f9424685df003a)) (q (w 0x81a25fc7e90e82 0x146c51186670586 0x27642f682bf0046 0x22a44da8aad1676) (w 0x1c4446786271126 0x16fc16c82db0e36 0x123413e860f167e 0x48425f802d01aa)))) (q (q (q (w 0x12fe053801d0886 0xadc1cd819f0b29 0x74246860f013e 0xb4417884b0ece) (w 0x29c25f87f501aa 0x745db8b24813f 0x259c3d3871b112a 0x2abc04f40a7813e)) (q (w 0x1c4a053c0a70f46 0x25ac4bf82bf091a 0x29c3c9809f003a 0x2cfa053c0a70fde) (w 0x183a25fc87f0e22 0x743e5848d057e 0x12fc55f459581aa 0x13441b185950c97))) (q (q (w 0x29c016809f12d6 0x17e45d1879489a3 0x183c25a82d7057e 0x12343d386cf137a) (w 0x27c26880d5003a 0x192c40244d1814e 0x29c04f864f005a 0x27e26887a309a2)) (q (w 0x1fd2053c59315e1 0xe6a268c7c5061e 0x68c00e848d027e 0xc3c3f7409f813e) (w 0x16562bb8a84827f 0xe62307c5bf13dd 0x167a325c5a9162e 0xc3c4e6459f8a72)))))))) (q (q (q (q (q (q (q (w 0x4543e346cf813e 0x27c00e848d0d9e 0x123400e81148d9f 0x1b6604f830f0f8e) (w 0x123400e88a50a99 0x21a406a86cf10e2 0x7604f86d90fee 0x27e0bc80a102e9)) (q (w 0x8d611a838f0615 0x5c20a4c4e90291 0x80c5bc4171829e 0x15362488ac289d3) (w 0x3152367c4b51821 0x1b6652082f5018a 0x13745548b89165d 0x8045ed89e48f3b))) (q (q (w 0x22ae2c8853690fb 0x22c649888b1115d 0x1c8a483c1d30c29 0x15dc429496789ce) (w 0x113e177844e92d7 0x2e7a0c4c2ef0311 0x6224bcc0710992 0xdb44ab41898696)) (q (w 0x25fe1a68a3292af 0x26ea4e6c389183d 0x181c501857f06d6 0x178c3ea839509c2) (w 0x7442a89cd1002 0x1b024ddc01d10a2 0x24c454f85ed0b12 0x15d438d88cf0bc6)))) (q (q (q (w 0x17ca4f2c7111152 0x15fc2d68b97070e 0xe2430285931406 0x21041ca89e51002) (w 0x15d438b863f104e 0x121c2ed87111152 0x1fac00e87d50ba6 0x21544dd884f061e)) (q (w 0x15fc2f94387803a 0xac615883988b5b 0x16f426cc4d908d1 0x26ec22985ec9377) (w 0xdf61be81c10dc6 0x114e38d889513c1 0xe9e1d283a708d5 0xdf420e841f08d9))) (q (q (w 0x1b640ff8b5486fb 0x114e22985d88db3 0x2d8a4ddc0b1117d 0x30b24f0c4370922) (w 0x174c4f949e582fe 0x1c6c5fa871093e7 0x28762f185d90e1e 0x173a553c311094d)) (q (w 0x2c8a294c3c90a52 0x25842ee4aa985be 0x7dc291891d0e22 0x2b6c3e645238afe) (w 0x2afe4f6881a9573 0x2afc2918adb103d 0x13fc3df85239572 0x118423d83ab0b9e))))) (q (q (q (q (w 0xd841ae816d08ba 0xc3c0cc80f7061a 0x534009416d85be 0x5240e68081013e) (w 0xc342648461005e 0x5b431e831101ee 0x88c35c416d85be 0x12ca0e6c9ab0422)) (q (w 0x294a35cc4390992 0x178c5b34ab983ee 0x221455fc5ef0be6 0x2afc43348858bae) (w 0x23e255fc7111152 0x41c23583a7083a 0x5fc113829b0616 0x27dc123803506d6))) (q (q (w 0x7dc1268399012a 0x1f6443182b90916 0x178c4c443a790b2 0x1f6a561c7b10f8a) (w 0xe9c43385190aea 0x225433d891d1152 0x1c6c3888abf0dae 0x258456185db0e1e)) (q (w 0x29dc18782df1032 0x5343ac43a78622 0x2e3c1ae816d02ea 0x201a4b0c4c901ee) (w 0x2b3414d87cb1696 0x248c1cb817f0076 0x12cc26b846d0a46 0x1cc29c8107011a)))) (q (q (q (w 0x5340b98aa91206 0x225433d88590eb2 0x176c387871b0dae 0x8940b688191586) (w 0x29dc18782df02ae 0x17042db83dd0756 0x129c1df8961074e 0x132407b846108ba)) (q (w 0xee18683110872 0x176c38d88951245 0xc2c40c836b1586 0x2a9408f85cf03c2) (w 0xb7c0ab803b0022 0xe9c2db8a77061e 0x117425383bf12c2 0x10e426480f708c2))) (q (q (w 0x89201dc30d0622 0x52401d8c07154a 0x117425383bf12c2 0xb7c07b843908c2) (w 0xee188830f0992 0x29c4541802f14d5 0xd1c1c48c0718ae 0x132407b846105be)) (q (w 0x1f640fb886280e7 0x177c38d867b048e 0xae438941498f7e 0xf220b6c7d90f7e) (w 0x3dc230845d0926 0x78601d84370992 0x89c185846f0c0d 0x5b41b582b90292)))))) (q (q (q (q (q (w 0x270a0a4c47b1032 0x1edc2f185850c82 0x1f043d887710f8a 0xbc3a387d90292) (w 0xc3c18682df03c2 0x118422e84930622 0x10dc03984c901ee 0x263c388402f8076)) (q (w 0x17fc24385dd1412 0x178c0fb88170ba6 0x206c3d987790b0a 0x2d8201dc81f0ff2) (w 0x174c1be4073893a 0x20b442d81a7024e 0xdbc2c287870ec6 0x2b341cc85ed06d6))) (q (q (w 0x1c4436b88951152 0x177c369870f0e36 0x1cc46989890572 0xc4418782df0bc6) (w 0x2514444412793c2 0x16142e984870bbe 0x1ddc40187b103ee 0xc441878127100e)) (q (w 0x15ec292412793c2 0x2a8c41e8a090756 0x1c6c388867b123a 0xae42e984870bba) (w 0x1f143c5885f1572 0x3dc01d812710d6 0xbc4f08311061e 0x160c360403b861a)))) (q (q (q (w 0x178c44288890ae2 0x1f6c3e585d3090e 0x1dcc3ee87cf0fa6 0x55c221803b0fae) (w 0xee01789e10622 0x3dc21c852908c1 0x87403984c905be 0xbc16f803b0e8e)) (q (w 0xbc1a38c1c805f 0x844009402f85be 0x301c5388c6d1506 0xee16f83470712) (w 0x12cc08d84dd154d 0xf0c009814d1206 0x10e4230845d077a 0x1ce26482df01ee))) (q (q (w 0x1b94480836b0789 0x1da43288a830e96 0xb7c039800d000e 0xc340178bad0076) (w 0xec28788d68077 0x2592017c2df005e 0x1ce017803b8992 0x2672093c5851371)) (q (w 0x3940c44149891e 0x62615d8b4a82db 0x17620f0cbc10bb1 0xdf637888e71812) (w 0x22221d3c6a50bb1 0xe9a1e2c02d113a 0x15dc1e243a7805a 0x129e24385dc88df))))) (q (q (q (q (w 0x9ba291c48f0bb9 0x14a62bd837d0cfe 0x16de3e68af51555 0xa9652c82a51819) (w 0xdd22ffcaef0a69 0xdd61a581bb04be 0x29f2320c2d71175 0x19fe1cc839b033a)) (q (w 0x16a42d885991249 0x1d1e0bf854a8e27 0x10dc21d83bf14f5 0xefe23d845d08c6) (w 0x10dc2e782e311d1 0x30c2e18c189007 0x1dca442c2fb05e6 0x2cac302489d92e6))) (q (q (w 0x22a434449018666 0x1ab436546899126 0x17842b885ea9207 0xd1e1a387969247) (w 0x25224a2c0b70669 0xf0c231494985c6 0x7cc123496181ea 0x166411485429313)) (q (w 0x1fe41a787968453 0xbcc17d82d7019a 0x263e00f8b508b33 0x161c13984150a49) (w 0x161e0168a6c882b 0x5524f0c7f7101a 0x1c8c45080fb0362 0x30c44f084dd0ae6)))) (q (q (q (w 0x17e42c7835f069a 0x21d460a80c3111e 0x3ee266849d0872 0x207440d848716d5) (w 0x6c640b87b30ef2 0xafc2ef8a1f0b61 0x207644d8b388ae7 0x226e01685d30fd9)) (q (w 0x3ee24e80fb133d 0x2fb447c8a7d16ad 0x295c54c49e1968e 0x2c0a50fc14f02f2) (w 0x1a5c35f4a57805a 0x14344ed46978aea 0x146461185ec93b7 0x1c4445485e31262))) (q (q (w 0x233c16b8a9d14d7 0x16fc4444a6d8e36 0x18c2541c57f05e6 0x2e0c448463188fe) (w 0x2a960628b7c9533 0xb45a38c291111 0x2a0a553c9310bc6 0x2822541c02d03e6)) (q (w 0x159445f4a09877a 0x119c08589269553 0x15f450e410b88d2 0xb5c01685e31112) (w 0x24740fb8126924f 0xa6c2a54a1d9152 0xe64123824d02fe 0x17ca555c67b112a))))))) (q (q (q (q (q (q (w 0x22a42bf8b471632 0x176438b863f0e22 0xef426989fc9573 0x2a642228aa8957f) (w 0x17bc20b870f005a 0x22bc16b87111152 0x5da222c71b119e 0x177a554c34b06ea)) (q (w 0x1c45f34ac38e1e 0x28fe50e8a3e95df 0x2192578c3c908c1 0x2dc2432c86f1662) (w 0xb845d8486f8b0a 0xb7615d82dc95f3 0x267a548c57f1521 0xb5c1954b0181e2))) (q (q (w 0x10dc24a845c9607 0x97c0b28288962f 0x5220b2c1bb06ea 0x5d2144c2d70402) (w 0x256418243758992 0x2c661a185f8860b 0x36c59d802305f5 0x2c6c0a78bbe9647)) (q (w 0x289610a8a24964b 0xcca593cb411359 0x1c2a597c37305ce 0x1c2e45d82010af6) (w 0x30aa45dc0c3133d 0x80c4484b399152 0x2a9417a82fb05b2 0x15c606685710b06)))) (q (q (q (w 0x2faa2c1c3d30d7d 0x24743854b418bc6 0x2d2e38d8711119e 0x12be17684af0669) (w 0x2d1c5f6887f0b05 0x12e423f8a188b07 0x2d1c5f686be96af 0x5fc14f892496c3)) (q (w 0xe7a492c5a90b62 0x176438d88951556 0x26740f8844496c7 0x12242ec888901b6) (w 0x178c16b802d110e 0x2d9e2bb8888910f 0x1112380c7010b35 0x178c4cd85ed03d6))) (q (q (w 0x1c44454871b119e 0x233c0fc82f296e3 0x2de65ca871b16e2 0x22065ca88811505) (w 0x1db2541c5e31111 0x10401f8a2d181a 0x1db604480870102 0x74482854d0eb1)) (q (w 0x313c186871f0726 0x3416f83110616 0x1040078007007e 0x22404380810086) (w 0x1d62516c76d0642 0xfc00688ed0922 0x2df6021800f000e 0x28b43a182d704f9))))) (q (q (q (q (w 0x1c5be870d0eda 0x1cca516c00f001a 0x1ba2516ca2d062a 0x1bac3b086e989c2) (w 0x28b438f801d0e66 0x1c0068b7d0e1a 0x1cea516c043001e 0x36c5b88b7d862e)) (q (w 0xcc23f89bd0bb6 0xb5c016874f0eaa 0x1c843834b718eda 0x6640dc817d159a) (w 0x1c6c09d81b7112a 0x26f42ed80c30e1e 0x3c003803f001a 0xf43a787550066))) (q (q (w 0x301201ec2d7005a 0x30c3b28b8d896a 0x22a44578c250bde 0x2e5438d8711119e) (w 0x178c01e84830ea2 0x2dc44828b7d093e 0x1d743b683110e86 0x2240438769145a)) (q (w 0x1c00687590102 0xcc583403d801e 0x14f2583c74f0eaa 0xf3436085070ac6) (w 0x2e2450488650ea2 0x1d540198a6d0eca 0x21c48280430e9e 0x1bdc2e980810112)))) (q (q (q (w 0x2a7c38384170e1e 0x3c38d88cf0eda 0x3443ac8007001a 0x26f4552873b0186) (w 0x233c00e82d7160e 0x22a42f785ed0e36 0x1c53d85db0e22 0x174c0078c4f001a)) (q (w 0xce3b685e30eba 0xe4c01789e30e0d 0x1d0c16f830b06d6 0x176c38d88950066) (w 0x7448285d314f6 0x341ca803d189e 0x1040078007007e 0xc8404480870102))) (q (q (w 0x28b43ae87690eda 0x3544548aa6805f 0x176c4de8711019a 0x3418a8c4f14f6) (w 0x1d3c3aa800f000e 0x28b43b682d7005a 0xbc3a5830d0e86 0x30e4372402f8ed2)) (q (w 0x233c61289c50eca 0x1d92019c7070e36 0x266c39f82010f3a 0x1c6c38388cf1862) (w 0xb5c4de85db019a 0x194418b8743189e 0x1d44241876d0e76 0x15343ae85d301f6)))))) (q (q (q (q (q (w 0x1c00686eb0086 0x278a01ec02f001e 0xec185870706d6 0xfc627831f05be) (w 0x1c6c44a82430082 0x120c38f803d0bbe 0x1d7401780fb0ea2 0x3437587610a9a)) (q (w 0x106021800f000e 0x22f43b2858b0dc9 0xc443a182d7184a 0x177c38d88cf0082) (w 0x1d443ae8483007a 0x10c07d854d111e 0x1bac01787610eda 0xf60078007001a))) (q (q (w 0x26f42ed80d90065 0xb40078007001a 0x1ba43ae403385ae 0x1d0c39d803308fe) (w 0x743998311062e 0x10c3b0803d0e1a 0x34375871f0eda 0xce017800f000e)) (q (w 0x3c18a827d189d 0x11ec4768a7a807b 0x3409080cd137a 0x10c0078007007e) (w 0xcc630802e807f 0xfc01e870c805f 0xc54627802f0e0e 0xcc186874305ae)))) (q (q (q (w 0x1db40078007001a 0x360618a56800f 0x246a007c0d11629 0x1582017c2e1067a) (w 0x14e41ec40338a72 0xfe29c855e807b 0x2192020c53907b5 0x14e428940438a1a)) (q (w 0x21e2a488648103 0x2192044c55110c9 0x1554432427d8a9e 0xf662ab88648727) (w 0x21921edc55b10c9 0x8e443245078ab2 0x143628888648473 0x2192288c54710c9))) (q (q (w 0x151443245138b3a 0xf561ea88648a8b 0x219211ec23d10c9 0x8dc43242338466) (w 0x8fe11f8864846f 0x21922a3c9c110c9 0x14c443245499356 0x153651d88648a63)) (q (w 0x21922a7ca4f10c9 0x11d443240d381a6 0x1d603a886488eb 0x21922a8c97510c9) (w 0x300443245558dfa 0x156647288648aaf 0x2192277c4ef10c9 0x14e412041398272))))) (q (q (q (q (w 0x11f623e88648483 0x21922adc9dd10c9 0x2e24432455f928e 0x167662588648ac3) (w 0x24020e6c1cd10c9 0x14e40d846518a72 0xa9629c82a48363 0x2caa374c9db10c9)) (q (w 0x14e45d946fd8a72 0x14e629c8b308e67 0x1cee2df85c513f1 0x2e9a009c0070025) (w 0x17cc179800f03e2 0x14645528951130a 0x1cfe2498470801f 0xac23a1c037158d))) (q (q (w 0x26f4567898f06da 0x233c17981ef112a 0xb5c01685db0e36 0xb5c0f981488563) (w 0xac415e8b528293 0x120c2ee42b1805a 0xcde5228336857b 0xdda045c0070115)) (q (w 0x1c4c14377800e 0xa9e00382a68e97 0x25623a7c0071171 0x1c4bd4751800e) (w 0x1d760038a4a8eab 0x2802080c0070201 0x1c4a94761800e 0x1da600389f08ecb)))) (q (q (q (w 0x1a420a9c00702a5 0x1c46e4691800e 0x6ee00381ba8edb 0x6ba3cec00711bd) (w 0x1c17b41af800e 0x156e003855a85ef 0x1672432c00711d1 0x1c5ef459d800e)) (q (w 0xb3600382cc9173 0x200a46ec0071785 0x1c50f4803800e 0x238600388e091bf) (w 0x592472c0071551 0x1c1824165800e 0xc16100893c800f 0x8be1768263045d))) (q (q (w 0x98e36b86f714e5 0x2c5a474c8cf0c81 0xf4c224490181e2 0x2aaa390c8cf0e42) (w 0x241644a839f03e6 0x30ba48dca6f0b61 0xaec4c442ed85da 0x1b26364840e928f)) (q (w 0x7cc43189170fb1 0xddc19a495183f6 0x1efc4a8886686ef 0xb459f86a50626) (w 0x254651c885101aa 0x1f6447e85871009 0xe9c0fd81f310c6 0x253c45e495390ce))))))))) (q (q (q (q (q (q (q (q (w 0x25660168c390fb2 0x2564431894f1849 0x3643d1802d05ae 0x2f5c402495990a2) (w 0x254c06c87a312b2 0x17d24a9c86710a2 0xc5c3c249598996 0x1efc428801d12eb)) (q (w 0x25464a8881912a6 0x254e2c982bf0b51 0x21a44bf8b330fb2 0x1c5c31f8587100a) (w 0x2c9a4bdc02d0bb2 0x1f642c588630a02 0x25ec0618869156e 0x1c4448e871b112a))) (q (q (w 0xb42ec87170c7e 0xa64136497b8ad2 0x6940ae83f50c6a 0xb6c32787a301ae) (w 0xbec179880505b2 0x1d7c41588451336 0x5760bf8683119e 0x25d2327c0c91501)) (q (w 0x2d44532497f8346 0x260e3af882b108a 0x20e442c88791685 0x2743c28abf12e2) (w 0xdb44c181a7012a 0x1e8c46d834f100a 0x5740ff81ef12fe 0x21cc431839f02fe)))) (q (q (q (w 0x233c44a870b057e 0x1adc388891d0e36 0x57601685d90e32 0xe6a43cc36d150d) (w 0x2a024b8c36f033a 0xe6c15b815917f2 0x253438781b70732 0x1c6c44a8971003e)) (q (w 0x7440eb853e92ff 0x181454081d78b26 0x3244bf836b06da 0x22bc4cd8869003e) (w 0x1c3c37b880505ae 0x1c6c44a894d119e 0x21a24bfc02d0bb2 0x25fc0a087d902ba))) (q (q (w 0x25fe26985f482bb 0x201415f81410fb1 0x5740ce8971073e 0x22544bd897f0f46) (w 0x50601685d90e36 0x225431f8ab710d1 0x1f642ec871b0e2e 0xb45948569127e)) (q (w 0xbb40a9833482bb 0x233c48e888492f7 0x2a5438d871108f6 0xb42ec857b0402) (w 0x25c443c82f2910b 0x268c06480d7129a 0x1c6c2c38895119e 0x20ac42288630bb2))))) (q (q (q (q (w 0x35e16b802d0ebe 0xdb40ff81ef0c9d 0x21cc4b882f3115e 0xb5c44a88cf129a) (w 0x193c38d85d88c9f 0x201406b855f0fb2 0x35e0a0802d02ba 0x15643ec856912a5)) (q (w 0x1f620aec55f0dd2 0x57443188851862 0xb5c17981e70472 0x18fc38d88cf100a) (w 0x1e8c26985d90e2e 0x305c016814101ae 0x254443380d70f46 0xdb4149839881af))) (q (q (w 0x2254467897102d6 0x1764387871b0dee 0x2a020a0c501005a 0xb6416d8095002e) (w 0xbec126829b02fe 0x21cc24588bd128e 0x24fc402415d83e6 0x2b34390429385ae)) (q (w 0x2ff462888050f46 0x1d7c4158845098e 0x7ec431858b112a 0xe7c0bf829305e6) (w 0x19ec0ae87d91536 0x176438d8895119e 0x35c3df8bc5005a 0x206206bc95110ce)))) (q (q (q (w 0x219c06b84c71296 0xba42e7415d92a2 0x197455142938a1a 0x193e3c2883914c2) (w 0x197638d88cf17c9 0x11ec4d685dd0186 0x131c0168875077a 0x163c2fa48798872)) (q (w 0xb43278879110b 0x1f6415d81f3098e 0x259c4c986068c9f 0x11ec43b88c509ce) (w 0x257c40282d7133a 0x193c44288691632 0x7cc21c84c71032 0x11ec5b2464f8fb2))) (q (q (w 0x206243bc9430a4a 0x193c3df88798626 0x22162638b248c9f 0x252e061847b133d) (w 0x254406b815d0c9d 0xc643f740d790ce 0x193e0af87a282bb 0x122a4a8c0d7027d)) (q (w 0x7442849538b42 0x1fbc18880730f0a 0x131c2ce495f81ae 0x239c21b8b6d0b9e) (w 0x1b4c350885908f6 0x1efc15c8953172e 0x35c3f782df12a2 0x257c2d087a310ce)))))) (q (q (q (q (q (w 0x254600e885110d2 0x25444a9c3110f09 0x17724a8c0d70fde 0xc443f7490d921a) (w 0x743c280d712bf 0x10c2e7496790a2 0x1f641af88f492ff 0x254406b87ef10ce)) (q (w 0x9ac5ea486792ce 0x35c18687ee92a3 0x206206bc8671032 0x2cb44f34867861a) (w 0x734073855a92cf 0x260e28688d6839b 0xef456a845508c1 0x26263888b9488ab))) (q (q (w 0x804237498f90fe 0x10342b988189327 0x15d42f986bf0626 0x263c38886d91152) (w 0x15fc44087bf0bb6 0xb4422882b0ebe 0x15ce3c280d70fb2 0x16fc0f38bd90a91)) (q (w 0x117c06182f505f6 0x15fc4c98863077a 0x11ec4c7843701ae 0x296c4288a6114ee) (w 0x24a2b9c7d90ae6 0x15cc3ec80d71102 0x20622b9c95f0127 0x271a4d5c805067a)))) (q (q (q (w 0x1bf430549c18aba 0xcf41bc84af15f2 0x10cc4d58300895f 0x214407e848d003a) (w 0x35c299892d0756 0x2c00885730f0a 0x24c3f7815705c6 0x12bc40c40fd8a1e)) (q (w 0x178c44a88050c22 0x2db45ec871b10d2 0x1e1407e855d07b2 0x24c3f7857f0ae6) (w 0x57207ec7d901ae 0x68c49b415d8126 0x57440c85d9057e 0x15cc3c283db0ba2))) (q (q (w 0x8f40f2415d8fb2 0x14a428682530867 0x1efc01f81f70576 0x24c3f782e302ba) (w 0xfe07e88630fb2 0xdf4388872703c1 0x2220aec57f143a 0x174c286823301a6)) (q (w 0x12e450740d38ba2 0x17cc5f689d30046 0x2474454851d0a3e 0x176444487110b76) (w 0x5743df80d303c3 0x20ac07e8863007e 0x35c3ec857f108a 0xc6440c403f87ba))))) (q (q (q (q (w 0x3f6428801d01a7 0x12be428801d10cd 0xfc3d1886900e6 0x15cc3c280930fde) (w 0x218c0ae87be807f 0xfc294c5530d62 0x1fbc00880d70fb2 0x222c402403f8126)) (q (w 0x12bc4d5c0d7180e 0x2ed438888a903ce 0x1e144e182bb0afe 0x1f6404987ef0ae6) (w 0x42405944af81ae 0x16f4104815b02c2 0x2d1c13888910b7e 0x12bc3d185ad0bda))) (q (q (w 0x109c212869304a6 0x2a442d48227053a 0x22a431f88630496 0x7dc0fa86830cf6) (w 0x1c6c388871703ce 0x14415d89c3176a 0x1e14422882b0ebe 0x35c3ec857f0ae6)) (q (w 0x24c3f782e3039e 0x55c32780d28167 0x1efc3ec85730f0a 0x42604987ef0166) (w 0x1c4445489ab01f9 0x1ac408487a31386 0x20e453080b30f7e 0x15cc3c28011007e)))) (q (q (q (w 0x24c3f787d90afe 0xd4c180403f81ae 0x15cc3c2801d1032 0x21a2059c0930fde) (w 0x42642880fd80e6 0xb7c04987ef0166 0x24c3f787a315da 0x12d41df40b3807e)) (q (w 0x68c3278a8514c2 0xc3440c815b857e 0x15fc2b9878517fe 0x55c01f80930fde) (w 0x5863ec80d70166 0x123406784b91011 0x1e140b0885103eb 0x35c3ec857f0ae6))) (q (q (w 0x281406b40b38166 0xbc0a5852882c3 0x1b5440288690f46 0x15fc0b085bd0bc6) (w 0x123405980d70fb2 0x7440c80930fde 0x10a20b0c5730f0a 0xefe20583b71206)) (q (w 0x117c25a847b1329 0x154c1de843b08c2 0x2ffc2bf815d10c6 0x20e401f816110a2) (w 0x79c3ec82bb176a 0x1fbc2b987850166 0x2ce3df80d70126 0x24c3f781610211))))))) (q (q (q (q (q (q (w 0x15cc0ad87848213 0x2ffc06b87d90afe 0x1fbc01f816110a2 0x34c08487a30126) (w 0xfe04987ef0166 0x16fc46785711111 0xb42ec8a570e36 0x1b3c5304093819a)) (q (w 0x1c444e78bbb14ee 0x2ce06b8121172a 0xe6c25d818314f9 0x22544548bbb073e) (w 0x218c059871b0e22 0x1d7c41588450126 0x1e8c18787ef019a 0x7442880d70b42))) (q (q (w 0x24e18787ef172a 0x222c1b6857d0411 0x20ac3af8927159e 0x1c6c44a8afb108a) (w 0x176c38888a9168e 0x35c016812114c2 0xf0c2648a148167 0x25cc0b68be10eb2)) (q (w 0xe5401f80b3100a 0x2ce00e88510242 0x143c2648be108c1 0xef42ae85330b92) (w 0x1fba069c03f042a 0xfc06980b3175a 0x24e049801d10a2 0x7c42dd8b4d125d)))) (q (q (q (w 0x11bc5528b47140e 0x2474454830f0fde 0x270c38d8711119e 0x21143af883914c2) (w 0x24c43180d70242 0x3c20885048167 0x2474454851d154a 0x80c0f885bb119e)) (q (w 0x11bc444871b0e22 0x15dc00e802d172a 0x2cc1ee813f001f 0x35c422882b0ebe) (w 0x1762049c09310c6 0x2ce016888714d6 0x295a049c09312e9 0x1942069c8890b7e))) (q (q (w 0x5d2084c2e70712 0x132404fc09f054e 0x25cc17687590296 0xdd209fc03f0696) (w 0x1324577415b8296 0x24e049887882bb 0x58616782c90115 0x1c445338b6d09dd)) (q (w 0x2d5c5dd8a1910b2 0x5b606c80d70972 0x254a0c1c2d716f1 0x8264338851003a) (w 0x2114415875f0305 0x35c42880930f7e 0x2a2a104c2090fde 0xfc104880504fe))))) (q (q (q (q (w 0x9d613a876084ff 0x1c419f816502e1 0x9fc01f802b04ea 0xde44c38a710eb2) (w 0x2014434803f067e 0x1da45d4402b8412 0x59619f81ab0376 0x5c619f87610509)) (q (w 0x5c40b2827914a1 0x29c43ac80710056 0x21a419f8379130e 0x5c61048805007e) (w 0xac0b881e90e95 0xae1048805007e 0x21a400386ef10b1 0x214406c80d70972))) (q (q (w 0xba003c02b0f46 0x824402886902a2 0x1fba0a8c03f0ed2 0x97c1688151000e) (w 0x1e1048805007e 0x304c028873b0d0d 0x15a42c683c11072 0x1efc2f38031051a)) (q (w 0x201425c833f0126 0x35c003803f0412 0xac3d1885101b2 0x26d4310886282a3) (w 0x2840a881e70442 0x3fc4a081cb014a 0x29440cc81af0f0a 0x214425c886906f2)))) (q (q (q (w 0x824402803f04be 0xac3d187ef000e 0x2914017400781ae 0x20144348379000e) (w 0xfc19f83370412 0x824402886906f2 0x7f44918890800f 0x15dc48e88a91542)) (q (w 0x261c003897a8057 0x21a401f833f06f2 0x257a003c209100a 0x74017c785172a) (w 0x28642880071032 0x743c2816d12bd 0x29642880071032 0x2d1c5b180db17dd))) (q (q (w 0xb45dd8b8317e2 0x1c443f788cf1152 0x1d7c05089990e36 0x2f1406b88451056) (w 0x25cc33c80930f7e 0x82440280a50f46 0x206400e8785007e 0x172050c851000e)) (q (w 0xac056875900e2 0xeac1d783b31072 0x16ec28f851d03ce 0x1d7c48e88a90bd6) (w 0x24c3df88451056 0x82440289730cf2 0x206400e8785007e 0x35c2bb8851000e)))))) (q (q (q (q (q (w 0x16a42c98b328057 0x218c2bb802b0e06 0x201405287a30142 0x20645e288690412) (w 0xae06b80070126 0xbda02ecc4d02f5 0x12e43d189730cf2 0x201401f802b096a)) (q (w 0x743c280d70412 0x1e42880071032 0x9a45d280db13fd 0xd2c0ae813e8057) (w 0x172050c007007e 0xd2c264806f17c2 0x1c01f874b12e6 0x1c444548b6080bb))) (q (q (w 0x2ba43f78b9507a6 0x26c414d824703ce 0xe641cf878502fe 0x1743d18bd10c3a) (w 0xfc422882b0ebe 0x35c1908bc5000e 0x19ec46780930f7e 0x1c6c30e802e814b)) (q (w 0x1efc02e80a50f46 0x1b2017c093178a 0x1fbc43483450712 0xbc35088e7172a) (w 0x160a017c2e7007e 0x1cb44f0405d9152 0x1a7c56689710e42 0x2b9c2a4406d80ba)))) (q (q (q (w 0x29844f78b6d10c6 0x1a8458e88a911ce 0x1e1430e85a10d3e 0x1e8c03687ef0622) (w 0x9ac422882b0ebe 0x1c04987bf007e 0x35c01788050bc6 0x29607e800680db)) (q (w 0x178c0ab84431671 0x20ac422806d000e 0x262406b802f100a 0xbe03680a50fde) (w 0x22a402e86c10bdd 0x2224388857d0ada 0x2114415875f172a 0x1efc2f1802d0886))) (q (q (w 0x1b600380d70126 0x1c411081650141 0xfc4b98be1027e 0x7ec1e24007800e) (w 0x1744c4403f8aee 0xfc43180070f46 0x20ac3af806d100a 0x24c3df80d7108a)) (q (w 0x2d6a003c02f1032 0x230a02ec5df1106 0xbc433406d81f2 0x26da003c0070fde) (w 0x22a438d88cf03f6 0xfc438402f8e22 0x25cc21c88b88127 0x1074210853c8143))))) (q (q (q (q (w 0x35e2418bf2814b 0xaf207ec921000d 0x213207fc0d71492 0x29209fc0070a72) (w 0x1b5c37b84670b82 0x54659b83ba814b 0x1441f7863b0bb9 0x1384426415d891e)) (q (w 0x210421b811908e6 0x120c24480071086 0x1c642ee816588f6 0x10740ae877f0d6e) (w 0x11ca0b6c02d0836 0x210c21b84e10232 0x5740b2877e82e3 0x596016841b083a))) (q (q (w 0x26740fd81eb02a1 0x5c423385c5086a 0x110c4268007093e 0xffc3a9841f083a) (w 0x177438786d7104a 0xcbc4264151805a 0x5444208a29000e 0xfa4025870f0dae)) (q (w 0x5b40b283ef0bba 0x106c016815d0efe 0x14c4423404b883a 0x12241f483ab075e) (w 0x1ba20a8c41d0836 0x120c4214165842a 0x30c28d88f107d2 0x2ff43ff85871336)))) (q (q (q (w 0x211c2bb884b099a 0x1f4c0a8884102ca 0x2af436e8569057e 0x1c5c46786b70c7e) (w 0xb42ec871b0e32 0x1ee409f841d0836 0x17ea0a8c0070096 0x1f4c4258359099a)) (q (w 0x212a0b6c57b0aee 0x5943e9857f111e 0x210a0b6c16d108e 0x175c3ff848314c6) (w 0x1c1445488e71116 0x212c55e884d0e06 0x4fc016816d111e 0x204c003804b0f72))) (q (q (w 0x2e04382416d82a2 0x6ae0168abd02e3 0x1ffa0b6c16d0ad2 0x286c457884d14c6) (w 0x1c3c38d86d7119e 0x107c01680d5167e 0x12240a88813000e 0x1dfa0b6c16d1082)) (q (w 0x544409816d063a 0x222025c04b0f72 0x130c003408987aa 0x210407d800682a3) (w 0x28a207dc04b1066 0x1a444c8847b0ca6 0x213403a874f0986 0x20cc00380fb005a)))))))) (q (q (q (q (q (q (w 0x1a0b6c13f0096 0x6fc00341af893a 0x6fe26680068377 0x1a0e5c49f000d) (w 0x6e400341bd837a 0x7a626780068373 0x1a0fec4e1000d 0x137c003420989ba)) (q (w 0x9e6272800684eb 0x1a13fc42b000d 0x125c00342858946 0xb2624c8006854f) (w 0x1a167c491000d 0x71400342d189e2 0xbb62608006838b 0x1a17bc4c5000d))) (q (q (w 0x6cc003432f89b6 0x6b60d680068367 0x1a0e3c1c7000d 0x13f400341c38386) (w 0xdd62798006866f 0x1a1ddc4f7000d 0x13d400343c189f2 0x1e27d8006878b)) (q (w 0xaf2205c1bf1885 0x17545f942bd8baa 0x10ae2bd8a94884f 0x221201cc0390d19) (w 0x175407f44359872 0xb361ca82cc81ff 0x782248c2951195 0x54447f41e18aee)))) (q (q (q (w 0x5b60b687e9092f 0x230224cc1510bf1 0x121c0b688130346 0x200c3e988430ba6) (w 0xec2ce835f15be 0x1e43bf81bf11ea 0x10141ff807d00f6 0xee0d78b01035e)) (q (w 0x127620f841d0c61 0x1e424e843d135d 0x10141ff807d00f6 0x128e1ea88d0893f) (w 0x1ec03c849d135e 0x127c20283ff00fa 0xa14426803b1082 0xec420801d0efe))) (q (q (w 0x29e201dc16d1026 0x13bc4d7449f83fa 0x3ec00e849d0efe 0x5b4409803b0fd2) (w 0xffc03e807b00f2 0xb0c5da403b880a 0x68c24789ec81f7 0x204c1af87d302db)) (q (w 0x12641b08adf06aa 0xec419804b0fd2 0x1e403e807b07fe 0xc443f444af880a) (w 0x1dfc01d88330096 0x7f44d7403b895e 0xee09f803a895f 0x175420f841d0149))))) (q (q (q (q (w 0x167a25dcac3014b 0x2ac1ba44c1855a 0x22c17680ab8776 0x181c3018195055a) (w 0x130e167843708e6 0x2132262c3d50e7d 0xbb422d44c38986 0x133e0b885a6899b)) (q (w 0x7b41ec80430a59 0x1ec03c85690aee 0x212c20283ff00fa 0x12c419813f0076) (w 0x3c45c941ab8356 0xfec1fb82190446 0x7341de85490ab6 0x174c26741cd835e))) (q (q (w 0x130c42184210836 0x211c01d884b0aee 0x71c051800683db 0xa3437e86090ea2) (w 0x1f4c10f8351050e 0x1b742b4857f055e 0x212c210841b0b4e 0x6ac3f481710076)) (q (w 0x130c0f688430ba6 0x7361ec81cc82e3 0xfa421783ab0999 0x1c6436b86b708ce) (w 0x20cc24185d70e1e 0x107420d8171039a 0x174c0d587e9083e 0x213426181ed1086)))) (q (q (q (w 0x1574241883282e3 0x87c0b2852f0976 0x15fc16187d30f72 0x21242d386dd0ad2) (w 0x1c3c38b86f70c7e 0x106c0b888130bb2 0x174c0d587e90842 0x212c26181ed1086)) (q (w 0x15843dc41718076 0x29435b83ef00a2 0x20cc1eb870f0e32 0x72c0d785d70efe) (w 0x7b42e9817108f6 0x107420d84c31086 0x7b621b895482e3 0x174c143c4af1099))) (q (q (w 0xffc03e807b00f2 0x106c0ae43ef880a 0x12b422d415d883a 0x2e1437443f78952) (w 0x1c5c10c80a50c7e 0x5742eb87b90e1e 0x72c421877f07de 0x108420d847b059e)) (q (w 0x169a052c1ab0fd2 0x18fc42483e913f6 0x1c6438b86f70d6e 0x107420d85d70e1e) (w 0xc6c3bf43fb8842 0x107e10c83fb091e 0x1e41fd8483050d 0x10141ff807d00f6)))))) (q (q (q (q (q (w 0x22a42d643fb87de 0x2a444628703096a 0x87c10887d30d7a 0x5743bf83fb0446) (w 0x106c1f7841f0f72 0x6ac3f4803b1096 0xef41fb40a5814a 0x5c40528833035e)) (q (w 0x106c2bb84ce814b 0x212c05288470842 0x2960b883ef0076 0x108420d85770b4d) (w 0x165a0aec03b1096 0x127442041718086 0xa9c15541ab814a 0xffc0d589af07aa))) (q (q (w 0x101403c807d00f6 0xc3c3f441ab909a 0xaae0d588330096 0xeac3e985691621) (w 0x18fc1f48a91157a 0x177c38c87170d6e 0xec425841d0836 0x1fa405288410912)) (q (w 0x20cc15587b90096 0x11c201dc0430356 0x11fc143404b854e 0x1ec1ff80a51082) (w 0x29e4202807900fa 0x26bc3bf883307aa 0x11ec23f848d0912 0xffc03e807b00f2)))) (q (q (q (w 0x177c0528841080a 0x211c0ae870511ce 0x1a01dc13f0076 0x1f3203cc27f038e) (w 0x1dc203dc773003a 0x5a40b7830f018e 0x83c221835d051a 0x3cc071872512e6)) (q (w 0x1e0a03ec0eb003a 0x97404540a589ce 0x31c0f280a9035a 0x2db425a850d047a) (w 0x1a8445488e70bde 0x1ddc2f184430d3e 0x1e0a054c01d12e6 0x1b44109813f8b2e))) (q (q (w 0x17bc145872703c6 0x66406384b502de 0x30c2f180a9073e 0x1ddc171820f06ba) (w 0x3cc071872512e6 0x110c3b8807d055e 0x44a03ec01d01d6 0x1f43c540a98996)) (q (w 0xc3c00e80eb0152 0x17642e9813e80fb 0x17b4286872711ce 0x1ddc17185e317b2) (w 0x3cc071872512e6 0x1f42b480eb003a 0x3ac03d801d12d2 0x2a6171859680fb))))) (q (q (q (q (w 0x22c026828f113d 0x6b40de8131026e 0xed431380c70332 0x2cfc48682f70e36) (w 0x30c221881b0ba6 0x1c7c4b981cf101e 0x10c43d980e301e6 0xec07587790902)) (q (w 0x22c12e82a08227 0x31c0b481ad037a 0x110c089850f05ee 0xb8c10780eb06ba) (w 0x38c079871f12e6 0x2a438f41138f66 0x2a640b80e301e6 0x1ccc259858d02cd))) (q (q (w 0xd74054850f0a1a 0x38c079871f041e 0x205c19782f7087a 0x44c1ae82f70bf2) (w 0x3ac03d807d061e 0x2a6323872e80fb 0x1dba089c27f07f1 0x2cfa09fc79f153a)) (q (w 0x26c20aec0d51256 0xec4e941678076 0x5be01d897682d3 0x1afa0d5c03b0c31) (w 0xec31941e38076 0x1fe01d807e8427 0x70211ec03b0c69 0xec36241c18076)))) (q (q (q (w 0xa2e01d86aa850f 0x1aea146c03b0c2d 0xec20442a18076 0xabe01d8ab08557) (w 0x1b021f7c03b0af1 0xec47c43f78076 0xfee01d889e87f3 0x2d421ffc03b15fd)) (q (w 0xec4db44058076 0x106e01d8b4c8813 0x112220ec03b14c9 0xec0b5441f8076) (w 0x108601d854a82d7 0x297a0ecc03b03b1 0xec4d144498076 0x120601d889088cf))) (q (q (w 0x278224ec03b0cfd 0xec3a344a98076 0x12be01d8a6c895b 0x1a5a25dc03b0ad5) (w 0xec54c44c38076 0x133e01d8b62899b 0xac226dc03b1571 0xec22242b18076)) (w 0x137601d8904888b 0x7820a0c03b0281 0xec00741e18076 0x1f))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14942159955973048942596),(3,122060287901856),(6,9999654962),(7,309515537854918758038709149702),(9,10872832132),(14,5704785945),(18,574473397201542202150809305240),(19,1950094376940314649),(20,125357748953229),(21,983017481616946023962196983814),(22,974901),(23,7646777936114756029508439083556870),(25,128106527785063),(28,19948973304261590514810884),(29,79),(30,13423403111),(31,68726255165481),(32,14362927207),(33,15369789542),(37,999917328870744262),(41,6653284008937552151285808593305604),(42,9740205143287027277828),(43,837725059920863261),(46,563005484664651812),(47,905319193217540233),(49,13909376516813084180550),(53,11068393247788337758237),(54,959369537115234437),(57,140202028212381),(58,140200685985894),(60,999917878022512785),(61,864785696656367660),(62,7084364962158684577836),(63,1823983139865886726),(64,125359560605799),(67,131406874599526),(68,8560307181928007909478),(69,11678236816),(73,1144052850595635241),(77,1657385143259897873),(79,66497856896847316790755476),(80,8117540287062253871261),(82,1148540510727225368),(83,17114521711),(84,391859901187997744),(85,122060556402833),(89,2535551287921141454198981091622918),(99,8117522257818525302825),(105,563014831855542292),(107,103367511472574634396368969),(110,1703885825068828578298268649308164),(125,328798509677707289),(126,2089119),(127,463922444504809545),(128,53199119357137852752724021),(129,68727664771160),(130,1657385142790397997),(132,140200350539879),(133,31240913380765589101129951235070679341565734862852),(135,1252017190694215698),(136,1252047977422446610),(137,7969898772232433442952),(138,48382874206249),(142,118209178165392),(143,963857191877664914),(147,14021128846212858224676),(156,102816082477158),(159,93095110232458807612948508),(160,2089338273013732066594577149198342),(162,544758907139085297784979890212),(164,2693490376279687766041),(168,2072797),(169,102815210102916),(173,64382236712511820130320531),(174,4353814436504194547737),(175,396352504356642841),(176,97318390276254),(177,1697916439925375012),(178,1062975417752035430),(179,2324550987356571828230),(180,14611532742963090702365),(181,6247232241761881723086555094056966),(182,328798509946085401),(183,170159296342010640582378275160472550424580),(184,125908511244390),(190,96725650673923516201844767),(193,309510702373001225107990192134),(195,13135027634266261790756),(196,1333121018059104294),(197,10805829785),(198,531473138903810080),(199,117658147291287),(208,84628054184644544429195281),(213,1783450743219552262),(214,10805829789),(215,14564368585),(216,4624919286004033131535120814571565),(217,12953329823),(219,3383611),(220,10805813401),(221,12953329821),(222,10805813393),(223,16980353237),(224,1841997538375368710),(225,10805780625),(226,12953329817),(227,12953329809),(229,14564368537),(230,1031441426146566246),(235,13208945181965079060515),(236,14610114065644726198278),(239,15168430258),(240,4612217498713587204125),(241,217710416461890),(244,14832803997),(246,8412706208291262996680),(250,563009332753702937),(254,17114587351),(260,2089183),(261,815242252061605928),(265,1751925545827958790),(276,13208400238161615511593),(277,1324083581899038754),(278,1324114368627269666),(279,8338770590665645785251),(281,92919941062758),(282,1148515773259784342),(283,96218610196582),(284,11342766182),(286,1765436344710070278),(287,11745419366),(288,7010609527555187982439),(292,1333157301674344456),(298,1603340297994346537),(300,12618536781614682906631),(301,12618036868861838139465),(305,1022574139561828382412160417814),(308,119997251088368065889599494),(314,1826975),(315,36874525160252848241590292),(316,17114587295),(318,1071984269830963302),(319,14027399313),(320,4353918045686252249124),(322,14564270233),(323,224307486228546),(324,3726571098101277630489),(325,216061149020226),(326,220459195531330),(329,14094196838),(336,213862125764674),(337,140203706007647),(338,9408681743091502334055),(339,14564384969),(341,222658218786882),(343,408356786424695808316473282158346184556548),(344,217897396588593040863963324422),(346,111232096331939019871346729),(350,206715098947657),(356,14564384921),(358,58337054131051667529572405),(359,14564384981),(360,14967054497),(361,1891572323413663789),(366,1333090231464960005),(374,1810645),(379,1810589),(380,6247608613620005558655665041539092),(386,486445391383273517),(407,1827031),(408,855787295844221085),(411,120960776274080),(416,12953542813),(419,7084401007450525270044),(442,122060556402896),(443,7121289991998116413584),(445,1724168240415099279843836362399750),(446,231453976010793),(450,1139536614571597997),(451,77078319114303449845997593),(457,1071980969417031782),(462,48382068629523),(467,3557064724),(475,11953868503918762827780),(476,11953940561512800755716),(477,122060556402848),(479,3099417835540070924292),(480,122060556337312),(482,999920078052524192),(483,71335072983978957723697284),(487,179226167279687),(488,179227241021511),(489,119997251088368065889673222),(490,118210990497894),(491,14362935495),(492,128108474212454),(493,128106594902118),(503,14500744178934093463588),(504,12102005413058997420040),(506,14499438098204019703812),(507,3911128624576359579676),(508,32039338422149743168847878),(509,215421515808933400127878594564),(511,32039744327097051387052036),(514,51176616607988650182734148460234194948),(516,7708078258234492957876059268947974),(517,139103052660764),(519,13578316908202998235152),(522,107605466447052119063502884),(525,32040260790891270690193414),(526,13903864545800483934175238),(527,14610114065644726231046),(528,1697249090063535636489),(531,103366958029716727928602697),(532,1513254010118275088),(533,55531243216941),(537,8338730055519884828774),(538,76473007658781141548376212),(546,513166580978933210479459937384032987299844),(547,1860053724232704050),(548,14462540113055049785350),(550,1026922973514604573),(551,855786744947318931),(553,64875548483616),(554,70126147137343280607690900),(555,8707894648615906992292),(562,23488880663),(563,1072086601833347573243160272902),(567,68726255165476),(570,972895730502099046),(574,1031432078150107238),(576,32039338422143145293692932),(581,1441187617906696224),(584,202317387784239),(587,16980123829),(588,2072764),(589,463042169349179571497212215443),(590,7708107968794513469805570184945670),(591,1148536666665304217),(593,9408812373322977845350),(595,206716105580569),(596,7708107968794144530410048858595334),(597,846764701413179532),(598,2324496937014083649545),(599,933444572279579257339535130649),(605,217710617993282),(607,169882466033689),(608,16040583271),(609,14611532742961547198509),(610,8191322759759008440422),(614,6247244626905520860370820571119620),(615,35665709971556467413843992),(616,138546787024936),(618,13356130436),(620,866661395011171209220746100758),(621,37783285672897212968181788),(622,1072075721021279125123820126232),(625,12618104422856315822087),(628,119989614136321549866778630),(629,7379400247656378327068),(630,8449581680390569140357),(631,118210990121062),(641,55531981414441),(642,207996898847158477818741964804),(643,128108473950310),(645,14905446649199623692322),(646,15235047526),(648,131406874861670),(649,140203772993638),(651,486444290999214116),(652,208915598762085),(656,1603336997244936233),(657,206716105465881),(664,8707894634869326946406),(674,131407277252710),(675,1031442525658071142),(676,1031441426146426982),(678,9408884436961980653670),(679,1062975419631042662),(680,8449369985366539518054),(682,8191327264457543041126),(683,1031441426750447718),(684,1071982616738316390),(687,1139536611417333862),(688,125907370319974),(698,208915598762029),(707,3959857172),(714,4612140932571649671200),(715,15168364722),(716,762647535842285814455130685465),(717,1648378493627318318),(718,8375812720143709413478),(719,16040444007),(726,208915598639149),(731,732918538042295384257480433689),(739,562998337637621789),(756,15168086163),(760,4612172462718655569956),(767,71335072956957909446852756),(774,2028404381750012634529708617285636),(775,208915598712883),(776,11806690918673359806489),(777,163418362162067680691423854596),(778,14647012050793696116740),(781,15089733908562725355524),(782,1441187617638162457),(783,3726638666390345908244),(785,3481897),(786,563017031013466160),(787,3547417),(789,3252489),(790,3350793),(791,563017028999684137),(792,51682885673030),(795,15053020601789300105250),(796,106113341292568),(798,7859159751647963676829),(799,3481969),(800,1387164214527172653),(802,3252503),(804,13134568224772871004201),(805,495455337001238576),(806,3449113),(810,3219739),(811,454910296507842580),(813,3350811),(814,1697886199597047828),(816,15168061595),(820,3219749),(821,3252517),(823,3252519),(825,3350823),(827,3726535061606871859208),(829,3547433),(830,4612235513113841344553),(832,3481901),(833,3547437),(834,140203706269883),(836,15385147558010628513812),(839,13208400242012121243686),(841,8449410519962276364451),(844,3350847),(845,89070240825411),(850,207261498900500),(851,3219781),(854,3252549),(857,3252551),(859,3514697),(860,122060086157466),(865,900808995714924616),(868,14463904738929132568592),(873,48382874091552),(875,3383639),(876,119997251088368066158075910),(880,26307452958),(882,774708206148550700),(884,1062975417483559014),(885,139648849559684),(886,1026909785281298532),(887,50583374045204),(888,3449189),(889,108203214751035348977229859),(891,3383655),(896,1328622920084013102),(899,729668911339962396),(900,103367511405016790553763859),(901,1603450798913003565),(902,954852191243370580),(905,7464194160323911249295026306613254),(906,103366643802285),(910,810737003167514676),(911,864780198695960640),(913,139103120826522),(914,729666712316706840),(916,108208269226468290463522886),(917,68727396466780),(919,25233645653),(923,1134996176338190460),(927,8191322759759008440518),(929,25994340245071138465660932),(933,102815948316816),(936,140200686117008),(938,140200551866512),(942,17114325136),(946,12550824068),(948,106114751766686),(950,1466500),(964,1139532212229275676),(974,117110136389781),(979,25234210844),(993,905332937783697448),(1017,7416487432919978786868),(1025,8338919231996424790197),(1028,4612172457770585071636),(1038,11400574282943886172201),(1051,269896318663066720822047588356),(1070,11364059142792415715348),(1074,8117540287063797440674),(1079,14021128846212858413101),(1081,175926223028269),(1082,8449599696438547857609),(1083,881479806750528351035208409124),(1085,4612235516959112183844),(1086,463926290916220973),(1087,3416373),(1088,68723033874473),(1089,3088741),(1092,68727664984172),(1093,208915598770235),(1094,3449141),(1097,3416405),(1098,3547457),(1099,855786745685713050),(1100,3481957),(1101,14362771575),(1102,6899816456628497383448),(1104,122060555853971),(1105,2398355981899217051668),(1106,3246919725037077635097),(1107,15168135315),(1108,3416445),(1109,9298203974170400096420),(1110,13909241388481083113480),(1111,169328750534676),(1112,563000534916046868),(1113,1139536612356890781),(1114,103366241058964),(1115,20737605720),(1116,8117540287063797285021),(1117,139102718173205),(1118,1387137825644060713),(1119,15237560108916392214578),(1120,531473138903785504),(1122,990910679572750483),(1123,140202162569363),(1124,208923115102330),(1126,999917878962200774),(1127,3547445),(1129,117661167190105),(1130,16980082797),(1131,15168348338),(1132,12544781373947945590866),(1133,1139540462392541341),(1134,108312969625746),(1135,8117414171978096681108),(1136,125906229436562),(1137,93096659790488945385873428),(1138,66498041364285305107202188),(1139,3449209),(1140,1950114167948484653),(1141,1026906485336940572),(1142,972895731307823254),(1143,209461327560736),(1145,139102516641949),(1146,16980287676),(1147,68727463518296),(1149,125908175700131),(1150,139103590375597),(1152,990910129817165977),(1155,119988322760644801400455172),(1156,1139536614571606189),(1157,50583374045252),(1158,4353827964897410449428),(1159,1139534963089514666),(1160,139103590326445),(1161,1711436585125978141),(1162,1531271707766587412),(1163,139103590424749),(1164,120960776315028),(1165,911210915557765046473666560024),(1166,3416421),(1167,37783433323401100503883788),(1170,911156512235675421526810886150),(1172,531481387657101348),(1174,8560320698775009566884),(1176,208915598639163),(1177,1711436583582261277),(1178,64875548508192),(1179,207262304305184),(1180,563014831855861848),(1181,3088681),(1182,59380540940324),(1183,139102516633773),(1185,486444290999230500),(1186,7010609527555859062931),(1187,1333094629780037670),(1188,846776247359135892),(1189,139102515830805),(1190,175926222757905),(1191,2531446),(1192,139103523274797),(1195,175926223003695),(1196,16980476061),(1197,959370085192925212),(1198,6004246896784072951436411433779209),(1200,8449599696438547423365),(1201,1022438076189417620),(1202,139102986346653),(1203,267425576998862690459324809241),(1205,1026937271662518356),(1206,139102986395805),(1207,9335025397028340605076),(1208,1441187618846138397),(1209,102815948365981),(1212,64382236712518966955901061),(1214,8412471988114417819676),(1215,125908175700070),(1216,139102986403949),(1217,117109935071334),(1218,208915598639155),(1219,855787295844180131),(1221,124258908332195),(1222,139102516314181),(1223,2531381),(1225,68726255165485),(1227,990909029164671124),(1228,1031427131153162388),(1229,169328750534692),(1230,48382068801572),(1231,139102718173332),(1232,17114579137),(1234,1603411766250586180),(1235,8560320698775009304709),(1236,124259244089522),(1238,139102516707476),(1241,106115490078874),(1242,1387155418031357977),(1244,14021128846213328445476),(1245,124826092412243082874101779),(1246,48382068801556),(1247,531473138098520084),(1248,8449626709787021705349),(1249,25233530905),(1250,1387141124380270633),(1251,8560320698774203957381),(1252,231455587082276),(1253,116561655046169),(1254,17114521787),(1255,396334361072549908),(1256,10330573032681254363156),(1258,206716105564233),(1259,84628054328772927114387461),(1260,12544740816812287483957),(1263,84628054328766330044620820),(1265,1441187619047448601),(1266,10330573032681254363144),(1268,76774906955189633609343124),(1269,13208400242012121243718),(1270,48382874066976),(1271,208915598884965),(1273,13208332681419566948390),(1274,563009333223882800),(1275,1603336998922854436),(1278,8117526769666905841817),(1281,954868685662224433),(1283,68727664844888),(1285,1026913082406707240),(1286,990910129817329812),(1288,10920927384338698674184),(1289,842272647731773588),(1291,17046904872),(1294,1878069770868596777),(1296,25233653847),(1297,14351864145614343290884),(1298,9335083949869669654697),(1299,563000536862203924),(1301,2760969),(1303,563017031550206040),(1304,140200350539946),(1305,140204712624315),(1306,17046904896),(1307,3407990),(1310,103367511405016791560798230),(1311,563005484664463401),(1312,14647012061241271173124),(1313,3121240),(1315,13909408032113864384580),(1318,122060287959187),(1321,138550612820008),(1322,995399983871516850),(1323,3557179412),(1324,140200283291802),(1326,7121294495048188510236),(1332,139651399745625),(1336,855787295844049043),(1338,1657456068538499120),(1343,117657945448533),(1345,68727396466747),(1348,10920927381589718278152),(1350,1022435876964696212),(1351,1603338098971090985),(1353,13134568225872583958569),(1355,1441187619047579689),(1357,175926223028265),(1358,1387155418031472665),(1359,1387141124380139545),(1360,1603340847750127651),(1362,169328347652115),(1366,1261056275853246471),(1367,16980025501),(1369,17113669695),(1370,1657464857853157424),(1371,13578244930325969379373),(1373,10330856773201741160468),(1376,103367511432038939215175750),(1378,10920801280799883444249),(1380,1531274456747122755),(1381,195720318328899),(1382,1441187618846269481),(1383,1441187618846138393),(1384,1531272257522393108),(1385,12544182333624451440660),(1387,89471357796391453502808072),(1388,1333091880732483592),(1389,48382874034208),(1390,1139514621720789020),(1392,1139514621720625180),(1393,1261056276323049479),(1394,89462281723581013191499797),(1397,1333091880732508165),(1399,66498779238551853317988485),(1400,68916889244808477934780548),(1401,24483552076567813023670276),(1402,105564659392553),(1403,396352504557969433),(1405,531473138903621649),(1406,1441187617638129681),(1408,1139529467276206233),(1409,11585104749883287748634),(1410,8707894651364685750405),(1412,8560320691625230835845),(1413,11544125607),(1414,76169337240737896247361660),(1415,1603340848153272388),(1417,1333126515751460900),(1419,990910129816936596),(1420,139102986444987),(1421,1139536614101516421),(1423,990910679572963476),(1424,140203706212542),(1425,12545173127191941521413),(1427,107603732957551385320923234),(1428,16980476117),(1431,106115490078890),(1433,17114710203),(1434,16980082845),(1437,12544182333623511719956),(1438,990910679707459780),(1439,206716105564185),(1440,208915598368813),(1441,99135717634043377827258376),(1442,8154415749262129758261),(1443,25502392427),(1444,10920927384338698674214),(1445,207264720265261),(1447,13135468948546837192740),(1450,119997251088368065554096134),(1452,1603349094557589572),(1453,1603350193599184932),(1454,13208332683068834390054),(1455,208915598770227),(1459,68727664984165),(1460,1387137825644011555),(1461,3984960646214125461545),(1462,3080295),(1463,121510330073116),(1465,202317387407369),(1466,13134568224770857803817),(1467,13135468944696331903012),(1469,162738995732487),(1471,229256563884124),(1473,169330495365139),(1475,98968060067892),(1477,15975276702193544249364),(1478,8449581680389965119581),(1479,959366238043398301),(1480,8449581680390569533588),(1482,3080245),(1483,391848904930598937),(1484,1783483732930953282),(1485,549710666078485005389936525364),(1486,999920077649698973),(1488,140203705983071),(1489,1139514622123278364),(1490,119988322805682997972582406),(1493,7464194143701107442617580316196870),(1494,1031441424804323485),(1495,8449599694786998206597),(1498,328789163828871193),(1500,1134990127547465752),(1501,1878069770264682516),(1502,7859042644861767557144),(1503,66497856829281777306730628),(1504,208915598860396),(1507,810740296265924657),(1508,207262304419881),(1509,207998410152006948694886785030),(1510,1878069771338817572),(1511,1765455589251022864),(1512,1441187617638162449),(1516,68727664902247),(1518,90673421260580225223573545),(1521,10920936388789107236872),(1522,1387137825308483604),(1524,983017480915911195768740061190),(1526,208915598516253),(1528,208915598581837),(1531,119997251088368065889640454),(1533,1657385139233234953),(1534,1139540462862295213),(1537,9335119972063175688236),(1539,959369537115160733),(1540,1603346895064113193),(1541,116561655931021),(1542,140200283259030),(1543,99135348699158055144202310),(1544,1031445275377049801),(1546,990910679573217413),(1547,139102516633757),(1549,16980353052),(1550,1148521271623303325),(1551,17114521790),(1554,1387164214527172649),(1555,229256563974252),(1560,139102516519069),(1563,1148536666665427142),(1564,139103590260893),(1565,8449563617055335612444),(1567,16979959965),(1568,139654957080604),(1570,208915598860389),(1571,851283137400242204),(1572,105564391800885),(1577,1387155418031357981),(1578,983017480915911197966488092676),(1579,15168323771),(1580,1387155418031431685),(1581,6641530511650326749316),(1582,983017481616946023962465419270),(1584,16980123805),(1586,15385147562958430838861),(1590,8449455562006669271173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60a059c03b0165 0xec01741838076 0xee1048602805f 0x121c26fc3110f01) (w 0x13962c387ea89c3 0x12a2278c2c3073d 0x2f042d484db053e 0x1c4438b88a90c7e)) (q (w 0x13ce1cf817f0afe 0x131227ac59d1005 0xb7c2e744c5886e 0xf54197873e89ef) (w 0x215c43084f9886e 0x121c246812114d2 0x21d227ecb6d09f7 0x177a28dc43905da))) (q (q (w 0xc443fb44fd89fa 0x13f43c685d9005a 0x14a62e985d889fb 0x14b61de81e913f9) (w 0x17e204fc14f013d 0xd843cf452f8816 0x120428589ba8a73 0x78c1348a410556)) (q (w 0x23c157450b805a 0x9cc5ba84150036 0x188c34088991422 0x23e0fd8c250d16) (w 0x1762030c06104a1 0x17ac2d985bb02c6 0x58e2bb89c90e4e 0x6ce0d981c70115)))) (q (q (q (w 0x21520e3c20910ad 0xe2430342518932 0x12a20e3c1c7055f 0x154e44a854b9152) (w 0x1c320e3c1c710ad 0x172c17282e31382 0x215c559862485cb 0x1cb444a82c31536)) (q (w 0x213a2adc5e30bda 0x156c3dd456b8b2e 0x20041868815061e 0xd7c24c455b838e) (w 0x156e2ad88550ae3 0x12722b9c35f0bed 0x22a44b884a906da 0x176438d8711112a))) (q (q (w 0xc44063449d8ba2 0x1c6c44a84f10332 0x1c4445485ef096a 0x20042f185d10bb2) (w 0x15e60e3830f0f76 0x1c440bf836d0aa5 0x176456d81150e36 0x1eec2b585d30906)) (q (w 0x25ac10f80430dd2 0x15a43ab8827106a 0x71c40082df0ab6 0x153a0e3c79f0af2) (w 0x71c4b58553843e 0x71e2bc855b0ad2 0xf1a2b5c96b0ab5 0x87c0218c6d0aa6))))) (q (q (q (q (w 0x15e40e3835d0ad6 0xb7c2ad8569102a 0x15cc42a41c7861a 0x71e2ad8569038e) (w 0x18fc08280a710ad 0x2e5c1cf884f0d46 0x1f5426f80a78346 0x1eea1e3c853038e)) (q (w 0x21522adc37d061e 0x156c3938b410a5e 0x1f5440a8a03078e 0xefa1e3c853038e) (w 0x16c45b9801b07ca 0x7dc15d824d0a4a 0x1c1433d891d0af6 0x156e1be871b0e22))) (q (q (w 0x9445a089c90e4d 0x1f5418c87bb03ee 0x156c2ec4251838e 0x214c12883c68ab7) (w 0x29c29c838684a3 0x29e3dd81c70faa 0x215c053831b0f01 0x214c0e388151406)) (q (w 0x1eec18c87bb04a2 0x14941f183be814f 0x1c442da86f10bae 0x18bc393806700d2) (w 0x2d0448f8a1d0cfa 0xd543cf88550bc6 0xaec0fb857b06a6 0x1c1455a8a9680cf)))) (q (q (q (w 0x20541be88570d42 0x94405382bb00ce 0x214c0e387d50af6 0x164c599885680cf) (w 0x1eec1be87050b52 0x1f542bd8a03061e 0x19c4008853038e 0xd2424c4067861a)) (q (w 0x165c270884e80d3 0x177c033804305be 0x164c01d8856814f 0x29c38b863f0b52) (w 0xee0e387d50576 0x2154053c1510be9 0x1f5401d85690afe 0x125c40a403b838e))) (q (q (w 0x4c119869284a3 0x12641a4844104ce 0x164410c80430b9e 0x270417281c70a9a) (w 0x864374804307b2 0x19c01dc03b0f76 0xdac32542e590ae 0x82430186070b26)) (q (w 0x280c0a885f50ad2 0x71c24c8355102a 0xc3440a431990ae 0x270c38d88950c3a) (w 0x200218dc5610f76 0x71c3ea8b41139a 0x19c18d83d71486 0x1e0424788570f3e)))))) (q (q (q (q (q (w 0xc6e17288350622 0xc6c42a815f04a1 0x20d41888781091e 0x71c3ea879f05ca) (w 0x55c205896484a3 0x136c613871085cb 0x123c1868a030bbe 0x1f542bf8157104e)) (q (w 0x9441728855038e 0xec41a425189be 0x22a01dc06704a2 0xec42b4067837a) (w 0x94627983988077 0xb962ec871b112a 0x2054501831910aa 0x1f5401d85d1061a))) (q (q (w 0xee3ab8827038e 0x105c24e8b4707ed 0x1c44454888b1262 0x1fac01688270bb2) (w 0x71e40087570076 0x15a42c58ab70fa9 0x30fc3cf43198bea 0x1d5c41381410637)) (q (w 0x8043ea81c710aa 0x176438d88cf1336 0xec3f58801005a 0x5044a6831a8283) (w 0x266c44a82010faa 0x71c42a871b119e 0xec3f5802d0bb2 0x102c18c41419002)))) (q (q (q (w 0x75c302431990aa 0xdac1b6823d07ea 0x1fac0168757104e 0x241c19141d78076) (w 0xe6c15b8159083e 0x75a0acc01f0732 0x3244b88159129a 0x71c0a088530632)) (q (w 0x18fc4cd8857003e 0x6dc37b8895119e 0x295c387871b0e2e 0xb43ab88270bb2) (w 0xec3f5880105ae 0xaf41e680628283 0x76400f861480c7 0x22bc552829103a6))) (q (q (w 0xc941cc839b1336 0x1c6c0db8895119e 0x214a0acc2d70e1e 0x30ec15b81d909d2) (w 0xe641cd89e310e6 0x1d5c41381590bc6 0x233c552899b112a 0x71e01d87eb0e36)) (q (w 0x7640d582c71269 0xe7a0ebc02d09d2 0x4ae15f82b10256 0x24c415ec57d07ed) (w 0x30ec5a382c79116 0xdb40eb88530256 0x22bc55281c7153e 0x233c4548acf1336))))) (q (q (q (q (w 0x2e5438d8711112a 0xec3f58757104e 0x71e474871a8257 0x4ae09583170f01) (w 0xc660d583d30839 0xec3f58757104e 0x19cc31b88be8637 0x2b5c2f18b470162)) (q (w 0x253404a8c3b01ba 0x24d43ab88270636 0x22a433d870f09ca 0xb5c45e8acd0e22) (w 0xb0c44a839906de 0x214c4cd81eb03f2 0x176438d88cf184a 0x1fac09587bb005a))) (q (q (w 0x69c202431b8076 0xdbc0fc81eb0636 0x233c56683991336 0x24d42ec871b112a) (w 0x50409587bb0586 0x1fac0168757104e 0x16c201dc03b1002 0x18fc44c8525077e)) (q (w 0xba417586ea8257 0xc6e5c18c5c8283 0xd4e011802105f5 0xf221c3c5850be5) (w 0x39c4328461035e 0x18a1dfc0090022 0x17b4031c5650ac6 0x157449643c78bc2)))) (q (q (q (w 0x233c45484088793 0x14121f1c71b0e22 0x244c06484110836 0x22a452b851d0be6) (w 0x16fc2dd85e1123a 0xb42ec88890e22 0x11bc0f882030813 0x12763b5840b8aee)) (q (w 0xdda26fca710dd5 0x239403780710eca 0xdde19f82f7029e 0x1e9a270c59b0b55) (w 0x86c4e044e5926e 0x2e605c89448a0b 0x1fe207cc0f91635 0xcf41a3453994ba))) (q (q (w 0x22745de433d8a72 0x23121a3c7770ede 0x22229cc1cb037e 0x27a044c50d0466) (w 0x3d4009409f8992 0xbbc04f423381ca 0xbbe1a58978813f 0x1a2a6c27f066d)) (q (w 0x307a003c1c304fe 0x1e0fe80070eba 0xaba2b2c75d0c0d 0x9ac1b242af8412) (w 0x22a418d84c286cb 0x1c6c38888cf0637 0x15ae21d80128987 0x70e0e1818b0115))))))) (q (q (q (q (q (q (w 0x17fa2b9c1af0a35 0x11522bcc21b0786 0xb3c61b44558aba 0x1636135858e8b07) (w 0x1e522c7c32f08e5 0x12e4344459180ae 0x98c38785d68b43 0x98e24183cd0ba2)) (q (w 0x172e16c8b230c19 0x27cc5ae85090c19 0x127e164849e8baf 0xc8e19185bf0651) (w 0xa2c37042918522 0x17de0e5899e8653 0x45230bcae10f51 0x5441e0461988f6))) (q (q (w 0xb3c27a46218412 0x305462d845c8c47 0xa2c08686e08c5f 0x12141e6846b084e) (w 0xa2e3178472821b 0x22e2213c1e91231 0x129c3eb448589a6 0x1c4429187d108ea)) (q (w 0x1e443e58a9f10fe 0x1f7a253c7c9005a 0x129c09c826514b2 0x38405a80b70ee6) (w 0x11744328c150dca 0x3860df8293090a 0x27ba09cc31100f5 0x4e43e444858bc6)))) (q (q (q (w 0x129e18887c88273 0x68c3d6848715b5 0x1f3c2e881e08c5f 0x2b6c0fe84fa8c67) (w 0x1f6c31983d50e7e 0x146c21b81a307ba 0x1f7a27dc62f0fae 0x4e43ea87c900e6)) (q (w 0x6bc27d87ac8a37 0x129c3b9851b0f22 0x1f343ee81390faa 0x146e176845c89f7) (w 0x13ee3e4830f09f5 0x222317c50f0791 0x68c56d408987b6 0x1e44570863c87b7))) (q (q (w 0x9061c482408c67 0x18cc3d683db0ee5 0x1f34253830f05be 0x13ec3e481390faa) (w 0x18d617e85f88c67 0x6fc3eb843708ba 0x1dcc319847b090e 0x4e43ea84a709f6)) (q (w 0x10dc43246338f92 0x11ec24381bf0fae 0x1cc1ed87908c6f 0x1dcc3ef86370f5a) (w 0x1f5425384fb061e 0x13ee3e487cd0272 0x77431bc2df11ad 0x4e43ea863309f6))))) (q (q (q (q (w 0xb3c07041dd8f92 0x17442e987d7086e 0x143c17e8af081c3 0x149c230400b8016) (w 0x2ca4005879d0102 0xb7c2e781bf11ea 0x2ca448e89a48017 0xc443b985230e22)) (q (w 0x131c3ed84610756 0x2c149897f0f3a 0x38416f85cf09fe 0x4e43ea81dd0fa2) (w 0x4e43ea84390f92 0xc2c0f382488017 0xdac0618107116a 0x19ec4f189df026a))) (q (q (w 0x14438d88950c4e 0xb7c18787ad0bbe 0x68c0ee87d1091e 0x1f543e480730f22) (w 0x129c3b987cd0272 0xb044f281668103 0x1b4c013829500a2 0x1eb42ef871b0c4e)) (q (w 0x2041b48321061e 0x1f7c03987910346 0x4e43ea87c90e7a 0x1dcc24787cd0016) (w 0x2e0ee87d1094e 0x74c581813d177d 0x2cc3ed860d0af2 0x31406880c30f5a)))) (q (q (q (w 0x1c3c0db8a2f096a 0x3343c887cf0e7a 0x233c4cd82d7137a 0x22a42f685690e36) (w 0xb424785db0e22 0x3a013c7cb0bc6 0x22c2040c7cf0e7a 0x304422f84b50186)) (q (w 0x2e32059c3bd086e 0x121c4de8a2f0186 0x2043ed80b30fae 0x178c16b802d035e) (w 0xd9c01387d10f96 0x2c17887cd0fba 0x2ce1048606804f 0x8f2070c36b0fbe))) (q (q (w 0x50c32a81a7056e 0x74c1cd83990646 0x233c567899b0c1a 0x34406281b7112a) (w 0x26f4387871b019a 0xb43e7873d0bb6 0x1f4209ac7cb05ae 0x121c24787d71822)) (q (w 0x1f343ed80e1026a 0x4d601381bf0016 0x1f5c21b800d08b9 0x1f2c16b847b090e) (w 0xa42006c1bf0016 0xe640d384050c26 0x31406888a50736 0x1c3c0db82d7137a)))))) (q (q (q (q (q (w 0x1c6c44a8acf119e 0x38409cc02d0bb6 0x1c6c467899b03e2 0x1cf409a800d0bb6) (w 0x1f2c3e6802d0f9e 0x1dca006c0270016 0xdb40b54027862e 0x1eb4006802681c3)) (q (w 0x1f5418b807a801b 0x1f7a006c7ad001a 0xd4c41b4027983a 0x2ddc5a782d905b6) (w 0xc5c3d6413585e6 0x65c2cf868482d7 0x10dc1eb811f0ac2 0x315c1e4822f181a))) (q (q (w 0x44287820d0462 0x41c11a859e8023 0x1b5c26b846b0d0a 0x158438783cd01fe) (w 0x1f4446983d70bb6 0x10bc21b83c90fae 0xb9c005802d0b92 0x5ac03d87d50fbe)) (q (w 0x2da208fc7ad001a 0xa3c552803905b2 0xb42c9859f0a7e 0x1f3c37280151666) (w 0x315c27f80110ee6 0x1c6c467870f0dee 0x1ec3ea85570bb2 0x1eb400687df02d6)))) (q (q (q (w 0xcea00ac00b005a 0x22aa004c00902a6 0x3342ae83bd1746 0x17141e682f50fa2) (w 0x121c016846908da 0x54c1548ba082a7 0x46c05d87d7066a 0x2c2c1328c0d020e)) (q (w 0x1b5c46780150012 0x155c2ec870f0e36 0xb9c005802d023e 0x1f7c00883890ee6) (w 0x340b5807b0faa 0xaa459940158f5a 0x86c009800904ca 0x1f7c1c48011002a))) (q (q (w 0x1f5400682e70f5a 0x22e2004c16b00f6 0x10dc16785cf0a1e 0x150414e822a802b) (w 0x7843ee411b8a7a 0x1f3c0f481bf0f22 0xa2a08fc48f005a 0x10dc08f832f173a)) (q (w 0xbc423d84870fae 0x1f543b9800d0016 0x243ed816b00f6 0xa7c14b8398823f) (w 0x1f34040800a82a7 0x243ed816b0ee6 0x2e8c297408187ba 0xb415b818d0346))))) (q (q (q (q (w 0x1d0c04b83fa832f 0x27440c682d90406 0x26f417d8131026e 0x3340d1839d114a) (w 0x189c46787cf0f22 0x69e01685db0e36 0x65c0d3834f004d 0x2c3e680810fba)) (q (w 0x1ec3b9800d05ce 0x47c00487db02d6 0x2061678b3c804f 0x340cb8c17034d) (w 0x1f3408f807b0faa 0x1dcc00580090fb6 0x106c28e400d82d6 0x11bc2bb85bb03e2))) (q (q (w 0x1f7428c8aa513de 0x233c48e88a9001a 0x1f44291871b0e22 0x1dcc00487db004e) (w 0x2c016873d02d6 0x25414d81668013 0x2d242788a9b02fe 0x19ec6128af51422)) (q (w 0x176438d8895119e 0x1f34005802d0e7a 0x2a9402a400d8012 0x1aa43578a230c5a) (w 0x7ac20983e50772 0xa7c12385a90b5e 0x6a2013c3530536 0xf4c134865f0252)))) (q (q (q (w 0x233c01381ab0426 0x5fc38b863f0cf6 0x225427880951536 0x9e01685d90e36) (w 0x2e9409480c90959 0x2b344cd85870356 0x25454d817f119e 0x176438d889509e2)) (q (w 0x1f340058009005a 0x2c5a03dc73d0f9e 0x1c243ea87d703d2 0x2e943c880c31706) (w 0x1f3c39e83d304d2 0x233c38786d7005a 0x11ac3eb411f8e36 0xb9c62b89a9085e))) (q (q (w 0x36459d416b8086 0x190c087816b0faa 0x198c0d4839d07ea 0xf9c1f08543023e) (w 0x1c3c37b86d70fb6 0x3401387111126 0x16bc57587cb0f9e 0x7ac38b863f053e)) (q (w 0x1ec0b3829b048e 0x13c404a817f0e7a 0x19ec57a88951536 0x1f3401685d90e36) (w 0x9e3b9800b0012 0x12841de8a8d0a69 0x2e0c17a87d50186 0x15431483f505b6)))))))) (q (q (q (q (q (q (q (w 0x1f3c3b980270fa2 0x2bac467800d0fb6 0xa6c12381eb03ce 0xa7c2d485690cf6) (w 0x5fc39e807b02ce 0x225454d84f1012a 0x1c5c31f8af50e36 0x1f3401680090bb2)) (q (w 0xfd436440278016 0x7ac0138aa500a2 0xa6c14f824715d6 0x1f3c39e807b02ce) (w 0x18fc33d88cf15ea 0x25454d817f0e2e 0x176438d889509e2 0x2400587cd005a))) (q (q (w 0xe4c2418b42804f 0x258c2c987d707ae 0x7a40e585af162e 0x1e4420e83dd013a) (w 0xbd43ea80c30192 0x233c39e82db1706 0x1c5c31f87190d6e 0xa6c11384f102fe)) (q (w 0x2bd433d80270496 0x176438d88951536 0x1f34005802d0012 0xeac1f5407b8ee6) (w 0x16bc2b4853b0a6e 0x8b404e87130066 0x1854336823d083e 0x1cf41ee807b07ea)))) (q (q (q (w 0x343ed82430f9e 0x1c5c31f87190d6e 0xa6c56c84f102fe 0x79c44a8a9b0496) (w 0x2bd4013824d03f2 0xb42ec871b0cf6 0xce00580090f9a 0x1a543ee818306e1)) (q (w 0x1f545c183f512b2 0x16c43c885690a5a 0x1f3c39e809d034a 0x5fc38b863f119e) (w 0x1c6c44a8a9b09e2 0x1f4418c802d0bb2 0x1f3c39e87730066 0x5fc467800d0fb6))) (q (q (w 0x92c14d8ad909e2 0x9340fc88951536 0x1c6c33d8af5004e 0x243e6802d0bb2) (w 0x2bf4202400d8016 0xa6c0fc800d0067 0x9c125824d15b2 0x1cf42788a9b02fe)) (q (w 0x233c44a8af50f9e 0x242ec871b0cf6 0x2600587cd005a 0x79c06184b50bfd) (w 0x233c4cd88af1262 0x2e38888a90e36 0x116c061847b137d 0x78a006c02d08c2))))) (q (q (q (q (w 0x9e5f683d3168e 0x2403dc2091341 0x32617488fa8013 0x1f7a087cbe91335) (w 0x17840f140098012 0x5ae17683ba823f 0x147458785010b35 0x69e287898a832f)) (q (w 0x1c4400588a91191 0x21d20eec5e30bb6 0x3c4231420d835e 0x8ae4ae824a8437) (w 0x8be21b82cf08b9 0x2d62118c19d07f1 0x15dc3888889123a 0x1e43a842358bb2))) (q (q (w 0x1e615381fd183e 0x91e21b82cf0b1d 0x53431e82e30025 0x3e44d68bbf0a56) (w 0x3e646d84d301ee 0x11aa124c2cf12dd 0x1094092826587fe 0x184a092c3e907da)) (q (w 0x179458183250302 0x15820c0c2d704ae 0x26340c08125079a 0x30c124881707ae) (w 0x233c35b82f5154a 0x7bc0ff81b70dae 0x2674387871b0e32 0xa243d9881b0bba)))) (q (q (q (w 0xf740ab848f0292 0x1fe416b880f0e92 0xd843f1802d069e 0x52600488f306b6) (w 0x5243bc80ed0bed 0x20520a4c8f306b6 0x5260a4818198c2 0x602124cb6b0f5d)) (q (w 0x10dc40b425791e6 0x2264215848710ee 0x3b417c87790d16 0xb5c26981570186) (w 0x2ca42b4834f0ff2 0xd6c1b087e30402 0x206a145c1af133e 0x20441ad828b0ae6))) (q (q (w 0x5240c0825706b6 0x1d942e741498012 0x95e01689d48303 0x2cfa033c1ad00cd) (w 0x2332145c02d0986 0x2a7c226428f865e 0xa5e1ac80088523 0xaa60a8858d0be9)) (q (w 0x1592160c33f0011 0x743ba42f98156 0x96a18cc7eb05fb 0xf3436b86f70e52) (w 0x9fc1e2425b8baa 0x1d543054323837a 0xcfc24287e0867f 0x22a429e85930646)))))) (q (q (q (q (q (w 0x176438787110dee 0x7a460887f10a02 0x7f446683cb0fea 0x7843f843238ba2) (w 0x17443fa87e51822 0xbb43f383230f26 0x11ec0fe88cd0fe6 0x121c3f6848f0fce)) (q (w 0xc8e3fb848d0fd6 0x233419fc3f306e9 0xd4e0df8b3d03fa 0x1fac3f383230fee) (w 0x121c246848f0fda 0xae4279432388f6 0x6bc18c4367952e 0x12d41174319850a))) (q (q (w 0xf262bf85a8878b 0x213a10ac2150011 0x4a1f3c783003a 0x743c343eb8a1a) (w 0xfe621c8b9087db 0x21ea1ffc5530011 0x39437644138afe 0x17444f5441b81ea)) (q (w 0x2fc05b8460889b 0xf5c2a8862e817f 0x116e21b843b0ad6 0x11c222fc9090011) (w 0x180421e84698c32 0x1de41ea8c1f06d6 0x1e0c1878771061a 0xb43ba878d0ba6)))) (q (q (q (w 0x139c234446d8ba2 0x1de4187877106d6 0xb43ba878d061a 0xf5423683930b92) (w 0x2c842e885d30f06 0x1e342e9878308da 0xb4e1be82d288d3 0x11d41f582df0b2d)) (q (w 0xb43ba85d30f06 0x174c3c182a70ba2 0x88c1ec89c688db 0x1e342e980a488e3) (w 0x9fc2a283fc814b 0xc2408e860b00b6 0x8fc1ea82a70aaa 0x1e342e98783014a))) (q (q (w 0x16e2e8846d08d2 0xc1c23c85110c05 0x174c3c180a50b92 0x1e3460f878d0ba2) (w 0x1e32052c5d30f06 0xc3c3b8411d8c0e 0xb43ba8489022a 0x1de41b5805b0efa)) (q (w 0x1e0202dc78d06fe 0x174c3c1805b1352 0x294016877505be 0x87c004405b823a) (w 0x1e340fe805a814b 0x2ca202dc5d30f06 0xd3424c411d8b1a 0x15c4004421f8012))))) (q (q (q (q (w 0x82417c878c860f 0x182217cc1510f1a 0x6641b583c114ea 0x225415f88c110e6) (w 0x176c38b863f0e36 0x25c4070437f805a 0x1dbc3bb894d08ce 0x162c1b1834d0f0e)) (q (w 0x233c104837f0012 0x11ec2ed871b112a 0x17d42fc856905f2 0xb4398877b02a2) (w 0x1e32070c7790f1a 0x3863ba80e100f6 0x38217cc2091739 0x15a42d443fd8ae2))) (q (q (w 0x12641aa8779057e 0x164c1fe800901c2 0x1e0c0fe8603014e 0x1a8c31f878d0152) (w 0xd543bc82bf0732 0xff400480e10932 0x188c294878288d3 0x11a43c081bf16da)) (q (w 0xafc1cc86a111ce 0x38424c83550ef2 0x2cc1b583fd0012 0x253c4e240e18f1a) (w 0xd7e1af800886ab 0x1b321fec2bb0011 0x92a234c4290382 0x3843c5446d8842)))) (q (q (q (w 0x9e454802688eb 0x11e638d8711119e 0x213c42b80791395 0x1e6246835911ea) (w 0x208440883531029 0x123c23d8079102e 0xd4c42d4079891a 0x23b45c8803c86b3)) (q (w 0x16a224ac495086e 0xff62b4858b07fa 0x282253c1cb1601 0xb145fd40a183d2) (w 0x10a4515822a858b 0x16a42d7857d07c2 0xf0c009422b858a 0xf861918774858b))) (q (q (w 0x22214c0f107f1 0xc5c3d940a18142 0x97e12f800889af 0x11ca166c2cd0011) (w 0x12fc54f44e7859e 0x315408f44f3805a 0x5bc20444fb8b12 0x1026488800882df)) (q (w 0x221a8c3510011 0xd2c004435d86ba 0xd5e1ab80088697 0x2213dc27b0011) (w 0x87400442218442 0x83e1078008843b 0x221a2c3450011 0x162c004434d869a))))))) (q (q (q (q (q (q (w 0xda613583688a23 0x892133c26b04cd 0xd8c004422584d6 0x986130800886c7) (w 0x22038c0710011 0xa0c00442cb8596 0x97612e80088507 0x22037c06f0011)) (q (w 0x1c5400445278e96 0x14ae50980088a53 0x22080c1010011 0x9ac57a452d8ed2) (w 0x14ee58680088a5f 0x2229ec9170011 0x261c004453f912e 0x15164f480088a87))) (q (q (w 0x222a9cb8f0011 0x25cc004455d9332 0x15c661c80088acb 0x222c4cc310011) (w 0x22cc004449b8936 0x157e2af80088b17 0x222c7cbfd0011 0xe14004459791fa)) (q (w 0x17561358610870b 0x222f2cbad0011 0x9ac2db45f79292 0x17fe46f80088b6f) (w 0x22300ca250011 0x14c4004460b95de 0x5960b280088a63 0x220b0c1610011)))) (q (q (q (w 0x24fc004406d80da 0xbbe17780088c23 0x22309cb050011 0x9ac07c437786ee) (w 0x526135814881f3 0x2372004c0790011 0x1f43cb4079841e 0xd7c47a407d9266)) (q (w 0x9ae1f6881a841f 0x16521f6c21d0ad5 0xfb418045958586 0x265c23083ed8bee) (w 0x188e13588528c33 0xd461a283510ff1 0x52622181490b11 0xb9c19a818f0481))) (q (q (w 0x1df400e8834831f 0x1e2c00e88548483 0x18be1bb880c8c5b 0x18ce17d88af03e6) (w 0x20419b83ab07e1 0x238c37543f1859e 0x3d407b80e50fee 0xab40e1463b8186)) (q (w 0xb5c4be815c8c7b 0x42418687950f26 0x2a3c14b87ab0ba2 0x12342ee8711123a) (w 0x18e412187a50ba2 0x424189878e8213 0x191e0a88b188213 0x192e1ca8add0931))))) (q (q (q (q (w 0x4fc4e2831d0f1d 0x1e9c38d88cf0886 0x42429e831d85ae 0x191c3ca864b0f26) (w 0x191e18b878e8213 0x1c6c467813f138a 0x192e16b84430f4e 0xb3422281eb0f1d)) (q (w 0x22a43cc87351116 0x36c4cd85e30e22 0x1e9c38d88cf115e 0xb5c09f81c5063a) (w 0x233c08487a90886 0x63a09fc7a70e36 0xdcc31c8121183e 0xb0409f87950f56))) (q (q (w 0x6ca0c7c13f0f2a 0x4fc3ca82c10a52 0x63c08487a9059a 0x1e6439a87a70986) (w 0x1e4a084c1090f52 0x426084813f861a 0x133a0c7c3110f25 0x1dba160c2c3174a)) (q (w 0x1dba18ec01d0622 0x4243cb801d062e 0x11160cc8ada86e7 0xcda31cc38f0165) (w 0x17c13f811311b2 0x10c422286390116 0x1c3d0804108fe 0x3f400e876f050a)))) (q (q (q (w 0x1e08487970f56 0x170c284837b05e9 0x3fc12d8a3d030a 0x127c3d0843109d6) (w 0x1c3cd803d0912 0x1e6439a83730f1e 0x1eac00e876f0ba2 0x1c6c467870f0dae)) (q (w 0x1e5c3d387111126 0xb644ce40078212 0xacc5f1404183d6 0x1dbc003818e80bf) (w 0x1e0848797003a 0xdfa034c0690f51 0x309432340fd8412 0x1dbc3d3871b119e))) (q (q (w 0x3fe3ca8797003a 0x3fc14b81c70f4d 0xa5a07fc4990f2a 0x4263ca84990c96) (w 0x2a6c56684ad15ad 0x1433884f10586 0x266c5c180db03d6 0x2254467867b115e)) (q (w 0x157c3d3878f0e36 0x4243cb8365003a 0x1cd417880ff0f4a 0x12643ca80070f32) (w 0x1e4c18e8adc800b 0x1a2002c499000a 0x1eaa034c0050bce 0xd3207fc0051466)))))) (q (q (q (q (q (w 0x1e3c16180ff09ba 0x1e4c3d3871b062e 0x1400e876f00d2 0x233c4be89b481ff) (w 0x1e5c18983150ede 0x1e4c3d3871b01fe 0x10c330406980d2 0xd0c4d982e700d2)) (q (w 0x1400380ff0f2e 0x78c1608646800b 0x22a45c18bf1168e 0x1e9c38d8711119e) (w 0x143d487990e6a 0x78a034c121005a 0x2e0c5f88b470056 0x181c13c852c8057))) (q (q (w 0x1e541bc81c50202 0x1e6439a88810306 0x1a43cb80050f52 0x71426182cc81ff) (w 0x1e5c3d380ff0f1e 0x1ea43cc873500d2 0x14b40804069800a 0x6cc189878f1102)) (q (w 0x1c303807504f2 0x1e5400e879706f2 0x1e9c38d88cf115e 0x1dbc00287a901aa) (w 0x26a002c7ab00d2 0x1bfc0d480770b36 0xa34155817f0cca 0x2fc45a38399073e)))) (q (q (q (w 0x4fa003c57f057e 0x140c74069800a 0x1a43cb801d0ede 0x1c6c44a8366800b) (w 0x158c1db819680d3 0x7342cd87a50806 0x144023879b081e 0x19bc37f86c715ae)) (q (w 0x76403f82130d4e 0xc443b78afd0892 0x13c41cc8acd06de 0x2254002879f0e6a) (w 0x1c4448e871b0cf6 0xb0c3d387170c7e 0x144ad879e80eb 0x1e5c03a879480ff))) (q (q (w 0x3fc1a2807e81ff 0xfac130843280ff 0xb8417f80e70f3a 0x27dc5e5410980da) (w 0x16c45508b5b02c6 0x15743d281138aee 0x1c1c12680ad00fe 0x42429585f703ce)) (q (w 0xb0c07f834500da 0x19ec002879f0e6a 0x18fc388891d0e36 0x1fe3cb87a70e2e) (w 0x1fc07fc30f0f1d 0x1d603a80fe80ff 0x143d487890c69 0x1e6439a82508213))))) (q (q (q (q (w 0x1e9c38d8895000a 0x76c487413f857e 0x143417181090602 0x1e5409f87a90692) (w 0x4263cb807f00ea 0x88c3d28c090ab5 0x1e9c388891d000a 0x8942b5897e82c7)) (q (w 0x143cf878f02c6 0x15ac0c387a482c7 0x79c0b182170432 0x424170879d0602) (w 0x1e5409f87a90692 0x1e7c3cb807f00ea 0x1e9c388891d000a 0x4e41b681d680eb))) (q (q (w 0x1e7c174898280ff 0x4a406e4109800a 0x122c126801705b6 0x5e0f98be5117a) (w 0xb0c54d892509e1 0x2b438386130ad2 0x1e7c3cc873501ba 0x18fc38d8895000a)) (q (w 0x7e40f587a70e2e 0x2b5a094c24312fa 0x19b4027c077009e 0x198c0bf83f50352) (w 0xbd413484e505b6 0x22543cc87351536 0x1e9c38d867b119e 0x4a43cb80750f26)))) (q (q (q (w 0x10c0fc81eb0212 0x1e7c16185490f36 0x1e4c121897d000a 0x4a63cb81e700ea) (w 0x4a409cc121063d 0x1e52094c0750486 0x1ea42b5888b0302 0x5942af89a70ad2)) (q (w 0x143cf80430a0e 0x4243d387111152 0x58e20883f6827f 0x61611a81818be6) (w 0x143cc85770a32 0x1e9c38888a9005a 0x1ea41a6895a830f 0x65e002879f031f))) (q (q (w 0x2a94567895703ad 0x65c3ca831701c2 0x1e6439a81870f52 0x1e9c38d88cf112a) (w 0x1e4c09f87a50f1e 0x4a43c7879700ea 0x173c309856a8253 0xb542df85ed0ad2)) (q (w 0x10c2cb87a905e6 0x1c4445480050f3e 0x4a44cd87950212 0x1e4c3d3871b119e) (w 0x4a4237413f80ea 0x4fc3d280750f26 0x4a44cd8795032e 0x1e4c3d3871b119e))))))))) (q (q (q (q (q (q (q (q (w 0x10e44bf412980ea 0xb54002879f027f 0x1e9c38d88cf05e6 0x1c2c3d241878f26) (w 0x247438d88cf030e 0x61e3c987a70e22 0x5fc04e829f0355 0x21cc27285b10b52)) (q (w 0x1c1c0568615057e 0x141c0218569134e 0x8043c787a50dd2 0x79c0f981ff03de) (w 0x18fc0848129030e 0x1e9c38d8717112a 0x1e6439a80750f26 0x1d63cb80050f3e))) (q (q (w 0x16c421186210f55 0x10400b409d8ad2 0x274594879e802f 0x1439a82e50f52) (w 0x13940cc87990ba2 0x1e9c38b863f057e 0x6aa020c0750f2e 0x5a04ec41d0db2)) (q (w 0x103460740178572 0xafc172410987ee 0xe120c3c5d10253 0x143cf87a916de) (w 0x27cc46387a0832f 0x13fc056860d03a2 0x1cd406485cf0e0e 0xf43cd85150f32)))) (q (q (q (w 0x143cf83c30eda 0x90c002879f0872 0x1ea42b4888a8193 0x6ce10a86010a6a) (w 0x118423d81dd16dd 0x17440d985c9151a 0x104002879f00ea 0x1c44454830f0f26)) (q (w 0xef406441b38f4e 0x266c00f87ab0366 0x1d4002879f115e 0x1bdc18787930082) (w 0x1e9c38d88cf0e1e 0x2eec15e8bd8803f 0x22a40028799168e 0x233c17a85bf0e22))) (q (q (w 0x1202064c7a70e36 0xbcc2be89f303a2 0x17bc4c285f30b76 0x1e8406884eb0212) (w 0xf424785830192 0x1e7c3cc87350f36 0x1adc38786f7000a 0x1c444548b470e32)) (q (w 0x1e9c38d88cf154a 0x65c18b876f0ae6 0x1d400f87950f56 0x1e4c02080050f3e) (w 0x1040cb401f861e 0x1e3c5e487a68193 0xa1a0cbc797003e 0xdc438986990afa))))) (q (q (q (q (w 0x22a45a382c300ee 0x8ac02f41b382fe 0x59c14f829b0452 0xb0c33d85d10366) (w 0x4e444a84f102fe 0x1c5c31f86f70e22 0x1e9c387871b05e2 0x1e643cb80750f1e)) (q (w 0x3240cb83210e6a 0x46424a405f803e 0x2b3456780328193 0xce4cd81f903d6) (w 0x1e6c275848308d5 0x12841fc41398ba2 0x2bc05887a10272 0xcc3b780dd0192))) (q (q (w 0x22bc4cd81eb03f2 0x1e6439a805f0f2a 0x1b5c002879f00ea 0x1c6c46788950e1e) (w 0x1e5c00f878f0f4e 0x70436f84bc80bf 0xc443b78acf15fa 0x1c6c44a8acd0e6a)) (q (w 0x222c2f185ef082e 0x185c3d387111152 0x15743ca82df0602 0x29400f878f0f2e) (w 0x10402f8793000a 0x17e21c8c56803f 0x1c6c46788af0f2a 0x1e7c31b87930f4e)))) (q (q (q (w 0x1e82057c0c3000a 0x1e6c01e88ed13e6 0x93c29b83bd08b2 0x9ec60682a5044e) (w 0x113c05b80b9016a 0x2c61c480050f3e 0x2d625a8bbb16dd 0x1e6c20b83c70219)) (q (w 0xb3c0d785ed0f42 0xbd45dd85bf0b8a 0x2d42c78c150f52 0x2c438380ef0ede) (w 0x233c45488af0f2a 0x1c6c38886d70dee 0x1e743c987a70e1e 0x2bc27f85c90a1e))) (q (q (w 0x1e7c03a85d10f32 0x7c0618041000a 0x69c3ca40af8f56 0x1e9c38888a91116) (w 0x10e42b4801f0f3a 0x14443d480050f3e 0x1e4a058c041015e 0x14443d480b101a6)) (q (w 0x7c06180af0ad2 0x7e03a85d10082 0x7c3d2860f14ad 0x63c3d387111152) (w 0x1e7c06188af0f2a 0x1e9c38d88cf000a 0x2ca42b48b268083 0x1404002879f0f52)))))) (q (q (q (q (q (w 0x247400f87a500ea 0x1e4c02087a70e22 0x10400f88ea8083 0x2bc0c0851c815f) (w 0x1d428080050f32 0x22a40208519123a 0x7c3d287a70e22 0x179c570895a8083)) (q (w 0x2be02080050f3e 0x1e741308a310f55 0x222c0f387950a56 0x7c3d28075127a) (w 0x1ea43d387111152 0x104002879f015e 0x1ea400f87a50aee 0x12143ca4005815e))) (q (q (w 0x2bc3d48005068a 0x1043d387111152 0x1e92002c01f0f4a 0x106002801f0af6) (w 0x1e4a057c66f0235 0x1041828a9301fe 0x1e9c0028711123a 0x1600f87a500ea)) (q (w 0x1200fc41707ed 0x2932002c7ab00f6 0x7c2f64041859e 0x15e6128056803f) (w 0x95455087010459 0x19ec48e81891626 0x15ec0fb871b0e22 0x1c142d484fd00eb)))) (q (q (q (w 0x15ec15d837d127a 0xd8407c40b183ee 0x2b4089824c816b 0x301c036801303ce) (w 0x222c002880d0aa6 0x2474454863f0c3a 0x1c4438b88950cf6 0x21c427e85770e36)) (q (w 0xb0c221876b041e 0xc443c6830f0f8e 0x32618787c70162 0x215c00e83110f19) (w 0x12064c86d0192 0xc3441040d38376 0x3e6557800481df 0x29a2064c0c901dd))) (q (q (w 0x140d189ed0ae6 0x208400e8857016a 0x1e340648409092e 0x3be6088860816b) (w 0x179205ac3110169 0x208400e885700d2 0x20c43b5878d061a 0x2d443884fd0192)) (q (w 0xc44002830f0f8e 0xc4430e878c80d3 0x2254034830d1042 0xc3c3e384fd0e36) (w 0x1dac23c84fc80d3 0x2d603487f71062 0x1ae15d81f300d5 0x1ac05a853d10e1))))) (q (q (q (q (w 0xb42ec871b0d06 0x147a035c0690fee 0x24740fd85030976 0x32601685d90e22) (w 0xa7c20784250b5d 0x2f4416184f1083e 0x21b403588211536 0x1c5c31f88950192)) (q (w 0x20c43b583d30d96 0xb42ec871b119e 0x2952035c0690fee 0x251c1738385069a) (w 0x107c566829b101a 0x225454d84f106d6 0x20c43b583d30cf6 0xb42ec871b119e))) (q (q (w 0x2d443880690fee 0xd0c1298b2e8193 0x7cc2b7880d04de 0x1a43fb89c50576) (w 0x233c06488210a7a 0xb42ec871b0d06 0x2d443880690fee 0x233c3b583d303c6)) (q (w 0x1fdc01685d90e36 0x1ae035883100d2 0x15c5a7834d11a9 0x1ac43680b103f6) (w 0x1c6c46780b510e2 0xb42ec8711123a 0x9a02bc0690fee 0x15f40f1402790fe)))) (q (q (q (w 0xddc406888b021e 0x20c43b58881168e 0x1c6c46787111152 0x1403487f709fa) (w 0x30c0e5842680d7 0x13f438d88cf0c66 0xaa058c0690fee 0x1a43fb88310ed6)) (q (w 0x1c44454871b119e 0x2c442b40b589fa 0x14035878d016a 0x27141a0880c80d7) (w 0x15c06988208163 0x1c6c46780b0816b 0x1a43fb802d0bb2 0x2c602b8821000a))) (q (q (w 0x2c41bb84cb018d 0x1ac4388149016a 0x28d402b80051042 0x2c662085f880d7) (w 0xd3c406894f1335 0x140f9802d0162 0x2c602b80690fee 0x1a43fb888110e1)) (q (w 0xb426740b18162 0x2d609081fb0586 0x15c03487f700d6 0x21c41b184aa8193) (w 0xc41e188570056 0x20c43b5822100b2 0x1bc0da80690fee 0x2e940bf81aa8063))))))) (q (q (q (q (q (q (w 0x266c56689351536 0x1dac056849b101a 0x233c44a82c31062 0x1fdc01685d90e36) (w 0x5fc20e405980d2 0x203456689351536 0xc402c86eb0aca 0x2340428083036a)) (q (w 0xb0c09080050ed6 0x22a438d88cf112a 0x1fdc01685d90e22 0x974349403180d2) (w 0x89c23640598476 0x16404581170616 0xdac018867b0242 0xb0c49a8a9b02fe))) (q (q (w 0x266c0f38895159a 0xb42ec871b119e 0x21c2018c0690fee 0x2b406e81830ae2) (w 0x7e40f580310dd6 0x20c43b5899b0b0e 0x5044678121000a 0x1fdc01685d90e36)) (q (w 0x159426f403180d2 0xdac018880d0696 0x1c6c44a80051536 0x1a43fb802d0bb2) (w 0x21c401588568063 0x20c43b5858b05de 0x2a02cc0690fee 0x222c42b85690786)))) (q (q (q (w 0x1fdc418876b0306 0x203438888a900d2 0x215c076803100b2 0x22a42b888710056) (w 0x176438d8711119e 0x1fdc01688310ed6 0xaa005c00500d2 0x2c436402b9152)) (q (w 0x1ac02b80b10192 0x7426488568017 0x20340cc85448063 0x13f202cc033073e) (w 0x162041c87f0e22 0xc416188310ed6 0x215c03487f70c76 0x239c27e4031803a))) (q (q (w 0x1404180310d42 0x23c4b6880c8063 0x20c4049857b09a6 0xb0c00e8857000a) (w 0x15c005878d0062 0x16603487f700d6 0xcc4061836b1145 0x20e173834f086a)) (q (w 0x20c406802d06a9 0x1fdc3c6801d10ae 0x10641fb408380d2 0x1a0439382730be6) (w 0x104c345888d0bc2 0x272042c57f05e6 0x2bf45ee819f0532 0x233c34188730916))))) (q (q (q (q (w 0x16fc2f6872d112a 0x20c438857f010a 0xc40f9805910da 0x2c3c6801d0586) (w 0x1dac02b800500d6 0x2e03487f71062 0x1f1a018c0cd0009 0x208202bc00b0626)) (q (w 0x7a400240598626 0x20e0058a1680d7 0x1425782010c5d 0x2e5424e846f1042) (w 0x1fdc418876b001e 0x15cc42b408580d2 0xf74042886d003a 0x21c43e380590f1a))) (q (q (w 0x442042c00b0106 0x5940cd8133021a 0x7fc4eb80490ad2 0x17143228a410bda) (w 0x26f417d81e30b7e 0x20c43b580cd17da 0x1c3c36b883f0f8e 0x1c6c4678aa50c4e)) (q (w 0x176c38888a9168e 0x1fdc016808514d2 0x20c3c6887100d2 0x6641f8408d8016) (w 0x183443089d70092 0x17b420b857f021a 0x289c2df85c505b2 0x1b5c418876b137a)))) (q (q (q (w 0x1c6435b86270e1e 0x2d1c38d88cf154a 0xb42ed87111152 0x7a443880690fee) (w 0x149c0de85448093 0x17cc49884fb101a 0x21841e681090bde 0x1dac06180d1045e)) (q (w 0x1a43fb8aa51062 0x23e00281e90886 0x20fc047804905f5 0x1c6435b871b119e) (w 0x176c38888a9168e 0x1fdc016808514d2 0x20c3c6887100d2 0x23400285150016))) (q (q (w 0xf5c0a080148093 0x10c2838561134e 0x2c3e381e90092 0x560468005010a) (w 0xa2c54e85cb1369 0x1dac28a801510ae 0x1c44449800b1062 0x176c38d88cf154a)) (q (w 0x1e34016808514d2 0x1a43fb88710106 0x13a41d681e2802b 0x54436846f046a) (w 0x233c4548aa5168e 0x29a42ed871b0e22 0x20c3c68085107e 0xb4418876b10e2)))))) (q (q (q (q (q (w 0x162200ac0690fee 0x21b403487f70402 0xa541fd81108093 0x229449a813113a2) (w 0xc4c41081a315f6 0x2c3e3802d019a 0x1fdc55283f50c86 0x216418876b00d2)) (q (w 0x208400e804910ad 0x189c04280050626 0x543e38b950e36 0x21b410181f10016) (w 0x46a024c0690fee 0xf3c14783d50a02 0x121c534885710c2 0x12423d848d091e))) (q (q (w 0x186c1fa86b50cda 0xb4418876b154a 0x1bdc10181f10242 0x1fdc0058b950e1e) (w 0x2032024c86d00d2 0xb5c2b481bf0b1e 0xbcc5a7870b10ae 0x2e54388891d136a)) (q (w 0x21603487f7002a 0x2360028c4112d9 0x12643680490109 0x1f1c02483170f19) (w 0x1a43fb898f0016 0x20340d1808c8093 0x2ca428882b11182 0x20c43b5801d10ae)))) (q (q (q (w 0x1a603487f7005a 0x543e38a6900b2 0x2c041878d0092 0x121c0df80ee8017) (w 0x208400e806910ae 0x1e34024801500ae 0x116a005c00b0106 0x8e40218557134e)) (q (w 0x1200ac5610a0e 0x15940024049982e 0x16614b849880af 0x12034c3570009) (w 0x6e4002408381da 0x23659a8004810b 0x1dc2047c02d0bb9 0xc343d940938622))) (q (q (w 0x27400e8092813b 0x1eec0398004815b 0x1f02039c00b015a 0x1dc421480b183c2) (w 0x1ed424184870f6e 0x1cc23d80ad0f76 0x1eec176822e8193 0x15cc05840dd815a)) (q (w 0x3c43b8848f0f6e 0x1ed406487bd01ba 0x2c603980ad0f76 0x1edc08c848f0ee1) (w 0x7f421b87c309ce 0x174c00587bd0b06 0x2c605687bb0162 0x123c3db83530015))))) (q (q (q (q (w 0x1f140df89010ee2 0x2b43dd847b0162 0x121c58087708193 0x2b43dd80c90f7a) (w 0x2c605887c508f6 0x174450381710f81 0x1c6c0618b8a8193 0x68c06485db01ba)) (q (w 0x7f42738771020e 0x2b43dd84370622 0x1f142f180730162 0x1c42064c2df0016) (w 0x1ef42e985db0a96 0xdbc1b680b10192 0x1ce43da80730f8a 0x30c0d18aba8193))) (q (q (w 0x7f4117877108e6 0x1ef421b8311059e 0x24c42ed84b50ba6 0x1a84454864d11ce) (w 0x1eec00580c90d3e 0x1f140588073015a 0x167410584328193 0xb3c0fe804110ca)) (q (w 0xc943de8253086e 0x16e42e885d30016 0x24c42ed82df096a 0x1a840db88a911ce) (w 0x2b43dd869d0d3e 0x1cc0ab83690162 0x1f142f18321072a 0x278c04940dd8192)))) (q (q (q (w 0x32603980c901ba 0x3241af815f0125 0x1dc2049c0730162 0xd14039831102da) (w 0x2c63db80930f62 0x2c3e185830f79 0x177c2ec84870193 0x1c6c44a85d481bb)) (q (w 0x2b43dd877101ba 0x24c3d8834500e6 0x2882039c3110162 0x1cc04e4093890e) (w 0x27607b800480e7 0x2d6a056c0e502b5 0x186418083ab03ce 0x2ce059800a8163))) (q (q (w 0x2a06ec2090015 0x2d1440f40ed8c0e 0x21fc18d40ef8fc6 0xa34332891a81ef) (w 0x15fc5a38bf11226 0xe641cf817f0e06 0x1cc43bd80f70d3e 0x2db42cd40ff857e)) (q (w 0x26c04882710ace 0x1c0c261857f00ee 0xafc07b869f073e 0x2e0c62a86fb0d06) (w 0x233c62c877b0e62 0x6aa048c0ff0e5a 0x1c0c2bf80910922 0x1a7c1cc839f02fe)))))))) (q (q (q (q (q (w 0x2e0c62a82bf01ee 0x233c62c877b0e62 0x2463c580ff0e5a 0x204204dc3e7102d) (w 0x743dd40f78482 0x121c4a140ff8f66 0x22dc14841098402 0x1fc41f08248821b)) (q (w 0x44625f89b4821f 0x281a089c62d103d 0xf843fa87e10bc6 0x334035822e822f) (w 0x1424379411b8186 0x4ce2c1800a8263 0x295c09780191481 0x78c0d180cd16aa))) (q (q (w 0xbd200cc48d07ee 0x8fc13e41398236 0x1b0c19780408283 0x272c21b847b182a) (w 0x2d9a020c12111a6 0xf414941498bc6 0x10dc020800b0b06 0xbb409088d31396)) (q (w 0xbdc002403d9396 0x36425c8bba8083 0x143c108892c82b7 0x5960bd800482bf) (w 0x120b6c3890015 0x72c28d41718662 0xfb2078c0f10872 0xe620bdc45d163e)))) (q (q (q (w 0x60615c8a1d0d3e 0x54c14d8ac5081d 0x2dec5fb86cb03b2 0x90c161811515b6) (w 0x19ec467889515f6 0x176c38b863f0e36 0xb44303418f805a 0x28453880130c16)) (q (w 0x65e0f485650696 0x55c00e85770309 0x176c38888a90a32 0x22a43074185805a) (w 0x66e01685db0e22 0x66c4de81850061 0x66e1d18234830b 0x4e20c2c02d030a))) (q (q (w 0x16fc3ab875b119e 0x2e545b3800f0e36 0x123c243802d003a 0x3e016819b030a) (w 0x15941a5860b0d35 0x178c16b8446830b 0x2b40c2419b805a 0x16945af40ad8696)) (q (w 0xfa4092818d137a 0x2b441188290332 0xe9405081af059e 0xe8c00180010e9a) (w 0x1c4445486d7080e 0x66c3fd87190d6e 0x7a401685db0e1e 0x52050c01d104e))))) (q (q (q (q (w 0x1ed425e86db015e 0x2842bf88810be6 0xea400183a502ae 0x20b400e88270802) (w 0x22a438786f7001e 0x28601685db0e22 0xa5410386690479 0x63446082fb13a2)) (q (w 0x68c066861d114a 0x233c31380a1000a 0x176c57d871b112a 0x43a6800f005a) (w 0x15cc01e40018006 0x20b40008003891e 0x600e8827001e 0x18c1e681d104c9))) (q (q (w 0x22a4622406384c6 0x28630e89350d3e 0x2b60168b4b0bb1 0x1372057c2b905c9) (w 0xd2c00241258572 0x2c157803a830b 0x1ee03d800a8077 0x39607a80e50e6d)) (q (w 0x3820d9c0fb1079 0x17fa0dcc03b003a 0x120ddc5650466 0x71e0d181c58b12) (w 0xd4571894b025d 0x18442c84035806e 0xadc0eb8acf0b12 0x2d3c5658935006a)))) (q (q (w 0x233c313891d154a 0x2e5438d8711112a 0x131c2fa8569005a 0x18441484035838e) (w 0x1c6c4678589000a 0x17d4288802d0bb6 0x300a01bc4c701c2 0x123c243803d06a6)) (q (w 0x2c01a803708f6 0xd626380e10bea 0xde2df811b14ad 0x150455281530071) (w 0x1bdc44a88cf089a 0x7c4101870f0e36 0xb45b6893d03f6 0xe6280800f105e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,562986791423352857),(1,125908376297497),(2,1277980),(3,517290348698313159603583503091792903110680),(4,9334453368947164413977),(5,254),(6,8117526774614707314738),(7,563005483121025049),(8,77077470568587905172005016),(9,10872832132),(10,125908376952934),(11,3568538508824167202913586719861235036570484742),(12,3434695894438824843495153533506389625941442566),(14,5704785945),(15,940872213290234952763604221980),(18,574473397201542202150809305240),(19,126035128678110234067312646),(20,125357748953229),(21,1032535084664186336395477196806),(22,974901),(23,933444572279579254040194949126),(24,85765463941141),(25,6491133664182408696024939721072646),(26,9335011851584909254700),(27,968391026127839257),(28,623954424597445434770677211161),(29,14227767361),(30,109957136056345),(31,68726255165481),(32,1810460),(33,15369789542),(36,139102516633628),(37,999917328870744262),(39,89471357796405197532373009),(41,6653284008937552151285808593305604),(42,9740205143287027277828),(43,102815276302364),(44,16980123692),(45,10201522200),(46,563005484664651812),(47,15168348347),(48,70125113921492577663877265),(49,3813588060338743988819761282843044261207785476),(51,11678261405),(52,106115556016156),(53,14832803868),(54,959369537114906668),(55,86321394720812),(56,86321126219820),(57,103915996905512),(58,13909344987217511424041),(60,887308643468460076),(61,193),(62,7707791073072111377418139315167276),(63,1126307422886402106929430458661489667960094726),(64,120960709206212),(65,117108257234972),(66,10805780508),(67,131406874599526),(68,968384432145981542),(69,11678236816),(70,16980082716),(71,25233653813),(72,76167934828761751721713688),(73,25233645593),(77,963886881375977558),(78,117110136283164),(79,7859159754945089142931),(80,309515537596583263017933971481),(82,125906229436460),(83,2072812),(84,391859901187997744),(85,122060556402833),(86,6778429485),(87,309520676232373977981194149894),(88,59155108469960842639329644044775890988),(89,190),(90,5645158585855172223004),(92,855787295843983507),(95,990909029164474515),(99,8117522257818525302825),(100,7859218291292333850664),(105,12953329692),(107,103367511472574634396368969),(110,223),(112,16979787800),(114,9298118368941223092348),(118,1818814),(119,9298154425228381814848),(120,14295670937),(123,954873085051469896),(124,16980025372),(125,328798509677707289),(126,77077138054262184720375853),(127,954868685393428505),(128,53198639584143957704482860),(129,68727664771160),(130,1657385142790397997),(132,3984951631315940515865),(133,31240913380765589101129951235070679341565734862852),(134,68915634438302421009801241),(135,564555065774806678957172621357),(136,531471488830963737),(137,1135023667216056444),(138,48382874206249),(139,9297996781646552801332),(141,968391021429989397),(142,139103523479597),(143,1783494180170465346),(146,130868618288728712417607704),(147,14021128846212858224676),(148,37783285672897214109032454),(149,8620291507128921894876293739184132),(152,13208400238161615429667),(153,14430150854),(154,881506398985921727018633035782),(156,11364162740426513989657),(159,125908377026662),(160,1071984269831037030),(162,544758907139085297784979890212),(164,68727396409403),(168,2072797),(169,175929310060591),(172,7646770497895939762241768792465414),(173,1878069769794920477),(174,4353814436504194547737),(175,8560320691627378516131),(176,97318121750572),(177,3911128624575889817628),(178,8117414157133011845148),(179,2324550987356571828230),(180,14611532742963090702365),(181,122060287942816),(182,1564859),(183,11419163618628244613593813751438263544376612405252),(184,855787295844220956),(189,66498890031614534005981228),(190,96725650673923516201844767),(192,4612140917728041345065),(193,37782068106719706889920518),(194,103916398542876),(195,37782732270575002822483974),(196,1333121018059104294),(197,10805829785),(198,531473138903810080),(199,3246924230285972545561),(203,9408798848778656522284),(205,1860055370077528117),(208,84628054184644544429195281),(211,125908175773859),(213,1783450743219552262),(214,10805829789),(215,14564368585),(216,4624919286004033131535120814571565),(217,76169705891833212500738073),(219,3383611),(220,139102449238081),(221,8117526762519476281388),(222,10805813393),(223,16980353237),(224,1841997538375368710),(225,11678261401),(226,139102515462172),(229,14564368537),(236,14610114065644726198278),(239,15168430258),(240,4612217498713587204125),(241,217710416461890),(244,14832803997),(246,8412706208291262996680),(250,563009332753702937),(254,17114587351),(260,2089183),(262,1031445275242807497),(263,139102516584492),(266,125905424130092),(269,8117540287062857916569),(270,99516876365868),(271,16980074540),(278,1324114368627269666),(279,120960709206164),(280,2150123604822722750294883674750982),(282,68727396409412),(283,96218610196582),(284,11342766182),(287,11745419366),(291,14430150806),(298,1603340297994346537),(299,206713890873397),(300,12618536781614682906631),(303,102816082649132),(304,102815814148140),(307,102266259726381),(309,1026926278358106197),(314,1826975),(315,36874525160252848241590292),(320,4353918045686252249124),(321,130304007315500),(322,14564270233),(324,3726571098101277630489),(325,37782068106716407818035206),(326,220459195531330),(328,11364221272378262659097),(336,213862125764674),(337,140203706007647),(339,14564384969),(340,16980410413),(341,222658218786882),(344,217897396588593040863963324422),(346,111232096331939019871346729),(354,1031441425877975186),(355,114852565026835943404298268),(356,14564384921),(357,106114751782956),(358,58336906516547437068722220),(359,14564384981),(361,495451488710402089),(366,1333090231464960005),(370,309520676232373977981395509254),(374,1810645),(380,1148538865352925341),(382,810731501515186228),(387,16980025388),(396,977391632138117172),(401,98962019614745),(404,477433792404406302),(407,1827031),(414,851279839670779932),(415,8191345279405808738501),(418,103916399665196),(419,64380908375745644525223960),(421,103916399468588),(422,139100906020908),(424,851279839670779948),(428,631425893006322757736399142998),(430,103915996815404),(433,139100905775148),(442,122060556402896),(450,1139536614571597868),(451,1711436584656273453),(457,1071980969417031782),(462,48382068629523),(467,3557064724),(475,11953868503918762827780),(476,11953940561512800755716),(477,122060556402848),(479,8412706206641659748499),(480,122060556337312),(482,118211795386461),(484,1657393389731446829),(488,179227241021511),(489,119997251088368065889673222),(490,118210990497894),(491,14362935495),(492,128108474212454),(493,396352504088207385),(496,98966247776308),(497,933444572279579254039859404806),(503,14500744178934093463588),(506,14499438098204019703812),(507,3911128624576359579676),(510,13577943179263451447337),(511,8707894637618642337836),(514,51176616607988650182734148460234194948),(517,563005482315522054),(519,13578316908202998235152),(522,107605466447052119063502884),(525,8412674653403164614756),(527,14610114065644726231046),(528,1697249090063535636489),(533,55531243216941),(550,1612349146651205702),(553,64875548483616),(554,69219120699707185345888404),(555,8707894648615906992292),(559,1139536614571606060),(562,23488880663),(563,1072086601833347573243160272902),(564,24483552076579908591157254),(567,68726255165476),(568,8449626709787826757734),(570,10201563160),(572,113945870481963942320250886),(574,1031432078150107238),(576,32039338422143145293692932),(581,1441187617906696224),(588,2072764),(593,9408812373322977845350),(595,139102516584601),(596,7708107968794144530410048858595334),(608,16040583271),(609,113945870567539482871308294),(610,999917329072070758),(614,6247244626905520860370820571119620),(615,35665709971556467413843992),(616,138546787024936),(618,13356130436),(619,105563384447016),(620,866661395011171209220746100758),(621,37783285672897212968181788),(624,911234489611508778457467584558),(625,12618104422856315822087),(627,999917329072144534),(628,119989614136321549866778630),(630,8449581680390569140357),(631,118210990121062),(632,175926222856224),(633,382838407476518937),(634,8117540288163510394982),(635,15168323765),(636,118211795820646),(642,1031448572972048517),(643,128108473950310),(645,37728445494439914689511922102899068069398238511108),(648,139104127590444),(649,140203772993638),(651,486444290999214116),(652,208915598762085),(656,1603336997244936233),(657,206716105465881),(660,103366643802156),(661,842272647127662636),(662,106114751643692),(663,105556404969513),(664,8707894634869057962028),(668,139102516355219),(669,76169337240729098476552236),(671,855786745685557292),(673,855787295844098092),(675,1031442525658071142),(676,1031441426146426982),(678,990910678767501457),(679,1062975419631042662),(680,8449369985366539518054),(682,8191327264457543041126),(684,1071982616738316390),(685,531480287004434473),(686,1031427131152957484),(688,125907370319974),(690,102815277228076),(693,117112149655684),(696,139103590129708),(697,15369674953),(698,208915598762029),(700,71335072956957907634782341),(705,140202162692294),(707,3959857172),(710,15906668589),(714,4612140932571649613856),(715,139103590375468),(716,762647535842285814455130685465),(717,1648378493627318318),(719,16040444007),(720,15385147555811403472916),(726,208915598639149),(731,732918534389799519218492055577),(739,562998337637621789),(746,11806672847648659316761),(747,3991973601328988202465252016508808760349736964),(756,15168086163),(760,4612172462718655569956),(763,846776246687924268),(773,66498779238544706290884652),(774,2028404381750012634529708617285636),(776,139102516633644),(777,8707894651364685422636),(780,66498779274588898083373100),(782,1441187617638162457),(783,3726638666390345908244),(785,1026937276159164516),(786,563017031013466160),(787,3547417),(789,3252489),(792,51682885673030),(795,15168348341),(798,131404458631321),(799,3481969),(800,1387164214527172653),(804,13134568224772871004201),(811,454910296507842580),(813,3350811),(814,1697886199597047828),(821,3252517),(827,3726535061606871859208),(829,3547433),(833,3547437),(839,13208400242012121243686),(850,207261498900500),(854,3252549),(857,3252551),(859,3514697),(860,122060086157466),(873,48382874091552),(875,3383639),(884,1062975417483559014),(886,1026909785281298532),(887,50583374045204),(888,3449189),(891,3383655),(901,1603450798913003565),(910,810737003167514676),(911,864780198695960640),(913,139103120826522),(914,729666712316706840),(917,68727396466780),(919,25233645653),(946,12550824068),(950,1466500),(1028,4612172457770585071636),(1038,11400574282943886172201),(1070,11364059142792415715348),(1079,14021128846212858413101),(1081,175926223028269),(1086,463926290916220973),(1087,3416373),(1088,68723033874473),(1089,3088741),(1092,68727664984172),(1093,208915598770235),(1097,3416405),(1098,3547457),(1101,14362771575),(1104,122060555853971),(1106,3246919725037077635097),(1107,15168135315),(1108,3416445),(1110,13909241388481083113480),(1111,169328750534676),(1114,103366241058964),(1117,139102718173205),(1120,531473138903785504),(1127,3547445),(1131,15168348338),(1136,125906229436562),(1139,3449209),(1143,209461327560736),(1146,16980287676),(1147,68727463518296),(1152,990910129817165977),(1157,50583374045252),(1158,4353827964897410449428),(1162,1531271707766587412),(1164,120960776315028),(1166,3416421),(1170,911156512235675421526810886150),(1172,531481387657101348),(1176,208915598639163),(1177,1711436583582261277),(1178,64875548508192),(1180,563014831855861848),(1181,3088681),(1182,59380540940324),(1187,1333094629780037670),(1191,2531446),(1192,139103523274797),(1196,16980476061),(1200,8449599696438547423365),(1203,267425576998862690459324809241),(1215,125908175700070),(1216,139102986403949),(1218,208915598639155),(1225,68726255165485),(1227,990909029164671124),(1229,169328750534692),(1244,14021128846213328445476),(1246,48382068801556),(1249,25233530905),(1252,231455587082276),(1253,116561655046169),(1255,396334361072549908),(1256,10330573032681254363156),(1258,206716105564233),(1260,12544740816812287483957),(1265,1441187619047448601),(1266,10330573032681254363144),(1274,563009333223882800),(1283,68727664844888),(1285,1026913082406707240),(1286,990910129817329812),(1294,1878069770868596777),(1296,25233653847),(1297,14351864145614343290884),(1299,563000536862203924),(1303,563017031550206040),(1307,3407990),(1310,103367511405016791560798230),(1311,563005484664463401),(1312,14647012061241271173124),(1315,13909408032113864384580),(1321,138550612820008),(1323,3557179412),(1343,117657945448533),(1345,68727396466747),(1348,10920927381589718278152),(1355,1441187619047579689),(1357,175926223028265),(1359,1387141124380139545),(1360,1603340847750127651),(1362,169328347652115),(1366,1261056275853246471),(1376,103367511432038939215175750),(1380,1531274456747122755),(1381,195720318328899),(1382,1441187618846269481),(1383,1441187618846138393),(1384,1531272257522393108),(1385,12544182333624451440660),(1387,89471357796391453502808072),(1389,48382874034208),(1393,1261056276323049479),(1394,89462281723581013191499797),(1401,24483552076567813023670276),(1403,396352504557969433),(1405,531473138903621649),(1409,11585104749883287748634),(1412,8560320691625230835845),(1417,1333126515751460900),(1419,990910129816936596),(1425,12545173127191941521413),(1428,16980476117),(1439,206716105564185),(1440,208915598368813),(1443,25502392427),(1444,10920927384338698674214),(1447,13135468948546837192740),(1459,68727664984165),(1461,3984960646214125461545),(1462,3080295),(1465,202317387407369),(1469,162738995732487),(1471,229256563884124),(1473,169330495365139),(1475,98968060067892),(1482,3080245),(1483,391848904930598937),(1484,1783483732930953282),(1485,549710666078485005389936525364),(1490,119988322805682997972582406),(1493,7464194143701107442617580316196870),(1495,8449599694786998206597),(1498,328789163828871193),(1500,1134990127547465752),(1501,1878069770264682516),(1504,208915598860396),(1507,810740296265924657),(1510,1878069771338817572),(1511,1765455589251022864),(1512,1441187617638162449),(1516,68727664902247),(1522,1387137825308483604),(1526,208915598516253),(1528,208915598581837),(1541,116561655931021),(1546,990910679573217413),(1549,16980353052),(1570,208915598860389),(1571,851283137400242204),(1572,105564391800885),(1577,1387155418031357981),(1586,15385147562958430838861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2442044 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168c27481d9073d 0x1134552813502a6 0x1bdc44a88cf123a 0x2db4387871b0e22) (w 0x160c25183cb0072 0x20bc3b3885f086e 0x2eea01cc443001e 0x1c4446786270032)) (q (w 0x15b42be811b0e36 0x7f42738107172a 0xdc5ec4019886e 0x216c21b84a30032) (w 0xe4435882d0ec6 0x11ec2478487007a 0x66247803d0ae6 0x2744556809702cd))) (q (q (w 0xb5c38d8627026e 0x22944de85db052a 0xde0d180cd005a 0x7401d81210069) (w 0xe400c800a8073 0xafc01b801d0076 0xde0d1802d126a 0x20b43b181870945)) (q (w 0xf204bc03b086e 0x11ec247848706b2 0x266c0f8807e8237 0x31444a88cf159e) (w 0xb42ed89bd0e36 0x64007882f0ece 0x7401d800b0072 0xe2c0cb407f85ae)))) (q (q (q (w 0x6ea062c60b00ce 0x7a403f880b0696 0xdc002801d0076 0x1bb2007c00f0072) (w 0x159420d809f018a 0x7401d81e90696 0x50c32d86de80ff 0x105c0e9832b097a)) (q (w 0x24c444580d10c1a 0x2b3c45780331336 0x1fc40385e305ae 0x225446788a9154a) (w 0x1c3c38d8711036e 0x20b443580190bb6 0x2c01c800f0ec6 0x1400e803b005a))) (q (q (w 0x25c435400f806e 0x11ec00e803b0236 0x121c42d848f1076 0x1d8c00782b10016) (w 0x16342fe4019905a 0x1fe0f48807069e 0xb403f82e510d5 0xdc002801d0076)) (q (w 0xafc00c882d0ec6 0x3e00780ad001e 0xe00e803b0006 0x12d40f48031144d) (w 0x10e417c800a8033 0x340a682c48063 0x16fc006c2090d72 0x1fe21c85ed0016))))) (q (q (q (q (w 0xfdc4c2800d0015 0x10e45a3807f0afa 0x22a4000800f02ae 0x6401685db0e22) (w 0x3600e803b0006 0x2d1c2df801f1309 0x183415f84da803f 0xbcc06880310e8a)) (q (w 0x63c163801f137a 0x145400681cf168e 0x1c444548001001e 0x176c38d88cf154a) (w 0xec0018019005a 0x601b8005003a 0xf5c0e885d70ac1 0x290409c82f310be))) (q (q (w 0x20bc55281ab080a 0x65c002400d907a 0x2744405800b019a 0x400e803b06de) (w 0xb42ed871b0c4e 0x6601c836b0006 0x189c5718afb02cd 0x63415b85db0e36)) (q (w 0xb400188c10032 0x3622a800c803f 0x1406180d103d2 0x85400f8a9f115e) (w 0x2bec000801d0076 0x2b8c467870f0dee 0xadc2ed871b0c4e 0x640078039031a)))) (q (q (q (w 0x1f1401680031182 0xc01688c10072 0x34400640198002 0x2bec457836d0186) (w 0x1c6c467870f0dee 0x67c001802d0bb6 0x640d1800503d2 0x8543b3801d0076)) (q (w 0x3c00080390f8a 0xd2c305853a801b 0x401c800d1016 0x140f4819906d6) (w 0x7401d80190346 0x160403186e8801b 0x9c40f381ff0ad2 0x41c129806504da))) (q (q (w 0x20f4060833b02e6 0x15ac009820d0296 0x1c6c341870f0dae 0x217c3b3802d0bb6) (w 0x7e0f48765045e 0xec09080110015 0x2a008c00f003a 0x16a406b85930546)) (q (w 0x15a4283842f107a 0x2c2442f8461035e 0x8bc1e189610af2 0x202c00880e5003e) (w 0x1d9c41787c50562 0x1c3c36b8001001e 0x6641b587170c7e 0x68c00281e9072e)))))) (q (q (q (q (q (w 0x3400e803b0032 0x46001802d0bb6 0xc4ac856901f9 0x2c00e803b03d2) (w 0x68c002800d0022 0x27c009400d8032 0x15941a580e50c16 0x16f426c885e8023)) (q (w 0x22bc0ac81390246 0x1b9c008880b05ae 0x7a43b3882f0382 0xe415b8199033e) (w 0x21cc1cc839b000a 0x400e803b114a 0x225438786d715f6 0xb42ed871b119e))) (q (q (w 0x4440540198006 0x44178033002e 0x19ec1218b7b119e 0x140f48adb0332) (w 0x225400c800d0c3a 0xc01685db0e36 0x2b92000c01d0076 0x42b88be503e6)) (q (w 0xb0c30e8adb000a 0x233c33d8019001a 0xb42ed871b112a 0x12000c003001e) (w 0x21fc015400380ce 0x3e1d98468801b 0x205a008c1cb0435 0x205200bc7e30212)))) (q (q (q (w 0x28c21640198076 0xae247803c803f 0x24a2018c04308e1 0x10ec1df40338ba2) (w 0xe600085b6806f 0x2201ec0010b31 0x40924009890e 0x196271810a80c7)) (q (w 0x2a033c3790015 0xe44005407f8a26 0x27e1c7800a812f 0x2a051c3810015) (w 0xe3400540c18706 0x3461c5800a818b 0x2a06bc6090015 0x180c00540e58c0a))) (q (q (w 0x3f60a580048017 0x12084c1470009 0x3ac002410b829e 0x38e071800481d7) (w 0x1206fc0df0009 0xd84002411b86b6 0x4961a780048247 0x12097c4d30009)) (q (w 0x3cc0024135836a 0x3d607a800481e7 0x12074c0e90009 0x1bc002407180e2) (w 0x4de0de800480df 0x1209cc1ad0009 0xd74002414786c6 0x5360ba80048297))))) (q (q (q (q (w 0x120a7c1790009 0x5dc002415382e6 0x5560ab8154800b 0x22a0abc1570391) (w 0x5661dd80ab0272 0xbc1ce81f102dd 0x22a428c899307c6 0x37c38f402f8e22)) (q (w 0x1304076416f81d2 0x38c38f41738016 0x584030417581e6 0xcbc1eb40618116) (w 0xb6424041778726 0x5e617d82f301b6 0x61e2e784b10669 0x164c072418d82da))) (q (q (w 0x49432087f8831f 0x10e40a24197828e 0x35e0b680d6828b 0x614130810b0671) (w 0x20c0358462833f 0x6b60b680e48357 0x24620dac2ed1231 0x3740b941bb80d6)) (q (w 0x233c5c18a2282e7 0x10441dc871b0d52 0x11fc377890d0bba 0x20442a480190862) (w 0x206c016880f0e92 0xe145a3881e837b 0x1bbc56984b50a16 0x1c3c40d880f0e92)))) (q (q (q (w 0x16fc38888a91126 0xbd416b87f90b8a 0xb42ee871b119e 0x2d1c2be850a8383) (w 0x12d41c2881f1112 0x206c016880f0e92 0x144422b897e838f 0x289c40f41c9870a)) (q (w 0x70400c81c70392 0x1c44454870f1036 0xb5c3fc85bf05aa 0x177438d88cf05ea) (w 0x7ac01681bd0906 0x79c0fd81f303f2 0x95c00c41bd874e 0x21fc3888b290383))) (q (q (w 0x165c3fc82d705ea 0x79c288854f1022 0x71e0fd881b03e6 0x6425a8083162d) (w 0x1c44013800d1776 0x1d240e3881f0bb2 0x6f440b802d101e 0x10dc0e08810838f)) (q (w 0xcbc23d84730aaa 0xbec43f87110bba 0x6f440b8119038e 0x72c45d81bd805a) (w 0x1c4401381ba8383 0x72c0e0881f0bb2 0x30c016880f0e92 0x51c22f4027837a))))))) (q (q (q (q (q (q (w 0x6ee0fd81f31036 0xff44a38b130459 0x1c420e0c5fd070a 0x3601685d9001a) (w 0x1c2c0cf80710e3d 0x5940e080fd1036 0xfd4092866d029a 0xb5416b82d90ff2)) (q (w 0x19ec48e863f05e6 0x1c6c3888717119e 0xb440787490bb2 0xcbc40b41bb8376) (w 0x70623d847f0776 0x3440f8c1b0375 0x36406d80cb010a 0x6f406180270032))) (q (q (w 0x1172013c80f0e92 0x20e0e5808300d6 0x6440b83d50049 0xac246848707b2) (w 0x3122012c77908f6 0x592013c243004e 0x12065c17500de 0x16d411a40db80de)) (q (w 0x5d6388891d0a3a 0x13da0cfc19f0ff1 0x28c04541bb8086 0x12243be40a38182) (w 0x8042f840c19396 0x71e197800a837b 0x1eca0e4c01d0075 0xa40b24027804e)))) (q (q (q (w 0x52c035817a839b 0x1ac50641cf813a 0x4942fc41d1813a 0x10fc282801283af) (w 0x76e12f833283b3 0x144291893b1511 0x1f842f1832683bb 0x54c4378c47027a)) (q (w 0xc641d5802902ca 0x2ebc60a89970fe2 0xe6c07a819900d6 0x642e682d513c6) (w 0x1c3c0db8395003a 0x22a448e871b112a 0x419185df0e22 0x2ebc08b87f082a7))) (q (q (w 0x178c2f784b501ea 0x12a400c87f50fc2 0xdb43a087e50242 0x54c38d8895159e) (w 0x177c38888a90fc2 0x7400087f50646 0x45c382e7072a 0x41918af6822f)) (q (w 0x2ca45d7858c82a7 0xbac174801301ea 0x6415f8153037e 0x66608b8395003a) (w 0x45c00e81bf0031 0xdac05941e9872a 0x17e40a389e303df 0xc8c2ef871b112a))))) (q (q (q (q (w 0x408b819903d2 0xcbc076411785be 0x7a6037808a8333 0x7ce0c281090669) (w 0x188a0fec4b502c9 0x21aa0ffc0eb013a 0xc443114209841e 0x8261ca82090417)) (q (w 0x7ca068c0d103b5 0xdac0c740c5818a 0x76e1ca820a831f 0x225430e41f381e2) (w 0x1e1c3e085d90e36 0x30c1e2420d83e6 0x41c01589cf0206 0x1744099824707aa))) (q (q (w 0x8342d985d310b6 0x1e1c0ed82090346 0x1ac01b41f383e6 0xb7c180821d0026) (w 0x52c1ca81ff0bee 0xde18781db03e6 0x4be091812f0bf1 0xe54188862310d6)) (q (w 0x216c2e980ae83b7 0x7fc4168763045e 0xe54188862304d6 0x76c01b830f0f82) (w 0xe54188862300d6 0x1a84473809283b7 0x76c0d180370916 0x24e18887870f82)))) (q (q (q (w 0x216c2498b6d09e9 0x239c4e1883b0126 0xdc3e0848b0d42 0xc443c381a305da) (w 0x3b201bc30f03b6 0xdc105409386d6 0x1c43764037872a 0x18640d781cc83b7)) (q (w 0x73604e81cf00d6 0xe84296827501d9 0x7fe17080d083e7 0xde01b830d1035) (w 0x166053858d00b1 0x442104c0dd0775 0x51c0464111805a 0x5444c085a8811b))) (q (q (w 0x201c0d6834d0b26 0xb0c38b85870c7e 0x16440d802d0bb2 0x23401b87f101b2) (w 0x418b87868417 0x84601b87f1041b 0x82c3e080591036 0xeec0c581548417)) (q (w 0x10e406e84b30427 0x72c29c88f5069a 0x82c4298217837e 0xdc3f880010f0e) (w 0xaa404680591036 0x2ce0b680b280b3 0x206c069806703e5 0x30c13b4067830a)))))) (q (q (q (q (q (w 0x1bc06d8165027a 0x178c16b80690146 0x16443580370fe2 0x60c3e040a386d6) (w 0x1fc44168763059a 0x206c02c886b006e 0x214c03580a2827b 0x34c0338807027a)) (q (w 0x6bc00f40a39036 0x5940c983c102b2 0xb2c52b80c3029a 0x1ac05183a10a5a) (w 0x201c16b813d10a6 0x206c03480d300ce 0x1f0200fc0370fe2 0x1d8c0c18067862e))) (q (q (w 0x1fc40008787105a 0x201c02c886b006e 0x76a034c03b02da 0x6140a6816501fa) (w 0x2e407486ec8147 0x2e402080a28173 0x28e04281850a86 0x1fc400080670f0d)) (q (w 0x28c4038183006e 0x20b43b1803b00d2 0x43c3805910d6 0xee01b87f1003e) (w 0xec03581cb0411 0x7c0008787010a 0x1f0200fc0370fe2 0x21ac01b87f11102)))) (q (q (q (w 0x206a00fc01f00b2 0x1fc400f8313041a 0x18c38d401f806e 0x2e5201dc02d0bb2) (w 0x464123406388f2 0x20b43b1806280cf 0xdc3f8805910d6 0x84400fc7c1003e)) (q (w 0xdc189881a806f 0xf44560401f803e 0x16621c8082806f 0x16a40bf829d0841) (w 0x1c0c1cf8189049a 0x28740c0869f0cea 0x1a615c81f70b0a 0x1ecc041c03f003d))) (q (q (w 0x28c18887e28147 0x2e65e082348147 0x31406881e902c9 0x12240ba85de81a7) (w 0x15dc01f87e7075e 0x3140454119803e 0xc4408c413d83fe 0x226c1978b9a8233)) (q (w 0x6065ec81758ba6 0x60e02b80fd0e39 0x178c5ec81751111 0x53403881830fc2) (w 0xfc042804102ca 0xa141ee801f0aee 0x178c0c08b6680e3 0x15dc0c281818fc2))))) (q (q (q (q (w 0x15c0c04189807e 0x1c407480df0e3a 0x7c2bb803f0312 0x1c608c828507ba) (w 0x1c206fc14b0279 0x112c4c240718622 0x22a417982fb0a42 0x1c6c38888cf123a)) (q (w 0x1332074c02d0bb2 0x1c6c25b85e1119e 0x80c2ec872b1112 0x1ebc016846f03e2) (w 0x46618887390f6a 0x1c600f80711416 0x8d409ec0671135 0x72c0d581cf0756))) (q (q (w 0x1c600f80710032 0x264c0c0c3110f5d 0x484051807100d2 0x2343e24071803e) (w 0x62609185f88147 0x133a0c9c08d103d 0x2d40c941cf8586 0x4ea05ac01f00e2)) (q (w 0x93439780451772 0x1bd448e867b0e22 0x2bca022c2c30242 0x18fc12685b116e6) (w 0x176438d87170cf6 0x147c1d983b50b6a 0x1fd209dc2c30a4a 0x2d4038808d0622)))) (q (q (q (w 0x177a051c0710146 0x20f424480b580ea 0x4ea0c9c01f05a6 0x64c1ee8285008a) (w 0x7c2bd81f70242 0x24042e9885e808b 0x11400c855b00d6 0x15ec3fa893d01d6)) (q (w 0x1c4042881f015a 0x11600f80a303ee 0x306c0e0842b003d 0x306c0c487e3010a) (w 0x164c06e800a81d7 0x7c07582d30277 0x1f8c467819681d7 0xeac29281cf0dea))) (q (q (w 0x72c0d588f5027a 0x62407580190af6 0x7dc09080451836 0x1eba022c01f0146) (w 0x1f1460d8189015a 0x7c03880a3008a 0x177c5e68710808b 0x37a038c577091a)) (q (w 0x31c17080570196 0x91434740a38296 0x164c03f85a90ba2 0x4dc045809f01ca) (w 0x12d403880a30272 0x1c5c37b863f16fe 0x12342ef870f0e22 0x1f8c2bb87790886)))))))) (q (q (q (q (q (q (q (w 0xeac0f3805c80e3 0x5ec30c88b508f6 0x64035805d813a 0x20c3f1814b00e2) (w 0x1c640f8045003e 0x7ec041c51702b9 0x1f8c2b48019005a 0x240c485fb11ea)) (q (w 0x1de40388c1b028e 0x1762038c01f008a 0x3cc00940a380b6 0x36c0b280b7018f) (w 0x1bc09b804100ae 0x222c3bb82e101be 0x52c05187111152 0x44c2bb803f0eea))) (q (q (w 0x106221801d01c2 0x172051c1fb01d1 0x17601f87750296 0x36c0b280f50305) (w 0x314045806f026e 0x222c3f0818501a2 0x2de2ef87111152 0xfc03583230aee)) (q (w 0x8fc18540cb822e 0x53c01980bb013e 0xa40f380790116 0x6bc09c81370756) (w 0x5ec0e68619116a 0x45c065814b013a 0x10400c806b00ba 0xa600f804500e2)))) (q (q (q (w 0xb40fd8001039d 0x6bc0f381b28067 0x52c04e817b116a 0x11d400c806b0fea) (w 0x640e280290066 0x7c02280710082 0x24f424680b48053 0x272438283c90b0a)) (q (w 0x174c40b403383ee 0xcc00c855b03a2 0x22045da87e31022 0x7c01481f70a5e) (w 0x562019c0450ef2 0x204407682a7055a 0x5c0ee832f038e 0x14bc3f1857b005a))) (q (q (w 0xcc40f8c1b0312 0x7c01480450ef2 0x122c096824c8067 0x1a450e869f0cea) (w 0x10615c81f7147e 0x17600080fb0fcd 0x20f2034c1f701f5 0x7dc02e8069025e)) (q (w 0x1d202ec01d0032 0x177c2bd82d3021e 0x1a6000801f0646 0x4bc42f85d30ab5) (w 0x6402e806903a2 0xa40208475003a 0xa60198045003e 0x294c2ec88830161))))) (q (q (q (q (w 0x45c039801f038a 0x27411787bd0ba6 0x43d780ff00d6 0xa43d980450ee2) (w 0x10647a87c48067 0x1c4448e88a9024e 0x174c24380330bba 0xc0411781e70f7a)) (q (w 0x1ebc0358073013a 0x1dc4000811701fe 0x7c02280290f66 0x203c3a480628053) (w 0x18f407640338fc6 0x11619781c70776 0x1760fd86a5011d 0xa1423f8045102d))) (q (q (w 0x36432b881100ba 0x512034c15103f6 0x640e580270a02 0x1f8c0fd815100d2) (w 0x172034c033103e 0x2074013405d891a 0x2ca447a8569007a 0x384066805d0032)) (q (w 0x7ec019881f00d2 0xa418880338fc6 0x15dc395403d803e 0x15dc404405d803e) (w 0x12e4034c0cf091a 0x239c01585de80e3 0x205c393832f098a 0x16cc2e885d30bd6)))) (q (q (q (w 0x1de4038801900ba 0x7c2bb8029007a 0x1c7c0b6854280bb 0xb8403680b101ce) (w 0x22a444587f906a2 0x28842ad8711123a 0x6401985d3090e 0x1e62bb877900e2)) (q (w 0xdd405583f30859 0xcbc09982cf0102 0x17425a8079102e 0xf43bc80710032) (w 0x55a01ec01f0052 0x138202ec3bb0156 0x1be402a80770132 0x149400d83ef0c52))) (q (q (w 0x247431f824d04aa 0x1c6c38887170cf6 0x11fc2ee828116d6 0x6e2bd81f70ba6) (w 0xb24022c1510089 0x203c090801b102e 0x16aa00dc3070a5e 0x1d40d083ef179e)) (q (w 0x1c5c313891d0c7e 0x174c59f871b0e22 0xecc2bd8b6b12ce 0x12340fb80cf0c3e) (w 0x5440ca805c80ab 0xf5415380ed08ee 0x204402a8817065e 0x384246896716d6)))))) (q (q (q (q (q (w 0x14bc0fb880f0036 0x6200dc3070af6 0x2e6202ac01b094e 0x17041db80650d5a) (w 0x95429284151542 0x19ec48e82dd0c92 0x1c6c38886d70d06 0x121c0ee85dd0e1e)) (q (w 0x203c40b81b10ba6 0x17600f857b03ee 0xb3c040833f03d9 0x38402e832f0266) (w 0x6c00c81bf00aa 0xf440f83070a5e 0x6e00f80290066 0x314a019c1510775))) (q (q (w 0x6401ec94f03f6 0x2f1c0f780a880ab 0xa444d80550fda 0x15600d8019003e) (w 0xebc2448a470bbd 0x1962e8817480bb 0x28c3f2805d03c2 0xb2400f80190972)) (q (w 0x64016803c80eb 0xf402287f4807b 0xa402a82c900ea 0xa7c007403d803e) (w 0x1bc454d8b7b0a3a 0x1c9c31288950cf6 0x6742d985b50e5a 0x1cac2f989f5034a)))) (q (q (q (w 0x17416185770b2a 0xc4401e400f8972 0x22c0a8854c807b 0x116142807f0386) (w 0xf400e800f08e9 0x6c014801f0032 0x1f9415a8230801f 0x2a6c2788b7b17da)) (q (w 0x18fc33d803f046a 0x1c6c44a8bd10e2e 0x176438888a90a32 0xa400f813d007b) (w 0x3c078801b001e 0x24d414d841e80ab 0x20bc23383d31692 0x19ec46782c30fea))) (q (q (w 0x16a202ec5d90e36 0x17459485690276 0x1c5c33d863f16f6 0x4f416185d90e36) (w 0x6c02a800f0052 0x15600780f1003e 0xf43ba832311ed 0xc8c1ed403d807e)) (q (w 0xf601e84750002 0xfe02d81490eed 0x17616181a30141 0x14fc2a180bf0e49) (w 0x12d42ad834500da 0x8d4395816d0756 0x15dc02e805b007e 0xc2a02ec01f0886))))) (q (q (q (q (w 0x173c05d859f010e 0x14fc06885430026 0x6b41a2806d0872 0xf2036c2df02da) (w 0x3c02a801f00ba 0x1a8a02ec0290036 0x13402880470256 0xae40fb8677073e)) (q (w 0x13e442f40478af6 0x24d45cb802b0ba2 0x83c16181a315b6 0x6c0078029007a) (w 0x7c02a805d08ea 0x11d40d18046807b 0x17401e801f0886 0xa400d800f00aa))) (q (q (w 0x7c2bb8118801f 0xbc00887ae8037 0x120c1d583b1096a 0x78411a85d90e56) (w 0x174c39c87b50aee 0x6c00c80670f7a 0x4600f800f0052 0x119a00dc0730931)) (q (w 0xb42ec871b03de 0x443e2801b0f5e 0x1ecc39c87b50052 0xaa008c01f001e) (w 0x2d9c50385d30192 0x1ebc03687b10bc6 0x1dc407f801f0002 0x10400787b30022)))) (q (q (q (w 0x407f87af00e6 0x3c3d980110ee2 0x1dc40de81808023 0xa400c80ff0972) (w 0x7c0088585001e 0x22542ea87708037 0x31143de872d00ce 0x1ce43da81290ba6)) (q (w 0x3c3d980290886 0x6e00d801f0022 0x2b43d7807312a1 0x7c007801b0f8a) (w 0x5bc0a6400f8022 0x14642664011810a 0x44463281f10406 0x42c0088779091a))) (q (q (w 0x222c3fc818500ae 0x1c6c38888cf1152 0x1f8c077802d0bb2 0x642f3880f0e92) (w 0x3c00f830f0aee 0x6e12184d68023 0x7c00d80690ef1 0x6400884b9001e)) (q (w 0x1c7c07a81648023 0x22c07e806f026e 0x5b417380c5066a 0x15c0c2806b0a52) (w 0x1c44454888b0ff2 0x1f8c01685770bb2 0x7a008c011003e 0x443f187490816))))))) (q (q (q (q (q (q (w 0x3a008c00f061e 0x87c148401b8036 0x177438d88cf011a 0x6400d8779091a) (w 0x207c18387e3005a 0x14e410940298022 0x432017c1bf0396 0x1c8c01787790012)) (q (w 0xa40e2861101ba 0x207c18387e3005a 0xaa440f40098022 0x264c18787e28023) (w 0x207c00f8009001e 0xb410080828053 0x306c0c4857b0fc6 0x7c00c848d0052))) (q (q (w 0xbe00d87790012 0x21f400b84f91021 0x15a43fc87e30512 0xa459480490312) (w 0x6c3bc8009003e 0x1de200bc02f00d6 0x5c00c801100e2 0x4600f80090036)) (q (w 0x24008811d0051 0x13a425b811e8013 0x2b2c5a7872b1112 0x233c5c18711123a) (w 0x22a008c5d90e36 0x5e0c280c501a2 0x3a008c5770021 0x443ba401b862e)))) (q (q (q (w 0x11d4187801d0e62 0x7400f800f00b6 0x4600d80090032 0xca014c30f0ee9) (w 0x37400580450316 0x4dc0b2400b850a 0xb9c0c2801700de 0xbe0358777068e)) (q (w 0x102c0178321007d 0x1e2c05680290e62 0x7c00780110036 0x6e007801b0052) (w 0xa611a83a303c1 0x2474565816310dd 0x161445483870aea 0x1ac1f080b6805f))) (q (q (w 0x44007830f0aee 0x45c0008121003e 0x1c42019c0090036 0x110c1f085df005e) (w 0x4090801f0022 0xc3c01980090036 0x4c42cd402f801e 0xf941ef82050b4e)) (q (w 0xa44f2866b0dfe 0x5a44dc82ab0046 0x2fb405c8c450952 0x1bdc3a087e50aee) (w 0x18fc48e86270e1e 0x1c4445485190e2e 0x22541cf89e3052a 0x4841f085df0e36))))) (q (q (q (q (w 0xc3c12181a30002 0xafc4778bc08047 0x68c011858508a6 0x6c00f800f005e) (w 0x6c00084d10012 0x6e004800f0486 0x18fc1cc818f0209 0x177c38d8717112a)) (q (w 0xafc056831707c2 0x8e47a81470246 0x1c6c44a80930735 0xc8c0d180dd0bbe) (w 0x83c10b80e1006a 0x38418781528053 0x8c01482bf062e 0x3c00480110036))) (q (q (w 0x30c0fe4009803e 0x4606e816a801f 0x12ca004c07b0011 0x10e40da88a102aa) (w 0x4d400b401b85da 0x5b40b8401f81a6 0xa607180c68047 0x22017c0570a56)) (q (w 0x2bc3b840338a2a 0x22a456684a8806b 0x1c6c388819d112a 0xf616185d9126a) (w 0x1f8c3ba8117027d 0x10c02f403f8012 0xf402c40418012 0x1d0409e80410fc2)))) (q (q (q (w 0x1fd401f83170f5e 0xee201ec07b0fc6 0xcc103403f8066 0x10629980088067) (w 0x22022c5510011 0x13b400440478aba 0x13647080088093 0x2202ac47d0011)) (q (w 0xf6400440578a8e 0x10e021800880b3 0x2202ec5610011 0x141400440678ab2) (w 0x1ae1ff800880d3 0x22036c97f0011 0xc40044071834e 0x1ce30980088063))) (q (q (w 0x2203ac5310011 0x14440044079814a 0x20e10a80088103 0x2200ac0150011) (w 0x94004408782be 0x22e0dd8008804b 0x22a004c1d90011 0x16404380310ad6)) (q (w 0xf402186368063 0x1f8c0aa811a807b 0x45c1968191017a 0x37446b80ed0e46) (w 0x54013408791ea 0xf4047c00100f6 0x1cc3b688d68127 0x2a0c3bb40738086)))))) (q (q (q (q (q (w 0x10c039856900be 0x24c3c5803d005a 0xc4c440877080bf 0x1de400a803480e7) (w 0x1e2c398805f00e6 0xf401684430126 0x14445689c2802b 0x208c187802b0f6a)) (q (w 0xae1d183a50062 0x1f94000807b101d 0x600a877b0056 0x3840218637010d) (w 0x4070808f0002 0x1c402480128003 0x19a00ac439114e 0x6c042402b846e))) (q (q (w 0x4406e80150316 0x600080430396 0x1b2008c07f0055 0x240254015887a) (w 0x26021832f07aa 0x1d200dc0910ef1 0x4240028c0b0506 0x16000810102c2)) (q (w 0x12015c2fd0fc5 0x40c2801901de 0xc62b48074800b 0x30c06780470eed) (w 0x260448008806b 0x45201ecc1b03ad 0x1f8c3f3848903de 0x11e00080190f5e)))) (q (q (q (w 0x1aa024c081014d 0x502025c5690afe 0x135202fc04300fe 0x25c030406780d2) (w 0x41c04180670616 0x96451e89d90986 0x1c3c38886d71126 0xf2c04d8a7f0e5e)) (q (w 0x10c11c805d0012 0x16402f802d0032 0x3fc3b840098002 0x64013802a80c3) (w 0x1dec006406b8002 0x19ec035801d16f6 0x240308b950e36 0x1ec00c802b0226))) (q (q (w 0x1442e406b8002 0x72406a8aad0516 0x24e2002c0010032 0x14c22583ab0062) (w 0x12040ea862b137a 0x2e0c591817903c6 0x6c3988bf1168e 0x441e58003000a)) (q (w 0x189c467824300ba 0x1c6435b88a90e36 0x2754388889313b2 0xac08980f7005a) (w 0xc7c00080190182 0x182001c07b00d6 0x1dec398800900c6 0xc2e3848d0182))))) (q (q (q (q (w 0x1ec00c81130056 0x1acc01b40038002 0x2fc40bf81e30652 0x11fc49a8399168e) (w 0x1c4436b88951152 0x1fb42ec870f0e36 0xf7418c84ef00ca 0x1618b8bc70fca)) (q (w 0x197c338804f0351 0x2fc40bf82a10556 0x22541cc8adb168e 0x1c44454871b0cf6) (w 0x1f9c004c4890bbe 0x1ebc3f28121000a 0x1fd43f18317178e 0x28f2002c0010032))) (q (q (w 0x1acc1e8863108ca 0x2fc414681e30dc6 0x1c4436b88a9168e 0x1ef423f872f0e1e) (w 0x61400f40118f6a 0x30c25a82e71102 0x20a448a890b0ff6 0x2dec00683a30336)) (q (w 0x1c6c388867b1126 0x13bc0088b950e1e 0x46016831707ba 0x6e17381850045) (w 0x178c0be81431605 0x29040e9801b0f62 0x199c32c8b230066 0xa340f181790912)))) (q (q (q (w 0x2e0c3da87b70542 0x2b44037800e8037 0xb9c0c280171592 0x66c41187fb0912) (w 0x6dc042801b001a 0xec3da84c2801b 0x2dec5a38bf1001a 0x233c33d88931152)) (q (w 0x1c3c38d8711112a 0xb418b80110bb2 0x1dc04a8ad6801b 0xfd4331866d0352) (w 0x2a6c5c1817f174a 0x7ac44a88cf0cf6 0x73c38d893503f2 0x20bc3e285d90586))) (q (q (w 0xb4013800d0ece 0x1ec00c8121000a 0x1600183170002 0x8401f86ad023d) (w 0x242c377857d145e 0x226c3f6872b08fe 0x363f283dd09de 0xa6c2d783e50495)) (q (w 0x59c33d863f053e 0x67438d87170bc6 0x4545238103034a 0x1f9c24486d30bbe) (w 0x1ebc25c8bc7001a 0x643a087f50fc6 0x28da006c3170002 0x1142007c02d02b6))))))))) (q (q (q (q (q (w 0x103c125848907ca 0x1b2c14f829b0b5e 0x67454d83d302ce 0x19ec449863f034a) (w 0x24d42e28895119e 0x295c38d87110e2e 0x1f142ec82c30b0e 0x9c0078767105e)) (q (w 0x14006802d01b2 0xc03d8019062e 0x1f40cf40038002 0x1e40a588b50052) (w 0x16000801905be 0x2d043fc833d0319 0x177c38888a9000a 0xc3c16f8043004a))) (q (q (w 0x18fc003802e801b 0x1c5c3bb88951152 0x79c2f1871b0e22 0x1dec0e788890bb2) (w 0x12c006801d00b6 0xc3403081130032 0x1e0008003061e 0x1fe4113817701ad)) (q (w 0xf245a0824b0b26 0x1de400280510a5e 0x22a438d867b0086 0x177c38b863f0e22) (w 0x18400c80c101ee 0x22002c30f0002 0x1400e82c30ef6 0x44c030800701ee)))) (q (q (q (w 0x4187830d0032 0x1600183110006 0x12c0fa805b0e55 0x1e00080190972) (w 0x24cc2d680350b41 0x3042ef87111152 0x1ec00c84b9000e 0x1600180050002)) (q (w 0x4002830d0225 0xe00183110006 0xb9c0b68125030d 0x1140f240058086) (w 0x99c03684410026 0x8e402e806900ce 0x23402f8005004e 0x16001804300b2))) (q (q (w 0xf5c0cc83030029 0x23401c87b300ba 0x3dc4ea871b0cf6 0x3840008019000a) (w 0x152002c02d0006 0xeac013811103ce 0xb9c036842f121a 0xb400284f30ff2)) (q (w 0x643f1848d01aa 0xc0dc80e100f6 0x197412b40058002 0x1e06c87fd0f62) (w 0xa004c0490005 0x1b4a006c0050016 0x2a5c1b6836f1756 0xf42fa87e10ad2))))) (q (q (q (w 0x1c6c38b88950c7e 0xae42448c1b0bbe 0x1d043f187af0fce 0x2dec492400f8032) (w 0x225433d863f10e6 0x24d42ec871b0e2e 0x17d42b48027057e 0xc007802d1836)) (q (w 0x1418b81210002 0x3e006800900f6 0x3642c380b3000d 0x24006800f008e) (w 0x1418b807b0032 0x3e400140058002 0x17a40264007800a 0xc2423b40098082))) (q (q (w 0xf540cc832f054e 0x24342e9809b00ae 0x64070848d019e 0x241d5800b0002) (w 0xc340218059000e 0x14001808b085e 0xdd4055842c800f 0xb7c00a81df094a)) (q (w 0x10c0028001000e 0x14188800302a2 0x2e6 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h48 h52 h56 h58 h60 h63 h64 h91 h92 h109 h120 h122 h123 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4056,(R u1 Z7 1),(R u1 Z7 1)⟩,Z882,(R u37 Z1874 37),Z3257⟩,⟨(R u71 Z319 71),Z1112,Z2227,Z3531⟩,⟨Z490,(R Z1339 u122 122),(R u57 Z2490 57),Z3825⟩,⟨(R u7 Z719 7),Z1588,(R u56 Z2769 56),Z3951⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4078 u63 63),(R u1 Z44 1),(R u1 Z44 1)⟩,Z909,(R u37 (R u7 Z1974 7) 37),Z3333⟩,⟨(R u71 Z362 71),(R u71 Z1161 71),Z2264,Z3616⟩,⟨Z546,Z1447,(R (R Z2565 u52 52) u58 58),Z3873⟩,⟨Z769,(R Z1656 u128 128),(R (R (R Z2856 u103 103) u117 117) u120 120),Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4114,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z966,(R u121 (R u109 Z2109 109) 121),Z3412⟩,⟨Z436,Z1199,(R u109 Z2356 109),Z3666⟩,⟨Z605,Z1529,(R Z2618 u52 52),Z3903⟩,⟨Z801,Z1754,(R u57 Z2926 57),Z3993⟩⟩,⟨⟨⟨Z186,(R Z4146 u63 63),Z186,Z186⟩,Z1054,(R Z2168 u122 122),Z3470⟩,⟨Z470,(R u121 Z1268 121),Z2414,Z3752⟩,⟨Z670,Z1545,(R (R Z2698 u120 120) u124 124),(R Z3926 u48 48)⟩,⟨(R u65 Z853 65),Z1825,(R u57 Z3110 57),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4060,(R u65 Z21 65),(R u65 Z21 65)⟩,Z889,(R (R u37 (R Z1888 u5 5) 37) u45 45),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u71 Z328 71),Z1126,(R u60 Z2237 60),Z3566⟩,⟨Z494,(R u91 Z1384 91),(R u57 Z2503 57),Z3830⟩,⟨(R u71 Z736 71),(R u91 Z1592 91),Z2773,Z3955⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4087,(R u65 Z68 65),(R u65 Z68 65)⟩,Z924,(R Z2033 u48 48),Z3352⟩,⟨(R u71 Z368 71),(R u71 Z1171 71),(R u109 (R u101 Z2304 101) 109),Z3632⟩,⟨Z557,(R Z1471 u30 30),Z2577,Z3877⟩,⟨(R Z780 u48 48),(R u37 (R u1 Z1678 1) 37),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3978⟩⟩,⟨⟨⟨Z156,Z4122,Z156,Z156⟩,(R (R Z994 u28 28) u52 52),Z2130,Z3432⟩,⟨Z446,Z1209,(R u109 Z2362 109),Z3690⟩,⟨(R u109 Z629 109),Z1533,Z2633,Z3909⟩,⟨Z805,(R (R Z1761 u97 97) u102 102),(R u121 Z2942 121),Z3999⟩⟩,⟨⟨⟨Z264,(R (R Z4152 u48 48) u63 63),Z264,Z264⟩,(R (R Z1075 u69 69) u117 117),Z2193,Z3489⟩,⟨Z477,(R u121 (R u91 Z1276 91) 121),(R u109 Z2424 109),Z3763⟩,⟨Z689,Z1550,Z2753,Z3936⟩,⟨Z865,(R Z1839 u52 52),Z3166,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4067,(R u65 Z31 65),(R u65 Z31 65)⟩,Z899,(R u37 Z1910 37),Z3319⟩,⟨(R u7 Z336 7),(R u7 Z1132 7),Z2250,Z3589⟩,⟨(R Z519 u27 27),(R u92 (R u91 Z1423 91) 92),(R u121 Z2529 121),Z3859⟩,⟨(R u71 Z745 71),(R u91 Z1598 91),(R (R (R Z2803 u102 102) u117 117) u120 120),Z3961⟩⟩,⟨⟨⟨Z87,(R Z4101 u63 63),Z87,Z87⟩,(R u91 Z945 91),(R u57 Z2067 57),Z3380⟩,⟨(R u1 Z396 1),Z1184,(R u109 (R u101 Z2320 101) 109),Z3644⟩,⟨(R Z569 u28 28),Z1494,Z2590,Z3895⟩,⟨Z791,Z1728,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3983⟩⟩,⟨⟨⟨Z161,(R Z4133 u48 48),Z161,Z161⟩,Z1019,(R Z2141 u58 58),Z3437⟩,⟨Z454,Z1222,Z2371,Z3710⟩,⟨(R u109 Z641 109),Z1537,(R Z2644 u123 123),Z3916⟩,⟨(R u1 Z814 1),Z1788,(R u60 (R u57 Z3001 57) 60),Z4005⟩⟩,⟨⟨⟨Z290,(R Z4167 u63 63),Z290,Z290⟩,(R Z1100 u30 30),(R Z2217 u123 123),Z3505⟩,⟨Z482,Z1288,Z2468,Z3778⟩,⟨Z699,(R (R Z1579 u27 27) u63 63),Z2758,Z3940⟩,⟨Z873,(R Z1844 u52 52),(R (R Z3183 u30 30) u58 58),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4072 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,Z905,(R u37 Z1914 37),Z3325⟩,⟨(R u7 Z341 7),(R u7 Z1143 7),Z2256,Z3612⟩,⟨(R u91 Z529 91),(R u92 Z1431 92),Z2548,Z3863⟩,⟨Z758,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2813 56),Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4107 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u91 Z952 91),(R u121 (R u109 Z2096 109) 121),Z3386⟩,⟨(R u65 Z421 65),Z1193,Z2348,Z3658⟩,⟨(R u92 Z584 92),(R Z1498 u125 125),Z2594,Z3899⟩,⟨Z797,Z1735,(R u57 Z2922 57),Z3988⟩⟩,⟨⟨⟨Z178,(R Z4140 u48 48),Z178,Z178⟩,Z1038,Z2158,Z3446⟩,⟨Z459,(R u57 Z1244 57),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3718⟩,⟨Z653,Z1541,Z2677,Z3922⟩,⟨(R u1 Z823 1),(R (R Z1814 u97 97) u103 103),(R (R u60 (R (R (R Z3074 u28 28) u52 52) u58 58) 60) u64 64),(R Z4010 u48 48)⟩⟩,⟨⟨(R u7 Z306 7),Z1106,(R Z2222 u123 123),Z3512⟩,⟨Z486,(R (R Z1313 u30 30) u58 58),(R Z2485 u128 128),Z3820⟩,⟨Z703,Z1583,(R u56 Z2765 56),Z3945⟩,⟨Z878,Z1866,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4057,(R u1 Z17 1),(R u1 Z17 1)⟩,Z884,(R u37 Z1876 37),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z320 71),Z1118,(R u60 Z2231 60),Z3534⟩,⟨Z491,(R u92 (R u91 Z1368 91) 92),(R u57 Z2493 57),Z3827⟩,⟨(R u7 Z722 7),Z1589,Z2770,Z3952⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4079,(R u1 Z45 1),(R u1 Z45 1)⟩,Z910,Z2011,Z3335⟩,⟨(R u71 Z364 71),(R u71 Z1163 71),Z2267,Z3617⟩,⟨Z547,(R Z1468 u30 30),(R Z2566 u58 58),Z3874⟩,⟨Z770,(R u37 (R u1 Z1666 1) 37),(R u56 Z2863 56),(R Z3973 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4116,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z970,Z2117,Z3424⟩,⟨Z440,(R u56 Z1200 56),(R u109 Z2358 109),Z3668⟩,⟨(R (R Z621 u5 5) u45 45),Z1530,(R Z2619 u52 52),Z3904⟩,⟨Z802,Z1758,(R u57 Z2927 57),Z3994⟩⟩,⟨⟨⟨Z188,(R Z4147 u48 48),Z188,Z188⟩,Z1060,(R Z2169 u122 122),Z3471⟩,⟨Z472,(R u121 Z1270 121),Z2415,Z3754⟩,⟨(R Z673 u30 30),Z1546,(R u37 Z2703 37),Z3927⟩,⟨(R u65 Z856 65),Z1829,(R u57 Z3112 57),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4063,(R u65 Z22 65),(R u65 Z22 65)⟩,Z892,(R u37 Z1906 37),(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z1127,Z2238,Z3568⟩,⟨Z497,(R (R u91 Z1393 91) u123 123),Z2511,Z3833⟩,⟨(R u71 Z739 71),Z1594,Z2797,Z3958⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4089 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z938 u27 27),Z2055,Z3353⟩,⟨(R u71 Z369 71),(R u71 Z1174 71),(R u109 (R u101 Z2311 101) 109),Z3633⟩,⟨Z559,(R Z1472 u30 30),Z2586,Z3878⟩,⟨Z787,Z1712,(R u56 (R Z2882 u52 52) 56),(R Z3979 u63 63)⟩⟩,⟨⟨⟨Z157,Z4128,Z157,Z157⟩,(R (R Z995 u28 28) u52 52),Z2135,Z3433⟩,⟨Z450,Z1210,(R u109 Z2365 109),Z3691⟩,⟨Z631,Z1534,Z2639,Z3910⟩,⟨Z806,Z1765,(R u121 Z2943 121),Z4001⟩⟩,⟨⟨⟨Z267,Z4156,Z267,Z267⟩,Z1076,Z2194,Z3491⟩,⟨Z478,(R u121 (R u91 Z1277 91) 121),Z2427,Z3773⟩,⟨Z690,Z1553,(R u56 Z2754 56),(R Z3937 u63 63)⟩,⟨Z866,(R Z1841 u52 52),(R (R Z3179 u58 58) u64 64),Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4068,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z901,(R u37 Z1911 37),Z3321⟩,⟨(R u7 Z337 7),(R u7 Z1135 7),Z2251,Z3591⟩,⟨Z520,(R u92 (R u91 Z1425 91) 92),(R (R Z2537 u97 97) u117 117),Z3860⟩,⟨(R u71 Z746 71),Z1603,Z2806,Z3962⟩⟩,⟨⟨⟨Z88,Z4103,Z88,Z88⟩,Z947,(R u57 Z2074 57),Z3382⟩,⟨Z410,Z1187,(R (R u109 Z2325 109) u125 125),Z3645⟩,⟨(R Z570 u28 28),(R Z1495 u125 125),(R Z2591 u122 122),Z3896⟩,⟨Z794,Z1729,(R u57 Z2919 57),Z3984⟩⟩,⟨⟨⟨Z162,Z4134,Z162,Z162⟩,Z1023,(R Z2143 u58 58),Z3439⟩,⟨Z455,(R Z1233 u120 120),Z2374,Z3712⟩,⟨(R u109 Z644 109),Z1538,(R Z2645 u123 123),Z3917⟩,⟨(R u1 Z817 1),Z1791,(R u60 (R u57 Z3002 57) 60),Z4006⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z1102 u30 30),(R Z2219 u123 123),Z3506⟩,⟨Z483,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2482 u128 128),Z3780⟩,⟨Z700,(R u91 Z1580 91),Z2760,Z3941⟩,⟨Z875,Z1845,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4073,(R u1 Z39 1),(R u1 Z39 1)⟩,Z906,(R u37 (R u7 Z1962 7) 37),Z3327⟩,⟨(R u7 Z342 7),(R u7 Z1146 7),Z2258,Z3613⟩,⟨(R u91 Z535 91),(R u92 Z1434 92),Z2560,Z3864⟩,⟨Z759,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2832 u63 63),Z3968⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4108,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u91 Z954 91),(R u121 Z2100 121),Z3388⟩,⟨(R u65 Z424 65),(R u56 Z1195 56),Z2349,Z3661⟩,⟨Z594,(R Z1499 u125 125),Z2613,Z3900⟩,⟨Z798,Z1737,(R u57 Z2923 57),Z3990⟩⟩,⟨⟨⟨Z180,Z4141,Z180,Z180⟩,(R Z1046 u5 5),(R Z2164 u122 122),Z3449⟩,⟨Z460,(R u57 Z1245 57),(R u109 Z2409 109),Z3745⟩,⟨Z661,Z1542,Z2683,Z3923⟩,⟨(R u65 Z843 65),(R (R Z1817 u97 97) u103 103),(R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64),Z4011⟩⟩,⟨⟨(R u7 Z315 7),Z1107,Z2223,Z3515⟩,⟨Z487,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2486 u128 128),Z3821⟩,⟨Z704,(R u91 Z1584 91),(R u56 Z2766 56),Z3946⟩,⟨Z879,Z1868,(R (R Z3208 u125 125) u128 128),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4058 u48 48),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z885,(R u37 Z1880 37),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z321 71),Z1123,Z2232,Z3563⟩,⟨Z492,(R u92 (R u91 Z1372 91) 92),(R u57 Z2497 57),Z3828⟩,⟨(R u7 Z723 7),(R u91 Z1590 91),Z2771,(R Z3953 u48 48)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4081,(R u65 Z63 65),(R u65 Z63 65)⟩,Z913,(R u56 Z2023 56),Z3337⟩,⟨(R u71 Z365 71),(R u71 Z1167 71),(R Z2273 u124 124),Z3619⟩,⟨Z548,(R Z1469 u30 30),(R (R Z2567 u52 52) u58 58),Z3875⟩,⟨Z772,(R u37 (R u1 Z1672 1) 37),(R u56 Z2875 56),Z3974⟩⟩,⟨⟨⟨Z141,(R Z4118 u48 48),Z141,Z141⟩,Z971,Z2124,Z3425⟩,⟨Z443,(R u56 Z1201 56),(R u109 Z2359 109),Z3670⟩,⟨(R (R Z625 u5 5) u45 45),Z1531,Z2627,Z3907⟩,⟨Z803,(R (R Z1759 u97 97) u102 102),(R u57 Z2928 57),Z3997⟩⟩,⟨⟨⟨Z247,(R Z4148 u48 48),Z247,Z247⟩,(R (R Z1072 u69 69) u117 117),Z2170,Z3472⟩,⟨Z473,(R u121 Z1271 121),Z2418,Z3756⟩,⟨Z680,Z1547,(R u37 Z2706 37),Z3928⟩,⟨Z859,Z1831,(R u57 Z3123 57),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4064 u63 63),(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,(R u37 Z1907 37),Z3317⟩,⟨Z334,Z1128,(R u60 Z2239 60),Z3569⟩,⟨Z500,(R u92 (R u91 Z1421 91) 92),(R u121 Z2516 121),Z3854⟩,⟨(R u71 Z740 71),Z1595,(R (R (R Z2800 u102 102) u117 117) u120 120),(R Z3959 u63 63)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4091,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z943 u27 27),(R (R (R Z2060 u102 102) u103 103) u120 120),Z3359⟩,⟨Z387,(R u71 Z1175 71),(R u109 (R u101 Z2313 101) 109),Z3635⟩,⟨Z564,Z1474,(R Z2588 u122 122),Z3879⟩,⟨Z788,Z1724,(R (R u56 Z2883 56) u64 64),Z3980⟩⟩,⟨⟨⟨Z158,(R Z4130 u63 63),Z158,Z158⟩,(R (R Z996 u28 28) u52 52),(R Z2138 u58 58),Z3434⟩,⟨Z452,Z1219,Z2367,Z3696⟩,⟨(R u109 Z632 109),Z1535,(R Z2641 u123 123),Z3911⟩,⟨Z809,Z1773,(R u121 Z2944 121),Z4002⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4157 u63 63),(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1097 u30 30),Z2195,Z3500⟩,⟨Z479,(R u121 Z1279 121),Z2463,Z3774⟩,⟨Z694,Z1555,(R u56 Z2755 56),(R Z3938 u63 63)⟩,⟨Z868,(R Z1842 u52 52),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4026⟩⟩⟩,⟨⟨⟨⟨Z35,Z4070,Z35,Z35⟩,Z903,(R u37 Z1912 37),Z3322⟩,⟨(R u7 Z339 7),(R u7 Z1137 7),Z2253,Z3608⟩,⟨Z523,(R u92 (R u91 Z1426 91) 92),Z2541,Z3861⟩,⟨(R u71 Z748 71),Z1606,(R u56 Z2807 56),Z3964⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4105,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u91 Z948 91),(R u57 Z2080 57),Z3384⟩,⟨(R u65 Z415 65),(R u56 Z1189 56),Z2329,Z3651⟩,⟨(R Z571 u28 28),(R Z1496 u125 125),(R Z2592 u122 122),Z3897⟩,⟨Z795,Z1732,(R u57 Z2920 57),Z3985⟩⟩,⟨⟨⟨Z163,Z4138,Z163,Z163⟩,Z1028,Z2145,Z3443⟩,⟨Z456,Z1235,(R Z2381 u102 102),Z3713⟩,⟨(R Z646 u69 69),Z1539,(R Z2646 u123 123),Z3919⟩,⟨(R u1 Z819 1),Z1799,(R u57 Z3013 57),Z4008⟩⟩,⟨⟨(R u7 Z304 7),Z1103,(R Z2220 u123 123),Z3509⟩,⟨Z484,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2483,Z3783⟩,⟨Z701,Z1581,Z2762,Z3942⟩,⟨Z876,Z1851,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4074,(R u1 Z41 1),(R u1 Z41 1)⟩,Z907,(R u37 (R u7 Z1971 7) 37),Z3328⟩,⟨(R u7 Z343 7),(R u7 Z1148 7),Z2260,Z3614⟩,⟨(R u91 Z538 91),(R u92 Z1437 92),(R (R Z2562 u52 52) u58 58),Z3866⟩,⟨Z761,(R (R Z1631 u28 28) u64 64),Z2850,Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4112,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u91 Z958 91),(R u121 (R u109 Z2102 109) 121),Z3390⟩,⟨(R u65 Z430 65),Z1196,(R (R Z2351 u45 45) u48 48),Z3663⟩,⟨Z599,Z1527,(R Z2615 u52 52),Z3901⟩,⟨Z799,Z1752,(R u57 Z2924 57),Z3991⟩⟩,⟨⟨⟨Z182,Z4142,Z182,Z182⟩,Z1050,(R Z2166 u122 122),Z3458⟩,⟨Z462,(R u57 Z1253 57),(R u109 Z2411 109),Z3746⟩,⟨Z663,Z1543,Z2689,Z3924⟩,⟨(R u65 Z847 65),Z1818,(R u60 (R (R (R Z3076 u28 28) u52 52) u58 58) 60),Z4015⟩⟩,⟨⟨(R u7 Z316 7),Z1108,Z2225,Z3525⟩,⟨Z488,(R u92 Z1326 92),(R Z2487 u128 128),Z3823⟩,⟨(R u7 Z707 7),(R u91 Z1585 91),(R u56 Z2767 56),Z3948⟩,⟨Z880,Z1869,(R (R Z3209 u122 122) u125 125),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4059,(R u65 Z19 65),(R u65 Z19 65)⟩,Z887,(R u37 Z1883 37),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z327 71),Z1124,(R u60 Z2233 60),Z3564⟩,⟨Z493,(R u92 (R u91 Z1373 91) 92),(R u57 Z2499 57),Z3829⟩,⟨(R u7 Z725 7),(R u91 Z1591 91),Z2772,Z3954⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4085,(R u65 Z64 65),(R u65 Z64 65)⟩,Z917,(R u56 Z2030 56),Z3339⟩,⟨(R u71 Z367 71),(R u71 Z1169 71),(R Z2274 u124 124),Z3620⟩,⟨Z551,(R Z1470 u30 30),Z2573,Z3876⟩,⟨Z775,(R u37 (R u1 Z1677 1) 37),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3975⟩⟩,⟨⟨⟨Z155,Z4120,Z155,Z155⟩,(R (R Z992 u28 28) u52 52),Z2126,Z3427⟩,⟨Z444,(R u56 Z1202 56),(R u109 Z2361 109),Z3689⟩,⟨Z628,Z1532,Z2632,Z3908⟩,⟨Z804,(R (R Z1760 u97 97) u102 102),(R (R u57 Z2929 57) u58 58),(R Z3998 u63 63)⟩⟩,⟨⟨⟨Z261,(R Z4151 u48 48),Z261,Z261⟩,(R (R Z1073 u69 69) u117 117),Z2191,Z3488⟩,⟨Z476,(R u121 (R u91 Z1274 91) 121),(R u109 Z2420 109),Z3757⟩,⟨Z683,Z1548,(R u37 Z2716 37),Z3935⟩,⟨Z864,Z1836,Z3158,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4065,(R u65 Z26 65),(R u65 Z26 65)⟩,Z895,(R u37 Z1908 37),Z3318⟩,⟨(R u7 Z335 7),Z1129,(R u60 Z2243 60),Z3570⟩,⟨(R Z514 u27 27),(R u92 (R u91 Z1422 91) 92),(R u121 Z2523 121),Z3858⟩,⟨(R u71 Z742 71),(R u91 Z1597 91),(R (R (R Z2802 u102 102) u117 117) u120 120),Z3960⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4099,(R u65 Z71 65),(R u65 Z71 65)⟩,Z944,Z2064,Z3372⟩,⟨(R u1 Z389 1),Z1182,(R u109 (R u101 Z2317 101) 109),Z3641⟩,⟨(R Z567 u28 28),Z1487,(R Z2589 u122 122),Z3881⟩,⟨Z790,Z1726,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3981⟩⟩,⟨⟨⟨Z160,Z4132,Z160,Z160⟩,(R u92 Z1005 92),(R Z2140 u58 58),Z3436⟩,⟨Z453,Z1220,Z2368,Z3708⟩,⟨(R u109 Z635 109),Z1536,(R Z2642 u123 123),Z3913⟩,⟨Z811,Z1787,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4003⟩⟩,⟨⟨⟨Z287,(R Z4161 u63 63),Z287,Z287⟩,(R Z1098 u30 30),Z2203,Z3501⟩,⟨Z481,(R u121 Z1280 121),Z2465,Z3776⟩,⟨Z696,Z1556,(R u56 Z2757 56),Z3939⟩,⟨Z869,(R Z1843 u52 52),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4027 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4071,(R u1 Z37 1),(R u1 Z37 1)⟩,Z904,(R u37 Z1913 37),Z3324⟩,⟨(R u7 Z340 7),(R u7 Z1139 7),Z2254,Z3610⟩,⟨(R u91 Z525 91),(R u92 (R u91 Z1428 91) 92),Z2547,Z3862⟩,⟨(R u71 Z749 71),Z1614,(R u56 Z2810 56),Z3965⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4106,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z950,(R u121 Z2093 121),Z3385⟩,⟨(R u65 Z418 65),(R u56 Z1191 56),Z2346,Z3656⟩,⟨(R Z572 u28 28),(R Z1497 u125 125),(R Z2593 u122 122),Z3898⟩,⟨Z796,Z1734,(R u57 Z2921 57),Z3987⟩⟩,⟨⟨⟨Z164,(R Z4139 u63 63),Z164,Z164⟩,Z1032,Z2148,Z3445⟩,⟨Z457,(R u57 Z1242 57),Z2382,Z3716⟩,⟨Z652,Z1540,Z2676,Z3921⟩,⟨(R u1 Z821 1),(R (R Z1813 u97 97) u103 103),(R (R u60 (R (R Z3073 u52 52) u58 58) 60) u64 64),Z4009⟩⟩,⟨⟨(R u7 Z305 7),Z1105,(R Z2221 u123 123),Z3510⟩,⟨Z485,(R (R Z1312 u28 28) u58 58),(R Z2484 u128 128),Z3784⟩,⟨Z702,Z1582,(R u56 Z2764 56),Z3944⟩,⟨Z877,Z1865,(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4033 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4077,(R u1 Z43 1),(R u1 Z43 1)⟩,Z908,(R u37 (R u7 Z1973 7) 37),Z3331⟩,⟨(R u7 Z344 7),(R u7 Z1149 7),Z2262,Z3615⟩,⟨Z541,(R (R u92 Z1446 92) u124 124),(R (R Z2563 u52 52) u58 58),Z3868⟩,⟨Z764,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z2855 u103 103) u117 117) u120 120),Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4113 u63 63),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u91 Z961 91),(R u121 Z2106 121),Z3403⟩,⟨(R u65 Z431 65),(R u56 Z1197 56),(R (R Z2353 u45 45) u48 48),Z3665⟩,⟨Z602,Z1528,(R Z2616 u52 52),Z3902⟩,⟨Z800,Z1753,(R u57 Z2925 57),(R Z3992 u48 48)⟩⟩,⟨⟨⟨Z185,Z4145,Z185,Z185⟩,Z1051,(R Z2167 u122 122),Z3469⟩,⟨Z467,(R u121 (R u91 Z1265 91) 121),(R u109 Z2412 109),Z3749⟩,⟨Z667,Z1544,(R (R Z2695 u120 120) u124 124),(R Z3925 u48 48)⟩,⟨(R u65 Z849 65),Z1822,(R (R u60 (R (R (R Z3078 u28 28) u52 52) u58 58) 60) u64 64),(R Z4016 u63 63)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1109,(R u60 Z2226 60),Z3530⟩,⟨Z489,(R u92 Z1328 92),Z2488,Z3824⟩,⟨(R u7 Z713 7),(R u91 Z1586 91),(R u56 Z2768 56),Z3949⟩,⟨Z881,(R u37 Z1873 37),(R (R Z3210 u122 122) u128 128),Z4054⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
