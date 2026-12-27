import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1862849 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1105999) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29139809902627) (lf 1859779) (lf 69826438291503)) (node (node (lf 1433759) (lf 136350717116456) (lf 1433759) (lf 1433759)) (lf 1044928033423917192) (lf 1008921229322190992) (lf 8255135803)) (node (node (lf 47830836387863) (lf 136352327729216) (lf 47830836387863) (lf 47830836387863)) (lf 12953460881) (lf 104576584825608357357961242) (lf 3277089)) (node (lf 1302559) (lf 1581237) (lf 130307497681093) (lf 3359067))) (node (node (node (lf 4630814725) (lf 85772107743256) (lf 4630814725) (lf 4630814725)) (lf 99517413499013) (lf 7047012361) (lf 15906709713)) (node (node (lf 14027202705) (lf 139649520484396) (lf 14027202705) (lf 14027202705)) (lf 26941055131661) (lf 12544200348022960848916) (lf 140204243271902)) (node (node (lf 7895918115861830975622) (lf 17047249022) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282388627) (lf 15101305045) (lf 3178801)) (node (lf 14966579355) (lf 69823350956087) (lf 9076870068535266394310) (lf 3424615))) (node (node (node (lf 1237127) (lf 139648178307096) (lf 1237127) (lf 1237127)) (lf 56628540203047) (lf 1925325) (lf 2023651)) (node (node (lf 46732801122323) (lf 105565330604086) (lf 46732801122323) (lf 46732801122323)) (lf 91277957943850287122169894) (lf 52232641372183) (lf 3424517)) (node (node (lf 7969714099905612644488) (lf 15302557780) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396149973036711974) (lf 123710025195679) (lf 3391803)) (node (lf 123705863954585) (lf 140200686117039) (lf 136904835915945) (lf 3408249))) (node (node (node (lf 756683911430455428) (lf 136349911810076) (lf 756683911430455428) (lf 756683911430455428)) (lf 22542605918217) (lf 15906480325) (lf 16577650871)) (node (node (lf 86321931657349) (lf 116560715481146) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605737) (lf 119311441764505) (lf 3211543)) (node (node (lf 981871590655615122) (lf 136354877866086) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576115739) (lf 1013431976714764448) (lf 3244363)) (node (lf 2617548835) (lf 1441187619047604256) (lf 1071986469458690218) (lf 10469212167)))) (node (node (node (node (lf 1597573) (lf 14362001415) (lf 1597573) (lf 1597573)) (lf 29139809902597) (lf 5704818693) (lf 16040943791)) (node (node (lf 1187857) (lf 102266124582956) (lf 1187857) (lf 1187857)) (lf 32438747504683) (lf 5704933395) (lf 70927023726687)) (node (node (lf 84022336846697872777953286) (lf 14228676692) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3557187619) (lf 14967070875) (lf 3227943)) (node (lf 6375612447) (lf 12148121757) (lf 1044961022799544484) (lf 3277149))) (node (node (node (lf 13221568645) (lf 100065759117336) (lf 13221568645) (lf 13221568645)) (lf 8412526040113757855906) (lf 1477237857751449608) (lf 130857723297968)) (node (node (lf 1812111379) (lf 12080144436) (lf 1812111379) (lf 1812111379)) (lf 11068532859376786243596) (lf 121510330785941) (lf 70927023808577)) (node (node (lf 1261025489527685140) (lf 14362992726) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1482805) (lf 14832804045) (lf 3391797)) (node (lf 1318945) (lf 34638576148511) (lf 9076870068535266164902) (lf 3178861))) (node (node (node (lf 22541666164741) (lf 100066027552796) (lf 22541666164741) (lf 22541666164741)) (lf 96218610196643) (lf 1925315) (lf 1859763)) (node (node (lf 46730922074117) (lf 116560447045686) (lf 46730922074117) (lf 46730922074117)) (lf 16040468655) (lf 1540282755446259734) (lf 3514795)) (node (node (lf 972865490711117960) (lf 15034138710) (lf 972865490711117960) (lf 972865490711117960)) (lf 105015642841255) (lf 140202699612375) (lf 3350935)) (node (lf 123705863938201) (lf 140200551866551) (lf 16712016041) (lf 3506553))) (node (node (node (lf 9887797112474236461060) (lf 100066832859176) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10920688686960707141640) (lf 647239) (lf 25233981561)) (node (node (lf 117108257235077) (lf 126456320278586) (lf 117108257235077) (lf 117108257235077)) (lf 11215841098488869093392) (lf 136904298930389) (lf 3408153)) (node (lf 18143888236565) (lf 11585104751532957909018) (lf 1859683) (lf 3244369)) (node (lf 6644129827) (lf 1441222253865205792) (lf 1941739) (lf 11543085063)))) (node (node (node (node (lf 1597587) (lf 1867783) (lf 1597587) (lf 1597587)) (lf 125905424130211) (lf 954875284410613892) (lf 140203773485287)) (node (node (lf 5435957257) (lf 11543371820) (lf 5435957257) (lf 5435957257)) (lf 102815948431523) (lf 14698602707) (lf 69826438225983)) (node (node (lf 100615582834835) (lf 1835203) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 51132995575837) (lf 3408169)) (node (lf 6375596055) (lf 864793395117523100) (lf 57731273252903) (lf 3277151))) (node (node (node (lf 13221666949) (lf 13087473688) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 745551) (lf 129757943038128)) (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (lf 3288719403) (lf 121510330671253) (lf 3195139)) (node (node (lf 88520954929301) (lf 1867983) (lf 88520954929301) (lf 88520954929301)) (lf 1387137825643986964) (lf 8265136760400524181660) (lf 3522869)) (node (lf 18143888220177) (lf 69823216672815) (lf 66527500754985) (lf 3342703))) (node (node (node (lf 1677860873) (lf 13087506460) (lf 1677860873) (lf 1677860873)) (lf 127005875314855) (lf 5436448837) (lf 16712130791)) (node (node (lf 46732801187861) (lf 126456051843126) (lf 46732801187861) (lf 46732801187861)) (lf 12819226791) (lf 9076798002144061571270) (lf 3162383)) (node (node (lf 50031738724379) (lf 139652339056726) (lf 50031738724379) (lf 50031738724379)) (lf 135802505322647) (lf 9371950412022486253726) (lf 3522881)) (node (lf 123705863905425) (lf 140200551833759) (lf 7449960547) (lf 3416479))) (node (node (node (lf 647199) (lf 13087604776) (lf 647199) (lf 647199)) (lf 10920940892388331913224) (lf 1695943) (lf 16712122600)) (node (node (lf 6641530511650192507012) (lf 13087801408) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953460911) (lf 1117015867454570708) (lf 3195163)) (node (lf 51129505521677) (lf 12819325083) (lf 13060772241828601151522) (lf 3490133)) (node (lf 12013838499) (lf 106115624206496) (lf 15906676941) (lf 12214255623)))) (node (node (node (node (lf 872488965) (lf 16643981319) (lf 872488965) (lf 872488965)) (lf 125905692598437) (lf 963883583311200390) (lf 16040960233)) (node (node (lf 11879456905) (lf 15033794604) (lf 11879456905) (lf 11879456905)) (lf 1053937981860438178) (lf 1744981) (lf 14093889002892771967038)) (node (node (lf 118209782161559) (lf 15436636262) (lf 118209782161559) (lf 118209782161559)) (lf 12148170915) (lf 14832853205) (lf 3195179)) (node (lf 12819112095) (lf 35738356244511) (lf 13208337187768711561254) (lf 3195235))) (node (node (node (lf 188423) (lf 15033630744) (lf 188423) (lf 188423)) (lf 30239724216359) (lf 12175328519692063703106) (lf 811091)) (node (node (lf 29138736029715) (lf 126455917625396) (lf 29138736029715) (lf 29138736029715)) (lf 7449468971) (lf 990909030104334484) (lf 3285391)) (node (node (lf 119307817394327) (lf 17046683727) (lf 119307817394327) (lf 119307817394327)) (lf 12148056213) (lf 12913148743045081579550) (lf 3473719)) (node (lf 10625473221738958618640) (lf 140200686117051) (lf 136904835916005) (lf 3424627))) (node (node (node (lf 92918464454789) (lf 117658213859356) (lf 92918464454789) (lf 92918464454789)) (lf 8486285992611741450374) (lf 14027432133) (lf 17114783959)) (node (node (lf 99516071190675) (lf 12482797626) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 9076798002144061472918) (lf 3293455)) (node (node (lf 120407194837147) (lf 17047486590) (lf 120407194837147) (lf 120407194837147)) (lf 1107986125593821334) (lf 123709890961617) (lf 3490121)) (node (lf 8265006124671624773784) (lf 1581121) (lf 15906726115) (lf 3539327))) (node (node (node (lf 1302673) (lf 117659019165736) (lf 1302673) (lf 1302673)) (lf 128104447402121) (lf 1513254010252525584) (lf 8523833451)) (node (node (lf 17044108140563) (lf 117660629778496) (lf 17044108140563) (lf 17044108140563)) (lf 11879686289) (lf 1794139) (lf 3490077)) (node (lf 10805813403) (lf 1532085) (lf 15772475619) (lf 3424599)) (node (lf 12013887651) (lf 811075) (lf 15906676941) (lf 12885426183))))) (node (node (node (node (node (lf 1106053) (lf 1695879) (lf 1106053) (lf 1106053)) (lf 29140078338083) (lf 1613893) (lf 13503516619794991923246)) (node (node (lf 1695903) (lf 139649252048936) (lf 1695903) (lf 1695903)) (lf 1044931881915957384) (lf 1728595) (lf 1941725)) (node (node (lf 47832447000599) (lf 139650862661696) (lf 47832447000599) (lf 47832447000599)) (lf 1466419) (lf 14967087323) (lf 3359011)) (node (lf 2214846491) (lf 12953428125) (lf 130307766132933) (lf 3178845))) (node (node (node (lf 78582687194285503361908741) (lf 92369177608216) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125906229502117) (lf 7046995977) (lf 15906513073)) (node (node (lf 7674638256168252833928) (lf 100067638165556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055082509) (lf 1531274456545656852) (lf 140204243271870)) (node (node (lf 7896026205551422750854) (lf 14227767375) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550824099) (lf 123709890928797) (lf 3244337)) (node (lf 12819095703) (lf 69823350956079) (lf 9076870068535266394278) (lf 3457383))) (node (node (node (lf 1368199) (lf 92369446043676) (lf 1368199) (lf 1368199)) (lf 88858040197222780681601030) (lf 1794255) (lf 2023635)) (node (node (lf 29139004497941) (lf 13087719478) (lf 29139004497941) (lf 29139004497941)) (lf 11879702699) (lf 1540282755446358086) (lf 3449251)) (node (node (lf 972865490711134356) (lf 126458065109076) (lf 972865490711134356) (lf 972865490711134356)) (lf 1396149973036711958) (lf 140202833862871) (lf 3440955)) (node (lf 123708011454623) (lf 140200686117023) (lf 16712016101) (lf 3424633))) (node (node (node (lf 24740957921293) (lf 139648446742556) (lf 24740957921293) (lf 24740957921293)) (lf 26940786663433) (lf 15906611405) (lf 2039929)) (node (node (lf 99516339658901) (lf 117660227125306) (lf 99516339658901) (lf 99516339658901)) (lf 26941055115281) (lf 136904298930391) (lf 3227927)) (node (node (lf 981886983952629915) (lf 139653412798566) (lf 981886983952629915) (lf 981886983952629915)) (lf 67624193450011) (lf 1013431976714698912) (lf 3260747)) (node (lf 2885984291) (lf 1441222253865320496) (lf 1941613) (lf 10470088732)))) (node (node (node (node (lf 1204359) (lf 14362402902) (lf 1204359) (lf 1204359)) (lf 29140078338053) (lf 46734412128261) (lf 17114718439)) (node (node (lf 1140957193) (lf 105564659515436) (lf 1140957193) (lf 1140957193)) (lf 32438613270563) (lf 14430150867) (lf 70927023726655)) (node (node (lf 84023517438318590189256710) (lf 14362001475) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3557187603) (lf 999920078253867162) (lf 3309863)) (node (lf 2080595991) (lf 1482925) (lf 1062975421309026468) (lf 3342685))) (node (node (node (lf 10000375941) (lf 102264782405656) (lf 10000375941) (lf 10000375941)) (lf 8412490009117514285188) (lf 1477237857751433224) (lf 1071986469257216176)) (node (node (lf 1812127763) (lf 13087703092) (lf 1812127763) (lf 1812127763)) (lf 11879686315) (lf 121510599237829) (lf 211114890608704)) (node (node (lf 1261021641035644936) (lf 1835087) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1387137825643986964) (lf 121510330736797) (lf 3424565)) (node (lf 18144022470681) (lf 69823216705591) (lf 9076870067985174806694) (lf 3211631))) (node (node (node (lf 1677795333) (lf 102265050841116) (lf 1677795333) (lf 1677795333)) (lf 100616656707747) (lf 1925339) (lf 1728691)) (node (node (lf 46732801155093) (lf 117659958689846) (lf 46732801155093) (lf 46732801155093)) (lf 11745452199) (lf 122610110881943) (lf 3522821)) (node (node (lf 1269787) (lf 15302574166) (lf 1269787) (lf 1269787)) (lf 105015642841239) (lf 140202699579551) (lf 3375425)) (node (lf 123705863938193) (lf 140200551866543) (lf 1117020816129425576) (lf 3539321))) (node (node (node (lf 918828891648401540) (lf 102265856147496) (lf 918828891648401540) (lf 918828891648401540)) (lf 10920940892388331929636) (lf 778319) (lf 25233924200)) (node (node (lf 117110136316053) (lf 136351925076026) (lf 117110136316053) (lf 117110136316053)) (lf 11879702701) (lf 123709622493337) (lf 3424537)) (node (lf 18143888236557) (lf 11585104751532957843482) (lf 7181492323) (lf 3375445)) (node (lf 87650737709102135901454371) (lf 12953575601) (lf 15906726061) (lf 11543830572)))) (node (node (node (node (lf 1597603) (lf 1867911) (lf 1597603) (lf 1597603)) (lf 99517413499043) (lf 1026932878448541828) (lf 140203773485231)) (node (node (lf 3288604689) (lf 13892943916) (lf 3288604689) (lf 3288604689)) (lf 102816082649251) (lf 14430134419) (lf 14093889002893577404510)) (node (node (lf 118207768879251) (lf 1867843) (lf 118207768879251) (lf 118207768879251)) (lf 3959840803) (lf 1567303803656044572) (lf 3424553)) (node (lf 6375858207) (lf 1564735) (lf 61029808365607) (lf 3318163))) (node (node (node (lf 13221798021) (lf 10201194520) (lf 13221798021) (lf 13221798021)) (lf 25841275035683) (lf 876623) (lf 1007715)) (node (node (lf 10403111059) (lf 117659824472116) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 990910679573217476) (lf 3227907)) (node (node (lf 84122774184073) (lf 15435874383) (lf 84122774184073) (lf 84122774184073)) (lf 1387137825643986964) (lf 1826911) (lf 3359031)) (node (lf 35736342732825) (lf 69823216672799) (lf 7047274537) (lf 3482023))) (node (node (node (lf 2751602697) (lf 10469629980) (lf 2751602697) (lf 2751602697)) (lf 127005875298467) (lf 6241755205) (lf 16712130775)) (node (node (lf 46732801122309) (lf 136351656640566) (lf 46732801122309) (lf 46732801122309)) (lf 16040452263) (lf 8191327264458147414166) (lf 3211535)) (node (node (lf 10404368998033204142098) (lf 1868000) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855784546461073558) (lf 123710025212121) (lf 3547567)) (node (lf 123708011454617) (lf 7084410014100092207262) (lf 7449960491) (lf 3359103))) (node (node (node (lf 647215) (lf 11274936360) (lf 647215) (lf 647215)) (lf 97318121824421) (lf 1827023) (lf 16712122584)) (node (node (lf 7822122132367603810436) (lf 12885549120) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 97318390276241) (lf 1008925627905638552) (lf 3244315)) (node (lf 10477894764999764770828) (lf 855786745484361882) (lf 15504023779) (lf 3539285)) (node (lf 15235063971) (lf 565315) (lf 15906676909) (lf 12214919222)))) (node (node (node (node (lf 2483101701) (lf 16644104312) (lf 2483101701) (lf 2483101701)) (lf 99517145063557) (lf 1035941177349128326) (lf 16040960209)) (node (node (lf 14026940553) (lf 15302230060) (lf 14026940553) (lf 14026940553)) (lf 1053944578930204834) (lf 1531274456545771588) (lf 14093884496544365527102)) (node (node (lf 118209782145171) (lf 16643981379) (lf 118209782145171) (lf 118209782145171)) (lf 12148170899) (lf 121510733455517) (lf 3309867)) (node (lf 14966595743) (lf 69823350956091) (lf 13208364209916567142438) (lf 3228003))) (node (node (node (lf 319495) (lf 15302066200) (lf 319495) (lf 319495)) (lf 56628003282983) (lf 1695949) (lf 811059)) (node (node (lf 46730922074131) (lf 136351522422836) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 990910679573102740) (lf 3293443)) (node (node (lf 119307280507017) (lf 17047347326) (lf 119307280507017) (lf 119307280507017)) (lf 99517749035156) (lf 12913288357382577569822) (lf 3506487)) (node (lf 88521357631641) (lf 106115691372719) (lf 128108608659625) (lf 3539315))) (node (node (node (lf 92919001325701) (lf 15033663516) (lf 92919001325701) (lf 92919001325701)) (lf 8486322024707295297670) (lf 14832771277) (lf 17114783927)) (node (node (lf 117108257235091) (lf 13087752250) (lf 117108257235091) (lf 117108257235091)) (lf 26941189365801) (lf 9076798001593970114710) (lf 3326223)) (node (node (lf 102814874558611) (lf 15436906598) (lf 102814874558611) (lf 102814874558611)) (lf 1107989974220062870) (lf 123709890961569) (lf 3539273)) (node (lf 8265006124671624773776) (lf 70922862583857) (lf 16040943843) (lf 3342721))) (node (node (node (lf 1433745) (lf 15033761832) (lf 1433745) (lf 1433745)) (lf 97318121808009) (lf 15101206733) (lf 8523833435)) (node (node (lf 30238247673875) (lf 15033958464) (lf 30238247673875) (lf 30238247673875)) (lf 106114751733905) (lf 6376104027) (lf 3522845)) (node (lf 10537361557) (lf 12550774941) (lf 15504007331) (lf 3473751)) (node (lf 8338730055520019054755) (lf 1614019) (lf 15906676909) (lf 12886007872))))) (node (node (node (node (node (lf 1204357) (lf 14227767303) (lf 1204357) (lf 1204357)) (lf 29140078370853) (lf 5704884293) (lf 16040943847)) (node (node (lf 1695919) (lf 98967589650476) (lf 1695919) (lf 1695919)) (lf 1044931881915941000) (lf 5839167571) (lf 1933532)) (node (node (lf 47832446984211) (lf 1597519) (lf 47832446984211) (lf 47832446984211)) (lf 3691421747) (lf 14832853203) (lf 3522851)) (node (lf 2214846487) (lf 1581229) (lf 1062977070778040516) (lf 3195229))) (node (node (node (lf 10000343173) (lf 94568200896536) (lf 10000343173) (lf 10000343173)) (lf 125906229436549) (lf 1477237857751449668) (lf 15638077617)) (node (node (lf 1204243) (lf 102266661453876) (lf 1204243) (lf 1204243)) (lf 11068262641749675245580) (lf 121510599237843) (lf 140204243140798)) (node (node (lf 1253401) (lf 14228774996) (lf 1253401) (lf 1253401)) (lf 12550824083) (lf 15101305037) (lf 3260721)) (node (lf 14966579351) (lf 69823350956063) (lf 8781695141208057757862) (lf 3506535))) (node (node (node (lf 1630343) (lf 94568469331996) (lf 1630343) (lf 1630343)) (lf 88859811084653856798556166) (lf 1925327) (lf 2023603)) (node (node (lf 46731190542357) (lf 12214460470) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 1540282755446358038) (lf 3457285)) (node (node (lf 972861642219094152) (lf 136353669906516) (lf 972861642219094152) (lf 972861642219094152)) (lf 1396146124410372118) (lf 123710025162911) (lf 3522875)) (node (lf 88521223381137) (lf 105015911309487) (lf 15638241449) (lf 3449251))) (node (node (node (lf 24740957888517) (lf 94569274638376) (lf 24740957888517) (lf 24740957888517)) (lf 26940786647049) (lf 14832738445) (lf 206716776947816)) (node (node (lf 117108525703317) (lf 15033909306) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605713) (lf 123709622509721) (lf 3277079)) (node (node (lf 981886983952621714) (lf 139654620758136) (lf 981886983952621714) (lf 981886983952621714)) (lf 11584834533905444192282) (lf 1013431976446263456) (lf 3342667)) (node (lf 2886000675) (lf 1441222253865320480) (lf 200118431989836) (lf 11274616839)))) (node (node (node (node (lf 1335431) (lf 1835015) (lf 1335431) (lf 1335431)) (lf 95119098552483) (lf 125908377247941) (lf 16040911023)) (node (node (lf 2214731785) (lf 11543273516) (lf 2214731785) (lf 2214731785)) (lf 58827831877675) (lf 14698586323) (lf 70927023595583)) (node (node (lf 84023517546408279781031942) (lf 14362894422) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959873587) (lf 1810525) (lf 3326247)) (node (lf 6375596059) (lf 1482909) (lf 1062977070777794724) (lf 3211615))) (node (node (node (lf 11074117765) (lf 105563317338136) (lf 11074117765) (lf 11074117765)) (lf 8412526040113556504708) (lf 647245) (lf 130857723101360)) (node (node (lf 3422740499) (lf 12080242740) (lf 3422740499) (lf 3422740499)) (lf 11611185293) (lf 121510599237781) (lf 3162371)) (node (node (lf 1261025489527685128) (lf 1835215) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 169328347856932) (lf 14832803997) (lf 3473717)) (node (lf 35736342749213) (lf 69823216705583) (lf 1908841) (lf 3260783))) (node (node (node (lf 2751537157) (lf 105563585773596) (lf 2751537157) (lf 2751537157)) (lf 100617059377319) (lf 1053962173398220994) (lf 135255098540210)) (node (node (lf 29139004465157) (lf 15033876534) (lf 29139004465157) (lf 29139004465157)) (lf 12819226795) (lf 122609976631495) (lf 3547567)) (node (node (lf 32437673631771) (lf 126458199326806) (lf 32437673631771) (lf 32437673631771)) (lf 100617327796375) (lf 8265145767599913156766) (lf 3408193)) (node (lf 123708011454621) (lf 140200551866527) (lf 1925227) (lf 3187075))) (node (node (node (lf 918828892453707908) (lf 105564391079976) (lf 918828892453707908) (lf 918828892453707908)) (lf 10920940888539839889416) (lf 909391) (lf 206716776947816)) (node (node (lf 117108525670533) (lf 139650460008506) (lf 117108525670533) (lf 117108525670533)) (lf 106114751783081) (lf 136903762026649) (lf 3490073)) (node (lf 51129505521691) (lf 11585104749883086422042) (lf 6913024035) (lf 3391829)) (node (lf 11208532131) (lf 12953575585) (lf 15906726117) (lf 12080021511)))) (node (node (node (node (lf 873787397950718084) (lf 15435874311) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229436579) (lf 1630279) (lf 140203773452463)) (node (node (lf 5436088337) (lf 116559775957036) (lf 5436088337) (lf 5436088337)) (lf 129204361715875) (lf 14698569875) (lf 14093889002893577404478)) (node (node (lf 100615985504407) (lf 1867971) (lf 100615985504407) (lf 100615985504407)) (lf 3959840787) (lf 123709890978005) (lf 3457321)) (node (lf 10805829787) (lf 35738356244535) (lf 13208364209916567371846) (lf 3342687))) (node (node (node (lf 1105927) (lf 116558433779736) (lf 1105927) (lf 1105927)) (lf 30239321546787) (lf 745539) (lf 1007699)) (node (node (lf 7748434236364146507923) (lf 15033860148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449485359) (lf 990910679573217428) (lf 3252619)) (node (node (lf 119307280507029) (lf 16643981391) (lf 119307280507029) (lf 119307280507029)) (lf 169328347742228) (lf 69825364451415) (lf 3408183)) (node (lf 35736342732817) (lf 96114251522628260181950494) (lf 8121032745) (lf 3359091))) (node (node (node (lf 2751668233) (lf 13892812828) (lf 2751668233) (lf 2751668233)) (lf 127005875364007) (lf 7315497029) (lf 16712130743)) (node (node (lf 83418980732527781374738436) (lf 139650191573046) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040583343) (lf 9076798002144061571222) (lf 3244303)) (node (node (lf 10404369013426501148690) (lf 15436873830) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1107989974220161190) (lf 123710025212113) (lf 3375433)) (node (lf 123708011454609) (lf 9371810785588751483038) (lf 7181459499) (lf 3383707))) (node (node (node (lf 9961593105864873607174) (lf 13892911144) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 92919941079177) (lf 1958095) (lf 136905708339416)) (node (node (lf 7822230220957683957892) (lf 13893107776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879686313) (lf 1117012018962530456) (lf 3277083)) (node (lf 10478164982626875818004) (lf 12953542813) (lf 15772459235) (lf 3359063)) (node (lf 11476983971) (lf 581699) (lf 1941709) (lf 12482723847)))) (node (node (node (node (lf 4630585349) (lf 17046683655) (lf 4630585349) (lf 4630585349)) (lf 125906229469349) (lf 8486466157489704943750) (lf 16040927441)) (node (node (lf 11879587985) (lf 126455380754476) (lf 11879587985) (lf 11879587985)) (lf 1417261) (lf 1531274456545771540) (lf 140204310388927)) (node (node (lf 118209782210711) (lf 16644595832) (lf 118209782210711) (lf 118209782210711)) (lf 12550856883) (lf 14832853149) (lf 3457325)) (node (lf 10671579287) (lf 35738356211759) (lf 13208364209366475784230) (lf 3359079))) (node (node (node (lf 581639) (lf 126454038577176) (lf 581639) (lf 581639)) (lf 56628540153895) (lf 1679555) (lf 679987)) (node (node (lf 29139004465171) (lf 139650057355316) (lf 29139004465171) (lf 29139004465171)) (lf 7449468967) (lf 1761367) (lf 3350935)) (node (node (lf 119307280490633) (lf 117661971955796) (lf 119307280490633) (lf 119307280490633)) (lf 1499191) (lf 123710025195735) (lf 3522871)) (node (lf 123705863954589) (lf 106115691372703) (lf 16712016103) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 15302098972) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 15906513101) (lf 16577781975)) (node (node (lf 117108525670547) (lf 12482895930) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622125) (lf 123709622509781) (lf 3490067)) (node (node (lf 102815008776339) (lf 16644866168) (lf 102815008776339) (lf 102815008776339)) (lf 9076653868811560468630) (lf 123709622460577) (lf 3162443)) (node (lf 8265006124671490523280) (lf 70922862583841) (lf 16040943787) (lf 10200743943))) (node (node (node (lf 1302663) (lf 15302197288) (lf 1302663) (lf 1302663)) (lf 792726454291169416) (lf 14027432081) (lf 8523833403)) (node (node (lf 47830433718291) (lf 15302393920) (lf 47830433718291) (lf 47830433718291)) (lf 12953460905) (lf 6241869851) (lf 3178785)) (node (lf 10537312397) (lf 1532077) (lf 15772442787) (lf 3490135)) (node (lf 1351717) (lf 1630403) (lf 1957999) (lf 1105987))))) (node (node (node (node (node (lf 1335429) (lf 14228185172) (lf 1335429) (lf 1335429)) (lf 24741763391493) (lf 5167947781) (lf 17114718443)) (node (node (lf 927837191354318982) (lf 100067101294636) (lf 927837191354318982) (lf 927837191354318982)) (lf 1400875) (lf 6107603027) (lf 2089087)) (node (node (lf 47832447049751) (lf 14227767363) (lf 47832447049751) (lf 47832447049751)) (lf 3959857203) (lf 14832853147) (lf 3211559)) (node (lf 4228128799) (lf 1581213) (lf 1062977070778040484) (lf 3244381))) (node (node (node (lf 11074084997) (lf 98966247473176) (lf 11074084997) (lf 11074084997)) (lf 6641602578041397330052) (lf 1477237857080344584) (lf 130857723298000)) (node (node (lf 1543675923) (lf 105565196386356) (lf 1543675923) (lf 1543675923)) (lf 11068532859376786292748) (lf 121510330785989) (lf 140203706269886)) (node (node (lf 18143619751945) (lf 14362001487) (lf 18143619751945) (lf 18143619751945)) (lf 6863008549520194945170) (lf 15101304989) (lf 3375413)) (node (lf 14966841503) (lf 34638576148527) (lf 9076843046387410583718) (lf 3539303))) (node (node (node (lf 1122313) (lf 98966515908636) (lf 1122313) (lf 1122313)) (lf 88859811120685952352403462) (lf 1794243) (lf 1859795)) (node (node (lf 29138736029701) (lf 13893025846) (lf 29138736029701) (lf 29138736029701)) (lf 12819243183) (lf 1540278906820018198) (lf 3482023)) (node (node (lf 972865490711134344) (lf 139652204838996) (lf 972865490711134344) (lf 972865490711134344)) (lf 1396149973036613654) (lf 140202833862815) (lf 3277119)) (node (lf 106113677893785) (lf 105015911309471) (lf 136904835899561) (lf 3473785))) (node (node (node (lf 42334217805837) (lf 98967321215016) (lf 42334217805837) (lf 42334217805837)) (lf 57727649128457) (lf 663631) (lf 206716776947816)) (node (node (lf 99516071190661) (lf 15302344762) (lf 99516071190661) (lf 99516071190661)) (lf 35737416572945) (lf 136903762043033) (lf 3375385)) (node (lf 1286173) (lf 11585104751532957909034) (lf 1013430876934635680) (lf 3178833)) (node (lf 6644097059) (lf 11806492703664705503264) (lf 15906726117) (lf 11275395112)))) (node (node (node (node (lf 1335443) (lf 1835143) (lf 1335443) (lf 1335443)) (lf 99517145063587) (lf 125908377182341) (lf 17114718383)) (node (node (lf 3288473609) (lf 13087637548) (lf 3288473609) (lf 3288473609)) (lf 10994736874783114616866) (lf 14295916691) (lf 69827243663455)) (node (node (lf 87421443301523) (lf 1835075) (lf 87421443301523) (lf 87421443301523)) (lf 3691405347) (lf 51133398294557) (lf 3375401)) (node (lf 4228112407) (lf 1417373) (lf 1892455) (lf 3244383))) (node (node (node (lf 11074183301) (lf 10201096216) (lf 11074183301) (lf 11074183301)) (lf 8412526040113757855876) (lf 630851) (lf 130857454665904)) (node (node (lf 82814444134824463330082835) (lf 13893009460) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1433647) (lf 119311307415701) (lf 3187075)) (node (node (lf 1261025489527668744) (lf 1867855) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 169328347856916) (lf 14832738461) (lf 3506485)) (node (lf 35736342749209) (lf 69823216705567) (lf 8121032807) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 10469531676) (lf 22541666230281) (lf 22541666230281)) (lf 127005338443943) (lf 1679437) (lf 17114800375)) (node (node (lf 46731190509573) (lf 15302311990) (lf 46731190509573) (lf 46731190509573)) (lf 16040452267) (lf 118211661586583) (lf 3178765)) (node (node (lf 32437539397651) (lf 136353804124246) (lf 32437539397651) (lf 32437539397651)) (lf 105015642742935) (lf 9371954918371161129118) (lf 3440961)) (node (lf 106113677861009) (lf 140200551833775) (lf 7315742763) (lf 3219847))) (node (node (node (lf 647185) (lf 11274838056) (lf 647185) (lf 647185)) (lf 10920940892388331929608) (lf 1712335) (lf 136905708339416)) (node (node (lf 117110136283269) (lf 12885450816) (lf 117110136283269) (lf 117110136283269)) (lf 11879702697) (lf 136904298930329) (lf 3522841)) (node (lf 51129505521685) (lf 12819325099) (lf 7181459491) (lf 3473749)) (node (lf 11476967587) (lf 12953460897) (lf 1941733) (lf 12080701492)))) (node (node (node (node (lf 1089541) (lf 15436144742) (lf 1089541) (lf 1089541)) (lf 99517413531813) (lf 6912925767) (lf 9372022478413690945710)) (node (node (lf 10805715081) (lf 117659287601196) (lf 10805715081) (lf 10805715081)) (lf 837765199746654370) (lf 8043744303020015894674) (lf 14093889002893577273406)) (node (node (lf 118208171548823) (lf 15435874371) (lf 118208171548823) (lf 118208171548823)) (lf 12282405043) (lf 15101305051) (lf 3522857)) (node (lf 10805829783) (lf 35738356244527) (lf 13208364209916567371814) (lf 3514795))) (node (node (node (lf 73735) (lf 117657945423896) (lf 73735) (lf 73735)) (lf 56627600613411) (lf 876635) (lf 1007667)) (node (node (lf 1220629) (lf 15302295604) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 972894631594852500) (lf 3260675)) (node (node (lf 88520954929289) (lf 16644694136) (lf 88520954929289) (lf 88520954929289)) (lf 12148170917) (lf 69825364418591) (lf 3424567)) (node (lf 35736342700049) (lf 106115691405495) (lf 15638257893) (lf 3391859))) (node (node (node (lf 84122371432581) (lf 116558702215196) (lf 84122371432581) (lf 84122371432581)) (lf 6715398561535624495238) (lf 5167947789) (lf 17114783975)) (node (node (lf 86321931657363) (lf 105565599039546) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715651750) (lf 9076770979996205891734) (lf 3260687)) (node (node (lf 102815008792731) (lf 16644833400) (lf 102815008792731) (lf 102815008792731)) (lf 1107989974220161174) (lf 123710025179297) (lf 3457353)) (node (lf 7084274890716363292816) (lf 9371806279240076607646) (lf 16040960235) (lf 3408255))) (node (node (node (lf 1187975) (lf 116559507521576) (lf 1187975) (lf 1187975)) (lf 97318121824393) (lf 1712209) (lf 16712007896)) (node (node (lf 1237015) (lf 116561118134336) (lf 1237015) (lf 1237015)) (lf 12953460909) (lf 1117015867454554264) (lf 3391773)) (node (lf 10478164982626875768844) (lf 1581243) (lf 15369789603) (lf 3408215)) (node (lf 15235080355) (lf 680003) (lf 1941677) (lf 12483354682)))) (node (node (node (node (lf 2483200005) (lf 17046757502) (lf 2483200005) (lf 2483200005)) (lf 125905424130181) (lf 4765294601) (lf 16040927409)) (node (node (lf 14027071633) (lf 136350985551916) (lf 14027071633) (lf 14027071633)) (lf 26941055131685) (lf 1531270608053633044) (lf 140203773386943)) (node (node (lf 6715326495144419672198) (lf 17046683715) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282388643) (lf 123709890928845) (lf 3359023)) (node (lf 12819095707) (lf 35738356211743) (lf 128108608413863) (lf 3408231))) (node (node (node (lf 1122439) (lf 136349643374616) (lf 1122439) (lf 1122439)) (lf 56628540137507) (lf 1794253) (lf 1666398938913718322)) (node (node (lf 46731190509587) (lf 102266795671606) (lf 46731190509587) (lf 46731190509587)) (lf 7449600047) (lf 52232641470487) (lf 3391749)) (node (node (lf 720660063086346376) (lf 15034122324) (lf 720660063086346376) (lf 720660063086346376)) (lf 34638307581975) (lf 140202833862875) (lf 3359035)) (node (lf 106113677910169) (lf 140200686117047) (lf 15638257833) (lf 3375481))) (node (node (node (lf 684626317392527492) (lf 126454307012636) (lf 684626317392527492) (lf 684626317392527492)) (lf 26940786663461) (lf 14832738501) (lf 16577781943)) (node (node (lf 117110136283283) (lf 13893058618) (lf 117110136283283) (lf 117110136283283)) (lf 35737416622121) (lf 136903762043093) (lf 3178773)) (node (node (lf 837756402579759250) (lf 17047519358) (lf 837756402579759250) (lf 837756402579759250)) (lf 1531963) (lf 1013431976714764496) (lf 3195211)) (node (lf 1335331) (lf 70922862469153) (lf 15772442795) (lf 10201653272))) (node (node (node (lf 1433735) (lf 126455112319016) (lf 1433735) (lf 1433735)) (lf 1044931881915957412) (lf 15101206673) (lf 8255266875)) (node (node (lf 30238650343447) (lf 126456722931776) (lf 30238650343447) (lf 30238650343447)) (lf 11879653521) (lf 6376087579) (lf 3244321)) (node (lf 8117288054694580748428) (lf 1532061) (lf 8634112179769926238370) (lf 3539287)) (node (lf 24741763391523) (lf 1728707) (lf 69826438324327) (lf 1597575))))))
set_option maxRecDepth 524288 in
private def p1862849 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fde3fb8086960f15cc2ba86168bbb177414c4b05843e161a4f6c9ed09352c0e32b860b0b412c0632b857b0c992bfe2fa868495fb135c26c84910a9d2bee19789ad09392be633487c10fa21db40688a0515551d963b2843895ef19444b14af5825e1ca41974af38a5a12d2578c5190a1528361ac835705a228324c4c9890cd12bbe065812e95db15ac2b6897495d70e5418683e113222b8a574c63509392b9e07f80fb0d69281631e849c8e2b281438a4ae589c619ca571c10306852b8627486728dd71f1437546ef8f9604bc366c6cd0ddd1b4e369807495bf1ca40974add88b218c2512c2e114490686551866a82cb06840b24adb861a0e543e5873d15591f1e3e387148d8f1b1c38a4995932a19aa56cc7bf0cd52b5e242866b13da1272389c7c50e252b562db8586944b2894534470f861a0e5411e8aad0e1e09ba569c11b06b11d863b0843895a306cc1f24acb95962102567c11909ad2b3623d8566959713bc4ac4ac989ce19ca563c40309452b1602a812e958713bc3394ac182320d5a55fc5bb0b0d2af6065849e957716bc3354aab955619a255cc13704f92ade12583548ec72aac33646b988721ae43b146ed8f2e1bb24bcc57512f12ad61f08985930a1baa559c30713492ac654d821f0502161c2c48461005210424d4c1c113512abe08c8358955b08f41a04aab92da0cba554c03900760d12553c23d0b6609b2552c3f10a8e29e2551c96d06592a7628c8a9c9543148427484ba8eeb032c19a422f8faa1dd2114c229000e08ba54fc50702c11d1e0e782fb07e10ed603a83b50dae1ebc3a346df8b8e087c14046ad8336027404340d58002035435687cd0dbd2a7624684b89537087c207858895331f8c42888550cd616b442d85af10be21742b98a9910c616d44218a95109a0bf42f786290c0a25e64bc86849533182c32b85a108322a5e2a186a0952b1aa43344a938c0e2a12548c5ef10b92a3e30285790b412a3629e849109a12a2e08a8086951314fc3504a8783520f92542c5e90c4d2a0e24684b29503179c53fc5750b0929f607484b694f70efc3514a7986020bc4043475d82c20dca357c6af0eba10e253bc307065929d63e786b083bb067c0af41d983b201e40ee4509834214242a74a73890a1312048c42701221092538c0cb065e29be31e849e94db19f41b34a6b8c6e1a5a534c5b50cd9299e1d5834293d319841ab415b82b627a2532c5770b0d1be63af84388d931b2437c4a63843a0cea530c65b06ad297e512866887970f2c1e6808694bb17bc47e4a5b8a8619643524a598756240a52bc5430ac12956072852d14a7122c25a4a518d4e24ea527c1c9028129362e4867694970f241ab4a49849a0f141a943c387820f0c0434a47850607b41424a45849a021a521c9ad093d290632a8674943f011450f4a3f8ae6161250cc66712da286237bc7d10ded28f61f48a3b93e20cd251cc64f0cdd28de2868684946b196c1e883569467118422f8684946313bc33b4a2f8bde1a12516c6571457182c3514a298bee1a123e3c6c70f8d289e1ca83e0944b261c1f44a23872a2392510c75107d1287e33a841d8ca2194c20e4a1d8c82161a50dc24b063e0d6250cc3050661285e0e984ef028d28561df865b0d4528261268a090776284e322835a9423092c18f8352941f0b1c506c199010d282e177808694130eec1a94a0785da09341414a058d8e1cb237dc6cd0df51c763d9871c94070bb40434a01850a0a0c0f6822c93ff17bc2c349fd891a12d24fdc1d3028127e6242849e9343196426a47518ea2268433349f78dc21bc63e786f093eb037c4f449f385ea0bf444549f192d61d3238cc7cf0e3127be24f89ed92f61f02484c909002927ae4038925010d27a624780b491b7236c3fb801493cf0bf414149e58c9e262a4f1c5430cb21a824f0c8f9070222ca4efc6550ce527762e1867693b719442dc866e93b3171c33b4993872a264a4ebc5c30ce11c3e4c7870e93ab15f432649d38ca6137c33949d182521cce39987d50dcd273e03a84390da61f3c3af49cd86aa0d640d18120939719442de866e93930f944c88342938f170c33749c589d2270e29084b4938319442dc8670937f122c26b47a18f8a1e8239ec6cd0e791f4e3ea87d2937b0c5c1ab47c38f8a1f0a4ddc79d0f7d26e60ce80b3023d1cde3e287368ef31f143bc49b7847a165a4dac6cd0e6126ce24584d09363186c2b149af82561ca639487d10dd126b63b8872e9357036c24784b493530744043472b877e1caa3dac7b50c7d269e17e81bf07e11b6e2cb863b06891af603a86bd0db52696102832c93471cc433589a18d9a1f2a395c3c305fa021c02e872a933f100c24f499d8be6161a3b8c6c90ee1266e183832e933313b4339499788fe158a4cac98f0f7d1e763ea879c93270b8411e83e1068226463a5898f8faa1cca115c005001e08aa4c6c1f30afd262e2e4867093130f944c3c7c3130b1f143a746b5800201d435887cf0da51ace00086b50d65260e32786709303124426d497f860a0cba4bec6cd0ea125ee3e8876c92f3145c292844c92ef01e403d83d292eb000421c86b30f7a1d824b9c5ef12e31484342472b85060a140f6825a8d871b0c395496f88fe0bfc317496d8f8225ae3e887288e4301d417486d10f9a1c824b4c1cb037a021a4b3c5bf04a20a0a224c4490029) (q (ReplayFast.packedGroup 6 0x2dc61ca830d16e20e344428b6f0e96263c57188b309c622d25bac5bd0ce12dce00880130ef92dc61c68885114a0b8418683950ce60f8c328874b1172263c5564b6f85c20f8a4f0c3ab061a299c4f0834096db0e2c4134b6b871622925b4c0130022236a5b3c01300221e5a3e2c0130f892d86411830d072a2b443a5898f15c621e4271887a943f287c34246bb819e0194204804d040e1aea50fc5ef1075278611c8a1e9327247449080c513c2040c5b38b610c9e0e0445e805513252d865b3805502060c344c9812b0dce263c117838115c62d4c5b088bc96cf040c1868055132604ac48186e70c9e263c1178b6595c62d4c5b0c3930a661a924f0c9e109c62d825b1c3a7111d2d8647d8b5f870222d25aec8f110c12d6e17088f110960c341ca83e30e96263c571885909c6216a5acc8a3070223025abc01300221eca587c38111152bde14486b4943f08d45734985930a24041c088ba932704ac3998a66930b247448a8921908e0e04426491d91ae0e044524915818a2454081891d0dce0154095491d82060c344c78a67068a08f4339864f15ed245648a8672923308d40ff826c922b194c4f049118ca2194c4a6490d8b7215cc484c5890b0e1186230841091e303140d988f1072a2224170890580aa0fa44c2812e91e30f94461c74f0dd62b12455c1b305c22bac49e84e3127d223e1868239068121c6439886f0d692146487892b101a1ad2418c6110af21782179c48d0a7e142a148c31d0522083412581fb0c820d641aa8115078a021c02e82f304f9043e06d8111021e04fc524805d010d201e18287cf065e200e4b587348fff134c26a865d08351f8e2ba864c8fab0c741e48372864b0c2418586b280b30164051410f864a123c087815d01691f4632584b88f9f0c141a147cd860a0d022d2c5a50c8216a23e2c0110f711ef61fd84b88e570f0439547bb861a264a238c471143d005640780148f6f1f7c3db47b390361eca3d7c7f30f5d1eb63fd87ac8f471fbc3d147b9900e24223cdc80b0f351e6640b87988f2f1f8c3cb479390261e4a3c2c81f0f091e063f387808efb1fac3be444d900611323a4c8010e910ff602283fc883b11c420e441988e2106220dc471083511363ff844c8027004c226400980121132008c0110899005648880148f6f20c400a47b3923a00523d7c8c300291eb647880148f4722ac00a479b921a00523ccc91900291e5e42880148f27245400a4785924200523c0c87100291df644780148e93241400a4447888e00521fec3fd00290ffe1ff8014887b10f400a43fb87f60052200c40100291c363a4870c80eb1e4c03a40018f26000235bc7af0d6d1d663d787ac8ae31ef42b847098f7a1c22371c7bd0dc51b563e786d48df31f3c37c46b18f9e1ac23a9c7cf0f091b2e3e686ca83d71d4c0f540238ea6008a38bc7530e2d1b763e286dc8d831f1436046d98fa21b6235dc7d10d751d063e88740815f1e5c05747578f2e1df238fc7970eb11afe3d986be8e0b1ecc3d147038f661d5a280c7d50a010b063ea82c08da31f54368463f8f7618fa36ec7b90c7d1b663db863e8ae31e6c2b846d58f3215c2280c7810a010b0638f82c083d71c140f546d18e0607aa057c6dd015d01d636c80748d971b4403a46c58daa01d2011c6cb00451b0636080228d7f1b1401146bb8d7e008a000c6bb00011ade35b800095cf00e45734ab180122ac221cc46d08712bb61fc8aec92f310044bc4a1f87fa287a583c657161d2bc62468af094930c745244a67861a299a123c03b048d090e01d8242821300e40844245807609122b8c3f90ae1180e23686028a7311ac29c453b88d614ea23cc46708f1043601c810c821700e408549bd88ea2c1a4c6c65513791ab623986ac883b0ff420e441187f61042030c03f00c1017e01f805e890311bc240412180820482091c0410245047e020811e84b3010c12c42578086095a12dc04304b5153e239854e892f0ffc24b441387f6104a30bc401131915fe200857e8aa311cc2a8454d88e6153220cc3fd0831177623a861688370ff420d42cf859e1772284c4730a1126e602089b896ab0efc1f84b53890a040c26246d78dae01d253ac00114ea1b825a8c30b061208243594b4f8c82162a358c6b100012d3611e826c8e8b1d4c3a2473f8faa1cfa507c09d141d2d2e2bb81fa8f6b14fc352475f8b6a19aa17cc7d50f690bae17c82eb010d10e621c86030ebe1f3c3d547258fa61efa380c7250f5e1c0208ec661023a0d5a5a4c7310cd51db628186a48e631f2c3e087530fa21cc43b68a05940a0cba5a3c0410086207c32d835c968b002c0208003007e2d0e07a813e9683183c3164b3f8232134a3fbc8df0fed2cf630386a29677116c231862c967317cc2c64b378a6e14d44e74b358c1618a237ec0750da21f3437e4b338be608642c64b3180f601e41eb4b2f8c221a8a26cc1170a8a134e269864309b11b5e3d786d6898313042cc4b2d860a2ab22f5c6070bd618b24f6c48513da19a2595c71504d52ca608984d4964f121424e4a4586ae0d5408a8a44964b04640a14b23822204fa590c5050a06134258fc3bd0776021a58ec20510f92c6e18289a4963316d42d7887e94070bec5014b17879e0f440434b15845e1efa589c05d01452c4624284c6961f093c30a85a2961b03dc26a4b0b8ae62c0a584c2fd07e1) (ReplayFast.packedGroup 6 0x1a5c2998b93172b158443d4b9390f6040c2718878971f19545c7867097230e344214b8b971619bc5c7c5c310f92e361cd8696971721dc41180cb13361cbc3b8887510f6138c43c8485093e100c43e85c30bde25e42c24b858012004c0088780809301245ac4b7587360f8a5acca2f12b924162d6863081f30ebc34b4049809203e4136c26d11911f1651789408e2700243e2432b87362b42136c6550ce2170c4a040f980920cac3898b7516b203e4482826d0b862de2136c26d0b86239a136c30716da1c9c39f872f0dda1cb436385c30b5a032c5c282d900aa2b14136812b0126233c408892f122608c415980f7030a19542de835906b61b4c5aa895b06420c7c1c9838712be08dc3c98b8b10b92e161838b8516d92e2e33e801706d2053c35840f9945e2e2446740af81960c1c1458289051a1d843b286b30d7a12240a780f9015d2e2632a867091e323d44784b5996b20e1447e4b858e5a1b1c2d6805504e12e0e3ba872915892d5e4cd839b16ad2dd65178b7505c228a444d4b6780122d9a5baca2f16ea239a5c0c6c704e12dd6065899b0e5a25ac363874d07c60e4c1cd86850bee2dd45bec64f0caa23525bacb7900aa2dd41384b79840a226a5bac5b312b628ac4af4b6988f618c25aec039006e04aa38ac7750e2a09c25acc5fb0d092d5e4f883e4952f081451e499387460e94362471380921c4c451865513ae22da48eca2f116d1c4e3898b590caa19c41c089058b8623f2389c32b120a1954338838b071a170c38982e111351c4e2e1871303662172447c5f716f91c4e2d6865507d21d3c375871300aa223a482c38b071a221c42482e1036603144824915915e2d72447c31704e209bc0fe823106760d6405b871b81ee04aa368c0b102411afe45a8a5b1179173e0d9885a89ff231c009800900221eba22ac22f0dcd0e9e1688258865720a4152c6550ce205c62e1883a80931c6c02488d711d623844158385123a222418280cb040a0cc4393872f0e5a263c37687710e3a0e144448387109623940b8868484c700245b441718bc6098c471865309c62e02024c71b061a0124480891b128a20fc40c893506560e4c1d583a9074e25941c2889f07020e1c45d88610196081455983f10e4e1cbc3968957131e1bb43b8871d14b6253c242810302e2098c55e849d0252143c0d886bd05b20a942e784550ec90cae41f8901061a0cac4b28385113e0e0445d8ab30e4e263c5718aad129e258432c860b152e255a195c83f0cfa0e1444f838111762acc393898f0e7e1f4c34b84ff0d2905ae0048b5680931c6c50f891502d61a1402482a98bde2502024c3ab0d0a178c1d383a907260c340658b6d0e4e1cbc396898f045e1bb43b8871d06560e14447820516ea098c4c9868516ea01245bf4263820605c41a2812b04c60aa2024c6850bc61c745c3898f061a2de411e834500920a2c2b686d080931b1c35f866f170616b4024826c8d7f138c48586be970703ec5c2866e96f32de42718951145625325bfc5ef12a52dd61c38a909327193c329895082e31214081849d02e204a2447c8a10c9e1a942998b530eb3225c52d88988657240c32786a30c3219c20b5c30d13261d641c2816b128e2254327820506561cd45568b75128505ae34285e3070e0e1418680cb16da1c9c397872d131e1cfc37687710e3a2b8c556891116fe08144478b8316f205ac31a88070f9a127c11a83f30d7e2e1e171806305511afe07f80fb0d7e01944288ae709c6249a0b5c71d06d20d9c0a6814f051605ac17182a10d7f2e1c271890b124e202436280550d7e1aca5c3c85100921afe20486be96f32444342866f16f2272c4aa4b8596f221420b5c5e302d60aa25c1cb7510bd05ae0b58ac497032de43374b7f95c6228444b889916b7138c52b4759861a19f43ac8385112a081419587350fae2b8c34b893d0a6624fc2718560865725ac19583870186215a3acc67d061a0e145b68727131e1cfc3e98ae3155a1a5c34a8b5b09ff1f3411c8a6701fe0c345568ae30cfa29b41b4828d0c061d6427f87910a712df644985f516e700245b94b7b80221e4a4c9c8f701960c345b688070e4e040c4c788f9155a194c5ba88fe930b122424e4915930a0e044588387108e264c48a4b5d8026004400487a2930b23dc453838d13262612478c013002200243d6471b8e36251441f88eb072a23c4065899b12d61d345688b6f10c20e3c44f48f18e3620fc4a288bb11e20e345ae48f18e360e2c45d471b8e360c1447888e1105628a44448b6d05c21c9c4b5822f0e9a0f8c4728393074223b432786a514b614cc5a988e291e30c141ca88f116f62df45b689a511292df61ca872712d6263c3a68ae3155a2dbc5adc897113a2d6c44c4b7b904a2dde5b7874d16d725ac4d248f1860a23c41c78b6b16da215c5b8c0c3065d2db6065832e96d70e54393896b131e1d345718aad15a2216442f885b16b7138c4e548f1872a0c1441a838f104203441978727131e2ab441e88ab8ca22dd238dc8ab071e22ac5b588ab11e22db2000c0010e360a3a478c39511560e2c4588847018a06cc4618ad091572dc4455884b11c223c441548ab943e22ac42288f1112922ae5bb8b5b1156215a5bbc685072a0c345b7874b131e2ab457189110cde2ddc5bcc6210acd2dde49f88f110b52dc65b8838d11492dc65b8838d104d))) (q (ReplayFast.packedGroup 6 0x1eaa651c2570cbe0962650c9370bea17a40b54c9f859a0b440fd4bcb8cb22f2a4c0c4470f360ff4020865913013276226801100260ffc1fe879b0a86196426d84d109ca047a64ac0131929326e008800901e132661028868992f0c140d04c958022002422683271735324e0688ad686b70bec1768b1f010e04541ad4c918232198427089be8c2b195c30a4c8f8cd632363e589b506691f1e13587c70cd51e9e32f87a68c2b18541e086a2991705240cb8144991317dc4b84c87856a0acc2cb4c8584a2197c1aa4a6f94de2aaa641c0bd065d32062db8a3e98ff18142bc85a2961716dc5854c7d8c16195c63dc6a1034e1a8a63cc5b10ccd31de556823d0c76165a63ac0c515ad31ce3df8aba98e326ec2cd4c6f860a0cb2636c411088230b2635c76103c21aca4d7c103060a032c4d78b6c98d31ccc57142398f1a14ea11ac239046a1ad2633c45908212ffe081841718ca131c31e8639068a2ffc2cc4c658efe1dec39e8705068a18ec2cc45a98c9e16f42d44a2b8a8613442698493023e068c35245a98c1628ac58185a90af60b4412b4c638c7a131a630c103082e2c4262fc0bb01921ac262ec54309c6134a12fc30512fa26d439e825f07c519d62e3867498b7190c25b425f8682097c1964c59881210145764c578c9e266262ac64f0ce5314e0d4813e97eb14cc5fa4c51882e131a627c0c303662b7e56f8334989b19544c540b98da61b14358832501720cba53dc61f14f5312e32a8c498b8e19c2552c2310b39155e1df86a50aae2a92623c025005e0a02622c02900660a02621c5c10b513106118859a9857029c0844c1f983e23924e8c9d10f9d2bf626b84d1034a02c408f411d89a6135c57e864b034e0472367cc2b0b0901a636586cf00d130fe24284c2987b03dc0a34c3b891612ca61cc047085130de16c827c986b18e42ca4c338af21932618c0e9096e00a40a24c2f8a3212d25c1c0cb170530b62e1858508b20b26318862705921772615c033082130a632885c10ce1309e242849d098625ec3bb4c258196201a60fcc1f0bde239a60fcc1f11cd308e0cd855098430be43934c1f92e2238446f89790932170c60ec5870b0a306e0198a33082130662768676898b131422a8128982f0874606473b882e1cea60ac45f0b19304e27789dc982308742e3833b0c8a19c25facbf50d41303e2b985a6981b17144ff4c0b868a0d0435b818f0dca042a604c0b703520522603c65309be26ca521c2d105a61a8a14cc2cb05310076063801d025e1ba44b5897b0662008455e401d80360074521429983ea0a62505c2ff1415301633785bd0835300e18283a1068529c64b5897b14e1290e5218330980308f4556859b17ff1c1439c4bfd896a2fee0188412959b147c5664bf98a2a14fc2b04a8b8c6e1a523d3cb1f06aa0d5c12a8a8a8f4b0c5c1ac4757863e0c841fd40fd820203f435a473b8b661d5c31d8639155a1cec2614757847a16643d387a50e7a1d5c556863d09852cf61e4865b1679184e30986a297ef16cc20b84270852100c23b85850c4e15a45fac5fd0b292fce02a85b3047a2a9c48c834504de081c1718ae697e319442d385a105a6095a5f7c65309c619ba5f6c0c503662b1239dc7570e752b9632a8ae497d70c5c19d4be9829a06ac0ba4be78bfa189a3d5c7250d2d060e1cc818307c91c6638c87ab0c050c5618a84890db12f9615e82b504d5060e0c1836887530c3407f83a897c718e42cc4be18c0e1a8216fc2df07460f8a5efc2010d612f761868aac97b70eac34a4bd9903a247c4e74bd785ce06dc1f4438990b60e2444c4bd5877e29825e9c05508512f4618d87ae95530fdc1f9849a8fe32aa43f84bcf925e244c40889ce809301245e6ca2f10f92f2e248864c979307fc11a826a978f06dc36247658c6a19fc34084530ec92f164c38a94978709c40f0826e87530ea41a1404980921f125e0c38f10ad2efe29986968e27249438940498092287a5decba510492ece3e58666809301245d98a2f11cd297652e868496f717bc5bd4bbb85c609c25dbc04f036204ba5bdc9310bea004c0048b7a97672edc06580c5123a2ecc3424bb7976e1a145dd830715552eee2f788b6976f1a141c0838b071a2a4452e81b3176e297a5dcc5ef11352ede1708bb5945e226a5d9c38d15212ec6184830b04121acc4c94baf809e06dc0974bad860e0da25d5cb8b093a2ea62298b98974f09ac00d826e974b0e6c5b74ba3807200dc0964ba187020e344264b9f87162e761c6884497370ffc200864c88a71274229849e97331ae43c485128f072e2c36586d70f061e4429c848513f2127422985128a03121c0a8850f171614025cbcb8b0a712e561fb83f3093d2e460d7839907c92e3e16f839707c52e2e24384fb09392d86065899a96b712142448a75021903e633e819101f12b460c381890d2d295e236846b0d250126024886b104621dc4408b8f10d20c345ad83951722220c3278b8b071a210c5b08ad10e96263c571887914ae21ea5c5cb8b10cd2e464348395104619f45cb8b9116c22b443a587d30d2e14cc5ca4b8590ea2e125cbc869072a208c43380cb100e040c43d88791727194c5724b5b90d621dc5c78869061a208c436838110ce2e4c06588830c9e0cbc393898f045e2d9443c8b5b10f52e4e33e83ab10ee0c34411886701960cbc40387270fa6) (q (ReplayFast.packedGroup 6 0x20c64e4c958106325228dc0830a35155e0418556823b020c08e47a781061e9a505c0831415002604180088023020c008410f8106043a148c0830521004e0418012963f020c58f4a0f8106283a58bc083162d0f2e04183ca8787020c1e14a4581062912175c08305d528360418a0c94f3020c53c4979810625e24d4c08313511cae041872a810f020c0434969810625a265bc4b3006212d25fdc4b3096a28cc5fd4b758b7a2e224fbc0ab02a627dc0864b518b862fba560c37f11d529464da8b6c92770e6c1f24937863a0d62498c405093524b61ca83e2925303444cd49258cc20c7456048f582063092463c41709851ad60f086b4915f340c19a4475891e0ffa12bc1f504ad11ce0d480488107020c498446f81ee1322041c08308ea11bc68a85c30c4d11165a887748887317c369443b82220d6217bc2050669020e0418d1508de11d431340858cc22b02041c93705ee24b42378d1508ea18b416c85ad0886111421d8083196e24ec35486670f9625f45ba826312e224941bf8855010a14341bc8af9115d02162378d1508ea23d4316408388de345423a862d05b20f644638a5101061aa433387cb12fa0f8a041cd1508860214041844508e610ec23a893b13c61a9c4b8892907a62494342837906fe14344578c9310a92946239847514a123d6237847305b20fa40d4856290eb08f41a342f79a2a11bc23a88f505ee21d417e862c85ef0bdc49b4893861a341217bc8f50b5a19ac3e589b508de345423a862d05ee224c221844508760e044578ab306ee098a515c659145529461c983a114a1346605383449a2f0c141d083409a2b110c2228b7a996f196c65b4d1383662baa564c6531591344618880fb0689343e27184189a1b063c0944d0b9282032c41d46ff8dfe06e2684c65f04a60d52394c729025129d631d834081a7034c0608a7518552a8e3338305154528f606181b31479341e27384189a0b0eac1a04d03819a0c92680c0cb093902ee05d898499ff116425d445d8c5e11743144cfd84160c9267dc5e70c0e18b267cc7c10cd133de30386a697a30c645e84cf58b5a18a2679c58b08be1042678c5e70b0d2ca62498b2899df1b5c372810c99db257c1d088ce99d733441aa81fb059a0f5257ec4e913bd080610482010d65168632b85a50b4215ec50a861504ad1bf637e81b894d71ccc1a149b394d62ab208fc48b13662bf40d28cc9000a047a66bc2e515cd33162778a4c99630cc43374c818a321a12616c05d027d2eae5ca8baa8aaf196c2ab4a7b8cb629ea602c5f11859043e005810e96b70fdc5ad4291801a0a4220ec41d180931a62458cb09887010c02285a48f0711ac3c14bab88d62eaa11ac03b046903f601c80fc966f11ac59b45018d0214025adc03916b52f6649c8bd890e31f944384a0d998e2832012cc4b004930160228c0496e30c1c5b84c358cb63312567c661159d2b562b98ad49473194462145158b7a28e2179c51505e52b4e3308ad29823198466b4bb98bde32025b9c5f71771237e4498b7284c7237c131416b926e05aa20ec0450839106e022841a91d7307c4754b7d8c820b3416a85e0959724ec0048c108b1307d412c43318c9e2df432889630ca625445658bff16fa2b2c2c4864f186a251c32989510ca2258c4418c69117a0c14065833119d61c9a634c64f18d208744af4cdd95c61cf431f4c6996fa2b2c327865318d225422c4c64f16fa194c4a88acb0b1222f40fe8c6999ba02dc081838d07020de4431890311da06cc186839518d204a22c4cacb0c9e194c4a8865112c62df42c48bff1106171c4af45899596193c61a894716fa07f432989510ca2258c3208ced080616244af4ced890a2af43b58ceb845e3182674c5030aa12b2e565864f0b86257a61ec04718792b2e565867699cf0de460f4acb8c9e2b2a672c641121131b61128c6d0b091b7e02d86df19c70a14162825a99c3039c66fc21b067530c602d8c311916048a579c0e515e53376322833a986b193c61a895898cb0e541f24be3868a319439c84c70e0a2f8a5efc32f065a03345ef4bff847a2ffa61ac9dd1869336e029804d0d69277627489dc988f048c0a34c358c9e257a5ffc5b317fd304649d801300221e12607c22f0f3a30d426349d984a2197c2ddc5bb181d273666389cc8833011420c44af863a09341e2835488c3192c26840258b8e2764624821d1822190401285890b0e12bc2304025800e00946238031050a1624162857304b5336620984b899af124c08d84da99ab20d4669c4e9107133461ac81a306a9333e0d384da996b18c465a862e999b0f243514ccb8d461a84660c1a70a9930de0fe8c369537123c295864b067514ae107821b07fd146e54d840f198215d4295851b0011332625b84b508be104a663c04100860d62662c24d079e0d52661c27f004e0a0a2edc5db0c992ade18f8ab699832a6c0768647097132fe1288358833b080c35940b38166067265ec3a30c021a5265dc21f050927fe10e89fe99730f0430786a2996f11d423986a0996b175c2ee4cb386f20e04475839b120106760ce8120818f031c025812e996313744e14caf8af218142d54cad863e094c1ac4cab80c2051a654c143004a051a653c31f07f9329613f809905012d9e06880c310692b4e1908ad290ab21545b34a13945e143457d435394260d4a3d5ca950742) (ReplayFast.packedGroup 6 0x198450d813b01b204f6073801482770c5c2848cdf0029038647d892912aa35f419e88b501c203dc08c8115027604f261bca0b04f9127e1f283e301260b7437e413d929223ec4ab86a9116a19a43e589b50f7e1e74117880f101a243c12e85af082e131c31c85990462282c13e81fd14ee090c47280e586fe216a070c95712aa127c07240d781c2035a072cc41027a25244ab86a90cd21f2c4be87bf0f3a2034487825d067a13c42d7841701ca03a406d815710b600541bd8243049630dc1f14c419292255c35486690f921c7c3e589b512fa1efc3ce873f101a243c495825d067a13c42d7841701aa216c6c881570a6a14dc121837b07ca0f8c0d481b5027e011c214842708a200845768599190e2efe0f0885086f70e4c3488c4106a5090e3548d910cd21f2c4da87bf0fa61e7419a81a1019a18dc31d8309197a166435887070485055e3e9837a81ab1264407880d121e04940b3815711ca19f41cd830714ee0da44cd836703c6035224fc6a90cd21f044bd87cb136a25f43df87d30f3a203c406892b12aa19842708a1b127e106c2d78d9b016e266c472831d149224941e38087072602245df849d093e114c2048ccf10b6364428783e507c61d8c57681ad190e0c244284ccf999e035e06b80149b37198450d8509002a016c09f81a912762394492839307c9349e073833a86f708bc3ce84c30c6a18e434b8d270b310a6602d80e11b3604fc0dd808682af03946cd8a4902b6055c1e3808682af0c746cd8a111a5a0d4c6a381bb02ae04fc1b9837b00b6112414c47bd87fe1ef26cdc05d038a04fa667c0e1199d142619085089aef29cc58a866898a702dc6294d479a5a351c1a94bbf890618d45df84da971b19f45c64ccf82321984663835706b235dc284824b05a204fc02d805d07fe333c0434d7d92b235f447d43a7874e1e926becda310f624a44aa8d7d12ae1aa42d88d9b0cd936961bc88e49afb35f46d189569843308453b4da38caa365e4eb8952940b25ac4bd8a048b130b2c2c44d7d9afa23ea5c7cb8f1af535f649488b512b224ac487880d10f61aa454a87cb12fa26d46be885b1b22080416f8d969afb256445a8a950f961c5c4be887b12aa16c4406892b024a059c6be8da1871e22626bec6a905c22dbc1028d9905be0e94138808d811a1bf25c7c67d060e24ec5c781830dfa0e6c04983e29af70dfc47249298cbe24a418b8cc71af609446be87a49b3f197c12887a50222046418b8cd106aa331c19d8379041e086c1ea840105aa16aa6bdcd7b11f5367606c80e70f5935ee6bd895910f62a546bd89590d5224a46cdc7cb12fa35fe1c583791afe22626ccc2e107d1363e6c1833a9aff2e94472492991f6363c1288d7b0cbe22d44ac880f0d5219a43e589b51b32216c6bf811909c224dc49f892911c936666bd89590d5219a43e5897d101e363c6cc8d7f883235fa6ccc25102322b4c6ba8cad072600541f280e100b6314a06ac01f01a9363e47d8d7b116a2564495890f101a21ec35486690f9625f44da82df1b1e216c6c882011b2f364c52f83e51b2b0b9c4c94d93835a06d43624201840222ba6c8c30b017a2aaa6c7c9590d5219a43e5897d10f60b7c3df873f101a24ac092816706fe2394183867d073624ec0c183e301261bf26c6c00b00060052056cc2b021202b4555403d807200f45888808915f22bc196445f9772117c6c24d8b85c21f1a6c4c5190a521294619864d089a002400980110801361e1fe84da995b197c6564d85977217bc208803315a9360e03c8199027e009c0304d8181b2039c3d94d7f84a2197c2df85a70c920d646beccd1027635aa6bdcb7512ad35de09c8d769af3035c070879a82b70c74088815a952f0b8454b49f1840a29dc4f88ba4935b26b419a4d77838a2832284c493023602d42848c1081df037c0778b9a9adf00240098d6e933b17bc4ce4d7584a20d4a53ec40f14f928d608a8a349ae7073c0df80869ae31524350499d8b6e2ee43138629146602860508480843308644ce4d6f80221eda06ac0a901a935b6004801100261e4a64ec009193935ae50589669ad3150c272841b09a5359e3138d65814218a26b1ccc7162e29126b0c07b03b5357e1c985fd0a661a9a6aec05b19520514507802f04f917062e0841a9ab700a42084d59946605aa6abc3bf0d4935563da816a9aa7145c51745ab883216aa6a8c6110af216aa4fbc18b13ed353e2f6858a9a9b192412885a71986329a6a5c5291a8135261e4831d06b9351e12680869a8b124c3264ca78642329a67fccff0acd34ee2928d3a9a87002400880130f35350600880090026005269fc009044d1036207840d089a004400983fa8f33004400980090f3134f62948d3b8bf21a1269cc60b13c5292e18e8a4a9617182c2db8b0b0c4e105423b84289a6f149428b816a960716b45814d35936a0cb2699c041008a135a698cb170d4a1a8c2a58d2f8c1e021a696c04100860d4a695c93f0a4e215a694c9590a4e218a096c18f0259349e118839306a5168e30585a29963170c6584bc197822252692c4191615348e2908bfa9a4312ac2c6858503e619242ba8011089a00245cd4d1f891a2e1268ec05515e9047e245811f09ad346e58e8b7910c9345632384a70b1534162868a2e9a0728bc4af4a03843215cc4ce40838106280a1adc08306b5326e0418c9a993b)))) (q (q (ReplayFast.packedGroup 6 0x223e51785ef0a5e368a36fcb050821167e42d80d11426254a2a7c5c70dbd13c62ba8d4e8217255c08584bd09e1042e47d809503b622d46d280f98d52233433487cb12fa1efc3e9873f131e0e84406892b024a19f4186889314ce1a5407c82bd071a216c1f283691b26053c08541db91f61aa449f8095119a19a43df898f074220344958125060a1f3c68b86690f9625f41f183e515560acc049818501a21bf20cdc48d185d038e075848b14aa12dc25a8519111e066c2a780e30c8a0c641c484d51a660fec09b821b03b609f420d859f0509038e08e80e28a9f002c4d9419b8336153a447c0eb0292050c01f805b023a044c44749ff8b7e27fa238c4710916194c60389bf0cea06942a7843f0a3217065fe8c3a83b70524645809d03b511c62e084709517016c0a249ff8ae627fa520c57519e1169e06085a68d3311b423586989367124c08987fe93232dbc4c2c74f0f8629a213cc5e91a81097e12f82790cee170c4a9410b8dc6042a12fc25f116a02541c5889912ae23ec43d88cd07422f1447d89570d522dba0e2c38d10b504d635483a10b6231e43df87cb038a1c5c09a425f812a233443d825f11f5035e06b833a921b194c339488f86320fea050c0a10c511ece242848902151cee06089848dff0e341c788848c03106412145b98bd2223a2d3c48915f514ae11e889289830acc15a8a8b06810f1632283c488c3085411287b2878b0c0c3258b0d06850e26322846084f3025413c838909da233443d885b12ae16d447d890f125620344ab86a90cda0f143e544518a32352a1c4c279012a233443d88fb10b60e8422884e71a0e252426088b507120e8445589550e76105c2d9868918020c346d24389919a0e8468384c1116a21ec1c4823d07420de41c588e511322dbc4c88892898321ec466893f01a225fc3938953131e090c596895488a321ec13c885b11f60254466880d12ae1aa433487cb121e24ac1e2c3a112fa2dbc44c8d7d071622d2187c0d112fd00ee01c803b068d09e604a88fb04f2139c4a488cd10f60e8418788ab12aa1cec20b85b30d12300418283c4861f0c3c1e2c38d11690c3e466887b061e0e26455895484f323ec4ab86a9012a233443d86690f9625f41d08279071222d213cc16704f10e2647d8095119a097e4ab86a90cd21f2c1d0825e848719442dc824286f72c642d98960861f0e84596898f0e962dbc6d041c58f3a263c11e85b1038a21d453a84c084f32dbc1c441358f3a263c1d0823d155a071443a8c77061e0c440c8860102161b8437281350d61090e2b98bf10b4e001c0f6890c840317f411885a4838b263c3e989b28377089410a8780827b0e841cd88be826b1b5c1738ba681c308f46c540d7999200cc25b409592b2038410080950b92290206ac317023a02b4071409591f6025418b820101c2035c06a811d80b600fc075833b041e087423a8cc881ab080404a80d512a6190418b811c81ab080406b805d012a0c5c07080d501b20444506814281ab080406b809512a6016c01f8317043a0cec09980d50f4a100413c890881af025418b820101c202b407180d70cbe09446108cd11ad5038e075814506763384020820f0a560fec25b40d781c2080404a80ad062e035c330895712aa24fc4a48c410d5216bc24284170676199407180e70f7e0054117824b098e03dc1bc8135028d047610e85c50676039c48440d7883603841008095015a04744ab8955127e252435485af082e19943df822f162203dc0a28a1b027903561258ab70aee33ac1b781fa815b03640888144812b038410080950caa19d44a940958402038404a880f15a6094432f84190b76254a04ac8b5012a216c4aa895711f62034487892b040209740708c8712922a543e4871f0f7e1e743548d91067a16bc20b8157048614d40568047084e10a4228802115da16542cc85ff18d502b63548157082e16bc54a87cb12fa1efc11780ad01ee131c607863d0d221d8c60483e4815b1f2c4be87bf0f3a0dec5438146812b03841008c87129225544ab88b511f62a543df87cb0e7e08bc4da809501aa2bcc07b848318a102560708c8712922554070820111f6255c45a893f1aea14dc2428a950f921c7c3e5897d0f7e1e7411781670d520cf409285af082e131c07b837b01ae011c21483e5015a025437186fe81af203c0a28147016e035c0d481c503762d5c5088087078a23926bac6a902af16bc20b815695a7094432f8119023a2b4c6ba8a1b1aba0ff26d3c03f0289368e58284110b0904d609a835282af055c3324c218082010c03e807f1a5a24dc1ea415782ae1efa237c30718410806100865501c219ca0abc22f08de055a6bfc48309852e3e1be8884823b046408e420191f6255c10086a910f62f146bf420192ae22d447d86a910f629a447d89570d5221ec406890f125604943df87cb0e7e25f44da8201171e216a6cdc0d901ce0ff26cac28703f535f64be89b5040135861c5889899070de445a4201999e08041858c82999f0b7c6c983e51b2a0fa2653c2e11111321e330811908360472494c661023205140a1809714191c96392866c8dbb1b743a1413b8c96329c56740e192b203846268d7c826b06646b083d481c335f407083170276044409a8c41067504ee0708929027635f2620c20f0436005209dc317083604ec27880eb0676142610e89528277) (q (ReplayFast.packedGroup 6 0x226c0d98ab597da0b8455a470f854212643878b81170613bc10b89cb12b6233c1d08b2d0e6a25ac637897f1a3603441c7885c970712641508b8110752d462928afe8e1f0a8424c8b510e1e2e062e185ef12f23072387c2a109de272c4ad82a117020a842d984ef116e2e4c4a5841706f20e2c60f889b05c208f43dd830d0e1e06a461e8be29703085c4674b5185421a1c24c88271076170c2f78b51171225e43008c6d0b0d2cde1bf8846961b01543ba8b830e5a0f7c5c04af388823012569c05701452a6e5ff88ce8dfb062437e4a65835e2f1a513c97d144d09161b381e5048909be02a826e888b11145b64a5580420c92513c9b517ae2db45d887749437061405347cd82c602d23c5cca102d6149434247078db21a242ca45078cbe141c19d878b12b9141e32f8d810672094c2bd87cc815b1c1c19d846102220c5c19d8225042a17bc2838259143601ec03080ac8a0f044418b833b071a1e941a986431b0602d4517850702c5286e12c807b058a0b4c030862d0aba04fa509cce31889280e32085c50bde230c51986de939316b44ae85ef118625e45828411088211ec16449318806230e2e285ef12f216123e6c3170f991e2e23081110f4a1e2c1ab47cd86f233aa3c5cd8304aa0f52084c31709ca198408c89290212286c6cd43e7836a0f9a347c67d098f0de447541578c821782084c31709ca198408c8929159e308450d80e701b20ffa048c5af0cca1efc3ce822f062e0cf401e894b02ae105c04886330d1e1652048c5370a6a105c24285af0cca1efc11784c70fa61a643e4871f0f8225ec3e5897d0d2a32f42ff8417090a3384048833b016e1e2c5d540918b5e083c4898793014a0244084478b890a02dc2298bcf071606d444d83e785ca0f9a048c6e10dca1be436b840501211c1e2f7897901ce0364230858b19e62bfc20843f989ca2cfa1fac3f507f2165236cc485118d1ad610e862b8bde25e460645a7890a24c459b41bb843a06ea110c38b1111085e32a8ac28427084c10b820f04361df2109c8650442084c3c042a18d0e0f6424c82a08b3f06dc36944e7842a299201cc03919dd0fde2f986308753124c08d84d485430ea41fb84e70b4e0a842cf887b018a06cc1c5889905c2230c1f045a7838a0fda2a7cb1108aa04aa273c3f70752255c3548a950f9625f41c6837910b60cac472448997522ba222fccd1186d01a600c8068880f17bc2e2862a87ef031c45a43a9804620e2150c39b19cd079e1cd83791055031e06388fa82170aec2cb40c7927e042c0118839121e20340f3838f06fa17dc42d85cf11ca2d8433e839b060e1c9c39786c3131e1cfc3e986ed0e9e29b41b483e1029a05440a782d9054221ec2e48c4d0c5223342fe88f506821a6c0f285390f1e031c35942a190722d8439786ed01962b120f3c8391132079c2e782a107422334159cc4d10f608145c142a18196080443d8c4d119a0c14612897f0e4e1b0c4c7874f06820f8416e80cb12fe1cbc3768305121e24ac57a80c700a22b9c11f8955053f254c12fc45f145d0806170820514760f820f3c83901962034487892b02ce0dfc4728b610cfa0e6c18387270e5e1b0c4c7873f0dda1dc43a78a6d06d20a2c14481e7119a30941d48201036e2b9c36b84090dea054c55e4201944e031c66b41e7901a24ac626887b05c22ebc1f081af0d7a1b5c3c586f502a6078424e4153890e12240a941e188a613f428941db8dee018c0b9418396da33f43ba410b8216255a08ec30b0b4d042e01186a9107224ac487880d127e032c33487cb0f8225f44da86cd12f62d844728aab066a18f455e8021064a0dfc2e783e514be04bc04789928037023c00d80b881c70fdc1f98907157a20ba053c01f0f9e029c07140238046256207cc0d901ce1e12071c3e307ca1f3404982b30d690336324833a812b001c2a7402384be03e4011810b12ad008e04a88cd04be033445a837911ca0c3447d80f901d60e84354802301c6060c08e8149028a06a407b89c88307203c0758a9b06360c64618801480471aa41c6837901d60e2c44c885b11ca0e8427089490832008c4aa867d0b7e19a43df898f0fa6224c100869480471aa4186867d07422034487892b0b5e19b43df87cb131e1cfc3e9897d1126299c5368369030632f434a83e307ca08fc07b81050ba60a8414f815102d20b940d4813f10a2273c02384070045033607c825f019a042e2768a4c819b255c04a88cd11f60ca407c825f03b6239433e810b03c2216c06685ad0b5e25544a98a030721078647d89570d5203e404a88cd07422034495812502ce29541c78949113219a43d587cb0a6e25f424f41db92ae23ec3548095119a097c1bf885b019a16bc4aa89530ae630340fe8c6f12d633e2066c6a9060a0e843338aa30f7e1f2c4c7897d136a1f3c68b83e307ca0cbc05381e1056606b404980cd10a1042e35483050742138433489490f7e1f2c4c7897d136a1f3c68b8105020e2aac1f183e518de007c1598093177d03e612f810b149a24fc47d809504be255c0ed88b5119a0de4472830d0cfa1aa41d0825d0cd21efc3e0898f0fa603e44498695090a0af436c859303ce174412286d50e0d076e0ed89568217097c08584e70b3e22d24d9c31b01b20cea2cfc02512a5139e49f810b09ce2524242825f012a233418285c90ce219042cf85c912a6) (ReplayFast.packedGroup 6 0x11e22ddc949119a2ffc4aa44a18366030c5ab44378206263c1178436864b06cc0618c4f15ea04bc10486eb064a1d3c667446f8366030c51d83e4886f318c571411f89d2272a06bc4df0ca6047a032c0d7107e019434383d900461484517860285cf0b9c5d4423580660fea032c06501ae22ec34383d9107e008c49a8819128a180c2f78979046a07f4315858b15aa22042018961040a082444f837d071e23ac430839b0cfa0c1c068899b0e4e1cbc4da898f0e7e1f4c3b88b2d06d2234c0a8814f086e18fc250851115d910de4a28483090a11bc4a7423581ae180c34383d9107e008c2f78979046a171431588c3160a280c208844108f618c431382c904e61a3c38385ba846b035c03288bb128a10dc393898f0c06220436e823511a62cb412f89608e0f139420c423581ae019445d883f0d0e0f640118945086e180c2f78235146e18e439787710e0e251211ac6030bde28dc06b883f0d0e0f640118603046a253c272870b159e097c20d470b81ae019445d883f0d0e0f640118945086e1cbc3b8860309061c1e517852710c2034424e446f89ca046433085ef159e135420d85330b6e361434d847b17cd08d606b80651176251421b872f0ee21214237823509391b7606b80651176251421b872d0d8e1cbc3b88603126a206448d839b11d60df444f825f145e0b844b0837b0a1a09c4135804d00a608dc4c9873b0d651a461c98417045e1e7458886d901ee1a4455283528d83186c342468f9036181430689a91a6e159a301c0d712b917462aa868488df19f4237443794ee0cd411ac8eb01a20dfc43040d781ae10dc11a868707b225cc011423581ae08d421b44618a421184339450790062cb211ac3d90d0e08d40118521133211863218bfa886f0f6434380d700462e0415ec247128108d6277802281af0af41238cd480cb0ca4032868707b210dc06b894501d608d206bc4370d0e0f6423080d70045139e02d8cc881af13b40758c1315c2191432180d688c30ca403284370d0e0f640118c13128110de1948065106a20fc66982bd82e219da11ac02309d614840cd8ca10d0902b607382250675019661e8247117602b4032824712c222044ff895c80cb091c4b0838b113e0de4475838d10c21a3c49a891b107e1a1c1ec825d05c20af4469830d188216dc2b985ef1772139c2c384031b0207f42308337014a01941b4814b046a1cd44c7897b0e960f840b4816d094508d6533889301ee08c405a8643092a31fc6ac406585c21d0c39f87370e96299c44983e101ee06a40d681b5027e08d402380cf00ca1b0215ec379062e141a056c247054220fc05688d3057a31121f3c7b305f10af61bc88eb061a0e2c44f838d10c21a3c49a891b10322ab43dd87350e8229b41b482890516053c6c986bb0d6502b612382a1015a3112122c79f0eee1c1a056c247054212642c7825d12ba0c5c1bc80ac80eb0af43a583e707ca0f8c0d682dd0d7a01d43ca87b10e1610dc3ec873d0e8a091221bc6950d2e180c21b85d30ba214e453684850db90af6186898f0e7e1f4c4498a6d0d2a0af42e982450c061c343d84c4591021ad44ae4c41848e257261ec247196622ea61bc65f04a20d72379c18b015600e20c1c63714ad03061d280c1018a06cc0c186f31326018c0b9817702ab143c0aa4c319176220454b889e985f0e6c616c38d1095309632f8cbe94d729ac58644578946115c0bb4c1d8012004c5cd4c09830a2b4431b8342848b0c3433e82451125102e20584a2964b02dc2728b24980b1a643f08c051095301e34c88890fd2301633e80690d2d300e1bf86fd86fa2112034c3e507c6024c37e4037806e01a204ac21f012922be32d8d6287e70fcc4574c018346363a5fec31f19d5117e663845e88e3137c2384069811601a25f8c0031ab92fbe32d8d308f571aa43d5429980060a625f1c6451a99056e28f8cfe81bb03740ad4bd1863e34225e3c1cf1859136627284d8875319841d4437b84ba0dea228c52108a12f1632c8d709787193c3514bbf8cb63522525c65b14952cbe32b8b2e883b195c6a842cb9a1e107212bc2cb04ad2ec618b8bd0971f017413e49ed86f22e3a060c0c106160cba438c0d1136a0cbc1858309066a0e941d189ed10e2082c5d7c37d10c927b66be820506fa22320b7c6e30cce1f2c38b87bf045e033c05f816f18561acc4f68b11083e2f0a5d4c1b507d122be4578a55065d2e0e0d98988961b06cc062812894371efc3e5898f12fa26d460183e512fe286c637467b836e297a33cc6790cf6122631a8488955f1f2c334408d806e0232387c661155d091e1508499048e1c3c532ca03131508662fd897904311c3e12382a10d0e1c3c4ad8cc50b92313441d8bef119e33b44a5810318c21dfc39e87cf14ce339c45b470f9852091a2ecc37f10b115fe2ec857e8b3f06bc2cf4709860a2db2123c2a109322e04123887c87bf149c2394269871e210a123c2a117061c3c065849900aa2e045d48c1f060e2bd40d9885d071e1c3c1508b830196015424c8b811752307c1838af5035204940d9885d0a4e01241ef867d07362d84393873f06ce0da439686c7036e06bc49788111a36226c586826905120a2c14685ad0b66299436b8bef0e1215c437a894b048e054c66e4ba986fe21741be8d1b189d2e0e150849917021c3c45b8379183e0e6c1c6838b10ba))) (q (ReplayFast.packedGroup 6 0x28bc4218525023f230c2e286de821303441f98a6e812300943548091023e208c0848a68823f00ec08f8324812300ec01286a90736079c415882706fe28bc410850d15f101d601286a90f7e1f2c3e9897d037100ee4a0846f004a1aa404888cf00ea21741c7889b007619a203ac091119e11bc03a889b04d20e2c09988b684d324bc4898811071622dc01286a9143629a203ac091119e00943548075116e0c140688aaa80eb11bc0128091119e09a4497881106f2239c03a8abb07cf0c3433e80250d521efc3e5898f0fa625f41f183e505ba06b46c986e314ce224c34a859307cd09a6012846f0d5226420c4c26910c900ee01286a90f7e263c3e9803b0d32009435487bf0f96263c3e9897d07ca302424f4075804a1aa433e830d00e904ce068897f0e4e1b0c4c787d30e9e0094354869900760f8c1f281b5035a130439041098f9625f4337882706f20e2c5de882a8123009423783250d5220ec4088913125e19a43df87cb0f8208bc3e9897d12f6024442e81c9071e226c24f83e5031206145688a730cf22c944a54091804a1aa423786910cd21f2c4da897d0f7e1f4c49789131022024445b80d10d1a0cbc1f183e50c6e06d40d68695056a364c67e872081230f6434380250d520c9441d846f0d2221f433487cb12fa04241f182d9026602444ad4133862e367c612813312cd1a4601286a914d21f2c4be869110ba0e3c5b7889a8d2324bc4898811004a1aa44be8d7d16de22dc1c5889a8d1b034419a466f92fa20cc41787dd004a1aa46be8b6f10420e3c41241b98d2a0f8c1f282b501262b441748701037118fe00580030f6d11be4a0868719da0e6c473839b107611bc45b837f10ba009435486690f9626d43df892f1226204418e839301a235f4197887d0c762494642894b0d22256a237c37911cd0c9634383d900460a8441a43159056238c15ec317010909061a08343048208fc57342458de605d2076c3150d65031e061897e80cb040c4034025804a255c0768973004a0194440824511761a1c1ec80c712ba047e4618c1b0c5501960128245117601944a280cb023e12f449a88191236015415e88eb073619f41838b6115ea1c9c397872d036606bc0db898f0e7e1bb4363886106ce0da4095838f0156227c14682890516167c01c8bf30de21b540a982f8857b0df41bf889f10c208146274245804a255c012806519660e2c1c6889f10c206cc12280ec823f00944ab8025057a22ec076806508de227c2fd838f10c206cc0618971023e23ac01282bd11760c1c032832515ea0154440447180a203f2237c2bd023e03b41ec829d072211862938a2e864b009415e88bb023e23ac0768065129e25142428b6101961cbc4618771133d0af60128957023e23ac1cd80ed004a01941c5838d113e21840d982458bde1ad444082e107c21d3c3758bed12e2251208fc02512ae00941bc88bb0d0e03b4032894f06fa0dfc44f88610366030c08f82bd0bde28bc4b8850d128a097c2428a050402258457d8881082e18ec4e48244857b009445d8065018606cc0768c3108de07f4315411f804a0de445d806506fe218406180ed129e047c34685ef145e25c4286894504be18fc613411f804a0de445d806506fe218406181b306fa03b461888c30bde18ac519821f12e21042076c95d004b1a1c076811f004a2e4c2384025804a047c076832500ca0af42308c4d116a25244668103145e1c1c296885a88c30af44b9811e857b254c08f866f01d90096076802501da047c4a9802509d2118208fc6fd01da0f64123811f14ca0af2383c1b30186274237ec0ed004a0af236ec65313ad03b607689d30e1a2e4c076c06501da1b7447586fd07b21cdc1238707023e1d9c4e58bb9095628ba3b3c5ef0b8616ec32a89c70d0a11442558a7e8e6f1c1c2e18b8907160e344a4885b113223341708d128e0f25cc5c046dd8dba1bf643d824712e621da36ec3790dba25cc02a837f06fa173c45a885b1132030c1028ade81db019437e88eb048e03b4383887681db03b44a9411f8d0e031c45840ed80aa1cdc123894109d2148408f894b0eee06a40d98acd0ace158423b853312b61d9c42e85b3082e03b421484130eaa12cc1178d7e8eef091c4a08055116e0c1c3b380b715e91d9e2748aa1033628cc4b885e91ad91bfe37f88468e6f254c15e8afd071a047c1c587070e6e06cc4a588cf17fe2bac170889c8e6f21644248bff10bd1c36123893e8dfb0af41bc86fd12a51c2e0618ade8dfb0494274852106fe25c4691848f091a17d42f4844d1936002400987bc864b01941cd83a111d60c9437e82470e1631344b988cc8e17312c46446fd80ca0e6c47583a10dfa2334032839b11d60de419289dd0db91bf619283790dba195418e85c3138e17bc517837d0a52146425584a50b1a16143f181f31a7d1b76123868707b222c45c080c6864b0e8419286dd0cde3134466466f89d2348c32185c90cdd1b7612383a10d9731344644325864a0de41ee88b70d962ebc1bf80550dfa030c56f837d16f11b2e1928379116e091c1ee8b1d0d960dfc36e870790f613a4290897117f617d42f48d1e8dbb015456f80c310b91b2e43b805506fe313c42b43258d9627b41bf8baf0dfa01544088913125e0c92365c379116e0dfc42e81b301862a5c43e468f89b626e4285463f882e2582301c6cb0ece) (q (ReplayFast.packedGroup 6 0x1a9430388d10a6623343da84ff00aa088436c4135864a0e541c981350817232c32d86a307e7181c4a483df8f6a2d446a1413d8cb61a8c352813d13be2e242a986190d0904d6192839314b622d41c98a5b026a09161c685ce826b0e4c1ca8397026a0d7418b808f168e296c32c83df0d4a1a8c5168bef0c0e24ac43d854912aa02241f3838d0b6217d442d866b0d0a03143e5850d0d9a1bec1228b0c87cf004460e43df862e023c5a38a5b0cb227a46428ab701ee046c5cd821b067602dc09486ed0f922aec4aa413594b60d744ab865902690d7652d88cc864b0e4c1928c8311c90c9652d88b306f2238a099c08f0266313419242df88d605ca01ec4bd007a11545ae419383260b7a19fc1871a190c9652d865b0d46181c3da8d4308f6182c4a686a50a8e21e44a580550b66170c2f8863105b21c540fe82050b0e1d643248b4705d50c564e7856f01f90c4e384872f0dda1c9c3ce830501962bd4094833f01f60ba431c856d003a2142174c59d0842165a16fc187031e131215ac0cb0e120a8e081872884d3282c2e4863084cb040c262424993ae257a110c77b0e061c1446785f10433170c5fb418989c628aa0c1c9e510d105ce2348c3f124d05be35286a30a8e34ba09ec4f313bd04d64c686a50996277a099ca5b129d0326064840a8183253c4f28878815729543ba408f804a1aa433487c112f61f2c4da897d0f7e1f4c39f82a10266023c05580c102120e6c33e8b6117221a641f183e50d2a1fb445486ff01260ad409a815508850426452877503fa18ac47340c18156023c099825d004a1aa433487cb12fa0cac08480c1114902ae055813d071a1f8209ec0250d5219a43e5897d011e02ac61783e30f7e1f4c1f28093035e2e7c16e86990f8225ec39f859f0ea604f40b7842f086a144c554416f98be30b40aac313051629b209ec699172a04d2055c08f0266009435486690f9625f4150832b0d6a239a047c08f06f204cc01286a90cd21f2c4da82a1166e1dd40fe862b06fe2172047c37906be04cc12e80250d5219a43e0897b0f961bec36689b512fa06cc0628b0d02120f941f48ba3025e0e841d283a3011e04f405580c1115a1b4c37986f102aa2c9a060c0250d5219a43e0897b018a2e543e586cd03662e8c4be83e50df626d43df87d316da060c060413d818a05cc0ba82a30a1a1dd448e4109804a1aa433487c112f61f2c36689b512fa06cc06283e507d22e8c09783a50746023c17487210e46042445641358cf21e0c34b4133804a1aa433487cb136a25f41508499026604d414e838b027a1bfc5b0838f109504f601286a90cd21f044bd87cb0d9a25f40d980c506560f945d18b95114a2374513886a826b00943548125026a04f4421886b0a4e0e6c5438048827b0094354813d07362e941f283df108904f642588890a4e11cc6cc4135804a1aa40d9832b07d2329c4354133804a1aa433487cb136a0a841bc8133026a210c43381890a4e1dd45178b1c826b0df41bc80250d5219a43e589b512fa1efc3e98bd705be04d434c83e307ca0b840d788850fd2223422286c4826b009435486690f960de4099837f10a6213c3f08a27108d04ce1be8379004a1aa433487cb0d9a25f40d980c507ca0fa45d1812f011e04cc433887310e104ce01286a90cd21f2c36680c5036604bc4be83e9136a0b8413287751109047e12481fa80eb047c01286a914d20c9401d816f071604f409985ef12f2047c03a8091004a1aa43df87cb0f821f4c4be897b0d320b7c17383e316de0b640f385b70836088433e86950d2e14cc3f4888d113a04d42ff888707f2225c68285a683cf2da40dc416f827a009403a811f007617bc192813303ce024435488ad0fda22a4452867d0cd21efc3e587c10fa625f44bd86950d2e0b7c17383e30bfa14cc16c86290b6e106c45c81350bfe28bc451850d07f2169c459413d804a01d408f803b0bde04cc0f386a907260e6c1d083a5074604f446e87f511b2229418a85b5071622241708a251b2634140b741e7804a1aa406881e7073619f44cd87270d8625ac3e9874f0f821a541f186670bfa0b6467a41e7804a1aa446e87f511b235f45574133864a00ec6a9811f04ba01d40b38091004a1aa43318a2f04be14341bd841b06f2199c3e5897d026627b445687ed115222e41708b6f144a333c09a8393074a228c18e816f1166139408c8661159e13641ae84930b121d720b7c16f15ad06e63678586826700943548af8823f01d40b38091004a00ec19286a907b217bc6a9811f026621cc3f2886f10d60e6c33e86690f7e1f2c3e087d312fa25ec34b869507c60f9429985fd056a0b6404981ad0c5a18a4390847b0b6e2e1420d887f0b9a0f9c51788690a1a0fe42d3887882671ad42e282190721047e517850d0a4a0de40468af910cd02362f78979023d01d603a80250d52023433487bf0f961f4c4be82df026621141be8c050736212a099c0250d520dfc1c788890736301a046c075004a1aa4170813310a62a642da8a250f9625f438b82df174a0f8c42583a5011a0de41388205166d04ce1928461007501d6012803b064a1aa433481e7031206e403a867d0266171410c888883cf0094354866900760c940dc87cb12fa009435483e305ba1efc3e9803b064a04cc2308c0483730e6c2f78979026621ac42585c5111d04ce2f7897906fe) (ReplayFast.packedGroup 6 0x3134441408b807a121404780210d0a0e341bf850d117a23b4033c0cb00c70c1c57d4019811e00840998021011e259401e8019117a018c0d982b511aa032c24283930d0a14346498a051a022bec2d686e90ee60c0c58689b501ee1dd41ab81fd143a257a031c021011e259401e8485003222f4065886306fe23b45b083070e5e25ac55586ed0ee21f041ee8aef03d22af200cc021011e04341bc838b11da228400c850d1a0500661cb803d090a03140c981b3011e008448f8939103a2c9c3b587730d9a1bec586812f00c605dc1b1815106c200640458067062a0be2086c021011e0e344314063836603140ba403d85d2023c010895900c622f40658951007a198419e891f12720e4c342850d0a4a34a428b811d140a06cc56586e90b9a0cfc58680f7021a1b841ab830316da2bec39784870d921dc422b86f880c70084047806312b104d606286cd026a04ba031c021011e25445c9896500c60ba604780210265018e010808f071a218c062837911da06cc1cc8397007a1a141c5850d0a4a145c4508acb0b9a018c174812e80c71b9c37486f712f605dc280806700c62f62174c0c5067a00840478939026a1dcc3e584a303d3108c3354135818a06cc36686fb161a05d40bb808b0de500f6047802112b2008404788d5072a23b41bf886306f222f41828b6d0e5e1b2406281b3073e0e7457a803d026717bc4af403d86fe218c342837d0a1a149428b88a115f605dc565848700ce022c2e68bd8804300f424284bd011e008419883930cc604d40658499024a07a40d483dd026602cc475830715f61434626804881671a945e18a4b016606941be87d50242003c1674133811e04d4010803d03d211bc0d980cb06620e4c3528329119a21243da813306fe325469d88ce83d304d401e808f00420cc41c986a50a6612140658663098a03dc0f48a4b11d62d8418387270e5e2bd41178771083e130a0f4c03d026a032c242808f00420cc41c986a50a6613140818bc305d22332099c53317862cbc2eb88d10d0a143420b8c26807b023c010833107262f0c01e83f31786023c19886a514b615242e780ab8c0e13046a0403d826a008401e80ab0726198c0f4813312910ace293839083d3296c33188eb16c21cbc37680cb025e313402a887a807b023c0108393026a02ac0f4803d06fa0acc3ac42bb840a254c625887a807b0cc401e40ab80420e4c33180ab11d60e544658a5b085d02ae1c981e901560d7446541e9836607a41bf85ce83d3296c2ec40ab826a0e7c1ce8021011e0cc41c9803d015503f651985f9147d02ae1c98bc3145a17f4065830515ea25540288312807b2f0c52d84d8804304d40658393093204940108485007a0aec0d983dd0816196c07e8aab0cd20c0c3e587c10e6226d44bd80e314de114c05587870a2613ec21a8d7681fb102c32d82bb036e06cc09a80cb004212140c9803d072624d448d88610d4a14cc1bf88eb072e2d84183859f0d7a1c9c3978afb0ea61cfc117877114e627e422987650a260be427e836d03d2102407e440b85760f7409a80cb0042108455583050815108615d81b310c2234c1ca8ac08577008409a8393056a0aec20580cb090a196c3528533098a03dc53080cb06062db457a87270e5e08bc3b88c3f083f107c4fc440b826a032c1c988cd16a211141dacd53119d0ba63da8420857704d401082b5019612141c988d30cb61a9429984c501ee292c475830715f614345ac4021826a032c1c9840b03660f740108a5b129e2164555830706fe238a010c393011e102c1ee81b7035e04d40658957121e2034495866915561efc3e587c10c7618f4182830706120c2c3ce89b50d9a25ec55e83b50eea008415f82bb0d6e1b94086812b05d228b44aa440b88fa253c09a8393098e102a26cc60707bd131e384896b0f8228b455d894c88fb131c1c98a5b101e196409a80cb06520f6409286a50d462fbc2a4854b0c0e35042fa847d09b22bbc094804701ee0d5c18e84c10d0a0e440ec846505d6028a26cc6e9140a1434265ca2f12a5131e1c98a5b119a04d41cf839d0726296c40786590d4a1a8c516854b0bfa183c4aa808701120c4a237c7090e4e08bc4c7830506622d920edcbed10f504d609a81db116a04d40ed846f1146196c1c987b50d46181c5a88914898317d4297868488e713cc62a446f826a076c1ca8103114a0c961bf8847018a2c34374897b164e143448e41db864a076c1c683930cb61214352853308de35dc53983dd045e13143df80c5153111be32d8317072610d607b835683b7076c1bc842f944623320edc4350c86023c1c68325072611bc1ca839d073e040c23984f90a2e14fc285814b06f20e2c217884b11ba1fd4444853b0366031458687910dd2076c36b4473872a0e341c98b5106f210bc131853319ed11be25e86630932049442480c516a2111428b853f0d0a1a9c230c61b08ab13d42af444588421a9c27f85e90d0a14342aa844395ae16b45494435871a0e4c35286a30f6a14cc1bc8421085f0e540818b5310961dfc3668b0c8843181c5a884fe87cf11341f3432587260c9421080f70cb6121425e8499024a04f41c686a510c214cc21a4421862e2982192c325085e193c21088d2885f0e4c24286a5071a14cc217843583660314262442f909210861ca84c6864b023c1c9810311a6060c1988bc3145a))))) (q (q (q (ReplayFast.packedGroup 6 0x1db4307854b0a62021c22d84650c62028c2d680470dde19aa025c01d12ad00de27b89a0803b038c0b3804b02122d4401b80c50366006424c83d9024a007423f81c502ee145c29f845482ef196c6a183e7090a0c0c18b831d122a2bec1c8850d145100760848b510cb60f640b7807d03ae05dc5f0801d0a2e11320bbcb510a7e11342f485d1038904265a8865b0a86296c5f0810907ce004400980090c960d2c6c3410994b60f241e8810882df196c0b74135893a18f457481b300321efc09a87ca806f012c0718167035e038c0b3804b0326253c06281b3003232843c581770d0a181c23f850d0c5a0b641f080370e9906be0c9865b0932049428b853f054e1a120c9cb510326196c2a18a5b17c20f443c581098a2e04220c9c65b167a0f246aa41358e7e04d415883668213124469c85430a16106c608815e809704240c983d916a206dc02588cb035e234451686570c1631f435083d30a7e0b340f084fe835f2d4407180c5035e09061da84fe835f17a4342850d0b5e2b5a025c0e303662d4406283d9009628b432b860b18fa1a841e9853f059a06bc0f0c5e91061012e071801900960c3447488e302062c3437386ed131e10dc3e483470b2219aa0e2c6070bd22a4c31685ad05b219ac4c383e0836f038c06281b711960ed43f98b5109fe11142f483cb0d0a11fc2868442836f2d4407180c5036606dc32b860b0d4214fc0e281af835e12146a141c5945a17a41b78830836f012c18283791166040c19241af8a6614fc1328d428097038c06281b3003229ac08189271216012c4a6419387b2054a0acc30515f5054e52d85430cb21a8416a8be11a722d4408e83d30346106c26d864b09220f9a08ecb510cb2150c5f08a5b097a0f3464e851709220dc4285404b95761efc3e5898f0d9a012a084c0e3003204944698109023a253c1bc810311d60c3453541098cb2150c69c8be10f16145c20d82b48097012c09740e38212216c0ac837f0212064c24c8125038a307c2398b610e5e1dc437687270e7e0c1c19e80cb0032126409284bd09962d74071850d15f62ba4243836913ee04a4495838f113206bc0db8152838b04240ac865b0326032c0e2850d0a5e147439881e11a8202ac5f086a307a215320f0c51d0a5e255c335880f1a8209e42d68bef0156359454941c58212132a059c65b079202ca084c109093207144308a9110ba25e469d85c3037107160c980cb15321cc42868a910d09054e183831306ce0da414486d70dea1e240a981e115f504261c7837f0a4e05640c9801902121c9c3978771038a2e4c1bf8c1f060e08bc39f8527019628bc1208485164e244c22982df062907160e282ca862b0c4c17c836706d2175427e8b98862719fc34084888597149c342865b09320494110853f054f118435042418a4e1a142f484c10cb6202c6a183df162e14fc0e58996838b196c25e85430d42149c34285d7098207140058003001a2604226410986521dd45b08109145e346a0acc1930032023c0ac8331054e212447a824110b50a9e04781590662064c00c83d9054e0b2c297851d062a0c4c3038be119821a8a18ac3d9011e0cc415383290a3a14bc1bf8c950c0e17a419f42cb87b2023c0c981590662132c153c329054d05660c980cb00320f6418a82cb09820564286851d06fe1a0c1748afb06ba12144a4435d86520f6432c8c950c0e0cfe5f086a30a9625dc1e982c7090218b20acc32900320f640ac894911ea23320acc65906fe1a1426085e9192a2f1424885490a16183c352815907a50c5642488610e1225b454c42cb86521264092852706fe1a1416584c10bd20a9c32183130a7e142c0bc801c862713fc47a8d42854f149c342837f098217a41538c95037a14fc18987b48597196452d854305960664189c6a105aa0f4a174c305060e22fa08ec11d129d0a9e293868506fe13042f48c950a7e0a9a165c6590a860a9e4d886a08327064c15388b485830a2416042b58922152434742a78326211c293891c838b183c30d89690ac5064e0c981c4844317a45bd421983320f4a0c9c38d032621840478331071a275c42e41938432196c1c68a990f921c7c3df822f04820a9c42185b500aa2a4442e8b0b0442217c0c98be0854f1ad442e42418482216210cc38d1092086442c86590483150c5f0885d044334ec6a9885484330e3454c87bf131e00645718379061a212a0f4c96b14e21dd420181fd040a2ce444b41938a661b620bbc65b103605be58b816e82eb1e4429d4133859616a42e4860b188628b451c896f049e0f2c63e83d2823b22ec47a88d2821b22e447a88d080a30c143938af5131e012e028804b0481030612e82cb0b52234420b85330a7e30fc3bd82210e061c1427f88cf0bce086201ec3c906a9008633189e5018221ec1658188803b13d42b0401985d2007406281b3011e0064198803d090a00841c986850a1a043445e82b5140a2bec46a86e9060610d4586410d803a03140478019007a00841c9837911da0e5446a898d01ee022e58686e9006f25ec593401d8042023c431808b0bc6006401e8485123e24e41c688bd0196064c1bf838f0d0623b4450839716c20c1c397872d0dda1dc438e8453021a0f741ed8af5003a04a401b82a7051611c2086c08f004223b45b086c30e9e0e5446a8499024a04340d480491896257a086c08f1b32) (q (ReplayFast.packedGroup 6 0x198c41e8955004223fc00c83a3015d00864aa883d076622e4010894315fa23441bb88e90312190c4888331138a040c1d580b7100d06264aa8021015f2b844a14021876622e44aa883d083600844b180af11a20624237894c815f00844b18955102e155c4ef4021907a0ecc45c80cb12aa24cc48b8815004221fc02a844311a22b941bb894d11d21214183867d00c62d8457a87270e5e0e1c39f8771070a217c4fc8453113a143c0d8816d081202bc1b6444392aa0ecc45c883d004221fc02a841b01960c14221894d1222138c4bf8af50e4e1cbc4c786ed025603dc26b84830ee20ecc45c8933122e2af42048377070e23a442f81b113c1110e41e83b3135e22e2010c83d076625545c9844311a20ddc47483ab0041110e625895a886f196c6ab40018cfa000221ac4ab0962052209ccd7302722822211c37711d10cfe17e8b550cb60cfa210c5c31711107e02d8cba811f092c047440b85fa17bc2e28629022228246b98b5507e217744de8b1f08822f1c06d81b887ef122c27084b486db0c1c1b643b386f2256c4aa83f30766258c69d8a2f0a2e1e641c586830aea181c18985e103d20a5c35382c30aaa33ea1d9c381076623fa1f9c97312b50f7e18d89f487bb190435243db80f2026462343d1823235a206cc0d916450f363e5897d06550ed603a89428767250c1d8c01900e90e9e18b800f02220e9c1ab43af863e092c5c788ae851f1c6414743a5945e256a1d1c961004a0cc2184c943025f25cc4aa401b8d5206cc0618a9517062aac52f87cb074a0e8c18489b50d9a0cd400d812e875b0e8450d429f8b5e105c14f439d8ae62afa1b1c49109a22a342a4802286c30c1c33e82f886bb16fc5f18c848227124c08984d6819b103c11280cd0b15053e1f683510285053633e836914da05340a78af6864b078c4a085c306490d561c088b0868f32a4655433f997235ca19bc5bd0c161682192ca31127d0c5622d848083c7266432184ed0cee170c054cd2312a500060ed801f14da0da434a85d303c602a40004313800e085467942df8bb61a8a166c44d0026002400883fb07fe12ca05cc01f01710b2e33e8bda8573194c33840c18c9e1a1c2e180c119610a9e2a18be084df16cc13742a3882e16cc11e8305065a1c9c396898f0f3a1b1c55683450b322a9c1d983b1020a15b466d405180a223ea14fc103045e10dc6078d5f0991014647e805112e623da048c091106900f632d803c84cf0c343a2873d06820d9c1188d94831b0ebc1b4818d0d2d09964118385070220944138307040a0682124c31714c509062788bcb0b1617e460e422b804a251c00c884084030cdc112821508ea1f8a0f8c831165e07bc0f4c36f059a0a5a0edc3ad06ce0ae434a41d98cae168a0e2c4dd187506de29f8517132d065e2e283f683270bbc521827c830f00a450941838082369a0bfc39517b905de112821507fd059618b8cde8243065c090413d8b8a0a1209ac1ed03e20d52099c1d11ae6008a096c4170b5e1662086c18702590426186839515c503ce3438cb081c705fc0b2856081af137c65889cb0836035a060cd3d0bde28bc6408d20811f084413f408b854625fa00ec4910a92135200cc08b003a006404780c1117a032c0718863036603cc441820111420df42fb88ed0d0a2d84183850d0d862bd4398874f0cd6099c1f040f3803a023c4ac895f16a2126404640e3803a023c4ac85271a050306047801d00320304441838d10c60e2c0d98ab51141030600e808f0167256435a895e811700740478965003a023c1988248809726ec3354021821a253200ec01d0042254c04780378662275a010c04b097a00dc010801d0cc6038c0928c4d011602cc475887d17da1ba44b58b61116d022e00e805189322e02025c037004200740718c4d1726252c45988790b862fb40f486e8806f008400e8b75003a00845c98b89011e0cc407181670932049462685c3006e04f41e8838b0da204841158bea806f0c5c4c68359079e0964007800703da03cc5f54021803a038c24c83d90266054c5a88021006e17bc2e18979037100de0d98019006e233c00c88f5116d00de06288cb124e242c459894d00a20c3a010c3d90266023c0a98b510662198c1bc88eb004200dc0c1805501822f84120403780320c340818a6a804304940108019119625341868bed0e662ab200ec0e3003a012c01b874d0e9e25ac3758b0d01ee04240458a2d079223945b088b5062e30940ed4109803a05dc305899d12a500de00e804b093200dc14f808b81c60314084874d0e9e25ec3e189550cd616b42d8887b12a628bc045850d043a281445a410981c606cc00c83e112aa2dfc49582d90cb60cf407183d902ce04940ec80c503661a1428681090792239455d87c112f62c9c09a41098a1a203c24c81090eda25242988ad708b624120bbc0e3003a012c06280370e9a1d3c4b5897b0f862554466866b0e1216b42d888b510f6254c10e808b945e17bc2c6850d158d00de071801d009603140d9801907c20b644668b7f0d0a05dc286808b0932059c0c988cd018a00641ec81250cb21a8430781b7006e03dc0d1870719060f4a0dbc50d0932120c248849d0a6225ec22d87c10c6206be2d6866a83271a7c2818b3b0a6105de40783d902ce04940ec80c503661264342850d0212022e4a481030115042632c86a30d4a) (ReplayFast.packedGroup 6 0x190c4e141618006058408e815b00861fbc005800d0cd2200401a87fd075a181c3c2416180ea01ac08e80430fde0c140ad8003001600343cb8aab016e19a440080350ffa0eb43c2807700fe01f43e589b5061e27ac06187df09d600fc020814112fa06a41f2839302c20bcc226851f096a192c32183730d460df4167415b80d61fec001800b001a01d402187ef023a0c1455580e306ea1e5a071c0b700fe01f403b803f0082034406189eb0fbe13ac4fd406b823a010c3f786690f9626d40068003001601ac3dc815b0ff6038c187879682b70034001800b11b6047402187ef0cd21f2c4da897d0f7e263c3fe8801006a0e5453b899b014e1f3c084c18507c9038e0718075039a0034005800300d61ee408e80430fde19a43e589b5007e0104384813f0fbd038e08e80430fde19a43e589b5016e25fa035c00d0006002c46d80430fde19a43e589b501c601ac05b899a81c7000c005800d03061e5c08e86690f7e263c03a84eb09ba18fc4058109070e1fea035c0750006002c00688db03061e5c291811d0cd21efc4c7807714a6202c153863f0206042453387fb0f0a07340ad8bf901c60e0c03542a7807e01045274183823a010c3f786690f9626d44be830500ea00fc00680030082002c5b887df155613ac05b81410352074c63287ac808701dc03f807d008627ac15387df00ea13ac0c1416180fa002c0b042a7823a0a9c33487bf131e0c24405807700fe01f408482b486130a9c03a807700fe01f402189eb09ba122c6998659103e011402084d30a6604743d5867d056b0de43fb404380860a9e1c087fa808700643ef811d0cd21f2c4be8043007e0034001804100160e2c1bc87eb11b60e5449683e516de0b640d487e704fa0ce409f41c980aa2d320e3c659056905860b08a9f13f9060e0758182823b1fcc03f811d06be071c32d807d03920f5469641c983920e043f741c9823a0034001800b03921f2c4da82170fce2acc1c2877c842f010c01f844283931fcc0e386551036072433541e78b8a08b20e4c7f3038e195440d865f0042010c01f85ad0b62279c3f341c7823a079c1d187ef060e07240e3881b0fde0034001800b070e1e5c10b83a50fbd085e0618aaa838f071c1f987f2838f01040e481e707461fbc08e8307001a002c00187b9007e085c3ef82a710362aac05b80d1027e071c3cb42a7808200fc00680030016285c00a421783920e8c3f7811d060e003400580030f72032c555881b07f2203a0f3c7f303ce1a1c61041e7801a002c00187ad039204743f98043007e01040f3835906a60c0c18b83930fde19a43e5897d136a0c241f183e514ee18fc16c81b303fa1e5c13e838f0fce2ddc3f541e7801a000c005878510361fcc03f807d00ee203c10b8ae113d507260068003001600543f9804300821e943f7800d0016000c1da87b90fe6108c22287ad00321f7c3c2811d06be01dc0228043042e2d4440d81c9115e1f9c0f3844d083a17a415380210d0a202c2d8850d0a4e324c3cb41e79aa6204a0e4cb5108aa002c324864b03ce113428b853f1512142c34281dd0c3607242b141e78c0e17a45f085e10d0a079c15585550bd511563da86a30c0e1132222c00d0006002c3c28a15077e181c3da8b510899108e1da83f910361aa43fd83a308461f7c0e983871689108e1da83f910361aa43fd83a3023a010c01f84230fce110e17e82830b8a204a211c7ef001a000c005875f10261f2c51789b50a4e2dc43cb43f99702204a10bc043001a010410b863f00321fec1df835287e72bf440743b5801a000c00580150a420ece5178812874b00fc0208aab016e04fc0e9880e87471fcc0018bb1198d0c2601f804112fa26d41f28c5313350ace2a183f8823b1fcc03f807d00ee1fdc08e8041008624da08ec7f30082010c03e807700fe1fdc5df8655023a0e4c1db800d0016000c159837f0f2d0ace40f800d0016000c3d6801510361aa400682b306122e0c31f4309903600fc02084eb028e06a44c442b3801a000c005812f87621ee208ecd2d0fe501d60068d8c804301d447f811d076622e401083a31286034442f8075070e23fa046c393100d00864ad82b3129a04bc4aa802100ea23fc5c989610766139445c881706ee23a4183832f12d61f04046854514f206bc0c4408d80ea23fc4aa802103a61584292808d0ebe21fa159c309004225541d28a3112c20acc1d988b912aa0ed44748307065e1cbc3b8893113f10ed603a837711fd0ace1d982b311710e961d988b90b8617144b082b390fe0814646875e836f17a4342416f84ee0d4a08ec385113901d61d18074815f12345fd407592aa250c010812500ea258c057837f10be05bc468811d056505be4aa8021102e05bc59e81d1036e1e6469d895a85670ecc45c8305129a12140688afb0a1a0e92057c2b311d202bc14e83b307b2079c4aa42b38bde256a0f3c2b30d0902be057896312aa22741d988b900420e3c2fb885f12e2250c068899b12d61f040f3896109de32c44ad41e792aa17dc33585ad076a181c0f3863108f61e646a9895a876b16b431481e785ea2c62057c89d004204944aa8c8907690086010896103ce02bc58c866a815f0e8c057894283cf079c1d1c3f312a9079e4a1895b107a006447f895505fa17140c4c5ef12f2079a057c83d003223fc1d988b90f9626d45b084228043))) (q (ReplayFast.packedGroup 6 0xf4a15dc5b1048f254c10bc2cf09ed01de03b809512ae21ec49f80c9048e0aea064c75f10f501de04a895700ee24fc06582fd019223341c3885b06ee23945b8872f12d61bb43e080ff8cd616b42d780fb84a20c24279821706b2011c38d40c996fe032c22e866b0b5a0f444ac830505fa2034487892b0c5217f41bb8385070e2394384889910b619f41d587270e5e23d4403873f0fa61dc407f80fb02aa0d9c34d8501051a2e5c3c7878d0d661be428880c888bb1f2c4da897e87a30c14065897f05fa25ac1e887c1129219ac2d685af059e118422e8bc504f10f46081872712d6263c11787c116ca0d14588866b0b220eca03bc09512ae20e403b887b05fa126c46683d10e8e269c1f88d47010e04dc2bc8a0687a30e1419483d10af317144a943d185fa102c02e8217050a0a0c523834f178e00bc50083d1002914d620583f089370e1c42d893f061e0bf44b587c10cd616b42d789530bde145456e848080ef025403b8956848f1f2c4da80d105ee14d203bc24706ee2394183807685472aec0e64247840a14d2084c11506a5029e08480a6818323342178b2c812b030404a8953127e091c01b4095818202541988d96812b254c47d8663012a060e1bb88ea812b24fc517850d11f60c1c04a883901960e14341889903060ccc3978771164e1b744a4418383fa081443d89d70b8e287204ac93f09362b244a48183060e1434406892b05460ccc04a8535870a226224dc0d105770e1c42d42a3890a19f418387270e5e08bc17c87710db2126c39d853518b102560c181fd040a0aec43d8c490b8e025467240c181820a8c22884ca89db040c53342a3836e198c01288fb070a2264406890f1256365c3208655074a194c46689490af220e42768a4d10f6081415145798af221ec4a985ed0b8e16142558676818325640608952864703ac1fb411f86460a4c08f458985f62c4a09cc48b075a1932001c00302710cfe001833e87a3000c1e84133800604ca0bbc00302ed08060018200846b000c11a424180060902134c00304d115fe0018d7281df000c07740838006020a1adc00306b515ee001875688df000c23744738006282a1fdc00307f510060018400888f000c2234449800611221ffc00307fd10f600187fe8817000c58f43cb8006283a1e1c003162d0f0600183ca8747000c1e142eb8006291216ec00305d507160018a78825f000c356411d80060e8a043c003010d038e09d8119195102e629081c4808b0114172867a80ff0c1c03ec20500ef16d40d04045860e19a43e589b5065a080c4be8aab172202e41cb82dd07c5010600187af1762196c5cd403f80060f6401a87b70d0e008c21e8447089200fc097403587b200d201fc4eb08a20b3201ac00308921eb400c87b908a228bc3c9400d8a661a6a005c60f07821a9a001c00b0006003400a840b001a000c005803509c613a4277879b0f6e01fc3c080450f2500d603f800d0006002c01a80e30f3500d60068003001600d42058041007e285c3db8781023a2ffc22a4035800600340058781001a002c00180350f5a00943c280770f36102c198807d08e5102e01a881a87a3163c20543a78b1e0f421cec58f074d00861ce802086bb0d7401041f183e2008219bc337004107660ec8020830f163c0c341e183c2008207ec0fd004115e62c785ba8ae72a3c010456f8b1e32d22abcc37004115362c7857e8a972764010425f84be00822a4c9ff004102562c7809486f7163c1bd45319b120082291c601004114566c280208a2722ac01044fd995a008227dcc33004113de4ce802089e72f8c01044df965e008220ec41d0041136e692802089b334e401044d796060082269c5ab0041131e5e88020898b32bc01044c18c2a0082164c58f0591122656a8020890f28b401044819772008223ecc29004111d663e802088e7145401044718b1e2bca237c7a70041118659a802088af20c4010445593960082226c58f16311116583802088872c04010442393b6008212ac2550041093e127802084a7094c010441b8c1a00821fcc61100410fce3028020876b15ec010425184a200821d9c65700410eb632e8020874b194401043a38b1e1caa1bac5bf00410dce2c785ca8613197c01042598b1e096212dc58f04b50bce2d28020859f182c01042b58b1e185a153c57900410a7e2b980208487163c20d421792ce00820e6c5b7004106162de80208307270401040e3806a2e4c40d4045806a206c08e833d008a09745ff8243102d01fe01a800d0006002c10b807f0f5a009440f407f806a279440d407d806a206c08e8bff15861f7a03bc035103601140208c5c806b0ecc0c180030016003403b8797006a047419e807f00fa143440785210f72038c3d686a90f0a181c2f489e3101612140ad87ef07160de41e9829702ae1a8a0adc30501a22bea071c381001a002c001880f0a421ee428680770f2e1fbc0718b49101e14841c2815a83070034001800b0766005428b8525089905864d1897e82b716b40068003102617bc4bc81890b0e0bf41134077801a000c00580150a4e0eca03ac29f18e501ae17e85c50c61010e10285b1192d00d6035837f02b6047402187ef0cd21f2c4da897d060a01d403f807d00ee00fc3fe8801006a0034001804100161e5c55583ad061e02dc061878513d61f7c275814103520f941c981610d46) (q (ReplayFast.packedGroup 6 0x26145d24015802e22d41bc80c912a6005432d8017116a0c5c2f78a2f08a2080468a87e2802b005441c88e512a6008c43d8017116a233410b82450f7500564a980c9002e22d4075818b071a216c0b080cd002a085419d418b802e22d4112840f153a13c42288d41097217e4323858a819b005c45a8319002a033420786830fa105860648017116a03ac4a980230636123c0b0894903160a7c1d9864c83170294472887b05c216c40b788cd085e0c3411e87bb155a06b40da87350e721d04363870517922e9c428828902ef0d9c319812c82df196c1ce41618cb20fdc3f184508193008c43d80c9119a091c0a688e5085e0c340a8caad029f263c639414d802e320a09cc5ef0911032649f80191072254c0118017116a196c0648139073a136a09cc017116a254c49f8019107202b4064865b062e00542bb864d092e141451740ad862e02b2064c953003220e400b88b50cb60c5c011887b010a04641e78359019216c41ce8259042a15dc19d82410c9a02dc201848301ff27bc33540c98232005c45a8317053e13f4326849302ee349c00a40a1859e1a82011c017116a14240508017116a008c4d98ce1002a03944a94023802e22d405089b306f201dc3248645062e0c6400a805b0046064c064825b04fa0a04239861f18f503061ba82f2814301dc47d8839002e22d41bc838d11ca216c05080c081cb15dc60b40a180ee23ec41c8019014224fa064c375090e11d422283d28183256404ac6a9079a2a5203bcb5f002f01dc00b85190995005e04a80770182039444c80170192233407f887b029a110418282790272269207fc8fb119a255c41c80ff070e216c061816081ff0bf407f8952829b114457f8d4081ff16b42f78a2f0c5211442d783f28193255c44c88fb019221ec41c80ff0f9626d41c3837710b62dc447240ff90720bf41c3837710b623940618b710e5e1bb407f40c992ae23ec12e80c8802f039444c80c111f601dc04a8957002e21ec064c14d12d61f04064414d9566053a09cc727131e01dc06088fb029a0ddc4728b6301ca2264396871d0e7e0c14102880d121e24ac09c8a67075619f45368369050e0a340c581551a82113c1c3885b02a21abc4e787a90bca2e1a0aac2a707e6178209cc9590d0a0ecc26082cf08a2332c1538457027207e414b414d860a039444c8205012a255c06088fb101a24ac2d8823d029a09ac17182db134a1c9c4b5898f0f822ab41a28c79031e1af43ed86ab1126053e1bb88e4829b2dac3884017802e05342068952829b005c0a7814d1199053e47d816f096212ac2538683029e139c1518435028a15fc1f78111049a0a5411a827c829f129c25584b10aea29f42bd864d029e0552151c4a7095612c427384350afe0fb41f7824d0c120b5a0b7c4410545053622082a3002e05bc47d814d02ab1d1c18a874705fa269c0aa862c854315d4606414d867a129c25584b106ee0fac1f684350286017427381a3062a0e8c1eb82d5080d005e44c88fb12ae005c230413186ea04c200bc451002e23340a682a082df17b44a941558c12021a0a6c4510b5e16b4098c2fd0bd20fcc3144017826212b4001801707e2020c08a816f027d005e2708949095a1284296885b08a22034487892b07260efc1db840b12b223940448bc7060e03dc1a88111069614c432685af082e15a42be8015002e05343a187790f421f0c26485950d1219920a6c155029904c62508451096e036c07480150afa0c7c32681310776102c1a8857f00ba051a098ca11022a04c404183f08943192c32184a5095212840a4805d08160baa250c6430c9615fc0e783bb05d5118657f82a384f21a12150cc9703fa13c44a941598afe051a072c0c1070a23ea060c077012a0a8c5bf887b07b2255c19480c102b222640728959090e1a14228852d07220dbc0f0415992ae21ec060837d11ca0564123895882b3255c34382a102b10306406890f1256118406086a918f21f2c6be8158818311844ac8685071e0df4640845110b6239430383070182196c6658243192220e42e780c31a390306230837d0b62265406044618b620f64194889905c2081407289590d0a118422883910c0e126c4668b1b047a2caa24dc65b1999039610282e107b21a1c354802313e220e44728a3d01c90a8e04a895700ee0a8c42d84618a5a132a1ccc30703410a8e1ec82a30046028634380a085470a8c050c95312b217bc2e28a2f1a7a1144549860701410a8e41c880d121e24ac00d42a187b2256401186a9094220e20acc38f10b502ae1cc81ad07c901de04a895700ee0a8c43d80ab16fe24fc47d82a112b20564342850d11f60a844ac82bb08bb1cc455d4159927e196432d868512922334286848502b102ae151887b127e01dc068885b16fe0e3c05542bb859e0dd41e840ab927e034442d88fb054225644a986850a5e14746a0857506fe171460680ab0c5208442f082ef052d0a8e03b893f012a255c15d80d110b635ec49f80d110b623ec183895305422564194838f113226944b587c10bde0a8c1c7825d0d0a14742978d410aea16142c38033044e07bc05585e0857724fc04a8957057607f4102895311320df42fd868511ca14344cd872f0ee21174563858c88bb266c4b587c105450aee03b809512ae323449f88fb0542256415d866a87a31a8c35086291ace069c1e082c70786) (ReplayFast.packedGroup 6 0x22c425b8bb2814f0c24053435587ee0052192c32506a9122611e8055039209bc48c820705b60b8c244432580ca25142d88385112a268c58d40658a260c94032426d83a60fc2123c5c9048d0196032851f04da21da28fc51f128e1b2c1d5837711c10196290826d10ee20d41aa8b6713161b2c3298065127914961fb84070a6914861c3885684db20d42908bff04d914860d6893c8a3f193c338851f0c3217d42f486a106ce1c4a28fc685062a0624389860717c21a8c1e783eb0c5914760c484628a2f0bd431485098b8a2502282c65b0d410a1632d83af050a016c02e87b907860c8417544f7874e1a7c239862e89e70a0420c44ef84be2502275c189062a00fa272c1890e25005e03c801688db07540e1846c8197006448180cb070a2282065c0191206032c1c088bc8197032c27280cb09d3081464744e58b5a16c44af85ef145e0a7c28684d889c70cc40b944e1862e0c2432640a18766028226ec6b3092513662c28587080607f44d684a2814f04443d240338066029a00dc033003501160198044899700cc4ba44c98066180a034c03300d113060198720807300cc01c449f8066127a25bc0331af912c60198d92895b00cc4e744ab80661ae2254c0330df1129e01986d6894b00cc36944a180661d82249c0330d8912260198ae683db07b412c4433865a0cd4183843288d70c540084447932a14aa219c8e101a2212a218c85716da208201fc8f10022004c004803e885b209400c888a881b19641ac842f09a1099e33582670f950c660e18086842f0e9c353411b843a26ca078c48b0b81027e18e831908a101ce1fb83a280df118404f845080671294479803300de063c078811b127201c632c835917c101be2198431085a01cc038806f145e2f3a078c31501e106b632982810ce5054e0c784510bde186c5fd86430d4100ce0d68033091224e2019c687035a24d419886730066054c456828904f220cc4918381003223ca0d6c0330b5e249c639846b045e1e7410b88c6806700cc49c83b3059e1a841ac80331272136c49740b9831e097a019c0b9115a10cc218842d00e601c40378bcf053e00cc20688730912124c2da8225042a111c24a831b0c9a06b42504493886601bc039842d086201c409c8bce8913009425288f2881b02e42a488ac806702e445684a1086601bc039842d086201c45e7848908320eb405c88ad090204e40198215007e103418d849309f5129605c83811159122605c88ad091212861c088f2835b1aa418488c50e4a06b2244c29f017222b42f78c1709020734206857307e60554184825705e51036206811a88ff0d6459f40f1831203c223dc3590d4111b604381c5083618ba07dc37501f5076e33e81da831b19f40c641c98b6607220e7c1cf0b1104ce03d813288d317145994467831e34aa00ac5650029118e2b1801488c3158400a44518abe0052227c567002907460e8801483ab075400a41bd837a00520e0c1c10029070e0e18014888b14f400a443b8ab600520e9c1d3002910d626e8014885f139400a440f8ab20052203c55d00290fde23f8014879f155400a43cd8a8a00521d3c54700290e962a0801486cf14fc00a43598a86005218ec47b00290c6628f8014862b149400a41cb83960052159c52700290a8e2a98014852b13ac00a428989de0052140c4e3002909e6274801484d7118c60a426187e62a12100c685031f148400a41898a2e005208dc3b1124503c6009801100121d2205cc015040221cc0a98375017224e4167896f09b21064179824f08ea021a05cc20110e600540c7893502a611ac234832904c21efc11787d3031223cc0d686a9118a295c34c86350cfa0e4c26188dd124e0c7449285571066046c00c892306fe02e4634803101e106260a9820110e600541ba818884c30dd454a88f3031324bc17e88c31aa604c420681888403063c49a846908ce16d41008425080624bc0a984808403063c49a871f0f921d7a0c7c153074a19c40a9818482e72b0c00a41538402248c0c7887302a624d4235892f0b8e09844198c491712194c4628173060a29443bf426182a624d41008923031e21cc2e38247946200520c7c46b08da11a4233824702e61dfc3bd89b50e061c142d984290b36063c130863b0659091e0a9893508d2119c2d98ac91066015421487550eb61e744da818f0c762db2122c3930483296c00a42018402005210bc639031d08064b9892e83b3231c58a8aba82a724bc0ec887302a623cc1bb88dd15761f2c4da8ab3040107660ec892f0c7615a455d8c0d0f9607f469a4201870a22420eccabb0f7e1e742d7818e835b1aa41d08698832716c433541538b62054c63c81930f7e1e740c7415387b21aa400a8939145e17bc29389710a1a214c4918019192620cc49383a702a5064e2d8846908ce31e43e4871f03262f4c419419398f216c4234846d0f7e1e742cd823d118a18cc23587d30d2624e41178639002a090c46382b3124d063e234846d0b29062e2bf824d157228220b0c96d16e1053639f898f061a0d041b38231050e0b5a053c3050cce2a8c3b187bf0f96263c4be80a7068503360888a4a81930c8421d407781ee314201bc1cd053e0762011c29f0c99005e08a8346802b254c00a895700ee23ec0128036802b005c45a8015070223ea00ac017116a3584011887b002a2564354814d11ca)))) (q (q (ReplayFast.packedGroup 6 0x844273415d836a28441c983e50352051c0a1805d016e266c0ae88e2836b1e6c0748a8a83370ec449e403d848600f40bec42f08fd00f62d7803d0d0e00bc2d7817d016e034449e866b0f9626d419681fd02b20a54645819a807b0c0c31d830711c600f411881b50096165a0dac5fd0935066e14a819a82b3016c02e81590f35066e23981370f36016c13e8149049a0bb20c5c201031e066c2fa85e9059905f64d1832e82bb29241e38086819b0c84524815d010e02d41e3864306ad00be190802f115e0112017c11106420174022865b019a0d5c01780b701b600040e88abb07ee1cc43e5850d136a118c0be85c509ed05f605b899b11cd059633e839b175905760ae8a49010d02f605e803a82b30c7c4574137863e0ebc17f88ae81cf039c0b2405987861a92017c1d1027d000e00181b5031609ec09b838e8007000c08c842f02b1000e00180590212020c0e9833f005b09dc13685510a06102c1fb844e8007000c016832102222f5402c802f06a5000e00180590212020c0c58007041a0cfc136852508162c4c101838700d900b600180590212020c0c5817d07d20fdc016417d82fa0ca402c810901060a0c0c5838503cd05f60be83810f4505f60c5821b043e22da02cc18b04e605f41a7826c805b00b402c417d82fa0efc126857f028e10bc017417d82fa062a084c3bd021109de0e9826d06aa102a0acca0902b109d61838332839f1014256417d84e609b2017c40b05f6062c504857f036a04fc017852516260ab40be842a836b062c13a805d08160d4a074c0db01d21e6a0c5c35b03160f8c12581b504ee051c09f81cf05fa0fc4205842f0a4a35e422c41cf88ca062c0da8277027e051c58483eb081605f429281ce88cb09dc0c5835b036a04fc0a38b0907d6102c25e852508b32c4c0158385085701b4101c465040509de1f1818b00ba09dc29a41b587c609340da43e387c6020c1f58108836b04541a78747010d062e0da818a86b70d6c45783bf0e8d10463df866487d3102c136435b86b60bf413e834904d90e5e018857a86b719141cb827706b50f8e13e839783160e3e02e853486d310d4245865909a10c6e0e881c18382021a17ac49907610b9e32c842f04821a8403782e708c10bbe14e839085db074404342eb8d421a94173c3c307820b5410c42d3931e2cb2158c4d90b5a2d22154c6b309610a1627a846084d70a542304203887e0c7423181a70aa1072e0c784ba81730a5405c41b585da15fa0cec377114d065e1bc838111ad063618d8d4482cf0acc3424127831e28ba06fc00501be336207ec21d148103561bc88ec817b0a5406a40b9831e26aa055c331051219d2022c0451106257c51785ef0b8a143418a818f1a5206244a380d11596024e2ba84d8808b16d4335895f145e14340c78d29128e03443984033817228ba00fc0fd031e1452000c4ef000203941ec839105661f12000c0010bee1aa44a3801f0c0e14c4342401f803e17dc28b401f80021aa44a380e507b2238443b801f02ce25042f78a2f0a6215d430383910bc20aac67d83cf0a0a2aec56d88c8803f16c407288b1060e215c233838f145e2de40d0400181ca22c44708307003e000463c87cb136a26945e04001803e238443b894110ae024c2e280e511620c1c40289070b5e199c3b187cb136a29dc0fe8045106a00044a3828511920e5401940018f9625f43df87d30e7e0c1c1cd818d093e0002022c0e51162199c3e4871f0f9625f418387630b8a20144838045112a149c2f98469032e18a4201847708b210ac38981270c0e24ec4a340938b8a03944588805120e0b6417a82ff05de11cc44a85af0cce1f2c4be89b5125a0f8c53b88c907260e6c0fe89470cb6024c022883481270bac08a86490532242200fc01f0e9e1f0c049401f91c2007c4b587c1012716bc333401f81ca22c40558307100a241c53b899b003e02f40da83e307ca024c0b481cb128e147c33e83690e821f5c65e84b1033a13020e5c0e5116216bc4cd80bd16ce29dc00f8307100a241c33380330f7e232439f81cb05620d920dac0e51162266c05e8b6714ee007c0fe80ab060e0e6c1ca8397128e23240e581b505ce0fa443b82d90a120a120e5c1fd100a241c252894117be1ac443b82030b8a225417a8284830f072c04340e5928217bc4a08a2f062a0e2c4a082a9128e0394464865b03121c4c0bbc5750c0e178418981e90d450396154894701ca24f44a08a2f0cb2150a072c33d070223dc154894709de2504135883505a625142f78a2f06f22384186839501ca21dc11e817f0e6a1ce43a0870503120c5438985750c0e1784143817681cb17bc10e85c501ca26cc2c681870f710b4e2e1898284d70e0447b84ef12820e2c44a8a2f071a0de442b88e103661eec43b821d0b8a290413584e485530e0415442c98b0e18a416989bc85530e2c44a88f7055221dc01284ef0b5e1aa433687cb12fa2e9429042a991ee009427785af12820aa43548687043a17142c68a410b0e0b243248459082233842a08834842f07141f582168a63062429842c7862e28d20abc2c70586055c309454383120d645f085308a8319943e5897d071a0de442b832b11c114fe18a86848a7b183c04344d186b21342298c3150e250b7616e862c8a5f070c0ea80868a4f25040c48a2e8a430de4470451f804a16d43548805120e) (q (ReplayFast.packedGroup 6 0x26e517852d0721023e1b385b8804f063c5da402381362254011848d0241008e44588850136225403380b911421aa401183090b5e009c412866d0f9625f409680ec804f0c5c07580270676083c0474023910a026c44a83170c9a008c41280eb067607cc0474023910a026c44a888b01722284011806711161aa42d7866d0f9625f4064888481db27b444440c980ce1aa40644023862e008a064c37911120cac5cf40b9862e196c011865b062e03b441280eb004e029c163833b04ba084c05c80c881db03b409280ef862e196c326818f040204cc077854d0b0212e2099c317001e07dc4e640ed8cb603b4121843509a103b621a80ec825b019c354832b173904862dc8200804f019c4328379004e222204dc885024210b424c888b0762228404d888b09320ec4450812110ca10b418b8d2713661df40968897023213f4121817c825b0cec05b80670b6a2b5c2868bb4824310b418b888b04ba0bd44508c35115e338402e8121136604dc3be412184260ce4088831b027d043e033888b0896143435480450566196c2dc88450c0e034439881af07a103b60c78309096a12cc1cb80238046226a055c3811109019e44f810f01da02ac1408279112e22542428b7306ee222434283810a1a019c44240ab9136043c44f89df110e04841988653112e04b407683770702222444283ab11ea22540558676825b043c076820106ee22544448381075623d444241218ce6227a055c5f90155047e12e84bd17fe108c13c852282372d5453d8982821f227c4458025066203b4092842d112a03fe13c867281db209444f828901da115207cc68500a6062418a88de815f146405740ab8bda160c46f85191505014e341844b0766137c1fc84570d4207a40fc800f088607d420e84cd031e125a013c31704ba03ac19d8053114219f41cd86a90b6a29a414a80ab0f7e06a43e981490d2e009c299835500c103b6076864f02e503b60f1889b01d317bc4eb85c30c8211c40dc40e7849a036a06ec435137d036e06d831907e1036e0ea83f0817b0d4c1f8812103aa0014007822d00be09f205cc48f071a0c5c32d83790c9a0ad4225816307be0d3c16f40a787160c5c19d833d043a02b410a804102de0a7c2708495014e1a140f8846a814f17e42f68010814b0d9c28e409b9136196c04d816f053e063426d409b815a088c10a877c80a70c5c075833b0cb6014c09a83c303a20a540c781490136113a029c31701d6023c19d404d809a014c4a3408f852a02e4047405381d60a540c5404d910603344b280bd062e0f644af80ad009a26cc3c28577014a014c4a882bd193e036a052c577062e0c2412984c716960dbc5fe4053890a0cec05b85b101fe100c2f7858a809b02b448f881d03fa088c10a88a101f21e1417080a5007a25442da875f0f8e1efc3e58231045e1c5c0538271082e1b6411d8237009a014c588819109b900f618b803c81b70de41ea40cd8512277a05ec2c7017a00942718964817b04540408317019a037406d80bd0675037606680dd017b03ac05e40dd862e3002066c2c7022a020418b80cd128e03ac19d8c0101b70d4c1ab81ed061103361638883022a020418b80cd057a0d4c1ab8951061212142d881ed067602dc07f840312be17bc5a740cd858e0f1c4768115062e033438787a512a20c2444181930f8225ec2d88485123e20740c08c0103b202dc07c8b8b010a14ec07f81df0cfe15ac3c7840901d903361638115062e033427e80f9180103361188199123e04540c0807901020964003801700c22aec217813f0f7e1f044a880b7045e1e744bd812d082e121461f856b010902f61d880e4816b003c0408643194602d40cf835281571d441f2408f846a072a042c453171612a411c406986ca18dc1b5405b91620ec445e402f80b600bc08c842f00d204ec387824d04a2021404381a704862cfa042c05d03a2051a034c02f085e016c330811919522fc40e883491419016e017866102320214325842f0276135465483cd03a2351a01ec42f125100be4a580690cb600bc007831f049608440ac845e805f10642a580690d0e000c47c803d0f36046c459802f011d00f602d8069115e039c45984190a96000c47c80ab129e00f442c85c50c92107c55882c5069a0a62055c0690d0e02aa02dc21f00b60bfc09e408f8156253a034c00311f220240928951004a1aa40478859017a22cc4a5819b0832152c2d7866700d2238c06e80cd022a036c3cd824b042215dc08f80870b8a329206dc5c50a3501a6183839b0cfa009435487bf0f961cfc3e9897d0d2e076c03440bd811e0e3442c408f800623e44a88125011e22cc05e800311f20924075819a811f000c47c8951004a066c4a584190a9616bc14a808e819b292c52480cd01d228441e3808700ba04cc14a8146819b292414a8145028601740e0408f92a21aa4333816911c6066c047811101b6043c0a280970199023e4a886a90cce05a447187cb136a25f40cd815d022a023c3cd80e900b605240d481331442021c16c824d095e09f411a8c5a811f1aa4333816911c61f2c4da87bf0fa6066c48588090522225c0da8a2105b2252c2e2808e836b077c35481a9036a02dc19783350c6e0c2c1058cbd055106d60a481b500ba021a0b4c7cb136a25f43df873f0d5224ec0b28169133506d6125831f095e0a4c320864303f6) (ReplayFast.packedGroup 6 0x39a063c23d02ce06940dc80c7112606d2063c305047a16c439a896b033a031c47c41b9847a1aa406e8d16834b06940b341b58b62067447c837711c5069611e85b1034a17bc100819b076206d41c0819d11f106d60ce88b2834b06744a5416782ce06944a8416782ce069611e85b1033b105c6388aba82cf012c0ce893d034a252c51781670a1a0c540c488591a8606be2ba81a71166034415841a78aea181c2f0837907160c4c14b81e905861a9c1e78cfa834b17bc4a5419d852a08040a985e90bea0d9c6a1419b81ca22c20c9c0dd0b6231dc3ce841081bb16c44c78410818f0e144d2800c80970374093809101ba28bc159850d0b6219ac02587cb0f8218e44da897b0316039423380c71161062e00c8d01093a031449040dd81ba1efc0c940dd812208f42d8833d131e1e7463b86db0b3603dc08184151296062c00c8ced01ba25020c5c0910f3a08f44c7802311fa062c449818d86ee239a0c5c23d0c76257c55d87bf131e29d41a28393020609044a540e781ce302a0c3c38b00190606222846082ef111424883a90a1611840e1815e8123287c0488177107d02460c381810bd2063c159882101062104048882d06ee0e141c0882b001a209c5b3818b031a208c13485c905fa02042b7418d840a09d4393898f054a20a41d58b2c831706141304187831e20d4159882101062104048882d081e05dc41f8a4d06ee115441189df070220ac414882707562cb439a896b061d05de0c085e9031e0c540418841012220b41bb882b030e05dc2ba883a830f063c12f883a82ef16bc132883b02e317140dc40838106287c18a818f030217a454983cf17c219040dc883a8107287c0418171107d020e04181771051020e2d6850d056620840c78835030217a40388837030e20b4242868702b6020c41387bf0716263c0298379105620ec0bf85c51045061e1c08c93104d020e4208abb01061d7c41141818312061a0bbc65b0302209c41d8a2f0bde0e2c0c78189062a05dc6b74181830220ec51785ef02ce14340c78821106a2d9c22e41818302136c41d4187862a35ba0c0c359014105ce2f485f5007d0246048818f143d05be0c78cd882d30d6417340cb8196251a0b1c7d3094210e425585710d361e441b084bf0a71058600c883a82bb291c12d415980aa21a20a2c3150566215209ec30d075629b208fc8b70b8619dc07988bd0842228c144828104f2209c45988b1023e040c433847d18c21dfc09e873d14ce229209ec66301e622f4012819c8277105c117879d17ea1b6208dcbdd114903ce62a864f027a229c079898b104e32e4433852f0276046c451413d81e6209c00c8279116104ee12e828109e622cc5ff833681e722dc14480f2826b01e40df81a5068d04ce0c48914825b0e14006412196e2239a085c2bf021503f632d86591195020e23a83b3059e0dd415d80830c5103b62d88446819306f40c34093876a094c18484d2811f023c1c388f6811f0e1c2968a5c80cf0eac133402792da0c3a006c00d110e03244428027112a023c445806701da1f2a033c89b00ce03244428027112a023c445866b0b5a28bc1c3850d062a06245b9884511be034404940ed936a0e1c18788448193023c587409b873e0d0a047c0c900ce023c444809b001a221c07686690f9626d41878c0281db023c076409b8192019c04788890d522284006888706fe21144f6830f01a21cbc3b8809b176903e630385e106de1a8a04dc50d03120c5459388df00e2225a047c09b001a221c0478395061a1d2c4c7834104621f4c39f80f9024203f44504121861a0b2c0ed8a6d0ba6079414740fd806e226a07cc0670d5204ec450409b801a221c047874b131e0e54186835f07b22ab4432889b16e628bc2e2816703120c541c880fd11bd023e0478bb503120c540c782b311be22541af83b111420f6416c800d110e0e541868067113617b407c839115761efc4c7834102fe08c4432821d09e2356c13e403b803200ea047c06701361aa4450808f176a22541af83d903120c5434182b311be03e41c880710c0e225c242812117c21a9c32085e103d20c4c44d4121821e019a04dc00d125a221a047c00d110e0e5404d83e1031e06a40d9808f04d6209204dc35f07b221141c6809b1135043e29981d881bb196406e40e786223462055c11d05fa1d1c4d3853d0c51012e2d8804b004716c44db400d804604d445080ab07260eec1db840b0a5e2224090888507d60032055c0ab03fa008c033812d11120e0444280e7021e04ca09ac135104a048444280ab03fa019c064877512d61f0455d813b96e603e209ac121110a008c05581fd00ce000c43285b501ce04b444440e78732019a055c02301ce0e4c1df83b70816228444483eb07da003405541338b6a2192006c67d00ce03240118307070e21141fb80d1065e1c9c4b587d30f8219ac2d686310c5e1a0c2fe800d08c5039e0648121110a04cc42280d101cd04ce1c3802281cf0484442812d11120c1c197896b0f82019c33585ad01ce1d7c432412d86ee008a090c3810045043e011806707b2000c4f98377070e20941ae8889108a058455d40e780460f644f980e704fd002e005852f08c503ae2948684811f023c10040238046032644a80b996e60802011c0b900462ed40c48315021e237a05cc89b1a0a009c44a802300ce2dcc57c81671089))) (q (q (ReplayFast.packedGroup 6 0x69c4a540d3823e22ea012c025120102ce0598877031e2f32059c87d0163126405883b1008617bc51781bf0312069c5c240b1870221b2055c1c504d9029e05883da813f074c1a3814700f6026409a80da810b113c674801480bb06240c0404d86fe0082025c0d109d101163e08aba8087010c02288bc8087257c0218127128d010e0218499009602cc1c08903009a2354441895f06f223b40868139090207341128a2f1466319c0c482611595012e04f8840808701244b2403783aa0d52010c02110b900be1218368804300842338a2e804300dc02180370042212401782f510c60f24243404386ee2132010c037029e0084024886115321f2c4da803716360de442340218092218454c87cb136a00dc017884306f2211c182885d065a07f45488020806f1264021884717420ec4431884b005e01244308a990f7e263c0258849072a0c341a08231006e2172025c043108e2e8400c8821005e12641d8886310ba029c19c81388087212c017804910c2217454c87cb136a29dc0fe8138805f2a4401788470156213424c83b110c61a140c4831510aa069c42e402f90ba28bc01780430092218454c87cb136a31bc0fe818905420512021c0ab109a0124430802f15321efc4c7884302fe212c1bc88470086053a017c0ab109a12641d888630032208402488611092196c01788470096210c2d88a990f7e1f044bd824302fa216424281d9027621742b580a7016e2eaa025c8490156213400c8821062e338402588af0636017406c8041041e04da017c04910c202ac4268a990f9626d43df822f09320ec443188490cb60064410884f0fc200bc42185b1048605f442c8485082e076409d8b11032218ec2b680d3065d00be055884d09320ec4055884d00322084424802f090a0124430886315321f044bd87bf045e196c42787e1082e16bc0ec813b162206442b6856b01a60212055c381108e0ddc425885d025a0c1c024886109322a643e589b508620cb455981fd10862a442e282fd01560b2413f40cd85fa03ea065c44f08c6111427a409f813e049c4af409f8092259402288bd0166032c4414045809201144b24065896632dc209843f063a027c611844e80a31494318404981ae144c02485c30cee09e40744049820e014428980cd070e217407f80490ce6277c329811c8093041c02886630a260e1c42e80ff0b66033441d805504ba035c4af8279050201944a580c5090a105c1c08377023e23ac183867d0a9e018c5b08af502021434288850f02da1c9c0d481b1038201245e7823b026503fe08380510a26033441d887d01fe293417e8c4d057209e4467894b00ca040c6308417018a1dfc2a786cd008e04a414180f303520b441f8410781ae06d2066c0cd0b86035c60c80e90a25033612380cc8137041c04d40cd8cc60334028802509c5033614480cd067a035c33b802d04da048c09ac3771661048e1448677005a09b40e98135019a0cf41a38149121a048a0a4c00500c202c2066c289019a293433b802d04da052414480cd03a6293433b802d04da04d406b83f7002a113c2818ac90aa1052620588ce826b01e40d18346805b074c0e28625026a005200bc1d3002e071401640cd81ae033402840eb990203ac01a40ff8b86172443e40d798aa193c07f89d701ae0a240b0411d92962a6c41d40d78c9e275c06b830107461a8c30f898281e7057414140d781ae193c65c80da81af193c06b898b10f9035e1d180d701e60b3c0c283f70c5d03ce1df88cf10762ffc0d6894a81af144c1368393023a0efc43e88cf01ae0e04079411d8a26172408e40d78a0e2c6c4bf80d718ae0194187814910b9035e19e86871a1620ec06b894b17fe144a0e0c3070e7e0be42ea836c806b004c01a41bf8bf214fa0dec18911e106e646088c9003220a2066c663004a033446a416182c2250201ac011001200d43db416182c223f20dac663004a0cc407f8673051208aa05ec29d0179014e14e8052801b0b7400641a5853a07a20cec2ab001901b614e806c83270a741134169853a0a5a0b1c29d0451054614e829a829f0df4006414987060032099c417045e1e7436c86890b35046e32c847a821b053c0bf404f809e2eea085c79d17ca0b6c11d810b0581039e11e85b10cd61efc4c78d110f961c5c366823d00aa0724244826f1232081c43a82e305b61acc086849281bb1cfc4c7867d0756224c533813d06c20adc0f281070baa058a06ac9a316e1031e24b89d480970c5c61a401d8096031c21780d506b2090432c86a105aa0c6c230801508b60e4c11e85b101ce116c1ac865910ea0f1407b801d01b90356011811b01aa04cc0c983a1032d04ce354819681ab046c06a802282370c3408d8151072a296208dc381004716c44ca8023116e04cc45380c7023622f429583771149046e12083930772046a099c023018e04cc0c9839307421afa099c6a9117a01c451783150265008e02580c7085e08f42d88305004605240ce86a9008a19641ac8071034a1ce4382859b082a0d8c1c483e7062a05a20d2c245155906760a488fd02cf28bc0c782b30a1a23dc42680d10e621d7a0a4c38500860032073c7390e0a166c20a83891642037603883e680470c1402580c7097a049411e85b1067a037433387f10f7e1f2c3ce89b507ea008c2b680e68163051c058814881cf0c14196897f0412) (ReplayFast.packedGroup 6 0x12448a80f501a200542178acf028613fc07b8117011a02aa005c02715750006006801d003200d4000800b00e600da01ac683003b0004006804904020e0400e831d07ee1a141d1850d031205142988487048205ac48a85af1926036200ec001006a074c100804907020034052801d0a1a0c540a2853102d6004c0048011122a0ffc20083fd01a2103406c8b2700b225ec5c287c10cd616c426b401d8002007401a8049145e002c1d381c5010e18b431882cf0d3e1d1c1b94035800208040418053003a14bc01a808300a6000400e852f014a01040068315170a01660358d6c80a700040068049063a0fdc1d1848704821a141e7818901b210dc0b5807509fd01060008381040200340248041063a0fdc1d1848704820dec34280158a1a06240a28531002a0362020c08300020e040248201001a007429780a5006a0c540a2853102d62454062875f191a081409640358092002c227835909e900761788b40802b023c0b54001803a14fc006801d0402010400085151ad90006006804100020074100871306b2350c2428049021e05aa000c00d0082007410088f10142014c000865b0cb213fc06c850d0e2601240b58145090a056c48a81870026002400884010b5e35b46798c17016207f40704001801a010400e80090026004420083fb11e200d400086a10c1e0c6c00a861d0b0a35b2029c01d0d09010600e802f83121a1200ec5f50bde00040068d6d06ce06240a9845108c201bc01b894108ee00bc1e0804105d500661b38b7a80030034000836716f6000415186848003012400c8477063a0fdc207802f003a0a5401b83c10002010436086a080830e4c51780a1001a0124321869d0d0a014c5b9895d119e204448988e7061a16bc20b8d6d09f2142c0a58abb0f7e1f244c7873f0e3e0d0c1a08069084a041411f828d0812101426540378d821a9a017c65b00b1007600c840f145e23f405080190486103c18e800d006a071c0418019063a003401a840f145e0fdc20380a100920a1410080b915e2123430d86230c421a9c1e0819f010e0b4400e82ef02f605bc661894b153621f200ec38d00e10066006802f04821a9435383dd0c86196c2fe860f006e0064043801d08760c6c0ca8aff0a1600d200ec0a10092003423180a50a1a0c540a2818f01b205ac38984ff003a12145c2815b122a305c6b64019805e090435286a7006e17f432d80a1001a012400c8463014a14341598315028a063c06c816b00121c4c27f8035003a12145c2815b05fe2c4c48a806d030d006603c802f04821a9435380370c1e196c32180a1001a06a421d80c90636027404b8a2f15fe1a140108083006a2dcc30c80190a16010403880f310fa01ec5ff894a80f7228c10281590e1501c61bc80df02bd010607288b1127a06e45b3808a805f00dc03880a1001a01240178019012210bc0e88463014a143418a814501b205ac0098009002212142d7807b12ee0cf4020808f9926245203dc3c909fe056c1bc8914805f01c4006802f052a07442988462805f003401780eb0a6228bc0b0402f80e201ec050800d009217bc2fa8b73006a0294064802f02c20dc4578402f92ee0004017848d01de0bba038c00d00920f040388001031e080414a84630bea06640eb8179011e2bc401a407187860f04050800d0092126401b8019012210bc038850d03120c540a280d902d6098c0098009002213fc2d78c9308021e8c33587bf131e35b4110817f037633ca038c0a1009200dc1e183c1072600343438a2f08c606a417583cb04321a7457f862d055e014c3178b73090a16b44ae88cf1022239c186866b03b21efc3e5898f12fa026c1f082e51ada129c27c8174806f23f40068a2f037e06f2006c0490c0e17a4100800d0d421a9c32085e10d0a0dbc01b840f0c5a085c06b8000806f181c00686a700e200dc1d140718bd2181c00686a10d0a0acc010850d0d4e19042f0836f0cb6028410080490002014c03888d30b5e026464988a28133181c00686a10cb617a43428201034e233a038c00d0c0e01242f482010d4e1a8432085e106de000402984850d0a0acc010850d00e2056c06981a712b901c600680a10c0e01242f482010d4e1a8432085e106de00040298b7d0cb6086400a8071082e11dc1e981a30d0a14342d7866b15ae1f2405b871f18720502038c607009217a4100800d0d4e1a8432085e106de0004029865b0142020c0dc801900ea2402000c945000223da006c5e90c0e01241d380db152618b4239800d03c217842ba8372801b06dc15186070bd2036c31683a702ae021c04c812f00e2003432d80a7001a196c1d386070bd2036c31681c504022a4c0db83b300e2012415980210a1a16b404181b901d2251403a893c801b177c1d386070bd2036c31681c502ae0034100807108961a8c07c81a507a6003c18f80c681d30124029801918ea240206dc5e9079e1a1206bc5e90c5a055c54985ad00a6012424c86a10d4e190432282170bc21a141b7819d02d21434159800703de0bbc679833b016e2b5c4ae405381ae0d9c08d805301b22bfc6a140538bd21a142f4811b074e0f3c313862d001a11cc15980210a1a17a4024894f0932014c0d7837281af012408d894f01421a8407e8abb0f9626d406d82b301b2008406b830f1165036e517894a81b3062418a8d4281af046c24c85e90d0a)) (q (ReplayFast.packedGroup 6 0x28bc004812d0702003c0e9805d08c20e9422783f712ba021c299841906ee22dc4a088e712960c1c242807d03b221f420d824f0181003e0038189145e0054009800703120124517800f12b9004e0038189145e10fc21a80f0801f001c0c48a2f00120e0404888b7000e062451780090002010c1bb83870042048406187270e5e25ac4c786ed0f8219ac2d7800f019a0046473894b09da233a004c0010086001c0c48a2f0012001c0c48a2f11fa00040218017052a0244003848d00920624517802500221aa454a87bf0e7e1f4c0098b8d0a66142c0a58165116d004e00981b300420dfc4734013952a1f2c3668ba3116e244c00988e6803300bc00340178002010c0038189145e02bc00440118022001c0c4838d00420de40008a2f0086012401288fd012a239a008c007031228bc00080910022123414a832300c900562468295015100460008043000e06245178008800f0004021800702e608040008043000e00240198001008601240038025002a28bc159818f09d6008400b80190762016c40289070036004443b401b8d5212dc3e58c78803300040218049145e13ac0c78025114e00440b3886c802f00542f780070002010c0248a2f09d615d40c782b30a1a00941898c17030e0de407280b3076216c447787f9032e005c47c80190122039c33588c10f820c5c330897b0c9a120c0c540198bde00040218049145e063c07283b1032e00942758575182e02cc1898d9d007a03b446040178b6213ac15980ed11820c5c00b8d9d015a1124088839d0c8602d43e64017856600842868c750121005600380010086005401f85f50002010c2758684802b000402185e904020022009c01b0099002647e803b1281001e02480070b5a0024650801305fa18c418e816b040200444ae40138092002400388810026257400385ad003e28ba009c04906f500260038009089a001c004800f04be00240068006801f063c517800d8b6a21f2004c0070b5e00240988b7b04010026004813116f6002409882fd000e16b4318825f063a35b2004c5af000f00242f48201070e00840068377000e024400780110026268c0904013870222da007c00100860244007812d06ee0e1c2f482010702008433587cb0f8226d40098b6716e20bdc435401392f61b3401088670336229407686bb018a01545628bb7025606ac342850d03162c9c05d863d0c722d6c01c81ff051608cc0f5400f86ee0e1c01085e904020e042208515001719ac3e589b5024222da003c009070e00840068377000217a41c081d300160554098801d07ee001c21783ad001e004c00a81d3085e003c1d684fb099e027a00ac42f03f21a1419383cf1651003e071846e800f00740988001036e103c00b801d07ee10640db840f088217a4100851502aa0a1c15383f30262074c0968377070e0e04000804304ae005400982f30c8a18940038169034a003c58e84330e4e1cfc09e88e6801f229433e83ab029a2b62003c163001e001c07a8061028203dc00c8b1d08661c9c4c78a6711cd0076098812d0bd20e0422082010a2a058c15383f302aa0ddc000804304c218b4178802d02d210bc0fc8093002a00641748b1d03410066452867d00cd002e0e98009070e0084006812d06ee17a410080010086006421780210702090c014801d0016228c174807d0045002e1c0800b004e002c01b401d91920c9400e40298cc204640898143195203d200cc009070e0084006812d06ee17a41c082010032000c014802b116201fc470402b80120e1c010800d00320ddc0968003005217a41008381009600ac0888115092e02ac1a8834b0fc622da015c0090bd208040248381070e0084006812d00320ddc0018029009622cc3f688a90002005c19e81d3024a11040218031038a02ac2a8852500a2102c1dd84630c5a0dcc28685fd137a00d4020805715a600ac09f4041832633ca01ac089082e1214010800703be01b40518047006a033c05f86b30d621da437080410eaa08bc60784c3032230aa020c4270852101423c4035882e2c9c613876b0ede14dc3ce87030b36109c214823b080a1322018c003010201e40848259001e001c0308b428053074c1c380210bd208041c0886710ee21ac43c80d1090a21f451785750a1a2c9c3b58773045e26d413a81fd09e233cc014803100ee04fa011c8690022233a00cc001008617a41008381070e00841bb812d0032008c01a803790ce004445b403581a20ba4197896b0089008e2f48201003b21dc00889408033006400e88b111c22c6c401852a803b008c00e802781da229200ec0d105ee081450c87270d160b4a00cc25d002b228c1748c990341004e2f4815504ae1312008c5e9088215d40b8400d830600242f4838101a60034048820100922514342812d0a1a257418380d10092206448d85cd0aea004419987270e5e1cb436487710d8e2fa428084a3093a100c31c8a8109021714440804f0216073a008c0490021003600485e9040201244a280d301a225740968575001a09d4008c1fd040a3034440400d8bd21a14286800100860124393872f131e1dc4251849d0806120c2428a810902253c2e28243085e2b3c440852b11a50026024800902d60c545ac400996f614fc0048a2f1ad900260a2837704c60e0448a800901aa0242004c1d3031e14c40a282b30012004c00883fd07fe) (ReplayFast.packedGroup 4 0x1240038189145e257400483770016003c0248003000a13d4004800100f20fdc0ea8084801700140068419001e000c04880130042001c0c4800907020124517800b07da0a141d288b7010e048416a82d112d61f0433585ad0b5e0bca006c003001e00240038189009207141f783a50509002e00280130042000c048800f000e06240048381025a28bc225800b0a5e003400885af002e0052008c4c7083609540a882d6801b0014000804300060244003818900120e040098021145e22dc0908727131e0042005c3f100110016009800100060244003818900120e0451784450922142c00d83f70032188c310800d137210f4203837707e200840cf81dd07ae0b44002805f0506002a006c00906ee006c00480190c46001c0c480130a4a05da005c00d0015006e00d8009000e062400180130042024451783810cd61f2c4da88b706ee048200dc049000e06240078003019600242d685af08d9005600a866b0f9626d400d88b105ee21da00dc8b7163a1dd200bc24d0179005606280c31161004e1c38008800700241c3800703120124517895d0042001c0c48009070228bc45b8007031200240968001002610bc0078a2f09f2010c4a0894b031a12140688913060e018c197807d0a221c9c4b5887d0f82000c55d80dd119d004e02480070312))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1862849 : (runProg 6 (evenMask 217) (s1862849,get4 s1862849 0) p1862849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h36 h44 h48 h50 h58 h59 h92 h94 h100 h120 h122 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1862849 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3919,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z866,(R u101 (R u65 Z1704 65) 101),Z2824⟩,⟨⟨(R u71 Z330 71),Z3996,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1020 u92 92),(R Z2059 u100 100),(R u57 Z3124 57)⟩,⟨⟨Z500,Z4076,Z500,Z500⟩,(R u120 Z1228 120),Z2299,Z3472⟩,⟨Z705,(R u126 (R u94 Z1539 94) 126),Z2573,Z3733⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3939,(R u1 Z45 1),(R u1 Z45 1)⟩,Z907,(R u36 Z1828 36),(R u120 Z2897 120)⟩,⟨⟨(R u71 Z370 71),Z4016,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1079,(R Z2142 u58 58),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z541,Z4102,Z541,Z541⟩,(R u121 Z1277 121),(R u126 Z2367 126),Z3545⟩,⟨(R u71 Z746 71),Z1560,Z2641,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3959,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z935,(R u101 Z1892 101),(R u121 Z2936 121)⟩,⟨⟨Z450,Z4035,Z450,Z450⟩,Z1151,Z2188,Z3332⟩,⟨⟨Z594,(R Z4134 u50 50),Z594,Z594⟩,(R (R Z1363 u28 28) u59 59),Z2412,Z3591⟩,⟨Z791,Z1588,Z2682,Z3859⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3977,(R Z190 u100 100),(R Z190 u100 100)⟩,Z973,(R u101 Z1937 101),(R u121 Z3041 121)⟩,⟨⟨Z477,Z4056,Z477,Z477⟩,Z1193,Z2253,Z3424⟩,⟨⟨(R Z647 u69 69),Z4159,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1459,(R Z2484 u128 128),Z3665⟩,⟨(R u1 Z814 1),(R (R Z1627 u28 28) u30 30),(R Z2748 u125 125),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3923,(R u65 Z23 65),(R u65 Z23 65)⟩,Z878,(R u36 Z1727 36),(R u120 Z2836 120)⟩,⟨⟨Z334,Z4001,Z334,Z334⟩,Z1025,(R u57 Z2074 57),Z3219⟩,⟨⟨Z514,Z4086,Z514,Z514⟩,(R u57 Z1244 57),(R u101 Z2317 101),Z3501⟩,⟨(R u7 Z714 7),(R u94 Z1543 94),(R Z2591 u122 122),Z3746⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3943,(R u65 Z65 65),(R u65 Z65 65)⟩,Z912,(R (R u36 Z1843 36) u44 44),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u1 Z392 1),Z4020,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1102 u30 30),Z2150,Z3271⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4117,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1288,(R u126 Z2372 126),Z3564⟩,⟨Z758,Z1565,Z2645,Z3810⟩⟩,⟨⟨⟨Z155,Z3963,Z155,Z155⟩,Z944,(R u101 Z1899 101),(R u121 Z2943 121)⟩,⟨⟨Z455,Z4041,Z455,Z455⟩,(R u71 Z1165 71),(R (R Z2195 u44 44) u59 59),Z3337⟩,⟨⟨(R Z598 u92 92),(R Z4140 u48 48),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1378,Z2420,Z3613⟩,⟨Z797,Z1592,(R u120 Z2691 120),Z3863⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3982,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z991 u28 28),(R u37 (R u7 Z1971 7) 37),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z481,Z4060,Z481,Z481⟩,(R Z1205 u56 56),Z2261,Z3433⟩,⟨Z653,(R Z1470 u30 30),Z2488,Z3691⟩,⟨(R u1 Z830 1),(R (R Z1632 u28 28) u30 30),(R u126 (R u120 Z2781 120) 126),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3927 u50 50),(R u65 Z32 65),(R u65 Z32 65)⟩,Z894,(R Z1760 u100 100),Z2843⟩,⟨⟨(R u7 Z341 7),Z4006,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1054,(R u121 Z2102 121),Z3231⟩,⟨⟨Z522,(R Z4090 u48 48),Z522,Z522⟩,(R u57 Z1251 57),Z2347,Z3509⟩,⟨(R u7 Z723 7),(R u94 Z1547 94),Z2604,Z3754⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3947,(R u65 Z70 65),(R u65 Z70 65)⟩,Z917,(R u37 Z1879 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u65 Z415 65),Z4025,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1132 7),Z2161,Z3319⟩,⟨⟨Z573,(R Z4121 u50 50),Z573,Z573⟩,(R (R Z1312 u28 28) u58 58),Z2377,Z3570⟩,⟨Z769,Z1571,Z2656,Z3825⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3967,(R u36 Z159 36),(R u36 Z159 36)⟩,Z952,(R u37 Z1906 37),(R u121 Z3027 121)⟩,⟨⟨Z459,Z4045,Z459,Z459⟩,(R u71 Z1172 71),Z2217,Z3382⟩,⟨⟨Z609,Z4146,Z609,Z609⟩,Z1386,Z2434,Z3619⟩,⟨Z802,Z1598,(R u37 Z2712 37),Z3875⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3986,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z996 u28 28),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z487,Z4066,Z487,Z487⟩,(R u120 Z1217 120),(R Z2270 u100 100),Z3443⟩,⟨Z667,(R u94 Z1476 94),(R Z2511 u50 50),Z3713⟩,⟨(R u65 Z845 65),(R (R Z1657 u92 92) u128 128),(R u120 Z2791 120),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3933,(R u1 Z36 1),(R u1 Z36 1)⟩,Z903,(R Z1813 u100 100),(R u120 Z2886 120)⟩,⟨⟨(R u71 Z366 71),(R Z4010 u48 48),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1072 u69 69),Z2117,(R Z3236 u59 59)⟩,⟨⟨Z529,Z4094,Z529,Z529⟩,(R u121 Z1270 121),(R u126 Z2361 126),Z3519⟩,⟨(R u71 Z739 71),Z1556,(R Z2618 u59 59),Z3767⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3953 u48 48),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z922,(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57)⟩,⟨⟨Z443,Z4029,Z443,Z443⟩,(R u7 Z1145 7),(R Z2168 u122 122),Z3324⟩,⟨⟨Z579,Z4130,Z579,Z579⟩,(R u94 Z1331 94),(R Z2404 u48 48),Z3577⟩,⟨(R Z780 u48 48),Z1583,Z2675,Z3837⟩⟩,⟨⟨⟨Z179,Z3972,Z179,Z179⟩,Z966,(R u101 Z1932 101),(R u121 Z3037 121)⟩,⟨⟨Z469,Z4051,Z469,Z469⟩,Z1182,Z2221,Z3388⟩,⟨⟨Z629,(R Z4152 u48 48),Z629,Z629⟩,(R Z1391 u92 92),Z2472,Z3658⟩,⟨Z807,Z1606,(R u101 Z2732 101),Z3886⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3991,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1006,(R (R Z2035 u48 48) u56 56),(R u57 Z3116 57)⟩,⟨⟨Z494,Z4071,Z494,Z494⟩,(R u120 Z1224 120),Z2276,Z3456⟩,⟨(R u94 Z681 94),(R u126 (R u94 Z1533 94) 126),(R u121 Z2525 121),Z3719⟩,⟨(R u65 Z854 65),(R u37 (R u1 Z1678 1) 37),(R u126 Z2796 126),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3920,(R u65 Z19 65),(R u65 Z19 65)⟩,Z869,Z1712,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z331 71),Z3998,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1021 u92 92),Z2064,(R u126 (R u94 Z3204 94) 126)⟩,⟨⟨Z503,Z4078,Z503,Z503⟩,Z1235,(R u101 Z2304 101),Z3477⟩,⟨(R u7 Z707 7),(R u94 Z1540 94),Z2579,Z3742⟩⟩,⟨⟨⟨Z61,Z3940,Z61,Z61⟩,Z908,(R u36 Z1834 36),(R u120 Z2901 120)⟩,⟨⟨Z386,Z4017,Z386,Z386⟩,Z1088,(R (R Z2143 u44 44) u58 58),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z545,Z4114,Z545,Z545⟩,(R u121 Z1279 121),Z2368,Z3547⟩,⟨(R u71 Z748 71),Z1562,Z2642,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3960,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z938,(R u101 Z1895 101),(R u121 Z2937 121)⟩,⟨⟨Z452,Z4037,Z452,Z452⟩,(R u71 Z1158 71),(R (R Z2191 u44 44) u59 59),Z3333⟩,⟨⟨(R Z595 u92 92),Z4135,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1364 u28 28) u59 59),Z2414,Z3593⟩,⟨Z794,Z1589,(R u120 Z2684 120),Z3860⟩⟩,⟨⟨⟨Z261,Z3979,Z261,Z261⟩,Z976,(R u101 Z1939 101),Z3052⟩,⟨⟨Z478,Z4057,Z478,Z478⟩,Z1194,Z2255,Z3425⟩,⟨⟨(R Z649 u69 69),Z4161,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1463,(R Z2485 u128 128),Z3666⟩,⟨(R u1 Z817 1),(R (R Z1628 u28 28) u30 30),Z2753,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,Z881,Z1730,(R u120 Z2837 120)⟩,⟨⟨(R u7 Z335 7),Z4002,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1028,(R u121 Z2093 121),Z3220⟩,⟨⟨Z515,Z4087,Z515,Z515⟩,(R u57 Z1245 57),(R Z2325 u125 125),Z3505⟩,⟨(R u7 Z716 7),(R u126 (R u94 Z1544 94) 126),(R Z2592 u122 122),Z3749⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3944,(R u65 Z66 65),(R u65 Z66 65)⟩,Z913,(R (R u36 Z1844 36) u44 44),(R u120 Z2908 120)⟩,⟨⟨(R u1 Z398 1),Z4021,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u94 Z1104 94),Z2154,(R (R (R Z3288 u48 48) u56 56) u62 62)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4118 u48 48),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R (R Z1309 u28 28) u30 30),Z2373,Z3566⟩,⟨Z759,Z1566,Z2646,Z3820⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3964,(R u36 Z156 36),(R u36 Z156 36)⟩,Z945,(R u101 Z1901 101),(R u121 Z2944 121)⟩,⟨⟨Z456,Z4042,Z456,Z456⟩,(R u71 Z1167 71),Z2203,Z3338⟩,⟨⟨Z599,(R Z4141 u50 50),Z599,Z599⟩,Z1379,Z2427,Z3614⟩,⟨Z799,Z1594,(R Z2697 u100 100),Z3864⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3983,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z992 u28 28),(R u37 (R u7 Z1973 7) 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z482,Z4062,Z482,Z482⟩,(R u120 Z1212 120),Z2262,Z3434⟩,⟨Z654,(R Z1471 u30 30),(R u57 Z2499 57),Z3707⟩,⟨Z833,(R u94 Z1634 94),(R u120 Z2783 120),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3928 u50 50),(R u65 Z33 65),(R u65 Z33 65)⟩,Z895,(R Z1761 u100 100),Z2847⟩,⟨⟨(R u7 Z342 7),Z4007,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1060,(R u121 Z2106 121),(R Z3232 u59 59)⟩,⟨⟨Z523,(R Z4091 u50 50),Z523,Z523⟩,(R u57 Z1253 57),(R (R Z2353 u48 48) u62 62),Z3510⟩,⟨(R u7 Z725 7),Z1553,Z2607,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3949,(R u65 Z71 65),(R u65 Z71 65)⟩,Z918,(R u37 Z1880 37),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z424 65),Z4026,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1135 7),(R Z2164 u122 122),Z3321⟩,⟨⟨Z574,Z4122,Z574,Z574⟩,(R (R Z1313 u30 30) u58 58),Z2382,Z3572⟩,⟨Z770,Z1572,(R u36 Z2657 36),Z3830⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3969,(R u36 Z160 36),(R u36 Z160 36)⟩,Z958,(R u37 Z1910 37),(R u121 Z3028 121)⟩,⟨⟨Z460,Z4047,Z460,Z460⟩,(R u71 Z1174 71),Z2218,Z3384⟩,⟨⟨(R Z621 u5 5),(R (R Z4147 u48 48) u50 50),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1388 u92 92),Z2462,Z3620⟩,⟨Z803,Z1600,(R u37 Z2716 37),Z3880⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3988,(R u7 Z316 7),(R u7 Z316 7)⟩,Z997,(R u101 (R u71 Z1999 71) 101),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z488,Z4068,Z488,Z488⟩,Z1220,(R Z2271 u100 100),Z3445⟩,⟨(R Z673 u30 30),(R Z1499 u125 125),(R u121 Z2516 121),Z3715⟩,⟨(R u65 Z847 65),(R u37 (R u1 Z1666 1) 37),(R u120 Z2792 120),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3934,(R u1 Z38 1),(R u1 Z38 1)⟩,Z904,(R Z1814 u100 100),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z367 71),(R Z4011 u50 50),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1074 u69 69),(R (R Z2138 u44 44) u58 58),(R Z3237 u59 59)⟩,⟨⟨Z535,Z4097,Z535,Z535⟩,(R u121 Z1271 121),Z2362,Z3524⟩,⟨(R u71 Z740 71),Z1557,(R Z2619 u59 59),Z3769⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3954 u50 50),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z924,(R u101 Z1889 101),(R u57 Z2927 57)⟩,⟨⟨Z444,Z4031,Z444,Z444⟩,(R u7 Z1146 7),(R Z2169 u122 122),Z3325⟩,⟨⟨Z581,Z4131,Z581,Z581⟩,(R (R Z1338 u92 92) u122 122),(R Z2406 u48 48),Z3578⟩,⟨Z785,Z1584,Z2677,Z3841⟩⟩,⟨⟨⟨Z181,(R Z3973 u48 48),Z181,Z181⟩,Z969,(R u101 Z1933 101),(R u121 Z3038 121)⟩,⟨⟨Z470,Z4052,Z470,Z470⟩,Z1183,Z2222,Z3390⟩,⟨⟨Z631,(R Z4153 u50 50),Z631,Z631⟩,(R Z1392 u92 92),Z2474,Z3660⟩,⟨Z808,Z1615,(R u101 Z2738 101),Z3892⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3992 u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1008,(R u120 Z2051 120),(R u57 Z3117 57)⟩,⟨⟨Z496,(R Z4072 u48 48),Z496,Z496⟩,Z1225,(R u37 Z2278 37),Z3458⟩,⟨(R u94 Z684 94),(R u94 Z1534 94),(R u121 Z2529 121),Z3721⟩,⟨Z859,(R u101 (R u65 Z1692 65) 101),(R u126 Z2797 126),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3921,(R u65 Z21 65),(R u65 Z21 65)⟩,Z875,(R u36 Z1723 36),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z332 71),Z3999,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1022 u92 92),(R u57 Z2067 57),(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z509,Z4083,Z509,Z509⟩,(R u57 Z1239 57),(R u101 Z2307 101),Z3486⟩,⟨(R u7 Z710 7),(R u126 (R u94 Z1541 94) 126),(R Z2588 u122 122),Z3743⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3941,(R u65 Z63 65),(R u65 Z63 65)⟩,Z910,(R (R u36 Z1839 36) u44 44),(R u120 Z2904 120)⟩,⟨⟨Z387,Z4018,Z387,Z387⟩,(R Z1097 u30 30),Z2144,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z546,Z4115,Z546,Z546⟩,(R u121 Z1280 121),(R u126 Z2369 126),Z3548⟩,⟨(R u71 Z749 71),Z1563,Z2643,Z3791⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3961,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z940,(R u101 Z1896 101),(R u121 Z2938 121)⟩,⟨⟨Z453,Z4039,Z453,Z453⟩,(R u71 Z1161 71),(R (R Z2193 u44 44) u59 59),Z3334⟩,⟨⟨(R Z596 u92 92),Z4137,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1365 u28 28) u59 59),Z2415,Z3596⟩,⟨Z795,Z1590,(R u120 Z2686 120),Z3861⟩⟩,⟨⟨⟨Z264,Z3980,Z264,Z264⟩,Z982,(R u101 Z1940 101),(R (R (R Z3073 u44 44) u58 58) u59 59)⟩,⟨⟨Z479,(R Z4058 u48 48),Z479,Z479⟩,Z1196,Z2256,Z3427⟩,⟨⟨(R Z651 u69 69),Z4166,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1468 u30 30),(R Z2486 u128 128),Z3670⟩,⟨(R u1 Z823 1),(R (R Z1629 u28 28) u30 30),(R (R (R Z2774 u50 50) u56 56) u62 62),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3925 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,Z891,Z1755,(R u120 Z2839 120)⟩,⟨⟨(R u7 Z339 7),Z4003,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1032,(R u121 Z2096 121),Z3221⟩,⟨⟨Z519,Z4088,Z519,Z519⟩,(R u57 Z1248 57),Z2329,Z3506⟩,⟨(R u7 Z720 7),(R u126 (R u94 Z1545 94) 126),(R Z2593 u122 122),Z3752⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3945,(R u65 Z67 65),(R u65 Z67 65)⟩,Z915,(R u37 Z1873 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u1 Z401 1),Z4023,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u94 Z1119 94),Z2156,Z3317⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4119 u48 48),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u126 Z2374 126),Z3568⟩,⟨Z761,Z1568,Z2647,Z3822⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3965,(R u36 Z157 36),(R u36 Z157 36)⟩,Z948,(R u101 (R Z1904 u69 69) 101),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z457,(R Z4043 u48 48),Z457,Z457⟩,(R u71 Z1169 71),Z2207,Z3339⟩,⟨⟨Z602,Z4142,Z602,Z602⟩,Z1381,Z2430,Z3615⟩,⟨Z800,Z1595,Z2700,Z3866⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3984,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z994 u28 28),(R u37 (R u7 Z1974 7) 37),(R (R (R Z3078 u28 28) u44 44) u58 58)⟩,⟨⟨Z484,Z4064,Z484,Z484⟩,Z1213,Z2265,Z3437⟩,⟨Z656,(R Z1472 u30 30),(R u57 Z2503 57),Z3708⟩,⟨(R u65 Z840 65),(R u94 Z1635 94),(R u126 Z2784 126),Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3929,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z899,Z1765,Z2850⟩,⟨⟨(R u7 Z343 7),Z4008,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1062,(R u121 Z2109 121),(R Z3233 u59 59)⟩,⟨⟨Z525,(R Z4092 u50 50),Z525,Z525⟩,(R u57 Z1254 57),Z2356,Z3512⟩,⟨(R u71 Z733 71),Z1554,(R Z2615 u59 59),Z3757⟩⟩,⟨⟨⟨Z88,Z3951,Z88,Z88⟩,Z919,(R u37 Z1882 37),(R u57 Z2924 57)⟩,⟨⟨Z436,(R Z4027 u48 48),Z436,Z436⟩,(R u7 Z1139 7),(R Z2166 u122 122),Z3322⟩,⟨⟨Z576,Z4126,Z576,Z576⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2394,Z3574⟩,⟨Z772,Z1579,(R u36 Z2667 36),Z3833⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3970,(R u36 Z161 36),(R u36 Z161 36)⟩,Z961,(R u37 Z1911 37),(R u121 Z3029 121)⟩,⟨⟨Z462,Z4049,Z462,Z462⟩,(R u71 Z1175 71),Z2219,Z3385⟩,⟨⟨(R Z625 u5 5),(R Z4148 u48 48),(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1389 u92 92),Z2463,Z3652⟩,⟨Z804,Z1603,(R u37 Z2719 37),Z3881⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3989,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z999,(R u101 (R u71 Z2000 71) 101),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z491,Z4069,Z491,Z491⟩,(R u120 Z1221 120),(R Z2273 u100 100),Z3446⟩,⟨(R Z675 u30 30),(R u94 Z1529 94),(R u121 Z2519 121),Z3716⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1672 1) 37),(R u126 (R u120 Z2793 120) 126),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3937,(R u1 Z39 1),(R u1 Z39 1)⟩,Z905,Z1817,(R u120 Z2891 120)⟩,⟨⟨(R u71 Z368 71),Z4012,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1076,(R (R Z2140 u44 44) u58 58),Z3255⟩,⟨⟨Z538,Z4098,Z538,Z538⟩,(R u121 Z1274 121),(R u126 Z2365 126),Z3531⟩,⟨(R u71 Z742 71),Z1558,(R Z2620 u59 59),Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3955,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z926,(R u101 Z1890 101),(R u57 Z2928 57)⟩,⟨⟨Z446,Z4033,Z446,Z446⟩,(R u7 Z1148 7),Z2170,Z3328⟩,⟨⟨Z587,Z4132,Z587,Z587⟩,Z1341,Z2409,Z3579⟩,⟨Z788,Z1585,(R u120 Z2678 120),Z3854⟩⟩,⟨⟨⟨Z184,(R Z3974 u50 50),Z184,Z184⟩,Z970,(R u101 Z1934 101),(R u121 Z3039 121)⟩,⟨⟨Z473,Z4054,Z473,Z473⟩,Z1184,Z2250,Z3408⟩,⟨⟨Z637,(R Z4155 u50 50),Z637,Z637⟩,Z1393,Z2479,Z3661⟩,⟨Z810,Z1616,(R u101 Z2742 101),Z3895⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z3993 u50 50),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1017 u92 92),(R u120 Z2053 120),(R u57 Z3118 57)⟩,⟨⟨Z497,(R Z4073 u50 50),Z497,Z497⟩,(R u120 Z1226 120),(R u37 Z2285 37),Z3469⟩,⟨(R u94 Z695 94),(R u126 (R u94 Z1535 94) 126),(R u121 Z2532 121),Z3722⟩,⟨Z864,(R u101 (R u65 Z1698 65) 101),Z2806,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3922,(R u65 Z22 65),(R u65 Z22 65)⟩,Z876,(R u36 Z1725 36),(R u120 Z2834 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4000,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1023,(R u57 Z2070 57),Z3211⟩,⟨⟨Z512,Z4085,Z512,Z512⟩,(R u57 Z1242 57),(R u101 Z2311 101),Z3500⟩,⟨(R u7 Z713 7),(R u126 (R u94 Z1542 94) 126),(R Z2589 u122 122),Z3745⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3942,(R u65 Z64 65),(R u65 Z64 65)⟩,Z911,(R (R u36 Z1842 36) u44 44),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u1 Z389 1),Z4019,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1100 u30 30),Z2148,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z557,Z4116,Z557,Z557⟩,Z1282,(R u126 Z2371 126),Z3563⟩,⟨(R u71 Z751 71),Z1564,Z2644,Z3792⟩⟩,⟨⟨⟨Z141,Z3962,Z141,Z141⟩,Z943,(R u101 Z1898 101),(R u121 Z2942 121)⟩,⟨⟨Z454,Z4040,Z454,Z454⟩,(R u71 Z1163 71),(R (R Z2194 u44 44) u59 59),Z3335⟩,⟨⟨(R Z597 u92 92),Z4139,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1366 u28 28) u59 59),Z2418,Z3610⟩,⟨Z796,Z1591,Z2688,Z3862⟩⟩,⟨⟨⟨Z267,Z3981,Z267,Z267⟩,Z989,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3074 u28 28) u58 58) u59 59)⟩,⟨⟨Z480,(R Z4059 u50 50),Z480,Z480⟩,Z1199,Z2259,Z3432⟩,⟨Z652,(R Z1469 u30 30),(R Z2487 u128 128),Z3689⟩,⟨(R u1 Z827 1),(R Z1630 u30 30),(R u120 Z2780 120),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3926 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,Z892,Z1758,(R u120 Z2841 120)⟩,⟨⟨(R u7 Z340 7),Z4004,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1046 u5 5),(R u121 Z2100 121),Z3225⟩,⟨⟨Z520,(R Z4089 u48 48),Z520,Z520⟩,(R u57 Z1250 57),Z2336,Z3508⟩,⟨(R u7 Z722 7),(R u126 (R u94 Z1546 94) 126),Z2594,Z3753⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3946,(R u65 Z69 65),(R u65 Z69 65)⟩,Z916,(R u37 Z1874 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z410,Z4024,Z410,Z410⟩,Z1129,Z2158,Z3318⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4120 u50 50),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u126 Z2375 126),Z3569⟩,⟨Z764,Z1569,(R u36 Z2655 36),Z3823⟩⟩,⟨⟨⟨Z158,Z3966,Z158,Z158⟩,Z950,Z1905,(R u121 Z3026 121)⟩,⟨⟨Z458,(R Z4044 u50 50),Z458,Z458⟩,(R u71 Z1171 71),Z2211,Z3372⟩,⟨⟨Z605,Z4144,Z605,Z605⟩,Z1384,Z2432,Z3616⟩,⟨Z801,Z1597,(R u37 Z2710 37),Z3868⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3985,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z995 u28 28),(R u101 (R u71 Z1988 71) 101),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z486,Z4065,Z486,Z486⟩,(R u120 Z1215 120),Z2268,Z3439⟩,⟨Z665,(R u94 Z1475 94),(R u57 Z2506 57),Z3712⟩,⟨(R u65 Z843 65),(R u94 Z1646 94),(R u126 (R u120 Z2790 120) 126),Z3904⟩⟩⟩,⟨⟨⟨⟨Z35,Z3930,Z35,Z35⟩,Z901,(R u36 Z1773 36),Z2858⟩,⟨⟨(R u71 Z365 71),Z4009,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1070 u69 69),Z2112,(R Z3234 u59 59)⟩,⟨⟨Z526,Z4093,Z526,Z526⟩,(R u121 Z1265 121),(R u126 Z2358 126),Z3515⟩,⟨(R u71 Z736 71),Z1555,(R Z2616 u59 59),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3952,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z921,(R u37 Z1885 37),(R u57 Z2925 57)⟩,⟨⟨Z440,(R Z4028 u50 50),Z440,Z440⟩,(R u7 Z1141 7),(R Z2167 u122 122),Z3323⟩,⟨⟨Z577,Z4127,Z577,Z577⟩,(R u94 Z1319 94),Z2401,Z3575⟩,⟨Z775,Z1580,(R u120 Z2674 120),Z3835⟩⟩,⟨⟨⟨Z178,Z3971,Z178,Z178⟩,Z964,(R u37 Z1912 37),(R u121 Z3036 121)⟩,⟨⟨Z467,Z4050,Z467,Z467⟩,Z1177,Z2220,Z3386⟩,⟨⟨Z628,(R Z4150 u48 48),Z628,Z628⟩,(R Z1390 u92 92),Z2468,Z3656⟩,⟨Z805,Z1605,(R u101 Z2729 101),Z3882⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3990,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1002,Z2011,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z493,Z4070,Z493,Z493⟩,(R u120 Z1223 120),(R Z2275 u100 100),Z3452⟩,⟨(R Z678 u30 30),(R u126 (R u94 Z1530 94) 126),(R u121 Z2523 121),Z3718⟩,⟨(R u65 Z853 65),(R u37 (R u1 Z1677 1) 37),(R u126 (R u120 Z2794 120) 126),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3938,(R u1 Z43 1),(R u1 Z43 1)⟩,Z906,(R u36 Z1822 36),(R u120 Z2892 120)⟩,⟨⟨(R u71 Z369 71),Z4014,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1077,(R (R Z2141 u44 44) u58 58),Z3257⟩,⟨⟨Z540,Z4101,Z540,Z540⟩,(R u121 Z1276 121),Z2366,Z3536⟩,⟨(R u71 Z745 71),Z1559,Z2630,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3957,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z932,(R u101 Z1891 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z447,Z4034,Z447,Z447⟩,(R u7 Z1149 7),Z2183,Z3330⟩,⟨⟨(R Z593 u92 92),(R Z4133 u48 48),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1358,Z2411,Z3589⟩,⟨Z790,Z1586,(R u120 Z2680 120),Z3858⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3975,(R Z189 u100 100),(R Z189 u100 100)⟩,Z971,(R u101 Z1936 101),(R u121 Z3040 121)⟩,⟨⟨Z476,Z4055,Z476,Z476⟩,Z1187,Z2252,Z3412⟩,⟨⟨(R Z646 u69 69),(R Z4157 u50 50),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1447,(R Z2482 u128 128),Z3663⟩,⟨Z811,Z1626,(R u101 Z2745 101),Z3896⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3994,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1018 u92 92),(R u120 Z2057 120),(R u57 Z3123 57)⟩,⟨⟨Z499,Z4074,Z499,Z499⟩,(R u120 Z1227 120),(R u37 Z2291 37),Z3471⟩,⟨Z700,(R u126 (R u94 Z1536 94) 126),Z2537,Z3724⟩,⟨Z865,(R u101 (R u65 Z1703 65) 101),Z2817,Z3914⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1862849 ok1862849)
