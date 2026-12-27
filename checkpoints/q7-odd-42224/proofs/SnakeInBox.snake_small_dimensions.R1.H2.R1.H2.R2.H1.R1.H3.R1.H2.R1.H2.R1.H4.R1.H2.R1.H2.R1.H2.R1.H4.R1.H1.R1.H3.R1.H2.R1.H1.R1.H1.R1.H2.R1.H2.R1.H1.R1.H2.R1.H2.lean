import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2292856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033172047) (lf 57349) (lf 57349)) (lf 26391030841380) (lf 7315529805) (lf 8255135803)) (node (lf 11879587985) (lf 62125695688745) (lf 14430027926) (lf 3309867)) (node (lf 102815008792731) (lf 279255615845777434) (lf 140202833862875) (lf 15033491552)) (node (lf 123708011454623) (lf 1581121) (lf 7584194637) (lf 116559775957036))) (node (node (node (lf 1237127) (lf 123159664394326) (lf 1237127) (lf 1237127)) (lf 10994736874783114616866) (lf 778319) (lf 2089087)) (node (lf 5704458261) (lf 132503030849705) (lf 6376104027) (lf 3260747)) (node (lf 86322065875085) (lf 139100906021037) (lf 123710025113761) (lf 109961363914776)) (node (lf 3422855203) (lf 869299194305052832) (lf 1080994218401956012) (lf 126456051843126))) (node (node (lf 112160656195725) (lf 130303739125901) (lf 132506252353737) (lf 3252619)) (node (lf 84023517438318590189256710) (lf 417811) (lf 68725718556701) (lf 3309935)) (node (lf 4228112407) (lf 69823350956087) (lf 1892455) (lf 109961632350236)) (node (lf 2751766533) (lf 1630279) (lf 140203773485231) (lf 12885450816))) (node (node (lf 1695919) (lf 7449468967) (lf 51132995510293) (lf 3326229)) (node (lf 101715094462613) (lf 105015642742935) (lf 121510330736797) (lf 12482723847)) (node (lf 35736342749209) (lf 106115691372719) (lf 7315742763) (lf 11274936360)) (node (lf 56628540203047) (lf 1044945627757707400) (lf 1085498367919587536) (lf 16107044931)))) (node (node (node (node (lf 1327238) (lf 16107044943) (lf 1327238) (lf 1327238)) (lf 128104447402149) (lf 14832771277) (lf 68727664902236)) (node (lf 1543675923) (lf 35737416605713) (lf 712789) (lf 3326257)) (node (lf 102265185861787) (lf 4501284809600976371738) (lf 140202833862815) (lf 16107233392)) (node (lf 106113677893777) (lf 35738289045536) (lf 62129722466349) (lf 131952938975276))) (node (node (node (lf 22541129293829) (lf 139652339056726) (lf 22541129293829) (lf 22541129293829)) (lf 102816082649251) (lf 1827023) (lf 69827176546366)) (node (lf 83418980732527781374738436) (lf 132503030833321) (lf 6376087579) (lf 3227987)) (node (lf 121506840682637) (lf 139101174472861) (lf 1013431976714698912) (lf 117657945423896)) (node (lf 1351843) (lf 581699) (lf 62129856897071) (lf 105565599039546))) (node (node (lf 253969) (lf 8707655931444491223180) (lf 8265082710607389065360) (lf 3326211)) (node (lf 118209782161559) (lf 3422855189) (lf 139103322218715) (lf 3195259)) (node (lf 10805829783) (lf 69823216705591) (lf 60480052314150) (lf 117658213859356)) (node (lf 368677) (lf 963883583378350214) (lf 9372022478413690945710) (lf 117660629778496))) (node (node (lf 2214731785) (lf 12819243183) (lf 120960574849172) (lf 3244315)) (node (lf 101715094446217) (lf 101167352037526) (lf 9298167940976811344028) (lf 548871)) (node (lf 53328528777241) (lf 140200686117023) (lf 1941739) (lf 123156577386536)) (node (lf 100616656707747) (lf 745539) (lf 1085498367650955440) (lf 13893173320)))) (node (node (node (node (lf 4630683653) (lf 17046683727) (lf 4630683653) (lf 4630683653)) (lf 128105521160329) (lf 15906480325) (lf 8389492828)) (node (lf 1812127763) (lf 62125695639569) (lf 794709) (lf 3178821)) (node (lf 18143888236565) (lf 104466222637210) (lf 9371954918371161129118) (lf 17046757502)) (node (lf 123705863905425) (lf 106115691389105) (lf 110016824881924623630434348) (lf 105565330604086))) (node (node (node (lf 92919001391241) (lf 139653010145376) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064422562) (lf 62128917192781) (lf 17114710238)) (node (lf 14228357269) (lf 106114751733905) (lf 122060556427418) (lf 3277151)) (node (lf 8117414157133615939724) (lf 1135012671898615964) (lf 1892515) (lf 138548666662936)) (node (lf 1351717) (lf 5704851525) (lf 110621361578709332567638062) (lf 13893058618))) (node (node (lf 1187975) (lf 1433647) (lf 5839151123) (lf 3162383)) (node (lf 963870386419851398) (lf 3355738132) (lf 139103053766813) (lf 10469212167)) (node (lf 12819095707) (lf 69823216672799) (lf 132506789404841) (lf 138548935098396)) (node (lf 11544076450) (lf 4899528773) (lf 62129789829168) (lf 138551351017536))) (node (node (lf 5436088337) (lf 16040452267) (lf 1761367) (lf 3277089)) (node (lf 828746454143238280) (lf 106115288719513) (lf 1826911) (lf 1695751)) (node (lf 53330676293657) (lf 140200551866543) (lf 1925291) (lf 139649252048936)) (node (lf 127005875314855) (lf 1695949) (lf 8187953202) (lf 126457259802696)))) (node (node (node (node (lf 188423) (lf 126458065109076) (lf 188423) (lf 188423)) (lf 8560118005452542083208) (lf 15906480269) (lf 16980345020)) (node (lf 1946329107) (lf 97318524526761) (lf 794697) (lf 3227975)) (node (lf 51129505521685) (lf 106115557187757) (lf 6510338081) (lf 100065759117336)) (node (lf 8264866511433774596240) (lf 106115288670369) (lf 139104396091597) (lf 13893025846))) (node (node (node (lf 900812294115631238) (lf 138554572243056) (lf 900812294115631238) (lf 900812294115631238)) (lf 216197523944275980) (lf 132505178579145) (lf 140203706269886)) (node (lf 47832447000599) (lf 8855234388183685070992) (lf 68725718605853) (lf 3309933)) (node (lf 4228128799) (lf 35738356244511) (lf 884804) (lf 100066027552796)) (node (lf 3020202019) (lf 97926090784102505085681668) (lf 140203907735783) (lf 126456320278586))) (node (node (lf 1302663) (lf 7449485359) (lf 46734814781461) (lf 3293455)) (node (lf 2214797333) (lf 34088551858198) (lf 139103322218701) (lf 11543085063)) (node (lf 14966841503) (lf 106115691405495) (lf 131957033582760) (lf 102265856147496)) (node (lf 56628003282983) (lf 128107132035269) (lf 132507192107217) (lf 14227767363))) (node (node (lf 14026940557) (lf 8781505959783715651750) (lf 52232641372183) (lf 3309863)) (node (lf 32437539397651) (lf 105565532897432) (lf 69825364451415) (lf 14228185172)) (node (lf 106113677910173) (lf 7084410014100092207262) (lf 62129722712109) (lf 11543273516)) (node (lf 8486285992611741450374) (lf 1925327) (lf 8389615675) (lf 14227767375))))) (node (node (node (node (node (lf 286739) (lf 15034081376) (lf 286739) (lf 286739)) (lf 22542538801160) (lf 6241755205) (lf 114248139091603012690067514)) (node (lf 14027071633) (lf 62126769446959) (lf 122060220711062) (lf 3178801)) (node (lf 120407194837147) (lf 549473243359494186) (lf 123710025195679) (lf 15435874311)) (node (lf 88521223381137) (lf 35738356162593) (lf 7584194605) (lf 117659287601196))) (node (node (node (lf 1368199) (lf 126458199326806) (lf 1368199) (lf 1368199)) (lf 102816082665643) (lf 909391) (lf 69827243663455)) (node (lf 1946329093) (lf 132504104607919) (lf 6241869907) (lf 3342667)) (node (lf 121506572230805) (lf 139100906021021) (lf 123709958095056) (lf 10201194520)) (node (lf 2886000675) (lf 869299194036617376) (lf 1957999) (lf 131953610063926))) (node (node (lf 112161729937549) (lf 130304007577741) (lf 123709085524113) (lf 3260675)) (node (lf 84023517546408279781031942) (lf 3959873587) (lf 68725718491165) (lf 3342703)) (node (lf 6375596055) (lf 69823350956079) (lf 7382818886) (lf 10469629980)) (node (lf 335909) (lf 56630687899719) (lf 140203773452463) (lf 109964048269376))) (node (node (lf 927837191354318982) (lf 7449600047) (lf 414377900465750036) (lf 3211543)) (node (lf 88520954929289) (lf 855785096552431766) (lf 139103053717661) (lf 12483354682)) (node (lf 53328528793625) (lf 106115691372703) (lf 8255299691) (lf 13892911144)) (node (lf 88858040197222780681601030) (lf 1044949476249747592) (lf 1085498367919587504) (lf 16912449603)))) (node (node (node (node (lf 1409359877) (lf 16107823216) (lf 1409359877) (lf 1409359877)) (lf 97318121824393) (lf 15906513101) (lf 8389607532)) (node (lf 1812111379) (lf 62126769446957) (lf 794711) (lf 3244351)) (node (lf 119857371906203) (lf 105015911211163) (lf 140202699612375) (lf 16912449543)) (node (lf 123705863938193) (lf 4362469408) (lf 8389501005) (lf 138550008840236))) (node (node (node (lf 22541666164741) (lf 126458870415456) (lf 22541666164741) (lf 22541666164741)) (lf 129205167055019) (lf 1958095) (lf 69827176415294)) (node (lf 117108525703317) (lf 106114751766673) (lf 14967087323) (lf 3342675)) (node (lf 121506572181645) (lf 139100905906333) (lf 123709957996704) (lf 123155503644696)) (node (lf 11476983971) (lf 680003) (lf 69826572574767) (lf 12482797626))) (node (node (lf 385041) (lf 8707709976289488486540) (lf 8855378520966094717072) (lf 3350935)) (node (lf 118209782210711) (lf 409636) (lf 123709890977949) (lf 3219847)) (node (lf 12819112095) (lf 69823216705583) (lf 15503777959) (lf 123155772080156)) (node (lf 303109) (lf 1035941177416278150) (lf 1974385) (lf 123158187999296))) (node (node (lf 3288473609) (lf 16040468655) (lf 14765695124) (lf 3326235)) (node (lf 6789122479188201341064) (lf 855785096552431766) (lf 9298167940976811278492) (lf 1105987)) (node (lf 35736342732817) (lf 105015911309487) (lf 15906726059) (lf 126455112319016)) (node (lf 127004935774371) (lf 876611) (lf 1085497268139327664) (lf 116561655005256)))) (node (node (node (node (lf 4630814725) (lf 17047347326) (lf 4630814725) (lf 4630814725)) (lf 6789194545579406164104) (lf 13758931085) (lf 139104127525053)) (node (lf 5570224147) (lf 62126769446929) (lf 6510256153) (lf 3227973)) (node (lf 51129505521691) (lf 855787295844155546) (lf 9371950412022486253726) (lf 85772107743256)) (node (lf 123708011454617) (lf 106115691323553) (lf 139104396091627) (lf 12214362166))) (node (node (node (lf 110511187435657) (lf 131956831289446) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 62128917192777) (lf 17114710206)) (node (lf 1237015) (lf 132504104607913) (lf 1810525) (lf 3318163)) (node (lf 8117414157133615890572) (lf 1564735) (lf 1925283) (lf 139648178307096)) (node (lf 24741763391523) (lf 4899512325) (lf 132507192090855) (lf 116560715481146))) (node (node (lf 1302673) (lf 3288719403) (lf 102157552558725185994768402) (lf 3211535)) (node (lf 1253401) (lf 294932) (lf 123709890928845) (lf 10470088732)) (node (lf 14966579355) (lf 96111964126363120197550110) (lf 128108608430249) (lf 139648446742556)) (node (lf 1368103) (lf 40136939708425) (lf 62129789599792) (lf 139650862661696))) (node (node (lf 5436219409) (lf 12819226791) (lf 6376054807) (lf 3326241)) (node (lf 828750302635278472) (lf 101717107875993) (lf 69825498701915) (lf 1105999)) (node (lf 53330676293649) (lf 140200551866527) (lf 1941613) (lf 100067101294636)) (node (lf 100617059360931) (lf 1794253) (lf 8523849851) (lf 131954818023496)))) (node (node (node (node (lf 319495) (lf 131955623329876) (lf 319495) (lf 319495)) (lf 8560118009301034123400) (lf 1695823) (lf 139104060407996)) (node (lf 5704425491) (lf 106114751783085) (lf 794649) (lf 3342663)) (node (lf 144131132739452940) (lf 106115557187741) (lf 6510321697) (lf 102264782405656)) (node (lf 1335331) (lf 7121298999747529801888) (lf 139104396091565) (lf 116560447045686))) (node (node (node (lf 1155085) (lf 139654083887216) (lf 1155085) (lf 1155085)) (lf 486415151055323172) (lf 132506252353741) (lf 3162371)) (node (lf 30238650327059) (lf 450611) (lf 68725987057741) (lf 3211631)) (node (lf 6375612447) (lf 69823350956091) (lf 884772) (lf 102265050841116)) (node (lf 303139) (lf 117111747322053) (lf 132507192058031) (lf 131953878499386))) (node (node (lf 1433735) (lf 4228243499) (lf 6241820741) (lf 3326223)) (node (lf 144128933447761928) (lf 30239925518358) (lf 123709890863261) (lf 11543830572)) (node (lf 8191210140627843104918) (lf 106115691405487) (lf 128108541313192) (lf 105564391079976)) (node (lf 56628540153895) (lf 114912455598217) (lf 132507192107185) (lf 14362001475))) (node (node (lf 10805715081) (lf 1450033) (lf 14899929286) (lf 3326247)) (node (lf 50031738724379) (lf 101717040758936) (lf 69825364418591) (lf 14362001415)) (node (lf 123705863954589) (lf 9371810785588751483038) (lf 8389501035) (lf 109962706092076)) (node (lf 8486322024707295297670) (lf 1925339) (lf 8523833451) (lf 14228774996))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26391030841352) (lf 7315497029) (lf 2072701)) (node (lf 14027202705) (lf 35737416605737) (lf 6510272597) (lf 3244337)) (node (lf 120409073885339) (lf 549473243359494170) (lf 140202833862871) (lf 15436144742)) (node (lf 106113677893785) (lf 4362584112) (lf 68727060930637) (lf 123156845821996))) (node (node (node (lf 1630343) (lf 131955757547606) (lf 1630343) (lf 1630343)) (lf 102815948431523) (lf 1712335) (lf 69826438225983)) (node (lf 5704491029) (lf 106114751766697) (lf 6241869851) (lf 3260753)) (node (lf 121506572230797) (lf 106115557073053) (lf 1013431976714698912) (lf 13892780056)) (node (lf 11208532131) (lf 869298094524989600) (lf 69826572574827) (lf 138550679928886))) (node (node (lf 112161730035853) (lf 6936768500368374268044) (lf 132505178546321) (lf 3285391)) (node (lf 100615985504407) (lf 3691405347) (lf 105180088500219139439820828) (lf 3252619)) (node (lf 6375858207) (lf 69823350956063) (lf 7382818854) (lf 13892812828)) (node (lf 2751766533) (lf 98530627489893313900199942) (lf 9372026984762366017742) (lf 13893107776))) (node (node (lf 1187857) (lf 11879702699) (lf 121510330671253) (lf 3277079)) (node (lf 101715094462601) (lf 104465954168998) (lf 139103053652125) (lf 12885426183)) (node (lf 53330676293663) (lf 140200686117047) (lf 7449960491) (lf 116559507521576)) (node (lf 88859811084653856798556166) (lf 1044949476249731208) (lf 8892402629997261095088) (lf 17046683715)))) (node (node (node (node (lf 2483101701) (lf 16912449615) (lf 2483101701) (lf 2483101701)) (lf 101716168335497) (lf 14027432077) (lf 8389607516)) (node (lf 3422724115) (lf 35737416572945) (lf 712777) (lf 3277119)) (node (lf 119859250970779) (lf 855787295844155546) (lf 140202699579551) (lf 16912539772)) (node (lf 123708011454621) (lf 106115691421881) (lf 8389500973) (lf 139649520484396))) (node (node (node (lf 79791760533807327459983364) (lf 131956428636256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167022243) (lf 1712209) (lf 69826371108926)) (node (lf 10470228117) (lf 132504104607917) (lf 14832853147) (lf 3277149)) (node (lf 6936696433977169445004) (lf 864795044787617948) (lf 123709823778976) (lf 126454038577176)) (node (lf 1368227) (lf 1613893) (lf 69826438291503) (lf 109963645616186))) (node (node (lf 385055) (lf 8707709974640019669132) (lf 5839167571) (lf 3211529)) (node (lf 819742003801809030) (lf 409620) (lf 139103053766869) (lf 10200743943)) (node (lf 14966595743) (lf 69823216705567) (lf 1071984270166769830) (lf 126454307012636)) (node (lf 95119098552483) (lf 1035945575865442438) (lf 62129856946225) (lf 126456722931776))) (node (node (lf 5435957257) (lf 11745452199) (lf 14295793812) (lf 3178785)) (node (lf 720660063086346376) (lf 104465886920854) (lf 9298154428528259072156) (lf 13422362631)) (node (lf 53330676293661) (lf 105015911309471) (lf 1958123) (lf 131952670539816)) (node (lf 100617059377319) (lf 876635) (lf 1007667) (lf 117661166649416)))) (node (node (node (node (lf 1105927) (lf 117661971955796) (lf 1105927) (lf 1105927)) (lf 8560118009301034123428) (lf 15906611405) (lf 16980476124)) (node (lf 1220629) (lf 91880723694654925561987088) (lf 696393) (lf 3342661)) (node (lf 51129237069845) (lf 103366643761306) (lf 1843297) (lf 92369177608216)) (node (lf 123708011454609) (lf 106115557171361) (lf 132507057873069) (lf 109963377180726))) (node (node (node (lf 110512261177481) (lf 138553901154406) (lf 110512261177481) (lf 110512261177481)) (lf 59926672416811) (lf 62128917192721) (lf 17114579134)) (node (lf 30238247673875) (lf 132503030800529) (lf 68725987057755) (lf 3342687)) (node (lf 2214846491) (lf 35738356244535) (lf 15705358498) (lf 92369446043676)) (node (lf 2751766563) (lf 5704884293) (lf 140203907735787) (lf 117660227125306))) (node (node (lf 1433745) (lf 3288719399) (lf 1744981) (lf 3244303)) (node (lf 2214797335) (lf 1499191) (lf 139103322218709) (lf 11274616839)) (node (lf 12819095703) (lf 96114251527134608856825886) (lf 132506789159081) (lf 94569274638376)) (node (lf 30239321546787) (lf 114912455614661) (lf 62129655382064) (lf 13422362691))) (node (node (lf 9731940489) (lf 16040452263) (lf 52232641470487) (lf 3211559)) (node (lf 828750302635262088) (lf 106115288604825) (lf 69825498701911) (lf 1695879)) (node (lf 87046200935750735069642768) (lf 140200551833775) (lf 7584194667) (lf 102266124582956)) (node (lf 127005875298467) (lf 1925325) (lf 8389615723) (lf 138551887888456)))) (node (node (node (node (lf 581639) (lf 138552693194836) (lf 581639) (lf 581639)) (lf 8560118009301034107016) (lf 663631) (lf 139104060407996)) (node (lf 1946361877) (lf 132503030849709) (lf 598041) (lf 3195211)) (node (lf 414348759850450956) (lf 139101174472891) (lf 123710025212113) (lf 105563317338136)) (node (lf 2617548835) (lf 869299194305118384) (lf 132507057627309) (lf 117659958689846))) (node (node (node (lf 95118293082253) (lf 139654889193596) (lf 95118293082253) (lf 95118293082253)) (lf 97318390292621) (lf 123709085556881) (lf 3195139)) (node (lf 47832446984211) (lf 483379) (lf 68725987057693) (lf 3244399)) (node (lf 2080595991) (lf 35738356211759) (lf 557092) (lf 105563585773596)) (node (lf 3020234789) (lf 13691846853) (lf 140203907735727) (lf 138550948364346))) (node (node (lf 1433759) (lf 7449468971) (lf 6241820693) (lf 3178773)) (node (lf 88520954929301) (lf 34088551759894) (lf 139103322218653) (lf 12214255623)) (node (lf 1318945) (lf 106115691405471) (lf 1925227) (lf 11274838056)) (node (lf 30239724199971) (lf 1044949476249747652) (lf 132507191877809) (lf 15033172035))) (node (node (lf 11879456905) (lf 35737416622125) (lf 122060220711062) (lf 3195179)) (node (lf 10404368998033204142098) (lf 105565532782744) (lf 105784551419033653416149022) (lf 14362402902)) (node (lf 106113677910169) (lf 9371810785588483047582) (lf 68726792478765) (lf 11543371820)) (node (lf 1384489) (lf 128657491869900) (lf 8523833435) (lf 14362001487))))) (node (node (node (node (node (lf 1335431) (lf 15436734566) (lf 1335431) (lf 1335431)) (lf 26391030824968) (lf 7315628109) (lf 68727732019293)) (node (lf 7674638256168252833928) (lf 62125695672361) (lf 5839167561) (lf 3260721)) (node (lf 120409073901723) (lf 549471593488007194) (lf 123710025162911) (lf 16107044871)) (node (lf 123705863938201) (lf 4362584096) (lf 68727060930605) (lf 126455380754476))) (node (node (node (lf 1122313) (lf 138552827412566) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 1695943) (lf 69827176546398)) (node (lf 5704425477) (lf 97318390276241) (lf 6376087635) (lf 3195219)) (node (lf 103914654638229) (lf 139101174472877) (lf 123709958095008) (lf 116558433779736)) (node (lf 11476967587) (lf 565315) (lf 69826572574823) (lf 139650191573046))) (node (node (lf 139271) (lf 8707709976289488486564) (lf 132506252353681) (lf 3293443)) (node (lf 118208171548823) (lf 3691405331) (lf 123709890978005) (lf 3187075)) (node (lf 3468267126628559306774) (lf 34638576148511) (lf 6912786470) (lf 116558702215196)) (node (lf 3020201989) (lf 127008023060679) (lf 8855513644349823500462) (lf 116561118134336))) (node (node (lf 3288473613) (lf 11879702695) (lf 14765695172) (lf 3195163)) (node (lf 101715631349909) (lf 104465954168982) (lf 9298167940976811344076) (lf 12886007872)) (node (lf 35736342732825) (lf 140200686117039) (lf 16040960235) (lf 117659019165736)) (node (lf 88859811120685952352403462) (lf 630851) (lf 1085498367919390896) (lf 13422420040)))) (node (node (node (node (lf 2483200005) (lf 16913129596) (lf 2483200005) (lf 2483200005)) (lf 128104447385737) (lf 14832738501) (lf 68727664902236)) (node (lf 5570207763) (lf 62126769446953) (lf 712729) (lf 3350935)) (node (lf 1286173) (lf 104466222637226) (lf 8265145767599913156766) (lf 17046683655)) (node (lf 106113677861009) (lf 106115691421873) (lf 68726792233005) (lf 102266795671606))) (node (node (node (lf 79791760605864921497911300) (lf 138553498501216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1053937981860438178) (lf 62127843418185) (lf 140203773386943)) (node (lf 14228324501) (lf 132503030833297) (lf 14967070875) (lf 3211615)) (node (lf 8117414157133615939732) (lf 1135011022429847708) (lf 1925351) (lf 131951596797976)) (node (lf 1400995) (lf 5167980613) (lf 110620845065368920025317422) (lf 12482895930))) (node (node (lf 9961593105864873607174) (lf 8707709976289488437388) (lf 6107619411) (lf 3227913)) (node (lf 963857191877664902) (lf 3355738132) (lf 121510733455517) (lf 10201653272)) (node (lf 10671579287) (lf 69823216672815) (lf 132506789404873) (lf 131951865233436)) (node (lf 11275640994) (lf 1646665) (lf 62129789829200) (lf 131954281152576))) (node (node (lf 3288604689) (lf 12819226795) (lf 120960574849172) (lf 3211553)) (node (lf 828750302635278484) (lf 106115288719529) (lf 9298167940976408625308) (lf 13422878792)) (node (lf 35736342700049) (lf 140200551866551) (lf 16040943787) (lf 138549740404776)) (node (lf 127005338443943) (lf 12175328519692063703106) (lf 679987) (lf 123158724870216)))) (node (node (node (node (lf 73735) (lf 123159530176596) (lf 73735) (lf 73735)) (lf 8560081976655523119240) (lf 14832738445) (lf 16980476092)) (node (lf 1677893651) (lf 91882494582086001678942224) (lf 696345) (lf 3211591)) (node (lf 18143888187405) (lf 104466155389082) (lf 53332690051105) (lf 94568200896536)) (node (lf 7084274890716363292816) (lf 106115557105825) (lf 139104127639725) (lf 12214460470))) (node (node (node (lf 110512261243017) (lf 139653412798566) (lf 110512261243017) (lf 110512261243017)) (lf 59926403964965) (lf 101553310987325458780586000) (lf 140203706269886)) (node (lf 30238650343447) (lf 132504104607889) (lf 68725718605909) (lf 3244397)) (node (lf 2214846487) (lf 35738356244527) (lf 7315431461) (lf 94568469331996)) (node (lf 2751766563) (lf 5704818693) (lf 132507192090799) (lf 123157785346106))) (node (node (lf 1695889) (lf 4228259887) (lf 5704933397) (lf 3260687)) (node (lf 18143619751945) (lf 34088551858214) (lf 123709890928797) (lf 11275395112)) (node (lf 14966579351) (lf 96114251522628260181950494) (lf 131957033582792) (lf 100066832859176)) (node (lf 30239724216359) (lf 110514274869385) (lf 132507192107241) (lf 1695811))) (node (node (lf 10805715085) (lf 16040583343) (lf 47834326425623) (lf 3227943)) (node (lf 1269787) (lf 105565532897448) (lf 69825498701855) (lf 14227767303)) (node (lf 88521357631641) (lf 140200551833759) (lf 68727060930667) (lf 105564659515436)) (node (lf 127005875364007) (lf 1794255) (lf 8389615707) (lf 139651399532616)))) (node (node (node (node (lf 1122439) (lf 139652204838996) (lf 1122439) (lf 1122439)) (lf 1400875) (lf 647239) (lf 139104060407996)) (node (lf 1677893637) (lf 106114751783081) (lf 1794139) (lf 3244363)) (node (lf 103914654638235) (lf 103916399599773) (lf 123710025212065) (lf 10201096216)) (node (lf 2885984291) (lf 869299194305118368) (lf 139104127393965) (lf 123157516910646))) (node (node (lf 112711552966797) (lf 95119232770189) (lf 132505178579089) (lf 3227907)) (node (lf 47832447049751) (lf 417827) (lf 68725718556749) (lf 3285391)) (node (lf 6375596059) (lf 35738356211743) (lf 7248314404) (lf 10469531676)) (node (lf 3020234789) (lf 14228750533) (lf 140203773485287) (lf 139650460008506))) (node (node (lf 1695903) (lf 4228243495) (lf 5704818709) (lf 3227925)) (node (lf 84122774184073) (lf 105015777091735) (lf 139103053717709) (lf 12214919222)) (node (lf 35736342749213) (lf 140200686117051) (lf 7449976939) (lf 109962437656616)) (node (lf 56628540137507) (lf 936859236700815496) (lf 132507057856721) (lf 15435874371))) (node (node (lf 14026940553) (lf 35737416622121) (lf 14899929238) (lf 3244331)) (node (lf 10404369013426501148690) (lf 1531963) (lf 123710025195735) (lf 15033171975)) (node (lf 123705863954585) (lf 9371806279240076607646) (lf 8389533805) (lf 13892943916)) (node (lf 26940786663461) (lf 1679437) (lf 8523833403) (lf 14362992726))))))
set_option maxRecDepth 524288 in
private def p2292856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28fe1af831b06220e840808992947b141423d4a3b892a1d7a51cc1bd13d923c631a850511e128de15888d4946b0dd41bb80629467110c2954a31819203ca515c443145528be244852b0852141428486fd00c528b601880869457249431a4a29892a1f0a513c4410a0a14aa512c3771435288e21584250bd128861af83a289df122441044e989de0fcc2744a1f85ca07b450ec063143703141734a198b0e184250bc0b308fd28563718062942702cc278847e942315bc1174a0f839a08941224a0d856a00d410d4a0b85c2086a504c5f30c55281e01e8183026518ee363863b00091a4e3628692940b095416b4a0384aa1742327c6c50c9d236e17788da94030a941ce49ff882e01024fec0a5103d27ee2fc89f9897a1832351c6a307dd27de2b385e893eb070c10349f385760b6a4f8c4cd0961237e17482e704e6237a4f7c1ed05c9183e2f6860e93cf009c4f349ed85760b2a4f5c0b7016a21b24f4c1c311d9279e0e9820493cb02e416c49e382020c324f0c2ab0536018a341c2950d06013a4efc5a30bcd27762bf860a8ca7194c02749db8786150a4ecc1530219275e01f824c93ab07c4172469f8d3e0fba4e9c167070d27460648480939f009c10349cd8b0614ea4e5c28f0715272606482e6938f0ccc17249c581920bcc17344198652061430d84190265038e07182128d5b15542f546a183d20b92322c6ad07de191435049c3816623f24e0c1d30a8d26fe1908227049926f615e8884912305fc44849bb81920ba24dcc1db05ad26de00c801b05b526d60ed82009367076c10149b1899a11ba4d7c0a105a526b61ac8310935710542b583fc935312b408549a7831e0ac417a83a286af013c1ab868d8cae1afc346465d800a02a431d86c70cb926962da85930bc1268e0c9852c934305741c3499f83620b2a4cec3410709266e150806293331b4c4cbc5310011265601b88f293270adc1518062932316641fe498f888e14aa4c6c0c908fd262e1e3847a84d7020413580629313126c3894987819223f24c2c6cb0c79260e2f9860a85a30af416849818b4e21224bfc153095e14424bec5ff060525ee2f6862a92f316f415085e892ef06140c387ca92a70a944a9497586920b624b9c193074925c6112830e92df17b4306496d8a0e018a4b5c96100c625a6080836d06212586111896092ab088c4aa49678b4e173a4b2c5730c39120e1e3848292c71a741f7496186d60c3a4afc5730c292576284863492b70dc41b9806292b312443e549578a0a18d24aac10100c5254e0e6821292a3089418a494f8156246a4a6c18701d9252e24086fc92930db4173464b8c961a8a4a3c229061d23961ad88e4928b1244401494389ea18aa4a0c77312421dda49fc887061d24f614c80629277138c49cc3230c31222e4458062926f0dc4187493583da0dac17149338b1a1842498c0ab01d924be1128312925b138c495c3290c3124a626e81871171249e1118312924b0d9c1b480629247086c0d2821c92430d64173491f86460c4248ec36f05cd246e271846a923314cc1fe4917830e03ca48ac4910ec923362cd88cc92270c9c30c4911881e0efa30fc59b0c3d243e2b985e4921b0aa42cd85ea9217148c296814d032d24261bb82e6920f10442078614920b07c410c49038b7a018a480c5b90c6523fe298855691fb0f1c24048fb8be6163430548f9898223de2fc860c9153086c10e8023115123d61b282e691e7086c454821c91e312243e448ef88260102476c2bb059d23ae1b2863291d307a400448e789221c02472c35d00c5236e0f688da91c707a417148e184d2237e0a5806291bb07a417448db86c20b8a46cc0b101d5235e212842707c5235614f806283a3087410d81a503a1234e1af831091a302c407648cf8a0a11fa466c3270c2d232e33186678d96199a384c70900112326259846a918f15541548216918b231415282a90f9d23163bb82b30f1119f6110867d0ce9230e36d800891830734004467d8d9619f245fc503096122f622083e291771be43fd80629173110429648b78dce002245ac6e3001122ce0c980f29163141431848af856617a2456c153021522ae20783bc9153069400448a7869218aa452c04f07de194c365869c91470eb423648a189ae11aa44fc4e30c3103360a780cc913b0414258489b8ae6185a44cc4db09960ff244bc48f0fd92256260860c912706c410e48918322018a42dc36510b5223e20b8044911b0acc0be83a291170404188488983a61512443c2250011196e027864b0cb522160de82ca910700f4043488183920b2a43fc1ab03f521f60c0819500c5216e17a83690566018c018885a90f70af443cc1c3059521de22685f090eb0af416641a7849e092c0d3823090e7131c26983fc90e3111c294486f837e14ea436c005009e18f436586528c83001431fc6410c7d21ae15e82ca90d30aec1664867899a137c1fe48658906218e05982d890c3014c02a837890bf00141f7863f0d8a1a7a42ec4d50c29216e10d821d034a07ea42cc5f90c151926002864b0c91215e05282cc90ab013c14b86838ca21b1c3414853863e0c2c1254851831605ec031484f864a06341d0484d8b7a18ca425c55103e2086a424c1db0a89211e0f085a90a892116422848b09321fb2422c821091a1fba421c48b09361ca2420c8150916205a41fc28b0709) (ReplayFast.packedGroup 6 0x49452582450ae606c4476845f0a7d222e14d82ab11ca222a27dc35f061d13e627d84f91149292e44c8227024a092a517c5730bcd28ae22b8a28824b0c7c092495388ae1942339c3c10901192e1f7864b0ce51b1e2dc85e28a931524027466d812a03b2328c49509221fba2a4c6510d8e19b2273c31f110e091a22bca4314ca139c22b8549129b125c38b454994ea152424b87188a931524152894d0d9e1b5c05089e8929b12cc36d884f05560a6c192806311ca04041898227113115262a484970d9d1526192818d0a920bec1d248d180aa014c1bf45498966115430286db0a92213e24b88f70e351b6e24b87248a93132c0c68549064a239454e4549888600d4543445788ae15243b9878905761b6c42b87368db70aec3bf860508aa295c2598899109e09ec36d875511ee1dd418d88d103b61e1c55085f30f1a0d7c2df863291a30b6c16b820501660ccc01389528db71dfc36d829f05620bd401b80631166031c53b484f8c0a115452b84b311ee1dd418d884f0be629fc3c6484f89662a822a4c84f05561524468860508aa12cc22b8a57054a2a5414d8a2b129a2ad2515ca4b145d253615d848915622acc42b894d0da6018a4a6c7490a0e1cd43a480c7155e11f2468c39111a22aaa2a4c4b308ae181422a8a57109e0a9454a82ab053625345538489145612242598a9f11ee1d6437187b50f7e018c063850708fa0f041e385490f71253642782a505360aac0878a7d064a034c4a68a8e951b031c283847c929b043c4a64a7d8c0a115452b83330722234454a88e5096623dc53e852f15192346010801f1165213e302845514ae12cc468884f15362adc18c8489154a28ae47b86e314552ae60528874945728ac3da4ab78c0a115452b83a0956b29543d34ab390ae1d4a558c8570e9d2abe1e083c70e9a15260ed85a70a9125364a688990246089c189484f91a2213a556c5a70a892a76533889891a3181422a8a5715262a745558021003e2342555c60508aa2a6c49288e515492aa6166887505761e3a552c4b311ee2a2a54ec0d3021e136c2658325153a1bd436f894d07fa025409588ed0362093c2b58244953b181422a8a93153a2a92553c8f70f1d2a9622b84b3153e23dc3d889250f7e2a8e2f98aa18afe182254fc4b311ee1eea54ec6051526295c54a88e495370fc41fb84ec952b10a4212852a9527295c2218033150e12ac29544e79532290c2738a9492ab009c076495381da048c18844e78c0a115453284e9064a254c273895505362a4a547ca8f00c52a4e302845514de13a425984910e02018c54788f70f6d2a3e0808a8e92ab239c4aa468d8d1a013a32bc6bf0cad2556302845514ca254c27384e9064a295c4aa499588f2151a4a9c4e711ce181422a8a6f0966239454944e78c0a1154274832514ae014402a82ab006600f4043840909ce12b4096800912a60254248879f13d21da24a9c2f5039a248c4a982450aa621fa22bc457132a2a6624884970e5529460d88216932b115c54a8457132a007c019803714a2181422a8a5709d22a5e15683250741265622b8995152b12443c2499588ae2654473860508aa295c15684e9064a220c528895592aa12cc549c8f709221eda4aac4e912aa048c547c92f001125565398955082a139a528c60508aa29bc19988e509de2a3c2a78a50951f12cc546c8f70f1e1d643dc8a85857626e2277c49109dd255653784e914e6139c20b812d12aa092a539c4ad062129be1f883f709cd220e2228882932b0acc2aa82f51329115e25984550c0a11045378457055a29cc5428a9314ae2a3c295803309e22a32549c4550c0a0bec549818d14eb29d424b88690e312a4e15683a3074a14ac0ac8325063212ac1bf84ed04ee2a462ce85e6951f0ab422084b30c0a295c29584f109562a1c546c8f715120e8418c8a8b8c1a17cc3df4a898666282438888e50f7d2a1e0438417007a13b2542c2ad0aaa11042f58a838ae629ee259861094eb0294050871288af29bc22084550c0a1e3436d877f0ee617cc15d8489092e1e0c38b8a570a5612ac283899314b215543aa81c308ae23b2537ca750db61dfc5378a2b14ef12243c14a75888211543028a7314f6122453b8a7495030c6453fc35f074129f644c873a929b008400f86d3129a1b3a53dc60508aa29cc36f8a6f1456291a539c3f107ee29cc53cc10f09d929de24b845500a2016c3678a57145d29d6156844114e2226415d8a6f1456215c3a44a73888210a43a2818d0a5529c62da85950bcd29be28f819510fa24942de863694db0bd41d24a6594ca1e4417b886901421c74052873d012a290c3bb87c50966256426d84cb030e0ff407780b305760b6447b833314d71ea4534c31f14cf089c1874a658f2212cc47b87a914861ddc4ac8869014a028439e871d09b600dc5324125824a0c52532c2bb0f8a0254052873d09960c7c4a683fd0166089c16c8a6386660c3a22cc4590a79115e22b85f094c31f4c52fc4b314a929764918a5b8e0a0022447c88f1459265610d8023132929662f485eb082a159c1fe4a57830a064c2744a558be61832529c15500c529461e3840f09ce12ac23d4a4f806e03ca207c40f08120f7246ac39f074a055446a4a4d86c60d840314a2b8a0a28ac2954a4b8a3a18d2524c4891049291e244879c948b0c6c39c4a43896624ca520c60f0595)) (q (ReplayFast.packedGroup 6 0x190a352c6bf0d49114e36284528cef1b1433b465f8d8a197a34cc6c50d31180e36586028cab1b2c32a46a78d96258a31ec6cb0c79180e364860288a71aa422946598d56114a32ac6a708a5013e32c804e8c8f195402740058c8e0012321c643000925761af895c91ab008446a497f944629624bac01913d50e6621183988833139420c488d85ea22324b6c555141925ae2cb89be928b0b0c4ba41e78036079a0f1c01b03c5079600d81e488a70eac22945b1884616c22d7c4230b5d13f621084fc87730e9c1dc402f802e00ba016c01700590f1600e83c4886f107421b40c38032030a060c019018125061b7863884d710ac1354039803e00e2225c425089511262128448819f008406740d18042034243fc26d10fd07e601181f88b8f10ac2e341fb804607ea420c4ef1081144621485108b8b10ac2e245138852144a287c4290a1d172621585c8910709c4508445d885225fa066c021019909d62148425110508fe092823f04ea1172473c44300c523861b283a288bb1244244830b098223dc3db87b515161414293430b943a1cea13ac27506320c2c1ac83a0861708fc18585f308ba225439c445d8be621a422e860c8caf195c02748cf800a2614331430b84ea08fc540830a91832a1c3cf430b8f4e0aec559423f86161b6c185823f11811a3616082bf03821902273c6290ba20a0431385d1028a0a441a9c68d06a508fe273830b04ea049422a8359047d139e18586db09ce0c2c460c497143a1c6a31ec63d0009139e1858275064a049422a88cf07360bec22a88c109cd233e19288cf11c921de04a812e8617049443b830a910714944014877884a10a42928944861709d4192830b05e20e92185c275064a0e8413a8125143a0c2c441892511c20ccc069878f0f7e1eac3708759057617cc16b82d9151207540a181c311da029c04d80050c7a1b2c3318877018123861928a6c91070c2c1928053007a281c0988095021a12bc248852710ea1eda185c32511ca00f409888530ae600f4185830d836214ea040c08111c109d613a88f0847f0c7c53484e7128200fc11f83fd020a0c32273c4e71106295a467c03d12810e4e280863484eb290c46783930dce1f14473873d0982124424487cb0f922244064836b05da09d452a8a1f0fa5239e37387c5063e060c4b548cf8726239c39e84c1092212243e587c90192295446787d291cf1b9c47384910f960e4c37387c5024a0dac1b6896d00c50e4e3c883930e7a2a1e052886887270e4c4784a778a0a2986220852291070c7c4414a57863e2506057813287270e4c4a0429d855e0a7403149419282290e3d48a1d90ea117447b496d892a14b422187c292b3088c18749418dce239e18f893e91331b9c0d4800891070904187469d8066220a31fc0fd000a18fc334468789e218aa1f7c4430a490e661f785af0d3a1b2c35d4393872612444bb4393866604944ac84890a4e1f24278850514121f4a185c31f02620c2c12243918d0e1afc338412594860e4424b87170966290c09283910eee0e641c9860508aa295c178839f065e29dc3bb82f105aa03244a0484f94aa1e32274c4f108f50e664a684b3072611543028a5705e20e7c18d8a870ee90e4e1ac88f70ee90e4609284b31132239c50e884f14c2181422a84e905360aac1c88a9b072606041cc8aa089db122424b87288813032c17343938c0a11542748a9b14c20a6c1558a1d06320e4453984ed0812122424b852b0e521b3c4b6439187260e4250ec4550c0a13a4530829b14ae0aac1c88a9b05e2236450e4aa5895618d2549c415082e092a530ca610966213c549860508aa2a6c274831914e613b420a84170496088c552887d07412a9e24b8732954b008401182ec95270d641b28aa494c3181422a8a5705e20e8c22a860514ae0bc446c8a9b09d212cc1ac8a4d1526298246cc021003e2362530c8f712a5287e282863893570bcc50f48f1892e1c72473c4b314aa1f4c44c88e70c0a115447884e891cf226439e88e715721ea2473c12506de298244cc12511ce226454389aa9547125c39749ab93561b6c213842909121ffc537c0c908f926ae192818d13560aac1c88aa305e229ba551c325031a26ac1558391073d2a860318a9d8042008c171439187222a7454a8a4c953b008400f849701e61b3a50ac7b1142926ae192818d096626ac1cd82f10db623dc537c497153a1c6a4d5c4b311ee0d644d58a6b892e1c6a4d5c3590f621b8c52684550c0a2a4c4a9489991ce1f1444c8a6b135609a409284b315420abc3e78a6f06de2a8c3e94aa18dce1f1409284b300c60db45374a9f806e03d2547c0370192245a4d5c8e70f8a22644d58a6b94d62a1e25988f6949716d431949ab91ce049425989ab063e29ba4d5c7c50dce132c2598a4b0ae626ac53a87d306de28d43d4803d057a267c1224a758be61822525c7c50966292c537c8f70f51239e092895914ea239c155829b0c0a11545378063149a2a6453fc2f1143529f60e1871494eb239c0928959064a181422a8a6f092213bc54c8651019225dc178839b01e600cc5264a65881210542f34457863e25aa092ca4308ae049424a877a9457159c3194953892a1eb2092c457024a222e24a8794824b28ac4a984570966125409288f70f59049624a82bb024a215c3a041258632125437787e9111612543f48899044e) (ReplayFast.packedGroup 6 0x308e0c28a6c98430d941cf839d17de09aa60fc49d0e3530762dc863102b218ca60dc2a90bc515f62fa857d0c1530662bf8982982f075c0ea886c982b12cc5f24bf7859a2fdc306467385b6151c0598672982715fc3084c11851e2672607c5ed0c1530361a08a4297ff0aec5ff8384981702ac2344c09896a1842603c1c90ee9301625a8c038bee1832600c60d0c16101c25a869e97ff0b5c0ff82ca8a2f145c5044bfd870a0e2c5cf833d17f705cc4524bf9851a05cc1c548a1812a22825fbc09511912fd616982cb013e2aba5f9c6530c8e18f4557809705992fc62bf8b3c97df05241734bd3831205e45268bd297db15ec34f453f838614fa5f5c1c304012fa60d882d297cf0d0c1a288a497cb0eb42374be38aee2f8a567c283159e22945f1c5f50c151a36169868d05992f86219896697bf2abc5844bdd88fe0ba4139815906f5276e2d389da97b702542354bd9965e0e1a5ebc0110cb9158e2b185f097ab0eb429c4bd393c20e725e8c9570f7d2f3e2cf861c979b169c2a14bcb83d222d25e2c5fb17892f261a1828307112c962ba8b24978f169c57c862d0bf62bb25e2c5fd1149285e50b82d8978702cc23e4bc1899a11aa5dfc5fd0c4d2b7e21a8ade977b160c2e84bbb857621e25dcc4cd0c312ede20a8618976b02741694bb383122ec615883a4975f070c29e45c784ee171a5d6c1c905a52eae05282d29753165c1fe48678c2e18642cb8866974f185c2c9861910cf1ec44334ba58ace185a455c8ab08d5241e48383bc9747135430c4ba18f1e17e43d24b9f867e2e760b2838697370b6c16b8643028219940604b9584da2e525ccc1cb059d2e5e4b889be972b06ac117499b856a266a5c9c2bb06820b625c8c3c50d321a7a5c7c19d0a892e36055846a97170ef42334b8585e203245c288b291cf149c296850911cd2e2626385010a4d2e1e227845110bd2e161788193006629341d14b83858a0b1c31e4a91855e10fc5484b81864a0e925bfc5c10c6519ae2c6886e8ac30c0c182856101fa19ac3514043808604ca5bec7ef078e208209ac339026a0e1a5bdc33312ad2de62628b77894617c209ac13506092dd612c839896e716d43184b71855a08fa22dc27f06860e121dbc45b0a7107161db81c50a792dbe0da863c96db0cec5044b6b869218a20b7c16f07152da624e87ea8c8b169431444c58c8a13125b3c4bf0b0a18225b2c0710ba92d8e4db86dc96c31df436c8779114906ce0d981d504012d7e16182d896bb05bc323402b805607141034b5b8e62125c40e4b5982c20e1a5abc207033a08125aac1e704092d4e2c086a696a314cc4df4b4f901e0ff25a6c33b16970a3c1c24b498ff60ff25a3c49b102d2d162cd859f1687202c1fe4b41850e0a3c3bb4b3f86a20d3c3294b3d838614ea0dbc1b70a752bee2ea8afb086a194a59dc2bd06092ce60b68386801b08040068204966f2cac1618792966b107421185d29667058419c8386966309fc19b8384919f1abc27e40c3919e030a597c139027618aa596c4230842189a595c3ab0be12c562ff84f716292bee2ea85d108622bea594c5ff069616ac3144b278ec60ff2592c5810d3d2c8e19d862a96430cec5804b1f839614f2588c32716212c760e982e49637169c3134b198aea14ea58bc5a50aea174258ac34d0c552c4e2e883330b4618ca588c3a5073e0d8c4f04b0f8f8a0ff2586c32b0c392c2e0de82d296130d0c1a28646960f17fc19d8942960b1e641fe4b0392ca14ea580c5ff15f12bfe1d6853c95fb257c29d4afb8b4a1a9a57cc5a70c512bde0ed854695eb070c579c3b10a792bc621685d495df0c9c30f4aed89e613dc45249918efe26443c44aeb813a0b32574c0a1059921de18282cd01ee21da573c83515cb14c44df4ae38e5a14c44c24ae18166251256fc43111492b762b28681800a1a0411048cb812203f446580c08c7f0a141c244a9895218fa56dc2870ba92b660df89cc95af15cc29d42b980a60ae256ac7610eba21b2569c21701d20852568c7dd10021bfc4364acf850615dc452420d83a60b6c05980ed041a03ba566c5f314120e1c1c2860d0276128427e806f0cb61ad2336c2bb14ae0b34059866c95430a9c14c8aa0959707340f482e905ca03141b5806300620a9c1094a1b86b20c64178839b14362782564c2a505ea0e6a563c80309361c9255ecabd10052b163f4849910052b0e4c2848f10fd2b063cf849b0e312afe418848b10512af624587fe95771ccc24e87f6912f2aec44b87209577123424e8728956f2adc395849d0fdd2ade24d8ab589321c82559c36f062d2ac60198445010d2abe15f82c10c812aae080836d06252a6e1b7830e917f041c26388be95170c6414d82ab13c52a262bf876c93c723944f1806294d3184430584b9098617d434f4a5983861cd252bc2bb05b1290e15d82d69447088c112868f00c5287e320858b0d3d2846125859507f9283611288b690b70d9c42d49eb8e0200224dfc70d00112616367800892c71b7c00446f98df2002243fc6fd00111b4e36980088d971c4400446c98dae0022362c6ef00111afe37a83fc8d671bcc00446ab804a0022354c02310fd0f3621383cc8793109c1e443cb884e0f2a347c6f500110f1620f83a907891a2634786888cf71a3c33d466b8d1e19aa330c68f0cc1013e359804e800b1acc00246438d7e))) (q (q (ReplayFast.packedGroup 6 0x318e174815505c931862f9862698bf0dbc31948e991d20ba262ec6330c6205642874c5b94f611aa455c8ab08d93166010802305d1315e17288e9804623a262ac5871305314e1a185ad0c5131462f98af898870ccc62182e4989f1f241458782989b1f1c145878098970e6c13c8c2698930d9c4264c4783d221fa621c1e9137d30f62b385c898730efc1ee4c29806e08721c1c0350439053e0b983830606067c129886c819f053c0674c1f807203ca607c0a5013a1c9a4fcc5f313f1301e3a283fc9807154c1e3854c8d7f1afc0044bcb885610a43184b8583860b0404b82ce943317d42bd860a942f074c10949cf8666285a433c9650dc72f5423346c78a7a19a604a8be4805f19a43db802f139d0bae17a82b1053e29340318119818a0baa017c02f0f52046433487b705ea1b1c371878e8d8f00bc3d486c70f7a0aec16582cd039202943ba87b3064e219a481c583111b072429d46e38f621b8c24c848b0f5a1ed401b80c917091b1e33487b7023200bc3d484bd0d8e0acc15287bb14321dd2363c6690f6e12f43638c130f751b1e08c802f0f5219a43db849b0e361b1c2aa84990f59216e0dd81cb0132287a363c6c7097a1ec437186110c1a15cc2f987bf10b6178c4d3888d12052e1662180f3031e2932363c4bd0aa21b1a4e7c49b0e351b1e308860d0ae617cc36387be8cd31b843d587af0cd21ef453581bb0396273c16680990c8229a42c5857b0d3e2a8625c8c02939f17b44b78aaf139d29ae16982cb0132028c2f682bf12de19044e7c60b0972130c5f6497383921634336cc0f059519a601787a90cd21c6c04e84970f6613544898c0705a519a601787a9023204743ba81c905a6029429d87b30ae6217208ec2f5064e0a944b9411982321c6c04e866882331d640e1866d0f5a12543d9811d0f7a22cc08c411d8cda1eb424a87b3023a12643db411d83860472348c5b511d519b60e1866d0f6e0f3c37087ab09220b4c165853b0a7a026405182bf080a18ee31d8691077122ce25e8a6a8cdb00bc3d481c30f621b8c33684b314d61ef426a87b3014a122447687b50f1e2e1406482f104f6273c4594a6b92de0b2a482c57f0a7519b60e18067012a02943d9804995fe11a2017c02f0f6601243dc80a50dc21eac3d782d3059a070c0dd81cb05761d645e5878f0666122424b87b5138a1c6a024c02f0f66029402486698eb2019e0e182d2809300bc3d98a6b00ce00dc2a9802f0f66029408782cd016230e2017c0670dc21eac61481b1038606ec0e58759005e1ee42a980490e3600dc334878f05760b3404a80990c8219b43db816d0cd21e3c37087af173e0e1c1c5833306820cf413d87bf0c8e085c032829303de083450a87bb029a30f2336cc290376072c0d881c30eb200bc3dc80670aa6012438d80370cd21e3c0e4877515422684336466985e62412024c09d059a30a40e18759005e1ee40b38387071609ec199809d00ce154c0d882bb0f1e07c417682170166009c06d402f985207243ba81c30eb2072c0dd81b100ce0f3c37087ab0f5e311c3db8bcb15421c6c04e8167059a0e2c1608aaf04a218f4334864d009200bc5f9814101b52f2e60f8384954300dc3d886e3066631243c782f31796084c14c8aa111223102624c0370f621b8c37087ab0f5e0aec19f8341067a0b343df809501321904323816b071609ec14987bb0882155410b897911220832623cc2903861d640e581bb0362019c37087ab0f5e05b41c3838b0666095c13d849b0e3600dc24587b518861e3c15d8b9f059a026432086430c8e199414980c10f760b6c622c55503a6085a621c2f30192238c45a4c4185e603140794c3f85e6212a61ec5b90c71052607a814901e130ee17981f1043603d40788149133530e63d886e3057630e43c782f303e2086c04080f49853019c1e786e10f560b2c16982bf0582028c31d869108aa14f429d8bd1880a0ee2033c7ad00ce125424c87b302331edc16582d3012a14f41d68118823b135408dcaff08cd046623484b309aa25bc3de40678f5a1b8c08c85410796019c24c87b7091a12743da871b13a228f45e8838481ff02643204067839606ec37087ab0f5e123424c849d0f6a1edc38d89d1147a1e3c3df8341183d0126024816b00ce046c08e84a501fd307e1c3815f02d60944323864112bf2abc61a425184b209542a2411983861d640e581bb03621eb437087ab0f5e1ee408c827b04a2026404e82c9000a190c31e871b0cf219944af838702be05ac329828304aa1eec52185510f1e07c4179821492bf1ee43ac825703ca257a5e8cc290f7d257e199871b0f5a2f7c3c7833f05b6123406042518dc21eac1668aaf183e0aec3c781f10dc21ebc61c82f306660ba41098387018a00c40af816b142a0944323411983861d644af87bd02320e141c582cd0666059c61c871a8233072c0dd86e10f561ebc04c8641071629a408c857b1806287a4afc4990f6e070c3ac81cb0716059c0b5871b070a0ccc5e887b509121ecc26a8c39059a025423483ad12be14e261cc2bb0f1e2f7e0f882f305c92f4619986e10f561ebc24a87b309aa11ac04a8bd117be0b3261bc1bb03962abc31e8c3581320b32618c1c3186130ce0dd86409863072414b4c2f8b360cb2616c4e50b321872615c5b91161309e0c48c2698530d043c74c2782f2018a612c5930c2d) (ReplayFast.packedGroup 6 0x33363e28ccd19bf2ecc3924cdd863a185a66dc25504052ece213842917650e5e21284290c360e5c2944ccd999a333a66cc427085229ba667c4270852333a66bc359073d335629186db999a135436d4cd3947a1ffa668c57313052af62478abd199a1c92667ca6f157933360c98a94999706b40fc4cc98386080a659c33b070d298e4058cb307ee2d1464a80610ae633243cc8a630fae1bc420d83f707f20fc429d860b0376072c2fc85f70bea323443485390c220c7c2018c0701ff03fc34f4a6399921e642b987d708360fdc1fc83f10a76182c2fc85f70bea323429c861108061a7c00987d70de206ec43486410112298c52b4cc98ae6182c663c3f707f210a41f8842b0bf217cc64689411025330e30585f314210f461e8854695571fa42138429091a2aaa65fc8070a621a3a65ec08905b532d601b88d69967312c3bf49438666250a652c3330c7131b615e8880989715cc446437d93da1e62118c62106f9018603083f9046206bc11746db8db61fea118c231044a1a3a5d9c48f155711ec3ff4a9b88f62af2508cbcb1025278e1fb83f907e2064c0c289d7900612f4603423180c20fe40d78230927b0b0c652491983a631da429c4d11139171618d8bb311ca31b2126cc6318ea018a0d2c4330b9d03a629880af863e001c1128a1110a603a455581a5198202ba0d2c29d0b3a092a057c31f142208940748aab127a2a6c42983f5061a001c2e280af034909160ae8388834b0c7c12281a50ae6092c13d83850f9a1f4c62887ce848b0c7c0d882450386275a0d2c605167a32f2057c359015d03a642983f5061a0c7c00382251422093454584fb04960914549859d0362171405788e5031204cc04a88ed120a1e8a057c225063e28440038a8b048a0694429824b08162a4c0918c4b04f2278c6138087026603a4057424d90a60c7c0038225142232d465980811232073449e824d0202330a48cccb5142224643ad831f196632ee13d8cca9967089465949d7853a32ea48cc919061a048c18f82251422092c12285730362331a48cc91903fa214c18f8225142209ec4eb824d0b3a20cc3d18cbf1369275e13d89190362275c6644ccb86660e1248ccbf10619214e4298918999320cc4da87a2998f184429f8bbb05a611843cd4cc5824a1f1a661c415026133061998970996f284c315430d90a60c3465b8ba9192a20e265bc22514220c7c65b430d861a089418f830f14220dcc49e833309f6214c6608ba9196d33063e88b4b0edd0c3618f822514220c3413d81a9063e214c1128a11049a15cc5d4883d0ba2169c2988834927b001c50782a712790c3612582450ae60c3265fc1c30ed932f63b789050ed932ee3b6877118a21daa4ebc225063e0c3c18a81511422001c429829d13ad32e63b4828f105932de0d4824c928717cc4a14cb383520912508c85314212ea62cf8ba8942300fc48c49d784961674508412390a6048c65989188247089418f88ab13ae119c091831493af089418f83bd082206a44eb4cb5863e25c2659c3bb09c2119a5dbcbb70c2d32961a482d6985b25bc1664ac1899a137c582495187160e1c16982cb051a251e584892f81462aba429c31f020a25421adc35b0625010e56080428243190460040798bd2102c2f14043985a0e0402182ad15de1e9403c885307361b7c11f879b128e00fc0908ca5025d0486090892f12c5251e09980ab05f6283c4b1485380f2010c1568c2d0dbe1e64472803d0262214c082859d0b2a2c1203ccc2d00f2010c57787a5055a0e0436f823f196501e6657878e8087010c6168947026601e429689470f3e30b42488cb388d61e6a658c2bd060e0b2c11b860a994b04146528b04995f025443a40438086251e0a98772881b04140984153812a2eb2021cc2d025e1b7c3cc804311ca0404031894712c5010e61681330086103420983f3025e04340a98529195e1e7a021cc2d008532be248846f0f3532b62c9861a995716d431b4ca989221e6a653c62b04c6189a115c35b04560c3a560c185031a2b02652c30f045a258a616cc2d0f3632942998962985b0e0461681250f49329627084cf1609328e1118244994304141884c2d8c2e30b426885931609294e00f83a5073e09a403e8a52993f162c25d8610993b17cc50c89830c1a162c25a88a4993731644cb4c99838206d432045498a9205d264bc97b137132562ce8595169d324e2668614992307243c644f5875213d2565c0071595139e59684e6959f0a4c5674c3b8aa230ea632c3a718c92f4e1928bd295bf107456f4c178036305a27cc42109f1239e54a88e695db108457644f5884213d263ec2ef18f918ee1d3863a970f0eac5c34acb85e62b2a4f1c31b13c52b5636a8ad491bf316446f4aeb857a2baa4c8c991168b165c5a24c8f8efe0ff2646c7b107f90f3601283cc879700941e54c8b870a0e2c19b81730c8d32260d581f8990f12ac2894c85844e0c52641c00b0cb932062cb861696df0b3416580a316dd2c7e029803101a3034407943b387662c7a63fc81307f92e4619585970c3513d627a84f3172131f66368bb3149931ee0108c79804a12021e4c02507911026526840900c531de1ac82e498eb07b41b582e498e70c8c30e4c71865231be272861a94030c9c5004c6d873a0e7c14f8c2698d70ef42374c6998b20022633ca19180131961d783b310bd)) (q (ReplayFast.packedGroup 6 0x109c3e280270242203c3fd805f01fa20fc3bf832106561ec455c874481fb0ccc2128121101e009c3eb86f108360cec1a183450f620c84191877f0e8a0a2c052838b059a0b4c0b581a10582071c436405f8ff6109c3e2805707ee017c07e87b113c61ffc1be83330fd2204c1a08343068a1e644e283110e4a042c05080270fae1bc420d8ae9135e17bc0d0846300262fcc149816e86fb278c3ff87fb01fa1ec407f8799128202841be4941804e10ac21480ff0f32250440984270f8a0e1416689d70bda18a42e6853881ff009c21387c5070a0a0c14989ed01fe21a2231c463092e124425982750e4a061c4014a118d320f124f1c4890ff5275e21387c5004e1f5c378841b085210ac43482cd05a60e141c387990bda0684160801305260a0c4a086410c8e2cbc409499d82e6251e149838a81fb109c3e2886b057a21d400780a5013603f4199892f867610963f4881281fb1d14090880f084a10a41c2838702ba03f440184dd0a51199e2ff830481fb009c14182930fae1bc420d81650ca6053c333863d0c0203f4292c19f0601109e0908525101d0e5e0c28ac8824328444098427072e04846694763854a08fa1beccd90e4904862388121157a1f12090c1210f32009c2bf87d70de2106c30585ed0bea17dc29c837d0c22100c19e833f159e22945b2838a80af015c3b14865860a0e1409a860d094a2b3a1bec0270afe04843cc87d70de2106c16c8385070e14e4308813705260a0c20188a48243009c66389dc81ff003c3eb86f108360e1c52b8a43011204dc030c19d10d9015e01380570f3201843e2828f16962674652406180c2009c02b879907ee0fe41f882bb02422f8c43482cb110a07040da877f064a0c6460387b101fe130c47b412180c20df43d885f902410df602b8799057601841be833306be219452b881315361ffa1bec37d0621015e01380570f8a0a3c0308cc706fa0fdc1fc842508520fc44a3877f125e32345a5838b0c1a0ccc0ae84b3062214a418f89d6925f015c3e28027085210ac5a58b4d066624ba02bc061198e0df402b89ad0f62048615e837d004e01843eb86f108360fdc1fc83f10c1616142bb8875059623dc04a81b5038212cc07f8c07025e278c0c687251006025c09040ff80c21f5c378841b154203fa02bc9470efe009c03087d70de2106c1fb83f907e20c6419287b1180e0af453185850aee21d402b82ca94c7182c0304947804e202c030468f8b0a130c308437d87ee017c085868f07f20fdc1f88947191a0c7c1be877e8d1f0fe41fb83f1128e3234013806114c61e6415d868f0666295c5a588650f8a1ffc1af8813153717cc3158a9588ea17c2347c3f907ee0fc44a38c8d06fa1a3c3bf437d80c2009c2c3837c8d1f0fe41fb83f1128e1a3a531c3f907ee0fc44a38c8d085210ac4a0881300c2284660c8026928f0fdc02f82ff021924be31c881286fb0184214842b037a260c409894106f9202e2c3860a80c3203c03087c50a4b1094214880b19aa200a122c2f1030a0e6a030c80f048a0fe41fb83f106661fa4409833b191a1494030830e91af043c08546f5925e0b4a292c3f907ee0fc419d8c8d004e0a3c3eb86f108360c8c1908c070efe06f41c582d3110a05ac4a34245901e235c3cc86f5004e0a3c212842917661c9466c87ff09121fec26a82450a49235e5088c11004d202e28a83968fd310a4215863880af2a8404c8c990d3d009e66f8057004e1d8c65a8aaa804f10ac2128a631016179413d8427085211ec3ff848d0fd2235c01389f4872f109c2148a9a80af0e5c02b842514c610ac40585e704f60e2c0ae8a94900f13746394057872e015c563880697870cd459c468f991a25c43474ac7901e0fe41fb83f110062f2c4098ac7191a0c845318616958f1f5c378841b158b0af458a886b10ea0cec2ff8305001e0e141c3808b029d201e40583970efe2b143b181bf100d2b165e1880a8c9f00b43278646900f2b14563854f0aaa333c40387630f320a144da405780ae32fa511c7990deb333c5634057872e1f5c20d8ce519d2145466188131306101c02b86f503960b4c05380a319d51bd625983f707f2109421483f11542301c292818719bd015e66188131306101c2598ccd14c61f5c37a86f107ee017c02b83f907e2338c43a82cd05a6323455781b117da2a84603831f14452fb63eb841b17d9338e25983f707f2109421483f119de1fec05280a119c6301a677ccc31026260c2f984b30a2a33bc25186c7059217c2677c4070fae1bc420d8cef05962abc5f64cef88aa101c3eb86f1083615ec262809919db06ec42f4ceb8af61312674c39719ca298c3eb86f50de2106c1fb805f00ae0fe41f88803096a12ec25e8c0719d217b42fc85f5198e0b2c646879903620c7c5fe827b144533a64058ce917861d8a674c8030fae1bc420d8ce798ce070c16582d30a7a00445574ce5998629544094ce38e4a061c2924ccd884a10a413d838b02ba14a2661ca6310161094214842b0bce32ec31b4ca5902610a42158ca49447288c1234bc38aaa2b1236dc1db05b90e5e531880b084a10ac3e283970ec60acc2f343978f8a298c405842508562f0c40185e71986203c36d839699870ab465fc77f0b1a330a5e1ccbf199a1e6424587ff084e10a415d8bc305b532fe666879903b632fa670c1bd04012196213842910c9) (ReplayFast.packedGroup 6 0x254458481c112be34d24d0c481078211fc27889a1066635b24d0ca09070e05b43a84955824625544d0848b0e921ff437d87db19ab05b40e1895098f305bc3a349a18a8231e419089611ad20ccc1b684810796337c4d080ec98f31cdc36c877d0ef205b44eb8950824725542458c791082048c3c14c798a82335463c82ed1ad61202683c31f19aa06ac63ccc791a0d255614281bd1a7a081c0ae895483f3335424081f9004a341a6b7c28d0c8d14663158519070d341e1b6836b00c6337c6834d6d93820bb26b5c1d30782151a6b4c3210355359e35d85b09acb07341098299054e018a27cc4f91635358e1c3838500de09f42a44d6190fa27aa4b6c2f3126a1c040f488e310fa0ccc1b6878500c620fc4b6882c9abf18f433a81e29abb23744f54d5b80ca1f5a6acc9230df133d60bb8cf48c47188c2a248e981920bcc4744b238bfe2c8a6abc30f05ca09b61368c889aab0e141c3828d0a91048e091887e97f715f45fd8d3c9aa717fc15e85f09a87350c3c24d51850a18fc0de8d3d08b60d141038d4f80d21522598c5ff057a32cc59881350a920cec03783849a8702bc4f541f98646350c0fc4d4d89ca31fa0ecc285137a18fc0de8d3d040205940b981d906ad06ae0d581f887870f0c3a04d4b9a6a34e26a4c7490f06351e0b68d3c9a8b0cac30c4d43864606aa66fc01f19bd332e1738273199506ae17681ab061d35063a38af50e8134fe268812e83f30bb4187826d03f134f6142838a9a770bcc0f880370aa6086c13d89c7070934e61468b089a6f057c0b586469a6b326437a4d339a5e1eda698c7851a5f03a44f54d2d868a2e72378c7110f7e1bc43c64d2b8f66349e69387808deb1bd41654b078e922c1c39d4d0b899a342a28bc33b0a2e32ca694c827160e1ef20a7c14f0ec9000600080a8928702ac0918a0708ae0084011870d10fe250c1764d2781d21be20a7c7f90fb21bdc3d982bd0bfe0cec659886b10ea0c141c281c1029d329e05586f88733329c1cc86268bdf17bc3c54d2581d221fa691c1f706d60bb2690c32b0c2d347e17980c911ba296a68ec4911031346e24a879a9a3312543934d17930e345624c875e9a0b341431a4d1383921e120a7c08b029d34463c583250ea1298e1b282f1153a298a687c9711309343624c87ea9a17137c684c52f07f9341e0c180ec85d707c41754d058a1a018a681c18f02fa018a0d2c5a303493406064892099ff00cc07a4c1b8aa2306a67ec50b0c6133ee07780f5018e00c40314cf98dda1f543f38c330c8d33de19e8283070933d60c18062947f1cd451f875499d333a43c24cf38c2a324c6344cf194461862425c8df109533961798ce499df138c605469d855e060c34e4ceb8bc202142f1464b8c9605d2674c59707f9339662c880f0fad338e62c880f05ca0b9c0fb80c500c52dd60198b74829f05940a74cdf8066018a5bac18301e9157e2af8b7499b31f3429888b699ab0f2c4e84cd3940e115a667ca0718b2115a666c30d1309331e2cf8c6e9987142c31a4cbf898e25fa65ac49710312da624b8b68994b125c40a4c8d86de255a63ec6a114b524be194892e98d3137c1fe4c3b86de0bb2615c45502de0682613c3dd18430eec1fe4c11875a26c25f9c4df17db133463f4bd389321fc25e5c5b507f92ece24b87649753208c298887e96cb30ac1e54127824e02b2588ca370f512b2e0748c68958f1dac29886c8957b14c463d80089573125c40f4aab901e18d4319850d0b7a018a54dc3cb08f5239e39288e6951723ac62c8c2094c730844754a53902e13743a34a4d8c32165c2688b48947f13442cb8b26946f1afc3bb4a35812a3052511c4d107f9286e26f8b0e93c7133421249e18656227a4ebc1c903861d524d5c0e912c5266e07486c88b8b03a43654027804e1712126c027049903a601380e8815f009c0574993804e294a4adc027146d25060138ba890e7009c439430d804e0c32091c02702450bae01382ea8813009c204492f804e31f2492c02717a5241e0138c3a91cb009c61348df804e266a46ac0271621224601389e090fb009c565486d804e2a2a1fec02707f921460138a1a9027009c5264081804e0202407c0271469200e013895a8fff009c49247fb804e23523f4c027147d1f5e01389aa853b009c14e47c5804e237a3d8c02713251e6601388908eff009c43e4457804e115a3a2c02711c9018e01380628e4b009c42846f1804e03a400446bf804e03a445b45ef804e03a44df44638b2e31fa215c12d026612b4086442994e61afa213c0270ea603a43654425920e119a20dc5310df10fe6249881880ff01fc042821a87ef14c44f543f187f613340d0437d88d6206213ac52f1069068640e875109c2133c5a7416f89c6133426f8c0682430c8c30b405f8642187202bc3350709009e21387c50242203c214842b00be015c199802709aa18dc4098341144503f61908616804f03f43d884270f8a0484407802702de187419183210e8a1dfc145838b02ba05b413a416f81fa1ec40138121101e172c1fc83f10b4203fe190861881fb015c1998427125e1f1202bc05f0242203c21387c501fa1d14271838702ba015c392817104e9015e07f8799084e1f141c3815d00be048440780fd0e8a138c02b82f30156015c1f880f508d200dc1de40fd8242203c1c3815d02da200c26a827480bf)))) (q (q (q (ReplayFast.packedGroup 6 0xb160ed8c97132a1b6a006c34103b626e464b86db10920b1416381430b5a03043318665001a18f205ec2d705b202f460b49ab93561dca55fc53d14370ec43bd41238682048a479c34106761e3a091c1db13721b6c4248547058e25ec00c84230b5a0ea427b80c10cc619945c1800d8cae0a34006407580ea23cc0914a11839214f2479c8e9157d22ae007819d0cb9048e03a88ab024514461698511059522ae4188abf130e224e24c87f68a2314f429d82bf05820044288484585a60ecc22ec2bf05821972091c0750fa621140918abe83b30afc1608bd682470b543b888310e1e204441b81d90f1a1f94064847f08ba048c3a9816d07160e1c1eb828d04fe0ccc32383390f7e0c5c17682231911048e0558122908b01d440f80750ffb1244418454b89221f1a1fbc2e901be22aa03ac54b07ee152c37f87dd100201d417988f3105e17cc50887fd0e96286c42280370c1616342bf8785105a29ac2aa82a91125286e17980c91ab91ff638082f311d202ac422803702921ff44ee882c942323a442048f38a9620ac3e5870100ea0bcc50888e911e62112508c2f3102e210432880c9006e03cc0ae877d138923ce47980c50ffa20b459089030f6e1e144d0c0fd12db0c842cf85970c3213341fe48f3806e0bcc078809513d621d44b687b68a97152c4d08b750a96268403a82f3091621044228827015600dc2f980f1029200843fe88c993ba20922a5c54b00ea23a4641454b80ea152c1798c9a8ffb00dc479454b80ea0bcc2a588c9134231640a783cf05e6122c3fe86fb0e9205b41c3833305ca1f5c0e980650a8e284458448f38aaa237c47949a191d201d2464c07511d22b922a5c3cb13a2211228bc8dd0d5513be4bd82ca81c311141f1407580ea1f2c070882b0a9620bc27788170ed21bfc3ee880101a606b43a58b3101561edc28b88c88a9701d42a587cb0ed21bfc3ee880101a606b43a589e1119335443c2454b80ea0384415881709df19444c384ee8853133450d42df8c3a299c4b884df085101d603a80e119b101d603a80e1158d053e245882280eb053c03a80e105be02ac245854b0e910b7e420814f80ea038423880c9029e02ac24086ab0a62152c3a6414f81c2124440c89871a1901d603a895100ea038468b876a80eb01d40a7816d16720e2c696845b06760a343d786e10f560f5c323414f80ea23244d0814f05bd2b964a78840934301d4070814f019211fc27889a1130e12643d686ed0fce1f5456249a1906a2db43dc414f929e053a464c73b0e7e1b443a18ac4829f01d4248814e80eb038403a848b0a9705b41c383331192152c3fe86fb0fb606b22a5c0c905da152c24049438ff21bdc3ec81ac91931c0c3ef8805035901d6245807483f31e1c057c0af14b501d607080750e9a1d240fc84910ea21d1c20dc8c914a907e60fc89871a8107e622a852f18f211aa03ac0e100ea07e43fe86fb0fb61244413881513062954696845b096612d42038bfb128507e60fc8ae509222954259846b083507e606487030fbe201441a8d0713062954696845b0f0e12d42038bfa80eb2ea41918969019207e42408d23004a018c0c180ed00ea04b422e847e81c303843e587690dfe1f7440080d313421edc5eec1ad166126863b486ff0fba20042a080d3035a1d2c6a88d428a2f0c7c3808a550966334a0d6c1ad07af34d4173c2c1186906b622d8d37070e34e41c540e185ce320c07081ac85cf268407083d7012a0b9c24588750f690b9e0648bdd05cd0f5e4d08d6b08aa145c4d08d6b08aa150409183d6934335ac4d080ab01c215046608b750192332c1744cc1934202546b580ab01c206b424587670e9221fc0b68b0b0f060c846608386934303846948d6b19aa26844a84b758916209c4fc8748934334a46778d2908aa034c087848b108a209c3ed8b750be614644d083330f062a7422b4cd581c234a44a880e11a5235ac24587fd0df61f6c49d8cd50e9135ae0708841035b032424080c90d5606b41744d4b89162052186c30d0df134a606480f101de01ec3e240e181c21d6c694809500cd35262718b0c9a53038424887c70a82048c641c48b0f912c1e15f8511880a18ea070c49101c2144404a814f015621d44aac02f0e75144607084910a22145a091c0c90245145e0a782df0192255216fcd2914aa145c16f49558a82048a288c0e10922144406483d7829e253c1eb495189161d9a288c0e1092215040a7894f02460f5e583816d19660b7e24587b4824712041e5847f08d611b425583d70a22053407640e18922048c3b282df01c202ac39a86c902da06b4176877d86660e1a16fc49102461d942a0848b0ece03242408025079611ac23f846d077612ac0048533164d048e24885410246025407082df0efa116c6968951059a0b4c39f86d10e860afc16081c10c7a2fe4329477d8a820b7c04a82d3037a29640b68387066635a4166877d07161de436c82c11a950b7e069810f01561f6437c80af13421e02091c4910246032416f8955190633be4a8895e990700842458d49064224fa4aac0d3021e25542458841104e1f6c52a89a10966250e3c1831f1285268614281bd110a081c16982bf0582005c64149558646247c18781051082211467784e3077618742b583fc8247048c4aa89511342257e245874892a305b41c3838b051a27e440687e30e16) (ReplayFast.packedGroup 6 0x6b424b8751101a1c2c28a8d510bdd245624b891516aa1f84404876d0e0e06b42f98a990a2a34fa48acb5506761eec24b8b5510121f843b68707035a2a6428a874f10121c1c6a8891496ab2d545a586d50eba1d842f98a5516ce12dc1c28387165e2b3a5aacb5506761d642f9860b0b0e1d5444a899a96ab125c147834506860d0419d85f3153214544c18b2d0aee16142c3838b112a29546a784b7040a006c2d685490ba601942d38b550cea1a9c37587930e7e1de422b87aa9b0f12543fa4d3f9a7e18aa4cdc99b0e69353e00b8d4e9907320c3ac4d858a961eea6c1c4bf0b1618226c0c59b01f935fe2b485349afb1d2447d831f0f0535ee15d8ae88cb30e141c38293050619626bcc67703c535de2648b269aeb13645e74d738b3e2c126b8cb5d0e7135be26483fc961b13745864b5d89ba24e25abc13b0a9105860b08b5c96ab2d5c5aa49c39386209a667c31f199d35b62e683849ad70c0c6aec1a303c9350e1d385389a8304dc0304d3f88b60e1c09d8d549a73118416943838aaa237c1c181ed04290e0e2aa88df0706018a69ac4d90c2934b601b88bd01e203241e64d23818e11fa68bc3cd1179341e01880f4977b0a2c5de4cd58912209a45ec555117933361d48542998312dc3064a998c420e0454c4c9b8d42230a549c9150e9d243e0748984882f168c48741a79526105c5328271034d2a6603a8a989923318c46f821299071b6c39a4c7f84be151261bc59f161d284e34983b892c7165c113824690b734bc3a5440d89a21032408c7170c0a33323fec5fd09e618aa091c49b15321c9a03ac96302461f4c03a87a710621ff441e82bb1426204425e87530a360e1c19a87bf063e22043c6481194260aec41888110fca1c3c24c87f7177622043b8878d006e30dc19a87bf063e1d4c61689ed0c222864550885a986f30dc63f4a1397761dc441884990fee00dc64183350f7e0ccc15d888114261e32641cb3918ff0e1c3a9815d015633bc07645c58b8a1e32030c00f14ae02240304bff811e17c2509c9710d951ff603a81230f4e1f4c4188a130ffa207c5ff8753186e0cd43df84990fee27b443481b1012a2f0423683bb18fe14646484c37967220c25ffc1230ffa29464a7881e8ffb048c3fe4061870a0e1c521806f04aa0182509c1230fa620c403a89630ee21e9c40887e50e1e253c3a9816d17fe0cfc19e896b87160f5c6b74963824620c40d0c491103d048e0d08123105e1f2c03a89630f3d11d62f983411156295c23a8a0892c70aec2f9834114ae28245098a95104122ae15d85f0910f130452a46bf870e01bc12c8b2f0a9119660af8b7483d707340f582168247068403a879f0f9619644a781228cb31d2c15d834113da295c6068385070e0b34044819d04aa057c03780a315a10b162cc82c4894f02c4077412383421f2c03a879f024619643db84a7006e29442a9855510562c844164659834201d43cf82bb102e196442b874a8cb3068403a879f1a5e1e14256c1c913d9129e0d08651102d0c36052854883430c340d080750f2219642458ce70576129c19983490f5212643e186e708da11ac1dd88ab0d7e13ac2568887062d22ae4408776894f339c22a846d075a1f442f986e50f8214f40e581bb094d19660d08c8300ea06843c88ce700ea06843c8830d129e1154091846d08d60eb426684df161e19641a487a9115614645088776915706c429e465988e21b943e0853d0362072c0dd81c90eee14643d485ff094f0aec2f88a570c56024c25386490cb114662cb8321044e25ac12382a700810686186807512c630dc64d83410a32034c22a88ab015611ac5a881a0986f1e9466a89f90e7114662f9851892c7258c186845501a6326c4a788ab85761b4439f82cb181a2e4c43480891155258e186807512c6253c39c816d16720d141a188f306421dcc3cb87930dba0e2c1448b7492c701d4186894f0e722ce419988f312c60c3c1168ac10c312dd63298647186e1bd2186c07509221e6c3e3830d19822072186c4910f8e2dd464d84910f8e1fe43ec86f70e8e0c3456287b2861b124424c87eb16ea0c340914cef8166295a186c0370f8e0c343c0834114a2155441f881a861b18141864ca3814e2e62210c423084218b2528c341181a0e144f681d304f62942331c3230cc530d614c8ca2858b164c1fe412382461f2c3b48075186a1e7a006c341058a003265bccb714ad048e03a81230eb62eec3c84ce7812a21a266ac0ab0835334e3f185f3165532261878c89062926664cc874c9997122c3c14a1385b2284c5044c978916209a091c0750246325c3ab876f198317cc1a08518992f30d464b4ca989321fd264bc6dd0f261e5c3d285f319cd048e0918075129e325c3ab873519370d0459c4c9780ea048c4a78c350dba1e4c3cb81ad0e71187e195861e991305440854c69818e11f261ac34117fd2fee2c98b489537150454d49158f12152e074870889d3164c4c841238246152a22cc4590be1048e48a8b7501a61244420847109d2048a5ebc5ff196e2512274c34117ae13c42748d0c97af25ec16c80b311fa3432091c123103113a61e38483016613a25d4c45f0a79270e1e389c309d30b64274897a96eb01d46544b3192e2258a572c9ab0f1d2b1e2668c68932b0a340b5838885bb006400d82dc8db7266c3aa4663820a34fa2d6c0710a91)) (q (ReplayFast.packedGroup 6 0xc450580f2886f0d0c1a281ad086e0e2a364c2f3006e27144ea8d168d6b166c40346a58b362c3233dcb310e7119c604a8bc08cdf1b1c168464b86421c6a2b0c90f0e3514d64a0861c88f3101c2b0424d83e2241c018824c886f353c103401d803a006c2a3441d858624f44be862904c2159440885af0cf61b0a186c58b0a7108ee24b800282771eac2ff8b36809b15c40d785348097160c11d40038b961b2454c85150c96000c210813b009601341418b29179216ac0ba87ab0c5217443378b17166904ee54c85cb0d9204ec28a864b08420b741c28387052621dc2a4413b8b961b2454c8515061a192c00186dd0f2e1e3c2ff8d928007172c6a0813b06462a6426e89ab0d92192c3b0851505ba108423c841d05260a0c52b8c0d03a61b6c21b80e90006050c05f862d10fe168c2d385cd0a72296c1d88c030d8910de0e98a57086e050c05f862d0f06168c2d385cd0f0e300c50d8538886f295c21082dd000510762e586c91532145432589ab02760e2443b841d009616ac0ba85d10ba619c420086a5092a10da20ec5cb0d922a6428a864b1a8226ac16e832309ba259420e447985ba2b2a09dc9ab1532172c364864b0ec2303452b851502760a4c14181d30e6a1b443a18003028602fc31687490b46169c2e6874d0a72300c1d88740827726ac54c85cb1a821b24325883f1aa21cfc3a18515071221dc58b8b530a2a04ec3a686d1083a15cc4cc4003809e196c32b86790d6a199423c81e5000612240604b53809616ac0ba86290ba219bc59ac5fd16a52b2e14583890c3a15cc2e885ab083b21dc20e85d49357172c364830d0c961ce441f89aa9333187426c84c90a5e301a43bc137165e17b416c4811858617fc6b5893c8ec3172c3648b4a827b04fc09e897b05b1192e2e586c90842029418685cb0d9221a43c986dd0cb111e62d3847915f10c362e586c91532145459a8999070a0a0c1c3815d107e20443b08d41061a192c56584dd0656313c69d89530bfe0af443b4c4f88421c0c6cb87b8959710843688d970e75192e21087750db2365a09dc4210b4e2be42e985d1199a18b42fd85fd080201c409d864a9333172c59a86c9107e20443b082f3061a2664565838505e60e043c381f105d20324627430d8b961b2421085a715f20c34316801b0c45354619183210e6d1d866a88b35153214542e586c9070a2d2c14187610daa1d646cbcb570bfe18aa6a8c5cb1aa12cd62e58b3513b7029443a802e90232a6428a85cb0d9220444ed871b0bfe1c8c3668d93965218ac5abc387070a01bc5ab49db8b961b244ed48118b96350459a86c91021363e48787169963243c3894c918bf232c2598c31f166116b662c8c90883b10742d6451987ea1462126cc59049935960038d64947f105451f4a33832228ca663c32b198d1036191840c92c70c844b14d0185e23402091c51502450fc622a83f0992b166c64a441388260ef2408c713107e20426a8cb350d9235426c6c3a70a79354654c8205084214541c28387051e0a4c141875d0a922cbc09d85ed0bf617f43168d990596328c2e681bb0c8214e41da869e966b350436489db1aa20bcc087845508420e141c3827b05160a4c141815d02be029446c82d3059a06c42f68af90c5217346c6832112c2363c59a870306da07c40318d918062084a6c7cd430cb1363636c877916e935462108385040a0a3c3ae865893b70e141c382930506057c6c746c99a822a6428a833306760d041a183451b221b243c787970dba1ce426e832316621dcc1458d928d931b244ed833b0e360bcc1998d8c93b71b246c88d410666276c59ac6cd138a365a4edc333068a0d0c54c85151aa20bcc4e28a9d13aa2cd413d8d9b1b3e061c43e8457006200f4043887f0886296c4ed86c49b3f0e04627c489189d2cd628a8d5105e62a7459a838b1ab615226cdc4890e91354638983231aa2343c38b4d518e460a2c1c585ad0f5f160c2ea46c99b220cec6a08a990a2a1b243d786e10e761d6426e8d510eea0cac19d8d9b0eb1367626e84d909921cdc5338c069b37259459e46c9953235041998d91040a0d141a185151b361cd426e83231b3a0a2c3aa89710d91367639a83230ec2364a6cdc28f166a0e2c6a789f49b33026c6cac2c10599364e30e8573071616b42ea4d919b2236241a086dd0f261e5c1a2834316e936466c883331b2627146cb8d891b29365e24486fa9b2b0ccc6c882f313aa029416685ed165a0afc0fe834306822c2433b81e309122ab44114d93814a0b342f68b2d040a36246c94205802e006c36a828f0409364e05282d3068a0d0c0e1875d16e936466c483450686363e36687230e3e2dd26c6c9c909121ed26c4c293135305ac1c543ef806e0c844b083110f3231040858063135212bc1f74d41892e24566c48839122a363440687e30e16363c3d28b9397260e1c4348d4113d9363e385880d1b1a0c3441a87311a76361a186ca990a2a169c314862d070a0e1c2f6813b05260a0c18682cc88f318b45e685ed0bfa0b6423c84fc9b1b1cc419983410f4a362e4e28cd49b13125c60c88090e0e2b3460c872f122a29241998341138a1e8a566c5f30c522a6428a8489070a09645664d6d892a1fca5efc71f17be1f7a5b3c48909f92d362f986291ada182a3ebc2f3153a1f5a48ac91510721dbc5a687bd15322d56385880d0fc6) (ReplayFast.packedGroup 6 0x2eaa05eca87001902ee0378629165e09640ba400d8076012c10f823b04ce1e8c00687390cf624a4445400d910e0a343d2400584ce145427480050d5e08ec3d1873909ba187c31f8772800b099c2748605084208ec28a863f132a0a3416e800d000a18a431685ed0bf617f416c82d7038a050c0eb8657009e1ac435c84fd017a0f9c2c88d42800b145400283ed0c55001616e8995084208ec2f685fb05b20b5c0e281d703aa16bc36186c10cb6057c05d8389000a07fc6c643ed85ba2654210823b08b60e1c0af8657009e194c35886c10b5e0fac1f684fd038a12da274c4e90d7e19ea13ac275169d1afe28a86ae801b00341d48af68d5f0b74210845b070e21dc6aa467b88421b7456687a489d3108444387e30e161e940068835092a1fd424489c2896f2e0c05e421f8476099c38c872f096e087c38984dd0c3e12b438b421f843e12de39886cd0e462b32025c4b7009600ec133867b0d5e1b2424a823b0db613a435f46db870a0e1c0378d99084214540e4827d05a60b2c04a80a70bda0afc4bd8b2f16ae2b5437682f31a7634b2364c23b014a2eac1668385070e366424a81cb039217b40b5815f09d218a412c8cf88d5f21ec0e18bab15ea1aba35fc7410d4a1dea357c63f047613a442287ac89d311041c2838704f6057445c852b099213c431685a309d2179a33dc03b047612dc21086af0d7e099c11d874f0eda0bcc33d8037122e032452446bf84761db43838421014a0e141c3867b05a60b340b5815f1a7607242f68a0b10651abe38387e110f606b431f8a930f7512de025823b0076099c28a86cd0e461cbc10f871309ba187c38b84378392358c1c382cb0bda2cba10fc4b704cd07662aa85e88097076401d82670a2a012c2108385043e1b2438587bd0bfe1afc314421f90f6087c3de404b83b2012c01d82670a2a10dc3648751070a09ec3b782f3030e1c3448a86af06d60db40318447006228b401e878b03a2155468d46c9847617cc47d83918c520e141c3825900de2cbc0bac297072205d221bc63f043e0e662f78750843f10dc52a41d98096099c4ed8915092a221c3fa870d101a1f8c38581ad0ede1b242aa86da80971cc439186cd159a00ee133851507020ccc19d834103b200ec39387b30f360e64529874706460c3c650821f0f2e1e040e4804b103632b450d880680971e04626804a8f2f25a44b089711176329c503439980760ccc1a0879b0e4e1f6437b87f906860d1413383ef10360e6436489430ec90fbe6c48b74807707641a08267007623cc6b8828d84761e8c05284950f2a11043c986dd0f2e06b41698757039215544868772807708ec0ec833b04ce0a3401d87bb005e1cec26e861f12521dd465f87ac8077099c19981d9051a1f9c1f7803b0d9222544a9403b84760ccc3a787e10e0e20240c384dd06460c3c549821f03920b2c1698d99057e0254053864102662c2401d828904710fbe11d8333014a0fbc36482d3112b070c4eb83210b36299c6ba8d770c350fbe08787e10e0e20240d682d30eda07241798789153a0fba3f3c3330fce08ec133867b12a607246a88d9d1129254e5d482d2912b3544656861b0b3626446508736908b070c5d7853b076215cc40387408fcf0ccc1a18345014a125416987e70faa1bb437781c316ea356c3af467b892a2af2146c23b03b20cec19982670e361cbc1468713096f303c11d872f092a1c8422087230e3e1b340d682d30e2a07242aa890d0e2d0a361918807194216641fe84dd195907660ec82678c420e0403a8a990e4d0766133884506820ccc14686f70fb21e6c40e85f30c1615fc40d86c90eca070c4a18baf05a60764165428d86820ccc14688f30f4a23ec3b988870cf50a3648a833b0666225414687bd0d922d543b7428d86760a34017873b14aa10dc24487590f6a0bcc547428d910e0ccc36485f30a2a182c2c5857b165a295425b828d133610de0e18d39175d0a363bc8343068a2d8436c875513ae0a3421b4895922a145419988fb101a1f8c38581c90d921dbc1428436908b1c9c398833b0e3623ec38b88871961099e1a08c4f0666099c1ccc7270ff21bdc3ec87eb07321d944e2848d10290e660e181ad108a0b2a133cd6b06762f244a982671b0e0ccc11d83450be628644c18a551b0612dc6cc84890be62cb428a889507322f7c3ae88cf874e2eba1cccb2d0d4e233c1cc48958a82007444a87ed138a03240d5489595e60ecc0e181bb143e1d744e287da84cf0ccc48a826716aa1abe6c5876e84cf08ec28a83450be628644c18a55112a2cb46c18573096e2c5c35386af04ce2d9c1cc42678be62cb458b86a70d5e00745f38065091215041e585f30a2a0d141998d7d09fa271454680c90c4e156c17685a30046178c13380629ad72d4c68dc8fb0fea32fe1d88a10989f346c3ca4bc9892a1c825a9c8fb103925d616b82d903c2077c4ba4b37958e186259acc2108cd2cc6145876c962f1cfc18f8778921732fc4854acb857e18f22b5c56b06292af63f5823b0fe5279616189e4943716645a4455f83922ed2250c98314aa101c250855e94172be462988548cab13f432a86ae93572fd4346cc99012e1a324ccc1d31559259623d8abd07952506056846a921f162c5f3490785060582408cbff0cb91d860bf8c4083e707cc1714743851a26a236dc2f306da0dac46f879900c6))) (q (q (ReplayFast.packedGroup 6 0xa4c14188050fbe1c0c68f87a1173e2dd2252c333198511e62ca859d19860ff209ac455092e122424a800510461fc45138836822720143ef80918bf20cd416182d9060a04d41c3860b0c1a0244252811308f12ba640c8add892e1cb256ac49d0fe1298653084ff1842164c42e4acd891e208a55ec82b00ea22ea559cc1910650d6e18f835b02612a9641b80750be6135441a4a9d870a0804103813904be353a549ca93146a2062549caa1143220143ef8703098218442c58a8f87ae1a7a51ac1c305960b4c5d78a3512dd2a3605787b894ef1b245fa490796120e1c48383848b67153c2d985e28b0f06f42c34a37812e36521f6cd9907d9161e2c3866c92f7070c3e8897b12e628da4ecc0370aa608622bec2bd15d215962fc82bd11ee2864305840716f11146308860d0bea2a840e581bb143e026461642678afa099c11d869e889f12bc4ec430d874a0e740c78744807300e440980f3018a1ec41d1419d8be20ecc228844f170e319418640c185b60b5c0a080c081170974007897d060a18a42b2819f01161a02044c25d001e0d244a2893d12fa18a4044819d15b9293667b868f13520cfc4a949a997c62a8434788a5159e26a250dc6b10595282e16e8312940f02e452b44b789aa12dc2354a0583a6290a25bc4b7140926564ca8776940b135442e846707761aba25bc4d507f60fcc04a84b710ba18642d0832113c228142808b8913e202b40bf8108940b21d43df44b790ba12dc2c983fd1782135442e859b0882148c28081530f19276e16582d3057a02743d483230e79271e1a48bd6938717fc5b5499b8b72317a4cac597186d26460d881c9118a08724bdc86b0f5124e651b873c8e4710e41f246798bea15ec3044561888a17a2277c33b03cd128602f834d8ae61b8a0f3c5f3141218a41c289830b9a1282027c7230e3e006c38a81ad0e2a013c1c082fd0e461c7c0e9845b0cf2079c4e3871883ff1c5c2b0871283cf006c1c28b5703fe13ba027c7150036013c39681e7069a1c6a027c3810e2a1c8c38f854112722fe433c8333070a07fc02782ca92730e0417e87230e3e074c33c82e50e3119e600d85c786822e4a1a6c38105fa1c540e981db0e320b9438f8723003606b438983330c7e363a0f3c7230e3e2b145ee404f8e3a0afc2f68723003618a413081e70cf22f64027413f869a0c1409f862a872724e42e3839292d3138c639495395420e141c3815f159d0d6e18f88e504460d6a4a1c16d071524e6280863092530af42fc849110d621d44fd81cb037620421a5cab304da30ea116c22d061d09761a5830304ba18a248bc5cd136924560f48d648d0f111c343852a921f17cc3a18aa1121e182a486c48f0ecd239e24787c891b30a1459848bb89361cb2432c5f910c908d62fc8303026a0e143058253046a21521a3c347115b050c52b48958322340c03a4887867e2d6206ac38701aa295a43bc48f104d21ce247882490e3123c3c1484d891e1d22422c505147a2dcc4398a7716c90f9e24b880d07ce125c40e8781168e32343d985f9109a32343d9884511ed2136405881a87cf125c24d8817101a125c3c083e710362dec41f43e7892e1e6c15d83e70f660cd416c80d5070d21162598a7716d12036247881487cf125c282895711620ccc1b88373117601441f389d30e8d1ad619086b490130c8407e8619099a2d12403c32b198e293430b46a18d421be236dc5550882135c36d47f9813a21a23f3c2dd08fd1e5e5ea846c8e4b1a7c2fb8c008deb072408d46db92f2239a364c1cb18651b0e5a289910b261e22360c0631006213235fc5b90aa2237c03f85e88d5b111435646b980c6203c2e186328d6b0dbc27444e592721854272859307fa33f428584b10b7a18d408183788d630aec15e878e8d5f15a41fe467b82960de21dbc3b70c21195e3dc870508ae1e1a316c4b312dd188e1b782e482ab055423f43e78e4a21c426583e7179516be2cc8c068b1f16641fe45498f6e0cd43cf44fd866a1e92272c59909ca1852274c6330c322a945db86170ace0ff225bc5991a6910de3a884db105d10865cb878a87db08ec42f43e78e4a136c43843918c6a0b7625788ac84cf12fc133428d8ade2e52133c58f0c2109562c58610849b15fc29c423b8bee330210fc5331185075e29983fc817b122424a87ec801b003401dc0a7038e0b4a006c641155e06e41654005800a00343a3826703ae137410f87810076187c40d403b800a087c3c08727001a1d1c05e876503ae099c26e87d90dee1fe401d851517261e6c1c282f305062d5c315897b0bfe0b343d98095199d087e002800d0dee1fe401d82670a2a10da0ebc005103a17cc05e800d0076099c28a81d7169a0e420ebc00516a502f605e8005001a1d1c37b87f90076099c28a8d3f070a17fc14782850f66206c35a8780817b0014133800d0dee1fe401d8515103a17cc69f400d800a1c9c01d800d0fb21bdc3fc80bd03ae2e4c3cd41d78eca0bcc3fc86f70fb2196440d810f070a0e1c0ae816b02be236442a825504b218a431685ed0bfe188c166802f1032025412640bd8fb21bdc3fc81c9070a0e1c37a827d1a6d02ee40a804b891a1faa006c943000b02f4006803b00960014133851503ae08ec16e8421070a0e1c03780bb10ee17b4502854883af02f4006803b04ce145416e8421070e21dc6b141758392) (ReplayFast.packedGroup 6 0xfbc41980ff0ed60bbc3d08869012a1cb404e874d031a135c41a87f9025e03dc382880b19222d843dc810112b60e823fcc31b064a2d943dc477f83a22b7440c83ef106603fc3b582ef0f421cb40a7882b09aa21a404e892a87df053c4158ae907de06343a6877f0f421fe4396477f829e20ac57483ef031a1d340e887050efe0e54177876b0e5a027457582d30f7206f44b0878695d32b7440c872d029e20ac25984d509ae20d43a6809d18590fbe0a7882b0e5a22e456a41d18e5a32d40e883ef151f20d4352ca350ed50fbe3b580ff10661cb40a7882b09aa12743f8848f168e208a07fc5cb07de03fc41a43ef900a1f7c381858717c61e1c56687b9015e1d34550868f151d074639688050fbe1c0c1f7883503a224142bf81cb0376182c2fb85f5146e14e4308840310bd074641983ef106a2ba40a7882b0e5a07442f986a483a307443dc83ef106a1cb440287df0e062de42c68787015e1d345bdc09d0af6162c51b82cd05a60afc0e5885f097312e46164b7987de182c41a46a58d4a20da0e8c3ef106a2ba40e88833159b1cb415e85f9059a027422a814f100a1f7c305860d17c616145bc41d183a21f341f7883515d2053c41584ef106e1cb4352c845159913be3ef84ee87df0d2c57443db90ea21ac19d85ff107e022a1ecc34507dd0d2e0a7882b09aa1cb407f834b0f722d7430c874d064202745d6878686971cb40a7882b15d621ac3a686a5069503fe419814f10561354481878707b203fc3dc43d98f0e1cb457589e10e9907460a7882b0e0a074415283d90f720c641d2839d032a1d121ecc72d029e20ac0e882a507b22bac3a643d9831a2e020e8cae90e5a053c415878716f6025404e874d031a135c574872d029e20ac382848f093a11a4296852710461fc41ec83db0a0e256c0e84b7b96f60b325a3ca6108cd032e396848f1046053c41580cb0a0e2d1a5bdc5ed05760af43d087b906b22dec1d1839f05660c74419880b10692dee15e87b905761e840a7882b0e0a31d43bf4ab3956620da5b5c14f10560c9c5ac8d751ade1862513c037019228c446d8d0293cf0d9431a40898bfe0222075c2f1073609ec44880c501d6279c17144a5864e21444b08d02829f053c68e427f8bfe022a0a7cb6b106a1294271874d16f61f3413f883309361cb44a18a27029d2dee5b58835094a133426f83fd04fe20cc4818b590f0d2dae13f8833094a12cc6094a2b86be28ac30b4b59864e3202598c8330afe2cc2495c92b0e992cc63b581c30cd91296252849106f92af60c282f5153d2a5e5ea89b095270bcc38280311661297601b82f504392906364869e894b129468e496b874a0e7c1558744917717e44ee44a5894a32bc3dc44a5917612943c3809512d626ae43487a092d7296c04a85150e0a2c2c3b582f303d2188c03a835911c6031406e895b0745246e1ac830e894b02bc3a68095094a128441a44a5897a30b213fc4a50ed6070c13f886b0f7109fe13f8bd28d3b0c6c1fc818911ca1d145ac43f9873e25ac1d2427f917609fc3e683f90e0a1a743c3891b106a24ec68e49918e8a018c48fc101123d25ae15b874492371294335876a8d3b061434e8745152d0fe613f87cd0e9a0fe418e8319106a1e1c2c6891a8c1f183c442491b897a12943b581c314810fe61fc896b04fe1f3438287b106ba0a8c1cf8d0311750fe63a6827f0f9a1c144c8883707f20c3445d43f992360fe4396491b894a1dac13f891b0f990fe64fc88350c322edc30b859307fa13341fc499184fe1f341af839d12d712943b5827f0f9a126c396891b85e22eec3d048ef85ea0c32391c4cd0d85195e3ff8d048a370ca461144a5894a1e8413f87cd0576172c24c849b0fe21cb416580370aaa0bd44c844a5894a22ea272c44500aa15542f48c3d0d591296252855517a5129613f87cd05de0acc52e803717a5091618d835904890c1e15e830684ff0e0428a8abd04fe20da23cc8551356191a1a5c1c90f0d09fe23c87a10936122c248872d104620640648d1f08fe09fc04a80ab10ea0b741a587b884ff122c41184790f42126c3968d1f0ed612943c380c9100a1f7c38184e50e9a250c0b68b3904fe0ccc4b583390f7235a4275ca9310691396245882308f21e84248881909361cb468f876b094a1e1c24c87f10fbe1c0c48d869d106a24a432b44a58922206414281bd1a7a22144a182d30a3625bc3a68095123620d223cc4790702145455e447985aa0e0441b8491103211e4252874d09c613940a744a588f2124440c85cb02da2ce419983350f7220243c38d3d0ed6126c24584990e5a208c3f886330aaa00dc31a85b50a160ff4610872288f3124440c8b9f057620d45b5874d12862ce444088350e9a122c411833d06660aec16a878708f2129435484eb15261dac0e68a5a8d53025416644eb8f0e12643f888350e9a126c396827b0b961454402870315261dac42a8555006e019410b86a9049223bc1f28469087213aa5b5c1130f7212b40fc4b67892a1fc2453c5ff114d2d962fc880b0f0d24fe382893e96c317e42f987b906be20da068c05300fa03425acc2a307392d561d2839f06c6256a5a9c91514b528f625b83cb0fe228f4246882287270e4c1fe4b4d892e00125a3c48f08fe208a55ec62115792d160b689ca9663203c63e4b2d85e607a4579cd9119c9289e3e6828f0ed6)) (q (ReplayFast.packedGroup 6 0x44e0128007004203fe4f5848b1295032e2408ac28047008c3738c7b0dbe001c62c82f11585008e63d80071586008c36f802101960e0417f805b00b203fc1bd82ec81ff014406586df10f6339436b40cb8dbe016c02c8051004a008450a8481000e2b0c010802318761c4400382ed06b222dc174801f0dd61bcc00a807505e6022c36b81ad0da6061c49840af83622bfa045c007169a1be201cc19d029e20ac07f87cd0072032c0c98705015e1e8446a87870116044c3b5408b815e1e840ce808b103203fc3e681e7019502be67380ae833b02bc04a80ff0f9a074406540af8116206401c80ff0f9a032c0a7882b015e13743a680a5033a074617889aa833b03fc3e68039029e20ac065819301ea03bc4c9831d0f720af40458819015e137442b874c815f053c41580ff0f9a00e406581930e0a02bc3dc831d026a186c3b5811d8ae62cf2057c14f105603fc3e6803901960af46368787023a21e43b5408b829e20ac01c84d508d6053c41580ff0f9a00e426a8b6b0f0e025430c831d03920b443dc4039829e20ac06580ff0f9a064c382808b106606744d188b9088e0744057809510d21e841788038815f0674057837c83a3022c41980cb029e20ac07f87cd032606744d18447106a1c140fe82f505660e8c1998b6110261d143ff87a10f72107441b419d81fe1f340a7882b011620cc41a80cb032612cc0ce876b05ea0acc1d18b610c1906760a7882b019603fc3e68193011620cc259883512de295447b8885106e1ee43c382ad1501022e41a808b07b206743d082bb059607440e1876a83f317cc5fb41d1819603fc3e682f50afe07e20cec83501160f642e5814f1056032c07f87cd03260bc44708ab28117022c259883501fe1f340a7882b11ee29543dc895d106d022e41a814f1056032c07f87cd03261f7c38183ef106e17cc0ce87b9057a07441a587a10692022a1a5c053019603fc3e68705102629fa0e8c835029e20ac07f87cd0196064c212419d829e20ac07f87cd0196064c1f78837106a0d741a580ff0f9a0c6449f40af906a053c41580cb01fe1f340c98705143a1ee40e8883307261e1c42880af03390e4e0a7882b01fe1f340658193024a0e4c1ec842587de315441b43ef8a12149a1ecc0ff0f9a1c144ad88910ed6161c3c34393829e20ac06580ff0f9a064c382823f0f0e161c3b582f50726288441b4393829e20ac06580ff0f9a064c382823f069731543c341f9829e20ac06580ff0f9a064c3058b610745074607f8125029e20ac0e880ca83cf1c1424a84890fe2289c41141d18f9a064c45c8b66833b1e84543874c826b0bd418e830d073e0ac43a24113829e20ac07f87cd0196064c4de88850f720aec18e87a105e2335a07fc0ff106a04d435281e70fe203fc41a81d10f7217e415e80cb100a1c0c08987a10c16347c2bd882310d606ec0ce41e78196053c41580ff106a07443dc85f903ce00dc08987a111d20f3445e89dd1065079e09a80ff151d04d60f3878701fe20d40e887b90196034c002883702261e840fc876b026a2cc20fcc14f1056032c1798a930ec22d4a0e8c0ff106a07444b981f886631634307413581fe20d451a813485f32a741c541d18e9a07443d080ff106a20143ef870305bb2864550886913da028c04c84510376130c42f41d1870203fc0e8833101960e4c3a680ff09d507460e8878703cf03fc4b9883483a303fc41a80cb029e20ac3ef870505ba24fc19981d109a6079c4018191087a14b216ec0cb029e20ac0e882dd10660be41a583d907de109426381910a590f66065814f10560e04382833302b20a741ec81910a5a131c1fe8a71106e2a94343434b85f207440a7882b05ba20cc07f88350fbe1c14223834b084b053c415870507de22fc257892700c50fbe1fe822714150be60e880cb029e20ac16e883301fe20d41c082f907de149c25984c70c1a0ff46558aa487df032c0a7882b0e0a25643cc42f9829e20ac06582f907b303fc41a87df0e0a0d2e199880303cf079c41b42f98322263a0e8c0cb01a6053c4158705103200140e8883685bb03fc41a874d0196053c41588050fbe1c143818a4d0f421a3c4b089530f320ccc1888a6707fa0b74263852681ff0be407f834b0f0e0c840a78ba310550e4e3b5887d14b50d2e17c80ff100a1f7c381893b0e9a0d2c41b8393106620fc1a183d8872703fc49d874d029e20ac26a80cb100a1f7c38181ad0ed6119c212803714c2345a1a5c2f9029e20ac3108a3c85f3206406580d3000a20dc07f814f1056032c38281d1892a12243f8882312ae1414519880281ff1ee463680ff106e053c415878703a20be42cb859f07250be60a7882b0f0e217440c8875014a2c343a641d181fe20dc3c3814f1056166c42e81359032032c0a7882b0e0a04d42448799104616f445840ff867617fc15e87df0e06022e43a808b10d5032e56e881901960d2c41a40cb95ba206439680ff09de123c411814f10560fbc41981d105f20bf43828845093a032c3f888df08821554272890a89df25cc3c38a8d07de20cc07f87cd03a20bf456e88190e5a053c415870509de20dc36d8ad487df2b7440c814f10561cb41f7809d11421d321f7c2cd0bda277207fc3ef10661dfc41a8add1032074407f876b05de1e843968869013a1d343fc8787159a2a323fccadd1032053c415877f03a2) (q (ReplayFast.packedGroup 6 0x3f412d878483df20b46c487b7057a21d443581ef001e026420c8333066e18cc56885a3171d10661bc800f1b120e141c3828302221494568437986720ac60af838684b7240c416423984b608e2090c573105a048404a81ef05621e142cf8a9719d10ac61458b13107d07be1c0883100ea2c8439587b7013a24ec3a54121905a0e0437f880110ea1edc16688690bda0afc3cf8121106201d42d38c530e5615142e881e3052619dc48341218d6a317c3c285a305161742036c06d0f9604843b481ef1082205c54c8831092e1cac16682bb057a1e7c3db836f138907be40b882f014a1d2c0f78d2105610bae07681d101c10ac63c28817014a1d2c30b832318da1eda0f7c817014a1d2c0f78c4b0f0907be41785970656167c6784121905e205c03380a50e9621ec3db81c315ae0482072c13701da038631986310bc633ac0ac85b904d216ec1bc406d902e125c417872b00da1da417a80e1105a039435f81ef0f3e0bac1b180c505c624244cc883083df039435f817d026a1edc14f82b101c20e040f786571081039640b851b0e960394460437b806203ca0f7c82d106214c40f740e581ca205a070c81701c21e7c17a82b3054607543db82bd0a361d2c052876285470d1c1ce83610dad075618e86ea828716fc1d140e585ea210437e865081c30acc28d874b150e205a036c82f00da20b40e1872b0702205c32883cf091221040ea832912ee0d1c3cf842f05460e841998a8501960dec07087b7137a050c3c2809515de106451140e1826e0d742ab80e501c10a8e15682b705461e144de86ef0f6d10be395838112ee1a741d287b7055a31b43c2434785e20a1e1cf83a5056e16fa0eac72b1082205c0e1874b014a050a0d9cad719b9050e47682cf0f3e0af468087b680db070c417806d10621cac40b814310d61eda0a1c381063a298c3cf88ed012a02943a589770832198c51583fc80db1cac40b882f02861edc3dc80a7014a026c3a588411a021e7c0368d308287205c41782bd137a050c16787850f3e0294178874b0d72183a0a1c9bd165217fc37f87dd127a270c1a488a703aa16941a389e9057a029c052809b0d0212a4184406d8dfe1f7440082870f42081c0d9863d0c9a01b460b8b3f005a295c0a1862b0bf617f442f8589085e1752036c28700da1eba3dcc8ed0f3e0bc41ac84a50f0a2c743d0c28719c114c62d389c283df1f2c29881d303ce07bc3cf86d7127a290c3db8333063a2b2448187848a631f2c17a88170f421e7c3d885310ca11ec615d899e8f430bd417480c910811e6617983ee8f0f0e2c0de8a9c8eff0bcc0f385308ed7031403145a980ca3392030c28b071620fc09c80a5150e05ac43a83570b5231fa010c02100c115263cf854915091d8e1938d13059d120602c84808c9f2eec3b6414183b60aec16d8a85028226d4664825700d6193a186c6f3061a05f42e44761856228b23a6c22501d232223a2c49b0e5d1cb63c4871192e20022386cba310591c1626f84cd1685001e0038b708e07001c5aa4701800e24ba09ac00702691bf60038a2681d7001c07544a5800e1292379c00712d51a76003869c87f3001c1fc46ef800e2642375c00711dd195e003865686b7001c1ad46e7800e225236fc00719e90c36003830c8db7001c3b146c1800e1b02297c0070a5d13be00384ee8707001c1c14425800e1092175c00705d51b5e0038d028da7001c67d43cd800e0f32367c0071555009e00380268d7f001c4ad4409800e102235cc00712491a9600388e48d0f001c46f460f800e23522e4c0071121171e003886c8b87001c428423f800e08fa2dfc0071025020600380808b77001c40745b9800e200a2d9c0070ffd156e00387e8853b001c14e426b800e09aa2acc0070f61115e00384568aaf001c3a24063800e018a2a9c4c10c21030e00c80c280871e4439c80430f45154650c8a3712de183430882cb002a17dc0dd8a1e8013001c00445418b7a0d9c31b44e58a821392026c541009900e62d980388a9f266c01c454d9a1200e2298c9d9007114be35f803889df1ae401c44eb987e00e225bc98b007112be2a08d7e83d707ac01c44838a8235a223ec5411aad11466858038884b265c01c41ab8a8206aa175c2eb00711076671803887df275401c43d9983600e21e6c84b007109b62a0826c8797120c01c43c7930e00e21c9cc0300710e46480803886fb307401c437b96fa00e21aec8fd007107de0fb803883df07bc01c41f583ea00e21a5c3c700710bb62dd803885a3170c01c41fb8b7e00e20f8c5310071079e0f8803883a3154401c419d8aa600e20a7c5410ab504de2a78038822715040fd40ff8a9a00e2076c5b90071032e2978038816315041e6409f8a821722045c5410ab1016e2a0855680b315041e5405188221054233402586be18ca011c3a1073e0a9417d4021826e0e1a00fc35f0722234a00ac09f1731001e0128007004203fc01280070042032c028870d0046007c37586f3002a001c01082bb059a0254076818705ba1b4a028c02300b601640288025003e001c01081130df2122424884970dfa1c04367847d09e2141438888a7142a022c373819301da2d740584113804a008408986ef091a252a089c113096e1354011800718f61bf40ce814f116a229c2398944833b13541a6414f8c3a008c37586f3002a001c18e85c7116d) (ReplayFast.packedGroup 6 0x56c11a486782b626a2432c15b12a5217e0ad890e90bb056c432485b82b6217a42bc15b12e919660ad865882c3056c0b0485582b62d5a428c15b16e9212e0ad8854908b056c5e241ad82b606b21a9c15b06a521060ad8ac4906f056c69b468382b61a0a41ac15b191520ce0ad8c9c9063056c633482f82b63192416c15b14d520ae0ad8ace9047056c5e3482182b6300240cc15b17f9205e0ad8b869027056c57d480f82b62c22405c15b114913160ad84c48d4f056c35346a382b61a8a32dc15b0cb5194e0ad86528d3f056c34f464782b6191a402c15b143d0d5e0ad83569007303c38980a10e8d200621d852c868f0b2c16982bd0f66029439d42b980ba0ae2151c2a3068d1ae635c87ff873e0e941b185c88ff3141423d441f8302018a0adc41f02b51fc6221819500cd1fbe28285228fd30d2c1ee47df88820f723eec44109fe0d2c0658c268f9b064c07747cb89a6119a3dcc4c707f91ede21d84d30a451ebe22385b28f3f149c04185228f0b1364395476989b2186a3b1c4410bd51d862828a6e8e971354235472b89920ff22a6c4d909921532381c5050c611bfe26a86188dfb018c2ac82ed0bd11bae0c9852c800f0e04003425d8bfe097209fc5ff027d1b6e1c086da8dcf006c6af452f80a614ba071c2f501c50a8e17882a28d8f052c5f745fd85ea17f235ac18f0ec11a9617787028a570154373451589aa294a0ccc5150331112628a84488a1f145428740678a56019a294c52900cd149e29380668a47148c033452d8a5a019a0c8c19100cd06560ca806682f705ec033417f82fe019a0c0c18100cd13fe27f80668997132c03344c98992019a263c4c700cd064e0c98066887b10f40334447888e019a290c52100cd110e221806688831104033451f8a3e019a28ec51d00cd141e28380668a13142403345038a06019a280c50100cd14162828066887710ec03344d389a6019a26dc4db00cd136626c806689af135c0334187830e019a0c5c18b00cd137626e806689ab1354033418d831a019a2adc55b18921a92359c1c315f9108e18e82b30dd5056e0f886b2818f040428680c702b5107e20f84230a851ab6626881a88c735246638462884f109c3c6469d976e18642cb8bec8cc72fc441e45ef8a6600221e9c5ef0f790c3624d871c80eb0c64186406d8a7a26cc1e98af680cf01b404a807500ce1da2316c10f015910660e18bb480db01d43b4841900da070c29e83ad08d218b416545ab838629aa260cbdb10e9106620c874b102e1ad43db8a1d00d9106640b80a500da0a9e2608c2c85330a9c14c806281c71b5c0f680e311b50e5e2bf866283df2b5c35640f79892195a03ac0750f6e03dc3a5806d10021f7437f82bd0bf2182c166858b0af6028c04c886b154233b203ac5ab00ea1f2c152831913d6073411284fb048e20c4668806c81ef16ac08781ef00da03dc395810f10021f742be40f78b5601d43e58325021e25dc1cb885b0f6e32bc15e806d0bf20ccc2d5832511ee12cc09780f7060901d636386b50d3a1cac0368075105a1b1c2d588010fba1bfc3a58a4d1ac21e7a010c2bb13da0b3401082d880eb1a74395807505e61bf43cf42dd93da06ec0078a1905ba197430884bf07d901d61c0869d0e5601d42d582a90d8e106436787ef0dfa1e7c1b789c9091a208237ec06d0d8e20043ee86ff05ba1ad43a546ef80623392363c06d0f6e20043ee86c7021e159650e85648d9f155461446c78f6e0af43db806d0e962a842fc860d0c16101c40087dd14321a7c3a587dd0dfe0b3416580990d91106620c85aa8d3b1a74087806d10021f7435a857d0f6d1ad669785aa8aa315fc24b8905039606ec29c8a370aa2100c31d469d80da1d2c37f87dd10021a0604e82cd0bda2dec30546638a7214ec308868f14d2004c2608a128bfb063c68345c7831e16ca2d5c78512e601b21adc2630b6108f62e385c9047a04041ad426d84da188a2a4c0c5183d14962d185d085470a8c0be85588953186430b8569158d11465ac8b36888b16d467943ef81da18c21c4c283067a0e221a7c1d101fd04861a08386823b2b1c59a406d823a20bc254806c823b0474417806d0f960484563832710cd0abe1f7899905c9096e1a785ab1406290a090cb590f950476036882f024204720f7cd330e9504763b481ef105a32e412d878516960ccc43c82bd0f6e0c845338ac7023a017a12dc1bd107e34f444287a105a6081c12f8139057e0b04034800b15a107be0f7859b0b26275c29241ef8ed207bc228861483df1bfc3ee880104b60abc0d681ee855f096c418861519262b1c2da854918ba1b3c15785e7088a01644e88ab68a93096c07e854884b70e043c2825b106218542fe8617158e0cb42da8c5f14721e7a12dc1bd0702188403a89bd0e561edc5da89690e950486036882f0242096c21246518d8e2eb22fec4e30de9096e12d84a98f0a07242548525958e046a254c53313d503862da855501c1096e2cd82a904b6017c5638963083307344f5425b84b61d2c154859b07021edc20c861519262b1c26f8a710b6a178c2aa87ef00b2112462e84a9093a1caa254c63313a22182217c37916ea0cdc128838488330e0403a8aeb0e55096e2cd8d4883df35243a5412180da20bc212882d03fa048412d874b03de057c1bc838b0f6e0a2c07e878484b7138c30a41ef83de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe368873f09162eec39a80030ea208dc408873c846f0bd40c9823705760b3404a84ad0e6e0a9418c839b0bfa155a11bc2bb0da21cfc39d834910d621d442c897d046e09fa001cbbb0e6a034c24580030e9e24041c0819308460bd4159885d074a0c9c636873692030aec368848b0e7a0d04480873b04ba24aa480c005095a202439b400397761cd4069848b00061d1c28a89010e7a0d0441f873709421cf41a086d10e7633dc495c855114d24060c98527026a13c4453873a80072eec39a80d309161134001873d032604d46a9873a91c311042f0423d8e9e1e2411e87ba91b725ec39e48a185660e6a432c29f0dad21763ac871b0f521eec39d82b30a3520be18c8a390e6d204e0c983a290230d04010480785de1a944ba81810d7e0e72402c2ef056625d41ce43b1875a0ec440f84d718151f7e50b82da8d430bbc0f38c768d3b1a7430b452f8a5e1a8430a452f8b26166c297878d0c320c8c63687be8d43138c40f849109b9154e22085528ccf11042964553830e14b2297c4d11a990876302821c85cf182c2f685f50bee0b3429c86110aa60264201882f0c75087641e87e50e1e25cc3c6821d105a0b762c5857b15420b9c452421d907a1f94387866d03760b743fb8397043a20ea16ec60b0bda17d42fb82cd0a720264417421d83861dc441e82330fca1c3c10e86810e6508763c682a90aaa1f9438780d3006e0b743d382f3043a06c441642dd95421f94387886913da028c04c81bb1432201416e44098b7e27bc204452b89361cca277c15d0715115e2aa844107c9107651880c90a561f121f3c6a71acd004e009801105a500366cc800c87b7207c180c4d50c290a465dd879a84a713dc2798aed0b02204a014c2910052081a072c7b3060203941ed881f04a621ec3b2425384a61c9c1f38333066a1e643cd43e7870a21ac13d81b107ce1e6c0f382f315e50f9e37b87d90041094e072881b0dee1f64599886b146e094c19b83038d9205844a3864684a728dc43586f70fb20e141c382830d9205820cfc2bd06060e141c3886b10ea28dc129819f02c2003c32043db90361ecc15e86f70fb20f6a175c87504fe21aa072c0e505d6207c1bec49b00090bae072837d0f360bac091437d8dee1f6421742eb883a1d9417589bd0f010bae07680e50702262c4808cfd1a95039637b87d901ca115c40f80ed085e1e6c17586310a0203b41be839109de0ccc223863f11b61e0448085e685d70e043b2841d0e4e0bac4a5890107cd10760f382f30a5e107222bc0e5103a17e42e5833b0c52115c47d878081cb0e0430280e5125e207a072c0ed0c62141428088151256039402544078aaa1f7a180c7b310f60c0420387b3057a1d94166886b18da003c0dd87810cce2da43a387b3057a1bdc3ec865d011e17c42fc88071039199e3d98c6d0f020aa43508727000a199c40f46a18f6631b43c082a90b96034c49f890112b9199e37b87d910d606c4470879b085f0cd40104301880e1ecc1bc82bd10ea1a841c2838700de04441808667103d0c0643a8099181e21ac00782bd0dee1f64010879b085e094c18046a190ea0264607886b001e0de415e833b066a0cdc40f879b085e01943a18ce50ec910be0d886f70fb2194c5b7863d0eca06e43c082a911c1101e40d87b3080e207443581c90f0210bc6c488a0885f1ecc43581c90f02101c40e86f70fb210bc45044078f661bdc40d82bd0fb2216447b840710ba0cd43cd833310ca17e45f182cd10d61a844a98b7709891a8600787b3057a1bdc3ec87270d421d940da88108d430bcc350495b89e2256a4c8c18b00c5263e28083ee93170394686492f8a9a24ba4c3c1810a0e019a20fc4410a0a1fc42a0841f00cd25de1348b7e90af019442b49758b7e0654352496b81f203ec42d486786722e72432c37910ce0cdc432495d82461d8a47ec3330b6626e422380ed0bcd052e0a588fc8fdf048c3f7495b885a148a4acc29d0bcd255e0c0819500c5254e0698122929703b41f78cfd1a96140249fc81b09361bdc3ec893f0992132c40e86810e8d24be40e8005125e24ac49fc48f16d2126c40a8441126313fc291492f8c2a2072495c59917f5249e1a080d487c711041f149258932064a487c31b121706341d04909832a241e2238066920316742ca8b4891fb09bc03148ef8bb218c23b1c5550ec52396282863491c32cb437c48df806a085a46dc29d0d0e1e0431f876491ab2f8c6048ade9143201c3a346f386321bcc1ce81950aad11e636482c10be2023c166445784661bdc3ec8005130611e451b88a106820cec53b87470f361ecc407806508ad11e62f98385070e01bc12c8b2f08f11526029854880670324178819301e600cc2df89c88fd314b437ec43b17150efe220813706961bf43f4852d081e0efa37ec19503021bf23eec34b08f604dc3ee48d38c2a148c2c984ff0239230626b846a917f12ec45ec3b90d261a7a45cc50516e522d62cb8d729163134c2638b048e4b14041fe415b82b61c92452c15b148116ae0ad85aa8043056c01042dd82b60b722b2c15b0ac915460ad85508d03056c340439782b60e5a217c15b085d1e1e0ad878680c3056c030414182b60502450c15b16f511e60ad8478912b056c483489182b62a72048c15b01210be60ad82f887db056c1f6426782b6099a436c15b164915f60ad857c846b) (ReplayFast.packedGroup 6 0xbcc069877705aa1b6405887c50f1a001422a8855015e15543c48aad0b4e14440d881bb042609ec1c583850ba601c41a18d79101d02be10c80af07c121560f488c28f8b1d54179832d06de326a1c1c755091a066a196c755065a1e0415a894c865b1d543e28717065a0e0c3c5483f891a1dea1c1c19b091a1dec3ba85f905e60af401b82cd0c1602542bf81490f1221ac0d88382865b1d543e287170336122c1964337866e2142196c7170dfe253c19647c58f8a126c41f48458a021b0a41fc4d509821dd23e2c78b09361dd43bc8aeb0af91cb624e87168e47137c647470d891a1e0a377c6190e46185a0d5c36f03551b1622085228d2b122424a87170f0600cc3bd45bb97e21d5228bc1db13e513e62668466883b03244e8805908fe27244dd841d04e6056466f440192ae0e8a144c55505110f8e15486ce841719ac41e412b832200c404380f5041604ac29642b58912066a144c03707c509f6245819b833627440cd82f30192145a12ec2370336032417989bb03da079c07987c500c6293c0ac805914dd03ce018819101e508de4e2819b846e2094623887f05e6066c2dd8623036221ac3da4237846e240c3c14237846e079c0cd82f30dde318c20042378b9608dc0cd82f300b600dc5128400846f066c1798ce500a600c4200878310fe066c672803105e6248c15a820f920620920cdc19b0e92038c3e4882901a600143ed86fb038e1ed46928783039225cc29d88270ae625a20e3c2bd067617fc420862b04ba21520cdc0e30f9210944148237018a21fc08887b50fb61bec43e878303360e2c1c3828904fa0d14428419b833605741078095059a0b4c2f682c1038e314c480420f85e603d427c803100c50446659820f022221d227cc2f318e908de179887f11c60ccc1c3815d01e603bc018809510ea08dc3da4401922a21fa11bc93506da018a107c5ff06762cea0a9c20f0fee1bbc0a987f3046e06c436281cd139a1dea11bc23703d21b1211bc15305e6016c10c420f82a61fcc36280e30f8623a43f685a70faa1bb459087ad10fa1dec41f828b06860d142e9838b0ba210040388579108a13e20a9c6ed01c61f0c06981530d8a16ec3fb820f080a08dc3fa45bb965a0ad46724405839200145d6853d08aa0044202420f81c61f0c3ea86ed12e61dec154887d165a1eb410787f6880b07245d68881142214ec0468b06846f1f54376877b1b021eb4107c2bd06760baa0a9c2370412083c36281b101c61f0c37680d3033607343bd81530b761fdc0028bad0a7614f422a8011080a18ec16082ca8b770bcc4dd87ed19ca122c0c880f482a7054c3bd423785e616ec11b870d0d0e03140bf80f2846f0bcc07187c30e5a08dc06f86c503d21a543bd82a9039a2b4a2ddc2f30b761cb601882b50e1b248c362423785e61c3411b80c502fe03ba11bc70d01c61f0c17980d30d0e018c0f6821503621b140e68ce50ef61fdc00288fb0a7a1fd41d682368e1b0bcc2ddc5bb0d0e018c0f68215036221ac63a87ac8b77038c3e182f3018a16ec34a877b0d8a07a40e682148d2b1bb40e48bad18da2844165853b0f5a004c15f808d080a247431d897d0fed16ee13d82a912861dec3a08c6d12e60e143d687f50666247a1dcc513095606a642e85be81c700240d480e282330d8c08c42e18326204c48385be8417223c2964143832603d2071c0e305c20bcc07983b901c60bcc018820b02850b861dc81ed05c10ee607186a505e60ee435f838f02310b8606282e1134e018a071c86501c516a6255850e87730bcc10980e30062050a133c31d0e19045e133881b077220e408b83010ae62234250454b89aa1872250c78904ce206c1dc8839022e13542a584a10f75152e133881b077220e408b8875012a2f043618300822f0ee441c82671036152c0e48c6d0f76045c3a78ad712d1045e2a584ad0f46220416082bf175a072413387e10e0e2ce408b80a3013a0ccc324872f0d2a2714508853b104a12345e8454b877220e43c4854b16720ccc2d487bb06421cb22d4c54b1672250c12b894b0f461f843838aeb10820de443d872f1076212c2d4876c8a97099c40d83b910721d3c2718d450f110ee63f087070b760ee44b985ed0bf21e2416587bb0a961d3c25e869385ba18421dcc7070fc216ec24c82671062183434984bb077211e429e43b980260ee246cc4d7171918fe0c8817f00c516ee3f0870712e61e2411c874f0aca361211cc82d039606ec4a941178fc21c1c3b688d90c7e34f40de8b0b07ae045c11c883684cf1f8438385bb10722574006c00d04cd25762dd8d411076252c3d184970e5e124424488250a0a26320dcc86b10ce06e4320895d106916ee4be84910b7525f622a8b4c8b7720ec2dd8505149116ee4be883b0702292447286310f3e16ec293497d92fa20ec24b872f070213742448495104a1fcc28288e512f625d43d185b91296265e119832c92fb20ec30c897d091220942828ba50c61262e22180628cf718c431a85bb8b7616e413b867a92fb13642648b4292f714144ba85bb11c925d60c8844300cd2576144827d0c8d252e3c482bb0fc21c1c21787bb129620e416581bb0396152c3a7895385ba0b9a4a5c7070fc210bc3dd878906420084199872c927f137430c492f83a624ae05989f29203190441b485d888e14b2001c003091e1c4a11bc4d508d1)) (q (ReplayFast.packedGroup 6 0x31fa0f1c25f03c513062da850f16e510c60bd899086a30d44271843106460ca426087a88863227c1a8c7c70652226c115c88d00d104d64818068818f169c1e2869b0d32031c4b385d100e610c432d83511045031e2bc858909ea2efc34f40a190ca04d2034c0690ee60aec1158781092a1dec43482cb13ae08ac3c080c70eee025405280a10e6e2af438b41638a0a23943f885b2816f058c1a880b689ef255c293852d0a12262a239c5cb118a15542f1422b818e1ddc115878b125a1cdc34080690ee60aec4348095013a1c5c16581b113ae0bd401b814901e21afc05987de84571a04115878d00d21dcc15d847310d2025416589d709ee15fc1268c150c2113de06387770f1223142aa8a5d0e2e126c247855b0f0511ce03487b10ee508ae239878b00d21dcc15d80c70eee1de436c86810b76133427184df191e1cdc434809d012a1c5c16589d701120bd42fe80370eea0524031831d045511ce034877305761de436c82a18be6260c2bd858b0596295423c80e196ee1a7a063c0690ee603843c580c70f1a0d042f98cb714ae28242398782818f03843c580690ee61de436c86950c72184c19f833d018e1e242bf86330b4623542e740c78d1e1dd427b85910ef618e4248849b0e2e122c3c18695021e01a43b987790db221a44f6800f0362275c0dd8555006e197416381d3042e0a8434386df018d18e6070878b0b221dec27b86970f02135c31c8783091e1c5c60583ad049a154c3c446398d2a16443bd850508f618e41e0834b0b46150a34bc695091223943c143b78afe0eda34ac3330c2701a434a87728ab7110428288b90f6e156c29144f78e6e1b64070878b0ef208e20a3c9750b7104f65438d5081c30384347877500d21dcc09e8697150e1cda09ec49101c303843c040b7816e04f427b814681c31a3c3ba80690ee61de436c893b0e6e0384196c6591b1233dc19f885081c301a43b980e10f1a0d0434a40e18f12184c649832d0d020e04034877313da03844eb46138dde15cc30986e28d2f0c8c49f46818d021dea34ac7790db20082347c0690ee61de436c842e8a1f18cc0ac850e8d1b1b0c30d46818b76126425984d50f16164442745bb88d601a467387728b2312543c0848d0f06127438b8499079e141423d80590a0a1c0c16881fb0c7e149c269855b898e323a274c08910d5139e2fa85f70d3d080e005800f04050b1e1638cbc868717442ad85ce85d71104033408f873e023c1ce4071832600cc1cf83a506ca0d8c2df808512ea321c296406980e201a424b84910d29023e0c0855880e301c4047878d00d20ccc1ac8775057a1de436c82ea811f01a43c0808f0f160d0c07187010e2e126c26a89408687139c3c4808f0f1601a44eb83430e2e0a8c18e886b0ee90d0e3c084e7011e1e2c1a1849b0f12135422086150a461b0c27f8870868701a43bd834305e21cb21a1c77b06861e2403484e90ab21cb4034817d0a9113a603483a3093a249438b434380d2038c396408f8686139c4eb886b0eea1b643bc87550b561cdc047877b09d21c32047c06910d61dd43c087890aee122c3c18d01011d15de0c684d70ccd15c6346886a89d301a4680872c89cf01c43c6806909d21e2c2bf88590eea139c35089d70a75139e2f9806907020b5436c8c510b4e2c6c0a284e70ba2173c12b855b80e61a0a274c78100e21e3427489d700d221ac3ba831d160601a418e830f09be13342b88c8e89d301a4157c2ef055d01c62c880708687156c0344071868601c403483650f0215dc3ba84e90b750ffe34783fe89d30c7427445778eaa15dc034856d11d515de3c48c8f0aee16846494577893e0af43bc86d90f1617e4166860b0b0a15dc34f886b17fe32621a1c0710f0201a41a1868101c6023a340c0690d021dd434b85bb8f1601c42dd87888d2f0c745db46818b22275c435459180d20d942adc2ef18ad0d0e3c484d306850ffe55083d717c61a7a1a1c06911d6168c1b288e50f061de41a1878b0afe21642e8877504f6243c39b848d072d0d0e034892d0dfe1acc39b831d0eaa1dd40718aeb0e2d01c63c0834300e10ebe2a089570a5101c6034869100e2323a047c49b0e2d01c603480710f160d943bc86d91892023c1d7873709361c5c2d580e30ea90ebe472895709a60eba047c3ff0f16156c0478774875f199c41f8782811f17e415e87790db20b34305857b0be2023c43588f7094622921a1c06906ca18d41a1850080e301a42e589e711d616d4038832d0687142c665432d8d86323c09cc4df0c2901c6422830080d301c43bb82d50ef21b640e1887b065a2d044fa8beb175e272c1658b4b002604e40348aaf04be203c1ab432d80e2070c36c832d0a2201c40e18baf08be0b4a196c32d00e2070c1e78abf03861de436c8781175e14ec16582d3075a004c1d78573057e0b0455780950cba1adc2d5878b0b2218544d8855d0e450cb603881c30db2125c12cc49d0a21087e1318259070901c6038894d0f021c5c196849b091e1e0c1a1821f09fe22744a0434389361de436c84d709aa1cdc340878a843f087c1a143e1893a123c29e81cb037628dc1c1c63d0d2e19d41e280af8a8602bc2a3434380e225343c08717093a1dec24d8c8f18421f2a057c26103c501c63aa82f30eee0e0c3bd803700e2079c0ce87991976086a038c75507061dec01b819b08e2) (ReplayFast.packedGroup 6 0xf142fb83e70a8514663ae871f052a1f543f0803703a6231a272c2bb136e1442054c6610151050615d89b703b605044f443838f261b7424d83830f4a25cc233873912522b92233c4bd0d2620b21c1c4e5084a12443cd848b0dba126424d8719129e119c56085110e721d5c3c986dd036207240dd81cb00d2146435882cd01320e0a233c46708d60eb404a853d039201a429c857300be2aa2272c49109321b74228c1c30a2110760cd87670ebe03241e388f5083911163c8819b0eb510d62fd864487ab15fc50c8c19049a27741cb86110a761c3c00984030bee06ec1f684c4852b0ea42a341c189361cc20dac0d305860b545b1887510d607040da829487a3141423f42538c6e141428485c901720c9448540b98e2602e43a442038576080c0da82ca84070aec16588690382094a0a0c1c3040605021e6c4d3169d0d361d68c210a7216dc51742df89aa17ba157c497093a0abc3e487d30f860f543e342af892e0c9c37f8815103e058c5b44295858e1972129c2c71735031e2d38bcd108e156c1e280c70d361a64344886d0b9e174421a829481ff074c07f41b9864e11420abc06102ae048a016c64d005a194c66d89f482af094c03486f504a601a40dc8715037e055c38e8ac7055e185c2c989cd0e5d0abe18e886b0e35094e0dc81570e3a0c9c53e82530ae621ac38d835905bd094e0dc8a7d0a7507be2c18ada8373055c38e804d0e360b5c03081570e3a0bbc54581b90e5e0acc1ce86a50b7e0d8c03d83cd09ca2ad20dcc1570e3a013438d82ef15161ccc2ff806103fa1b3438f8b15165231b415783330b7e18ac31480650b4a1a0c129404d863a01320abc1b90e36055c397890300d2013c399836f0642343a0abc1b90e36013c399836f0c66168c31a854f07020f44390854503a630ec311815705fa1a1c360855503de06c446f41b980c206e40914339933a219c41a82830c8d06e60dc871309c61bd4034834d1a9106e615e804f0e660184366871f02da0e2c1c382cd0666095c19c80a3013206e4034864b0e5e166c22286328c971b3438f829310a113be388806889530a2c1c543798b7e0e7211ac04f0e3908ae27f852680c3018411a872f07961864030878516b201a462584dd0e26018426a8c0f19ba21d438d4061846a1cbc366871d009e1ccc1bc822b09ba13543898727181e13b4282863103f6159c030861710ea192a115c3790c2a15cc2cb822a86f31e142548614866f0de419b44a98f0a1c740278733046a1cbc254850107fa167c20580690a5a0a2c27744a98e3a013c39984078a4e1e7c33d4235846a1ccc027871d080e2bbc03484a9063a31b438d44a98c32101e11a87330f0a164c027871d080e1c5466e8b590e3626f403444078f0a164c11a8733009e1c7415987630e42135468c4235846a101c3c289a50a3a2dca203c6150b32164c1fe85010a4616642c983fd0a0223ba11ac2350c2a16642c985d707fa1404318423589aa188411a43358f0a185211ac7270e661254390844109da1fbc45c878480af0b0c19a838700ae01bc11a44058932072428843d1880a0f3c02c83cf07a211ec44b440587de0f4624684990a0a1ca216eca9100d1071e28283ee826b04440e3404f800a04d4397804f05ba13540eb815d19661c6c6c080690d6e223216ec499009e04d439786cd0e3e101442080691b021c6a0ebc52d0cce1bf2027c7310be6182c57181d705ba001422a86cd0a6e013c1e8851085bb29f429e41d78e6204d4397898315c6075c20383ad05b9075e4c1858b000a1154366871f03ae0f3c15082c1057e0b74009863a85bb1b3438f82a1057a1c6c2c680690a7a0b7465841d7826a1cbc4c1858d00d20aa4571872100b2126423d84ff0952075c209858d00d215cc366871f054214f415e81b105ba1c6c127831f0e25075e57187210932016423d84ff03ad12a61d681d7800a119c4c284d303ad101e44b80b11086101a09ac13518321cc209ac6df15c604d438d833b15f104d600284a9064204d236fcae30be61cc42ff871b0b4e00145de86d9934201a227cc539075a13e2325c64b00d11ade2b9830100091a5e18e801e8cb7110432d4319869217cc15d8304855b0ab418c83a08d2b12ac033468f88821baa340cca50e51044e4918112886f1a0426c84368d032d3c26e8c068cfb0bd4409465b8c7e019a2f7c44111a5047623d84ff0bde04721eac4d508ce141423d83d50a4518e618e86fe8c1f183c0344613855a01a22e3c91300d113ce18c8068889717cc30485cf0c4e12cc4ad429f8ae6160c07ec0fd00d1051e0a3863483470bd40d186d706ce0a7c1ce43cb864e04d2184c32700d105be0b788bb0ea105be0b782d7864e31b403441a3873e0e941b486be82df068c3a982d70e2631b4034816f092e1d1a0b7c61916b205ba16bc2f518da01a41528a010b8e0e920d1c1a30c261ce400187490692188416185cb05fe229c58089c309e2168c184871305ae074c1c9849d0e810c2617a81930a4e0e7c03384d911a2112c3fd83ca8347184c39c8349000617fc16181fd093614c44a28a43114e2c5459489c318da13cc2d288cb0612068c33e8d5c8c27038c3898c6d00d20c9c24d88068b772bac017404d92360134350459186320c9c3de45898eba1e4c12e871e8af3066c4e887668ab713cc5df417382ca05cc329450f84c6))) (q (q (ReplayFast.packedGroup 6 0x6ce05f873d08aa2d343a984970e2625ec6cd4147861602fc39e84970e2612243a48455169a1d4c2488505092a051c3a041a3930e1562067c501180d02fe0d187510e7e1b4400680bf03461d441f380cf0aed02fe0d9873b017e125c389859b019f12440c940bf817e06cc39d873506c213cc39c89810006076c3a780cf0e260bec249808e819f1cfc36880d3040502fe0d9873b09e606cc39d87530e6a0d846cc80bf01a635ec248873911ca033a05fc7530e6a1cec1c0873f0da21c4c1368739057602fc1658c990d1509b648d82f104d902fe42481db0a2e2a141308203017e0d520d9c1a3143a1d420d1c1a30e46068c52c81b286c30ccc1ac8a850e71068e21b83610e9e15dc39a82b30e76038c17a8c6d064a167c18485c903460e94468814b0e5327fc125443786c21d3c3028491092e122424a87130e921d0434780330882132439c8987086e21242ac859313bd0d861b0873502de1cd439d8723814215de24b871286c30d8439c81c31092245c29d4361892e1c4c56c834d85e20c2430786d706c20a6c1ce42df84ee18fa128c4b307ea1834615416992de21e206cc169107a0b7c06c825083af0d64156416995720b7c297875302d2057426a81d685bf126c0698abb091e20a424b881f05be20f41a6825181a62aec24d8497103e123c41487dd0fca172c10e8869059a1d4c2bb87d305a62864128434d81a62aec24d8497103e123c4148441012a02743a9857709ae1f4c333852308d20e2c21884ff04f60d32390c5a301fd1c5e1c082bb0d62291402143f98aae06541fc47119062327c27343b9864e2c9a170c1930a92156440983b905c11c360cd879c88a7114c34f41ab8e42125c3f540cf8622033c0d5421b81ce14b2089c11304350e16013876c86b71e443c784f30085096629c86110c16100c2734251838606ec0e5801d05822abc31e86850d7a19d40f1806f870a0e1c128806f1861078e1ad81e30a89023650c801d0a7614f416982cb0b160e9c00982bf011a0fb411c82590cb91c263a0848d0e91119623289108e0b12dc2144701896e0ff21a8c4b718f1094e26983fc80d3094c03442af855e01a20dcc1b900d10ab61568068846708cc1a8412b846604aa2c8c59100d10f8e1f18068834f069c03446fd916a01a2379c95900d11bbe5e780688dd71bcc034469d8d3a01a236fcd8100d10ae611982b88db725b4034407580ea01a2369c74d00d1118e23180688d5b08cc3564299853201a2360c7ff00d11ae635c80688d6f233403441eb83d601a2352cb5900d112962528068800f001c03443d987b201a2011c02300d103ae07580688d33245403445358a6a01a2349cc3500d119ee40480688cc33214034461f8c3e01a2146c2330519017e02f80688c9b331c034464b92c601a2241c48300d1191e6b280688c8b3524034462393c201a2074c0e900d117ee64a80688bdf2e4403445cf92e201a22e4ca0100d1170e50680688b4b2b2403445a18b9201a22cfcaef00d1167643e80688b37170c034423f847e01a22cbca0f00d1165654080688a9f08cc441429d853a01a2299ca6700d112e64b08068807b00f40344241848201a2121c24300d10a6e14d8068808b08cc0224227844e01a225bc59700d111f611985a0844b0894034432b865601a2152c2a500d108be119822e84930924034424b849601a201fc03f00d1119e2cf8068848f091c034424f849e01a2197c233065d106e2ca8068864f167403443258b3601a2190c32100d107360e6806885530aa403442ab855601a218fc32500d10c6618f80688447141425b411586b211f2013c117004e20e4111872f022a02843e7402784461cbc08b87cf01c61e8c013874f063221a404a80a518b6206a18cc2230e5e045c3e782f5022a009c3a787e10e0e0c6441d835f0b1a119c46288128633088c39781170f9e038c3d180270e9e21a454380950836206a111c0270e9e1f8438382231072027418c82a1130620b4160858b0af612e44524319822a045c3e7849b10760d7c472887284cf0ccc42b85568447169408a81170f9e126c13341158a32045411187a301c61d12111c115093604543dd80270e9e0c643dd8115044620ec24589c71049088e397851903460c9c03482230392046c38285330e110c664fd8838822b146408a87a301c61cbc013874f013a173a08ac5190446153c04a80270e9e0274397819305ea050c3a588390f9a17f43dd8993065e0a941d185b3107623dc08a83188a9f1eec16182cc89cb169439742239036124440d8aa30f76088c2a7883b0692206c28c819305ea13922a7c81b0922206c28c84950fe6058c524422390361e8c28c80e31545009e28c82230e5e126c2a780270f760e040c68c6d00d223145c045cf90ea1eea2a7c2230e5e153c2d2c4971035153e2a780950a320bbc43487a28a9f23043a2822384460bd428cc1170f9d088e11181170f9e038c67387a289cb295c0598a4f1ad9088e08b87cf030a088c07a43e78db601a2111c0370fe6126424a88c1103505f617a805d02fa1b4a0eac22300d1028605081d484c7084c10a803700b509861308263148507860a288ac82b7124424c84e5039628640ad86110a7230246a188be82b7124424c849b09ca28640e581bb036212b40348141057626dc245857f0b16146432e82a102b60b1c34c847903c2) (ReplayFast.packedGroup 6 0x1f9404886f0809b13643774049841614bc00186b317e6135400a859319ba351c3e9401f8e62209c4f287bc802b21ec017400f8b420e82001c0490e9e240c00f87510006003c18480bf0dfe1d1a001c98900062964007801f0ea2005439c84a50e760af41678095009a000c52c8afe809b02fc2368746803f000c52c8049120a1d3a00ac00317761cd2001c0490e9e003c0b7873b00061c4c07182f50e7212b403a400380921d3c007816f0e76000c00a81cb057614ec39c857f009a1d42001c0490e9e003c0b7873b011a13cc05f8747003e0ccc1af835900ca1d4c39c80030e9232dc2f986ff0ea1007e046801f01050196024874f011a003c0b7873b03fa0e0439f86d106660d7c1ac85570ea61ce40328003016e10d43fe82bb04ce290c52b8749016602d41ae8741086601dc2c0880b03ba216a046c04912061d3a041c00f00921d3c0b7873b09e60c4200fc0490e9e003c0b7873b003e0bbc48182a509e60e7200fc0d3019a1ce4024874f120601243a7800f02de1cec279801f0ea6000c3f38748803f007c007407784b61a0c2ea406f92ae0ab2024c00f01ee184c0248753019e02e4047873b00de1cd404680ad0e72201435082ef01c614cc4508c770d8e07b40cc809f00ee020c668824f04121792056c0bf0e8e01243a980cf057607e405c408d819e02e4047873b001e155c04684f11212023c39d800f0aae01941ac873900921d4c06780b9011a078436885f3066618a4130873f106501be0378bbb0e7101be0fe800f019e023c39d806f015a0452037c00f011e1cec1ac80f70c26033c056806f18ee0e6c0fb86d7131102b600780bf0e8e0bc407e8139015a11ba09cc1c315fd03f606780f7011e1cec00783590a6601243a980b90be602fc3a38a7304a2301a07bc0cf12e602e2067c08f0e7601243a9800f063a13cc47d8750811f003c047875105ae02e63a880bf0e8e185c30c85931855023e368873f00921d4c03dc2bd054101e643585f900d311e4388404980d2257c00780790e6a01ec199835f06ca1cec39c82c3137203b467e80b9001e01ec19983650e7201e439a835f0e760b0c4dc80ed19fa0da42ac85b3087e29942f380490ae621643a8407b801e0e4431985a30a860f045258cc3180e03dc21f82b700f21cd405f874714b22cf429e8573075a04e42f58751029e19ac43583df0e7601ec1564079801e02fc3a38079019e023c3a08a4b1986301c07e805d00a6195a067c49900d1023e007833306be0d9439d8b5f0e7101e6059847f001e02cc0478a4b056602fc3a3850b0a1a301c07e80cf01da074403c40fd8aaa308421c897907ca00d403140cf81661202047c00f056616cc23f850b0c5e023c240800f0566074403c80b98196301a047c5550ac101a600780fd0e7201a439a808f06660d7c1b385b30e76255c16182d90166033c1e880b8819f0bd41bd408f801e01a439a82b30cfa1c4c04785051099023e00785410c6e255c2d180ed0a86023c3a482eb078501a600781490ea201a4335861280d3033c034873a819f05243a880fd0e72003c1af882f074219ac4ab81d509f501a607e8739001e02fc39f82c302e2033c1c8884903b6168c0da806905b5033e0b880fd0e72003c19988fd13720c9c20d80ce82e305243358750829303f400786b70d2e06fc50d40fd801e31240a485050e9202fc3a3800f0d22140460384d312ae199c07e414993ce003a047c7f9083e0162046c00f06660d7c504875280df0fe4047400f801e02fc3688405011a003c05f89330ea21454037888c811b12cc03784b3017e1b8c3a3406f801e15cc2c686150ea1012630a85930b5d003e212873d0e7e08dc0078207143201243888c05193e19dc35186a70d121aec0468a5512de1844165857f038606ec037815b03c50236368873f0e2202fc259808d0c0e126406bc4790a21023605f874717ca14e2024c00f143208dc05f873f0092023429c861108061312046c237001e012439e8a19084a02fc39f85730afe162c3a784c50d4629540b486890ea6023439a806f0666239409e87088093081c05f87470bee183425984a30be20b24024400f846e02fc3a38751001e0c042b98467096e14e46088c06801f1d4406b873d02e21d3c1a88739046e109439f86d10e7621ec43a886b06721cd400781bb0cee19040578a370e260bcc0cd83c3006e052434c800882e30d4439c80bf0e8e1d4439e873f0da20c9436f873b10f60c2c39a8753192618541808c2b1496130419988e902e20e1a1a8c7510e7a1cfc368842f01ae1cea11bc09510ea1cec10380d70ea1081e39e84250e7e1b4443482cd05a6286439c85ed057e0b0452c81c303962774364863d0e9e1a14410867500de02bc19983c1040e1c4c11b828901f9081e21288690e7e0b4c16685ed0da2182c29b81c307c103f6246874081af0c8405f80fd06a21862005c1bd1616221469e820700160b0406b865c861704d4136c5ff0676067a0b8c1710e25033e06783ee84070d7c4ab86350b2a14242d041b38be6168c1768629066610020a3c1930b3502fe2128491017d04f61548762817f02fc39e81b3057622040a387510e7e1b4409e80fd085e1cea09ec0bf0e7a051c3a8873f0da2119c25b8c07099210bc30c813d0e7506ce24880bf0e7a11545a687530e72125c38981b30e8201643b084870e91)) (q (ReplayFast.packedGroup 6 0x34c3cd834113a6123c001868109fe214a055c045099202ac06980e70dfe278c23581270ccd039e055810701bb125c40640ab80fa011426485cb00c202ac30f894f036902ae02281970a060184083807d0992172c08f8441015618fc0ba8325036a03dc235836b01ba039c0f98008836b06d4005411f8016172c08f419780c201f400580450992172c2918441023f278c0ed4107808a13fc083898d00c1041e0838045099213fc2588527023e1862083c0d3008a132427f84b10c2a18641928997020e149c3cf819683b700143e380e1064a18520dac00501c21f1a022c2c5008a06d40bac3010c2e05d409e832103b505d603e800b0b9605d43e3816f000a0c8c5d680d31005076e03e800b0b9605bc5a6875b02ea070c0ee8346836b01140da83fd0b320cd20dac07d0016164c18081b503b5077626e861e83b71f1c5b48004836b01f4005859306022d34514417581c2012e24b8060808b05d42c98301008a0184025819916d1012e6128309036a000c2c9830100c2303c5858bb2808b064c0ba81b5184a0c242c9830107ea012c0ed8441130e15642f385b700c6011455841db8006076c0ee8a8711150776256879a83b70bc406484a6809705d403e804b01c60bc417082f1032606d42c9830100fa110405580c5094d012e2c98301184a0c240ed804b092a12243b381990fd9012e2c983010eca20540cc804a83b728e40dfca470f3506f60c98a6c836b13741948cac83430bc4694419985661d8a0c3ca85019505d62c783fd0ed231c418e800302ea16ec030417589b2064c400407d80fa061c2cc8725033205d41d787af0c6906660c3859900fa1caa0c3c07d066905d60c3817509b218520c3c59902eb01f41fe85010992101a0b8c4c909b22c3a03ec5b500fa18c20b7c0e50f8d01f62c983010b6a22e4284816f134a179c4bb868700c601f40b880cb0162053c48883de82e70a443b241718b2618520b7c5930a3a18520a4c1170291059666287d0829320e4092881a8273236c3ad411d9512182425986e2822b156440940fd898e2c9a07bc6ff185e0c0207ac98f001503860ba800b08aa2d343e780e10006124424a87c309ba154a070c455169a0382075c0e30f49038647d87d081b3186426489950c2d033e0f58008819b000c18d891a817f061c00140b988ce0ff205bc309009b1a94026872b0c3102d65888002815f0a9418483a4815b143c0a28342815714b4643806681431d7c5dd8794813f2e34001408f875a12cc25e8469009302ac0014013863e000a005c0130e66125c00582bb059a207c024809f00261ccc04a809d00062f04231404980261ccc06c883b0092023c41e409f895a002a048c095013a23040014049802614aa01dc4c90455004e00987711776002a009c049107a00ec0fe87e500260e1410e824d00060ec41ea4013809220f401d8013030e08740014013809220f404880130fa5024617a82b307460ccc0058869012a33bc0774049807601240fe83850a5e000c00584ad150e0c941ed404980161f943878049085e1efc19684ad084d0126048881f00921f4a048c03b0d9602443e983cb0dfd024600587e50e1e10bc3df832d095a020e074800280cb24ec0014049801602843df8c6d054a146c54380028077068401d883d00160aec44080490fa6188c34e800306422f0c3df404985ea002c15d82a5059a025416581b1112600dc078892f042500ee10e80030922207c05580130fa60bd40c28a9f1125004e4b9800b043a0194001400b8026002c3b887a704fa14aa009c03b00161dc43d380910e66097400987bf10ea02543a580488027020c00940918122027a041c1c918da027c3df8733175a0254041409f801603641c2803b135e0b2c29d8903103e0af42b984d500be1efa048c00b039606ec069803b0fca1c3c51b86490c7a1a6c33a8497093a123c55d881f10520f1408e80af069500ee005883d00761ccc06c8385011f1f9410e8905000615f40e486f0807720f400587710f4e0bcc12e803b043a000c0c38a9f01560122046c4d70005020e3d3800b0ee20bcc63a802c8093122440f403b80161dc43d3825d091a1fda016c63f01ea03bc018876a8027002c3b887a70b3a1b2a005c04900161ccc04680d91076125c01d881e8017002c02480830026034c3f2870f0076207c0e1828f071622441658d9915ea2fe40b281c5057e18f4016403b8006188c331401381a6000c3f2870f107614bc41e81c30a7a286416982cb0a76004c15f82c10b160fb432e400d91b2000a005c08300921f943878285007620f40068885057e002a01dc04900062944024808300060a1406987870a5e20ec3f2870f050a06f45a5838b110a366401d820104be2b2c0b940838092000c3d387d3011e20f4297883b01060bc404889bd0f4224643df40918fa6061419485c50f7e0af40e182cf012a03ac2df8363007a10aa041c7a70092000c3e9808f107a020c22a82330b8a21ec3df408f8006023c39982f10122161c18f86b881230bc4001883b10f61efc1228559018a2522047c0030fca1c3c06c883b0b0e2f8c2e287bf057a17e442c857111ee16140704049843a20f4047883b038602445d5881f00921a72048c21d107a00540e1832105a601244fe408f843a20f40e18015053e14ea046c0d915b220ea041caa7103d01de0c6800280cb) (ReplayFast.packedGroup 6 0x16f400541f38b6a002a076c0ed001507c6317800a83d70dbc00541e3891e0aba0f0c2f10839069e1fa81a683bb012c4ed41db8fba0efa016c2f30059071e1d388bc80e30bc4038419f8c2608f20bac5f30c51059e013864e82c3171c08b411985e20462099c3091a21009624e8024800b2d340024117800a1f1a085c6190c2e12dc3c240db90562062061c431000501f6099800280a71404005404b892e0014025800300a6072424d84d70ca1014e24d8497000a01f40b0805280fb125c00280d30016030c00c807d0e161f8c13640c38096000c03e816107a501ae1e980028097059c1c5809d175a123c24d807d02ce027424b80050702042c08b804b0e161f8c029800b035a249c1668387057e0b0412b8345109601ac16980db0396030a085c49b02ce027424b800502c2014c085800a82c3125c00280d30031042e03e87e30e16067a029c49d091e009422a807d0fc61c2c41387f904460f04085883900a6150c51b8511043e173436481610715042e28288b90d8a1edc2638b4e80a701f438587e3107214ec0e181bb0396150c2a38a37043e1b9c44383028033014c08581c7099a05d419284a10ae628dc29d8d430716006414183031666188c36d89548033006400b867101b5071e0b381b58c46000a0c6caf903e105d6322805f0319042e029871f0d9a13340ab871902160c94397842f065a07fa085c1570e321c7c366805f085e1c6a029c17500a6042c0c6c00315d62552085c6cd0e3e1c6c0ab842f0e31014e0ba8321031a0ff425b805f0a96000c0b68227096e0c841c5838704f60ccc394831300a6042a0c6c4df0ddd05d6322864d0e0105be0028497012e01820b5c0a30132216a0afc019003627cc36e40d581aa002a04bc491000900c618c8002800b001437b8405070200c428c8005007625cc40e4031920600160188005012e000a06ac1d5126d001601887650702035428c816f051e00143ec86f705fe070c4f6838b02d6057c32c835704be2faa06ac0310eca035400187d90dee070c416881d0a22126401d40e585a6117416540d58062025e3b2887b1a5500c604b8727000a002c3ec86f70702035428c80310f3610bc3d98d270fb21bdc21787b3000608e436f881c81ab025c393800500160354018879a81ab1f6437b842f065a01ca018c2f319ca014c01886990df1025e03e881d012e1b7c0724097903a001400587d90dee0e0428c80e50642126c04b83330b7219640018515031a17bc0c5803d081a2d2204bc0050016239406e40739a56000a002c07300fa0012039c073070220741be803b12061462039c09700060e0440e837d0076146406a87d90dee00140b3809d071601cc0ba419f928e05d204bc0971a5506362338c6e809f126c0274175912a28dc36482d281ab0354002827b012e1ecc40e817506fa06343c285150c9602745f4418d81aa20740ba80970f660c8430c4175800a20741c086ad093600ea06ac37d103a025c3d98381007614642ea85d30ae6169c48183210a9a187204bc005067617fc3ec86f7033d01f624d807d092e1274247818d004901f624b849b091e1274012838100fa15fc28c809702ea144204bc01d036901f624d849d092e025c08b89dd0aa217b403e86f6812f025c247860b0be617e400581c707221ed4199836f01aa1e720dac6f70fba1bea0cbc5f30be1025e30585ed059a025c00e8a7704b105d60e18497091e1274012818d0b1615ec29b8a37032e1d9c5d986d50fba29dc45283e109ce0aec0ba41978ae6127401281c9027906361d387d90fb609343f087dd088225cc29e81c30eba0aa42aa8ccd082e350a0c3c505001505d65bb860c82c70acc0de40f1925603c2099c4d708dd049e0998002823f16fc1c784470bd5041e27f806681d303a407bc0a5054d03a643d823c81cf134400140cb899e000a05dc491007502ae15d809189d221d2012c49b16d202ac01284c707fa034c44b809100161fe402c80ca812302443fa8a5f015700945c58b688123126c5b4802509aa2e2a012c0250f8602440698965112d00965b480d30936225c012800b01561fd426985f313ba1fcc21d89870a5a15640c68957032a000c04e860b10d215cc3ca80bb05de1022055cb690936134c37f86f50611024624d80d3112e141400584f116d2134c04887f500a22c8c3d686f500bd024624d80d3112e1414005850709e22db43d6800911f60fcc11280e90006042c18b833313a501f604882cc804b126c012850500fa2da43fc8059015603843cf85270b66255c1688636815707ec381407d8936058c012c49b0c420e042478025104e01f410782ae804b02ac069848f004a1ed444b849b0bf2039c28086c51191039e247849b01ba034c44b80ab09ee0d9c01287b516fe308465784688157123c01287b501ba126c25984d511ee209a012c49b01a60d7c47280dd112e02ac27d8025045a08a427b80e1898e094a055c4f30636157c0014025804a13ea011c1d512ae008a012c02504e2153c10140458016292c199818680770114055803b16d2018205dc5eb0bce053c1764045808a13242208931015600ec06e806080770114264804b0156064c347803b017a02ea025c04b01570c046258324809702ac022807d0016172c07387c70096038419281751451012e055807d00160114073804b0f8d039e0028b4d01ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c0ce87a5028620e424580c681cb125440e83cf00121f443f1870b01ca1e9415d886911020b2c04a81b101121ef40aa85910e62123441385fd02fa018c349841308d905561e78024826f023403b815481cb0f3c00487d101c60d8a004c0050012012c398870b0fc620443d2845501ca1dbc179819b091a1fd428881b1039202044df40e58096070c0d6806581ca0ecc288400980ca0022088c13700f900260048111000a1b6422a84990dda1012088c009031a00141c081110a32097430a89e3058906360b68cb3005d044648186d9022206d2004c381009608d4002803b09aa1464481800902420634088412189aa0482032c0050702019401d84d50a3209140048903031b0c8429a85cf17820ccc04a82cd0bda0632122c38100761464481800509aa00640908111822200ba090c04904e22f0429a4065809e0014122806502da1154245833b02420dbc1b486dd06cd0da622a83c7003a0da21b7c6e90f260da60cd83c7019210141c3833309050d9e40883828677019424586fb0fb60cec408879c8677122c3ed86fb033606b43b34245800a11541e7824506ce0cec59c809e86cf1b842288758848b09f4122409f84ba027a122c245013e23cc59c424591e609121a5c49d0f590bae2d38424848b2ce412e415588de04de2098126820f04ac0838136825709840cc813703260bd415983a3025605640aa412b81c6064c17a82b3074609840cc812b0a3a111c03182770bc62a6c0e84107822a041c09584470076155c3de834503261e945708c1e825704542ac819304c2019c2f3818704ee018c12286eb02560332083c0e3020d053e13080670bce12ac11e81f0826f00ec08fc3690fe9041e0c98549066a0452066c0cd0326098409b8107029e068c15182f1023e152408a41a3829e00ec3fa8261069e12342d188270bc2178c28e8d230ab1041e1e78106819b00ec1b38033103a134c26380cd0ada2d3a066c03b0e62098422081a30199041e01d87f50066207426984c7169e00ec5a840cd807621da019c03b08aa00cc1fa83fb14f2110409b8261020e076c05882e903320332174c03b0fa22d6c00280bf04d3061c03341078076155422081070fa2033601d8455019a179c2ac898719a9041e22a8005020d033601d876f0b4615bc0f9834f000a1f444de80cd0f7900ce1308033020d076e2078c38820f110401d849709121cc441381870cb607dc2f38269045900ce22a8441026e00ec13080050fa2066424b84890e62209c0c981070066261c5a7834f0ab2168c532413780760ba440e813701da00143e884950fea076c66a413780760ba440e8261026e361a174c03b09a6131c13a41a38346179a130c2e9068e15cc4c1834b068e131c00284ab007620743e8826103260baa130c34b04c212ac24a84890fda11fc0648a870f290d5e01d8d868697098426384b300760d2c40e8c0f18590d2e1a38573096600ec1b7434780760d2c1a381f706ea12ac263865b06ad0dd61a385db0bae0d2c220897e868f0d1c1744351841208ca1a5c35106ea10543f5848906be1fb41b985670bb20d2a1bac351004a123424a8727102a045c0c9818700ce1764223834504590dce0c3800a86e3080411b436f94ea125c3984369891a209a1b3c03b06c50d9607a83fc86c71cc41b0c49d0fe90d7e5b48bc886a315a41a8435795062d6a1aac49704690d4620a87b8869707dc31f834a869f1dbc42487a486971a541fe43478956002a1a2c20f0416018a1a1c555088222ba19cc037153e119422b4335832616fc22380670956064c0fc85bf06c6111c033823d006607d64e889bb00b207d4355432f83f208da174c4150d5d0b8e29d857319ba00bc1298ba683d30bd40c283a48007043400140df85e622dc0f480df05c60ba210cc7cf00761f4206fc8b703d20bcc44c80df0f8600dc10c855512061f3a06fc3cf116e07a4179889911ba037c2d688ff04310b8e06280df0d3102060f480370c8e084c0628c4101020b8a195c0ed069d0ca60c3847e845f00f409841af862a0c44137856b065206bc11743298b860c5209bc13711c10c8e03e808d063f200433383bc8637122429381870f910c6611383fb0cc20c3c0a888d68607032c23542ff83d608ca03ec04900f901460288b8a85db09c430c42e18c321c1430b425b84e2096c63687a885b709c430e42d18b4608ca164c5a30459029e05382d2806b062c01a8443010f00f404342c3820a00c436988b6855f061c23d42a78a4e1e7c0bd806283b31a1c0ec429188361bca141c1f70465053622086670aaa148c0a680530d0e27dc610410f821e265a096c10f065d010608780408213043c0844003825a000a098c131000504be097800284e30cac001417b82f6000a0c5c18b000509b626e800284cf136c00142618996000a0bbc177000505e60bc8002807b00f400141298252000a0c4c1890005060e0c18002830b0614001425d89c6000a12dc3230005096618d800284a70ca4001403f807e000a128c4e10005041608280028207040c00141018202000a122c62106fd08f63108512801718c400542378c6a002a119c633001508b631b800a8453142400541fb83f6002a111c5c10015087e1b8800a843b0dcc005420f86d2002a105c367001508261ba800a840f0ddc00542038a16002a100c35f001507e61b2800a83ef) (ReplayFast.packedGroup 6 0xa743b1428380620db211dc15f1b32286411d82770b1612243ce87db114a27b213bcd991a8614ec308860b0d9212fc27342458afe350c0af83e682131b9405a406580ca0114084821f8076087648180268213042403241e380ba07620b8c18706e6087411b410992e61f42032c0650fa205c41748301043e265402989f10212078c38e410989aa04220b8c11702e223c20bdc489088905c603287d109121f240c38373046e03642d1827702e207ec24a87c312ea018c12283c10a85019637287c10472019205ac57f120a06ec0e582e680cb02d4141871d00ca1f3c0bd8024850702d40b2c045063e01f41f08026827b079c19540b5822e011405a87cf092a1f0c220813d04c2106c193828d161d02d608b80b5092a1f041cb410b81da0f6205ac1170c0a059447880bf063501962bf885901690116032804505060be2032c0450eb61b543ae806505061dbc01d83850cb2042c1998117060212dc233823700a62c9a085c0a510ea042c3ac4283808a0194133c6d50eba08e2102c869031627b404c86c91542286434f40e1896e2c9a022c04501c2019413382fd17762fc428c8317002a07ac17f82e50b46222407640e1808a03841418065040a146401d8bbb0f4a0824413819d05fe00520cec03b03e607dc246863f0fea0674333425580760dcc413848d0fea110402e82de840b081412a825f89aa1aca12ac28f0fc619641eb8beb0716097c41b421f86421bfa0c5c4c304a90386141806517e2146400a8bbb062e0bfc10f863f03e603840c543178dba1e4c2d542df8de60a761a385fb051b014c291428380ca045c0e18baa82170c8408541ef85fe07ac1468316808b011403241dd83e60dca08dc29107bd019e0f982290a3a0a4202ec05d065101160e180450fa2019c0308497022e077437f4067808a1f440e180670236019c24487c901b3061c1b9852705be08da033c4d502e2045c24487c9030e0dcc11b85a303f6088c42484950c7e1e443e18067040e262a022c1c3008a2ed438e40458f821b941ff87cf0386011406c811b8236045a06cc7c10dca0ffc3e78045091212543e487c3030e1b12022c6050966059426384d306622c3c0f98373008a1e4406c800b046618fc114851d053a053a06cc22306a1019606c80650eb6012c38a406583de0364032866b04cf012c19141ef81b21c740f787d104da239c0c38373046e09dc15341ef81b21c7403281ef0506023413384410a46061c4734283892e045a0f7c5870f9d019606c81ef0506070c025871f0d9a0192191c0610e610a0e22a849700c20f6c5ad41ef81b21c740f187d103de036438e8497022e05ec133418b8a5a149c2238229050505ee0468667088205ec0c5852300c6014c0fb82910de60c9c5874267804a1c720f7cbf10f9d036613380d903de0be63b7803b05db240c1c241ef81b2099c05f81ef05da0c8c08b42ed86ae1104019852c83df0364176826d017e14640f7842d0a590bb606c826715b220e206cc26701b20bb2174c2710dfd036613380d901a6070c17c851900760c7c40e84950fea11041748cd485f30a3c17c40d98fa209c406c42ed8ede09b4176426792e6099c08b807d075a0c7c1268518863f01f404680bf063d0f861d6824c84cf02fc1ed83e104ce146454483ee84cf1104033852d0452014c133826107fa07cc37943ef8daa1d741f3c9050376072c308860b097e17d41f643e187b628ea1efc2dd07f90f6e0e182cb05a62ebc230896e86db03541b6806286c7049c06a836d06c50ef602483bd08d1087613b821d00c50a0e031821f843e0a0a19cc3390d1d0f5617783d101ca1afc1e9c229065d0f460fc82ef13de255a1e6c2610a45053609e803704c2053422b40c585e20a8c08a812d018a24821d8c2f110250ca6114865a84130324194402d817e0124016820907610f2e1d182cd859a1afa1e3c6670049050e15981d10285096603b820104b20e7a1dec8010779060e683834482ef060c0bb8063006203521e1c10507f90efe0c4817901aa018a1d9c39f041e16821d8c2f31a0e1f5a088c08d009204421d7c08d087a110c5c5439184020c4e11b83a10452168210dc4110816086c234417f89aa1bfc1808321096e119c1fe805309620426293817f0211090602983fc8263041411781310aae0904189422b8992064c115438f868a0e821bfc053065d053e0a7852c86fb08b4114811486f714a413085e6807f094401f8126828703b42f4844702850de63608179031216841bc429b873a0e7c14d895686ef06545d84375866608da1b7c1f305fd0a3614682e486db08741b3436980620db40f5836b00c6001452a803d009212cc0934367806204041884363807a018a19dc341196d0b361148236858b010412542b78326019a13fc1f30efa08ca0a1c345028509161148c68835b061c11b419d898e0f320c6c1f3046505f627e87bc82ab0adc1d1414381da08ca075c1f9046503960fc83a2811300243e8870b01ca02241658511135e0aec075873081131f440e482a501120af415d87bd0b221e9407182ef18ee0d640f687310736126c4ab40898fa2072415281b10fc61c2c166809502861cc404e815505de1e94044806a826704cc01e8557084105560e482cd054a04cc3f1870b074a0e740c483330aae09fc3de41438fea07f43e887e30e16297407182f5006e)) (q (ReplayFast.packedGroup 6 0x209a011c035005a014c01182ef07a20b34072402380a600d40168023004e0acc04384011026019a043c02d006a008c013805305ea021c4ab806783ee03b4033822c810f0bd40a1811504c2066402c82af112d008e0298035005a021c08d802312e60a94375402385ea25cc0114087859a25cc0a6405380a600b41a28195120e014c0168345006a009c2bf8a7b0f3d014e0168345006a080404380b500a604b41bb4053816a00d40f88053005a08040628027023722ec01740c5841e0d14223811a816b00b41a28035010e0ddc4b98012810f00b40c38345032a00d410786bf04020314043802f0bf2277405a4087805a00d4062848f03f2061c0f88345032a083c35f82010f3a1ed42fc89dd004e111c2f484ad0422021a062c38d05ea07e40f88345032a080438c871b0bf2277401384ad018904961cf839d030209aa032c19500c903b60fb8342804713cc011830e80cb0bd458f4035806a019401680ed046e01141a240ed830e21da032c03500ca03b4016814f0b1a21641b8875881db19ac032c03501a600b40928065070a184c076813d045a07dc4ab832f02c904f60168909068903b60168065070a061c3b380ed02e2122409e876482e3014c11489570a4207dc3798291077103b60298229068a07c422382dd05222c9a032c02d029e05f4197857f01a601940b880ec82fb00b42bf820101d9053e0c3890c824b00d40168bf1024a0cbc016803517e204940fc82290b4210640a64125805a049411b80d30452014c2d0816512ae14840a787a303ee1bcc14883271609053e11485a1029d05c60b2895709e603520b2c2fb0745053e0a681c3013a23b2092c02d068a065410785a1008a061c05ac48f004a2094220814e80bb061c022c7f1004900d60168045006a017419187a5032607e417883a3120620e406680b480bb00d402e866b0e29045629685270882019e0c3889680bb00d42c68045005a019c3ab82f100ba0964076c8590eb102d608a837d0452177429440678cd600d6022802d016a019c19180350f4902d63ab8715006b0bc40c9803480cf011401680ed0d9a1c640fc8125029a02d4397806712ae05760fb80ea80cf00b436681f9024a053405a872f065e061c029889709da1104393852d023e019c1fe414d80ee004c1d0412584f6168430982290e5e08b42bf852481db00b40768bf1032604940a6822d0a4e0cbc3d181f3116105360c98229030e014c2d083a305e21e8c3ce811f091a2c143ca80670ccd04960c98381029a04943cd881b0c260ec2092c1250a4d05360c98229030e16841d182f1037d03b610081f91742277407687a2808b12b402240ed841e15640764045808a2eec3b740fd83f608ca07ac1ad104d031630983a1041e03141a24045808a00b407a8bbb0daa1c5405a8193070a184c076811f027a08b429381f301f904f608f8053031a2c9a08fc4d3100103b60c9820f01da0d1207ac045005a0e0407a86d50eca1c5409280b5092a0e14347875e81eb011401680f505aa0054279829b05f6064c1c840f5805a080400a40ed888e06440c3814e818b111c16e829104820dea022c02d008a004c03b838117761d940928313002601dc1008345041608bc22782a680cb09ec2d085d104520b2202ec19305e207e41d1839f018a04b415c81ef06fe235a01ac03501c90116016807700260234293852d045216841d7838e806b0f4c2d0403385e20de2016c04500ca00cc01683010ae600d402e803b004e135414584a902ba2bc4296405d82fe006201ac03b004e1bfc4818270805b0194025802d0e6225cc366871f04721c7c2b281fe805b00cc0228035005a240c01389730f4a01740cd402d80ca011401a803301da1e940cd802d01ea009c0ce825481eb0bcc3f1870b18861962076c033008a07f40768027063e053407a847104121624085c6dd047103d6154870d0792047c085823b0656102c20d81e701ea2c1208fc01d02c903b612689dd18260eb42f684b30d5211a201ac4ad00690176246819d03b21fd201ac065008a017438587e3006a0cb4013828d023e0abc1b9805901d900d603287e30e160b540198045017e0084199817d006a0366018811080bb00cc022805d01b2009c0a6813d030e0abc0ee87b700b20d9209ec13d05aa057c0b2c239091a1f5209ec7db0df6081206cc24d1826339c60a405d82ca00ce0228033043e01140198117092e018415a8045006600ec0138065022e125c030805d030e08dc06c833304da029443486dd0f26196202ec065022e00cc244815f0f3a1f6c5438021085e09c419987b50b9e21fa019c117008a05c40198495035601740c38497064616341db8027088229ec291405d851e00ce0b88117008a01740c38973092a1fd410e80330d89017602e8044817b0f240a9813c80bb240c013805d0179076622081e280bb110402e828903b202c4076423b81da07442f44171822e011411d818702e2091401382a9053a0d7a122c171022e125c19184970d9a09da0b8c04500ca08ec0b8847103361e940c387e30e160dd40104171847611c40cd8187022e07f4122802705520a740c88171092a1e5437680570f5906460c88906853b11041e68762848b045c238819b048900d61b38283053200d211dc23b051f1a0424481168477045c15a823a84ef15fc13b423b84763352146c2a90882) (ReplayFast.packedGroup 6 0x12c2568157009901a64b981c0809b012c38c4047801e00b4010800a808b1e5447480bc804312b4032401989161112005c02d001e00840058045016e025c33d802f1786122c0268018808b002c010802d001e01140328019012d0116005800f008a00843028bc302da0e2416a82bb02be36245cf832d0ca60fa41f5860316550116010800b008a00640b74035820604ba005c021005a003c01a830d004e0c940fe80470f22111423884850016045a023c027064a231416a8491022e19ec30a84df085207cc23985e7089221841194035801e126c007848b0e3a0114016802103fa008c08b87c10dca1f2422282bb084a211c33981df008e1ea443588690396025404c846b08da1b2421483ad0cfe157429c82210b0221b44b58034808f008419082bb116e1b4c2e78203139d01160108023010d00d630083068043003c24d8045005a003c01a8731008e01a40358027055202a457380270e621f8c38582bb13da21a401081b1039606ec04c833d0932190432187f50d7a199401b8555042e074c4f980c10a8e151423b85630b6102a615484550e621f8c38589ed10d206c40e581bb093219743fa82c7006e3112034c73100d201ae13e87a480d31f8c385832d0fc61c2c217806a808f003c04b8044806b0114016800f006a011a032c48b009b066c1c14047812e009c15484990152011c38f86cd04721154366871f0ae614440d8871108f217e4032871a808f009c24c80a90b1615ec026816d07162ce412b84bd004e07f4602896f059606c403480470faa03143c940478d4608e43448047052d01a625e896f059606c401382a9136e08e43ea80370aaa085c0e9829508490136054845505520134303806900021f543c982f301a10006388865f000206c423c815f0dda00743bf40018596144416982c1000101a615d89ed136e2cac034404d815215cc15488f712de0b2c0d8804d00ca1e3c3d680c585e60f8a026c0a90ae625bc16581b111ee012422a82a903fa03143ea87ab162e00dc2aa824f009a085c094820c818b25bc4db82cb0376072c61687110cba008433b82c7067a056c0f240a988aa19b4308860b039612ec25a85f5038e14e2032c03100ca093a01ac045001e00d404b84550d9a1c7c2bf866d049a182c60980a910b2072c2fb85f509761c6438d81c7034a0bfa01ac57f012e00d425e8c1280bb094406583fc808b003c01680570fa2014c022871d0922045c062805c81a300dc2aa88a8818b23140138031009a09440658b0f0b86106c1258065807a0a0a02ec7d10f821b9403c87a8809b00c40248064808b124408b87d1021215fc38e803580921e5a016c00f093600d4007802d008a115436a8404805b00d43ad800f005a01341c28325012e324c30a80b509be05b413f8b26809b00d43ad802d009a0314007816d0daa1d74196838707161d5c14983370eb20c8402e40c58e2a09c412e80490c3a0c0c05c404d806a013205cc46701c102d61388617147e186201ac00f093602d401a8285001e250c05a802d001e025c12e86b2806b00b401a8117016a02e4062867b002903165a2800e8173027c00c403588aa00d405a40b784e2185c30c80e70d8502d6016800f016a02e405b400b8c2a10a40f982330016081c2d440b98922336408b80b90f2221bc2b985830f9e185c30a810f06de10a205cca8510920ccc16840b7816a00b40078491022e0b841908014816b00b4007871d0922021e04f811680cb05dc1b1405d83d613ba016c02d00af126c007402d80ba003c032876f0e2a1b543ae802d0472015c05a875912e6021a05ac6d50eba01e2043c1eb0062021c082831080af1d5c17b84ad0eba1b5405480570eb23454024817719fe0a0a054c9dd182600842fb85f509760cfc06d4087806201240f5853302ee00fc5934065805a01943858455001e070c24c851080cb00b400784550023070c336857b0b1621e4169853d180a0b044b78011074e1a8c25e80a880c312f40b4405d82721f44029c7c10dca08e2026c00f008b025c3ad4035812e003a016c11700471244007c023005a003c18e825305ae00ba007c02d001e00d40928232806b00b40118345032a003c1d282ab03f21bfc01d8045010a00b40ca826900460184016819501a2003e011803b001e009c4818034808b03740228372806b008c05b802c801f008c01d802d006a07e417880eb035a01840078053072a013406e83010ace11f4205852c809b008c26a804c80a7008c01680eb001e00ec022404d805a008c0fc804d01fa1e12026c02d00460cbc28e81f9035a00ec04580b103b62da2022c0450c2d003e016802303f203ac1bf832f0612013400789570c36088c05c4045976e014a01ac035035a011417d400f8452147c0074045805a00d40118193009a08cc02e8045037d017601d830109aa086c029c56708f90116011802d006a064c022804d804600b41848312806b0bec011802d071a1bfc1a28035009a25d40228c4e809b00d40168023071a1bfc0c381bf008b00ec4818166806b00b4011838d0099008e016803507aa00b401a802300a60114032805d0e6101960c983ca808b00b401a802300a60d1419987a500ca061c03380450e61019e67780f280cb1e944138a0700ca0c8a029c02d006a008c17a873100a6017624780f480a700b41a28023006a0bd4398848f00ba))) (q (q (ReplayFast.packedGroup 6 0x2c1c282a9017a13ac0f383f6817b066c24681528107022c00180a3070a08d40608083017a012c47340bd800608d402587dd0f221f04001801d0189020e00180a3046a012c1c2808b0146000c060808311ce08d2041c003046a012c2aa84410006002c15487c10dca08e4046807b0f5200c405e83330a66033404186aa817b000c2f9800b02ea18ac2d184f10a52030c0f680bc819b11ec1ee84ff1841031615d82a08183000c0518025046902f61b581d504f1028e1c2808b017a028c17a81930671028e001800b00d60bd403a802f0552038c05181d10182271c49e81b3079203fa060c7930215028e17a800b00ea038c35880030552064c1d1833300d600bc2f98455018a21a4051818b130624f40cb857b0036077c40b80c0818b0bd4005807501c61ac41548193074601ac0178795018a123438640c580060ccc2f9845508e203062f8813f060a18ac07c80fb0ca902f61c2800b0552000c04585f301760d0c14e85a309e2189a05dc08b004a1b3438f8003001608e405bc07b03fd0266001800b0f261b7403d823906b5022e1c2803b0016000c00482190ede184c045819305ea04ac035811f0a4e0e8c2968159088e018c139826f008226fc0e682150bbe0922045c03b0e620d8401d800b0882066413085fb0a4613fc43b4087870a12443b28d0d022e0bd400586130aaa00dc6ac4085870a002c248881d022e1d9409180798c260bd418483250b3e108c0d3806b0b9202bc0c7814b0589009e17a802680e305ec08b406781be1d2a005c903001500b612986fe804f061401640238b4618945028392804301dc0468666801f1234222400b92e60084005800f0abe0c8a010c973001e000c00482190326002c01080231072009c17880670fe6125440d84d513c6152429381f50479019e1c28071063a0052013c38514721e8a011c0cd032600ec34787f5092a1fa440e4021804e038c0b182b305ea00ec3d2812d10260ccc0338556801f002c00789f90005003e001800b039212440078021006a07042af886b004500d624d82348043008401a400f83921c1c00740218392220415d82d3012a122c24c838303421bec0104035800600240e486e5001f1264010400b800623ec00180090016003c10c803500f220e412986ff09c901e6191807703fa00ec066866706c1018624b8322806b000c004800b001e086401a883904a609b430c4035817e07f401d80cd0d1e1fd424a83bd1039003e21281c9001e00d43a28491038226f40e4849b00470b8c393400f8392000c29e83ad137a07f400480d300da008c0c2800f05e2018441c808b0f76094c6808359123626b4412839b0202123413280630fe6337c04283e480c301143de8d01192d015e0e98118808b094c151402380062cf42b9800900461f42005c00b070a000c004804500760c8c3e880770076125c40e808d078d01160058003039200d429d8573008a0136044876e808b094c026861a806b000c00487d10a7615cc011c25b0c2d002e1c2800b00461c5c4404023830a038c178876f04a60a1a007c7a504a6010a005c00300121f4405d80868007015c00180450016003c0118061038622cc0e1886b006a1c6c04c8078806b004c01a40618046000c0fe804500c21c7c3668a7d047221ac0ff40618046003c0018061016d023e0478538816f000c01181c3120a008c00582f103861c5c165406d838601b2011c003004602dc0548003008a002c007807513f600ba05bc0030046002c02380a98e3e025e3668238808f0bd41334023808a002c011804680f3004c10080a90735008e0078003001601140118013012e1c9c38f86cd014201e438d8201015200fc188830f020a089c1fe40a980260efa050c09510ea07fa04bc00f0006011400582f505e2025c5448859190502661558282812f0614009861307420d1401e849915620282023c013006a011c1528714806b011c0c283b28007011400580970132000c01a8015040213cc2104035801e126c0058045012e02640078731006a1dbc39882f50362038c3d282a5195200dc10981d310d202540784035812e0264005876f000601144358591005e08042d280d50dad000e04b8099001e070404b80990016011402480a90ede061400980b7000601240098185007e03f41d08c2b169e00d42d04003868a00f409383f1000502de01987a50386034c036c06d028102a60c2801305ea060c2d24099808a06e40054097801e025c248881c812f003c091800b008a025c1a6800f092205ca04bc2f5015e17240c783448067004c019406b80260a940f44003808a002c0098201041e0d1401e800280d31d94071879a808b01142124047873a011c1d2404d84ba048a023c18906890116022800f00d20114007849b02ae12b438c4045808e003c0268903008a19ac6544045870a345424c84ad00890136481804d0016011c02c809700d61fcc24689d110490136007800b008e0e1424c875f01c6108c0e48a1a808f240c007800b008e025c17881f901d6013424589c9104901360fb804c812f003c5dd8382808f002c023838500d612b43ab406b82ba013617881f90dae055453f8062808f07f4176800b006e0bd407182b30aaa044c49181f7095e178a016c049153d002e005800f008e0c32010c4910a21002e005802d001e0134010897300961cc2026c00b008e) (ReplayFast.packedGroup 6 0x260c00e80030be6006c6c1800d000a001c37287c10af6070c0538879057e0fb200ec017000e006c001800d000a1f44136800b12721ea415e81c3003a14fc22f82ce803b002c2b982da800f005c03b801b00060034002800b003a181400f80070042008c0a480e9047d008e001801700ee002c15680250666111c50484f1056d0086003801f003600740fe8aa3002e01dc00581d70006005c03b800b0c2605940128333088e05d450485a309e20dea003c01f0036007400b80770016070c003886b0f75007e018801d802e01dc005801d00c2008441c801f0c2604cc0128ab11b0d0086030801d002e002c009803b04da186c361822b1491007600b80770036002c24b83230042166c5dd801c8043005c00d81c31b1a125c1918b1900ee002c009801f04da186c019857302be1ac40db853f19460b3c1da80950136216c093812f093e090c08681510299007e001801b03861ef42ff82bd08b20b3a00dc003003e0034002801b0eb6005c0058021118a08fc05f83548043000c006800500361b9413b801f8016005c00d8003001a00143ad801f0f22125c191819b127211346a987a8803f000c00680050036086400b875b001624e43d48531114e270c24a84890f86008c3e4401b8036005c03b800b003e001c1c2401f8062006e00b800b003602d43b7401b802e002c0098807002e01dc005801300c20bd42d2801b057602bc19982d90166293c6c3401d8f4a09b403b80130f4a186c09886fc802f003400e86f70fb2005c2d581c3103a005429d800d00760a7c40d4017803a003400b881d0fb21bdc11c4017802e002c006801d0eca0a941848807037a1e6c6078868803b125c00e80a900c2007607b801d002e064c00580a5038600544f484f30b36291c3d2853b0ae608ac3b483191609007600e80170016011c03a88f9005d00760058017003a2a1c00d401d8326038c178860f0edd006e0c987570f4a0bd40574017801a045c00b801b014a21a4001800d000a01c200dc0170006003400286e50f82045c05285ab0386125410c87c311da1e4416782bf05820714324869b09121f241e280c9179a0d7200bc003001a0d5408b400d801a007404681c3175e19a4169400d803e0074006800300a6260c0c5857b08b61d0c55088cf0042005c00d8cc88043000c405885f0561007e006800300121f4412f801c801b0084006801e804b155c15640218042002c00f8193003a166c00a4021804200745dd83168043009400f8193003a07f400580210076184c08f80290d1e11042638261169e179c01c85a3069e0bc405d4029801600940108613003e064c00e81fd00520bc42a483b1020e06a2014c025003a00540058021003e064c08f803b003a07f41568557088e14b426381a304e9009600f801d0016070c5f88015028e13cc37f87a511da02544518bae804320e418484d517721a3200fc01d08aa070c00f8025005200ac01083cf0e0e1442015c01d003e00a404681c310d6002c012819f005600dc016871a806f0234005819f0696002c016c359029900ae00e801f0052002c01280130702026404189e88053070c5d7818b05a60b2c5508a19074e027415f86cd02d500965f8801c803f002c00f8025011620e4010801f0016022c41c801d005200542798359097201ba014c323013a002c045801d038623b43d2401f864600740e1800b004a007c16a8029005a0234015866f0f7900ae016839880530f3c00e8003170a070c1c08455002a02744358639059e1c2c2f682bf0a7614f42c0863b005200ac14085cd0c52189c0a28352803f0074191800b003e18e43d289e9013a0e6200ec003003a00dc02080a30eb5010600e8003006e002c020876f0be6172c08e4041861213545dc80b90c3500de00e8003006e014460c80030112002c00487d109aa22dc09081cd00821ea402a82f3010101563c8853108490106005800300be0c8411285cf0b3a119c18a8151053208c42cb80550081014600e8051000615fc175844a80a302b400180090fa2135411a800b00a216ec138861d0ae613e44ca405189aa017c1908995178206bc31682c2803f0c8c00185bb005a1e943de83490bfe32dc00f4037803a00dc05680310006002c00487d109aa014402f87a9017a000c00480670fa102f600182bd0bfe1e444e38945114e2a543e440ad803a02260188088814730640044037806e009601283228113000c005808901170c2437f4083812a04da03ec0030afe17cc00585a718a202b458d4037803a00c660c8002803b020c00e80a301a600dc1e7808b00061b543ae8455001608e44c182a1102204d4288807d017e15ec2c582c10eae1d6445283bb00620da424f8533164d020e00e80830eb502ee19a88128147007438a808300961d6a041c385006e022c00e86d50eba08e40104037803a000c045803701761b543ae800b061608e40618758806f02ec00e808b0daa1d743ad82390016004c060401d870a002c1548083003a155401b828908ae0f041d680cf0a7a06c44e08216803b02f404183850116028c00180cd079200740e880c5068230343908174803b000c00e80c508ea1f6c40840cd800617cc19d80c58006002c3c986dd04720a8406080310d61030e05f80d8818302fc08840a3814602f43c8808b0dca1f040628002817b020c005838505520bcc068808305e6)) (q (ReplayFast.packedGroup 5 0x6c40b588ec8023003400786f7000e000400284bd0b56304c043400f800e0014000800f05aa005c372801b0022005400c401b800208e400d4017801e001c00280010016038c2128017003a129400a8950803b005c0588005091600042bc88270df616aa00bc00108e227446808059002a0f3c0f0401180161b62007c0050706003c00380d300da1092007c0050706003c00280030002002c245842502be004401786df070a1264063401180060aec0058090801f0014001800113f20132003c005024600140018035001606e40008013012e1cc2000c00d000a000c003800107561f04004800f01a600440cb875d05760192007c003000e000401187c0800300340038117001606d400380030036260c003801b001e0014006804b0022000c00382350be6295400b849900021b52007c021000e006c2bf8519004a04e446d800305aa0074009800f046900960038cd88047013c0024021801a001c08b800b036a0084003801b000a000c0068117002629d404782348043001c00d800302be005c52a401d8b1615ec2b98003000a002c3e184730b46150c27a8c608037000c00487d0800f003400387d9000a006c04f801c8037001c1d387e30036007e5d7875c8037001c00d800501c6007624d871e8037000c2f980070f260eac4554017800a12ec25a80030be600342bd849901ae1a7a003c0070027126c0024007884a005c00d815705aa000c0058013001a061417884a5008a027c40d80690f6617fc57c8333000e0e6a00dc017001a006c00e87268037005c0058032802f1094005800d0006005c00d87270e3209742cf872f0a6207fa00dc425002e0014001800b00260e040068185013e1bdc3cd848b00da1d940438aad05ea01e42d28531018e074c3d983cf0aae016c01e807f0d69005e001800b002e1b3405b8730802f109400b800b0026061402480210036007c15d876f05ea1694199886301dd006e005801a803f000c2f9800b030a004c024803f07020aec2f8815f015601f41c2801f18d6009c641401f8016184c0028003091606140098049007e003425980cb14ea19e42b9858b003e169419982d90ffa024c229401f80161d6400f8b2680431094010806d0f490086212800b00260e040e1853b00da15fc021401f844e1b4c0e78246802f0034393879b00da005a00ec7310016028400186cd0016004c03d871b06b214cc00e8179031212e4031401d80ba00fc1e1812e803701ac3ab4017801a002c0358764801b12440024007801609ec2d0805717d5001600b800d000a002c039800d000a1f6437b8003000e01ec40e4007802e0034002800b04da0582002c003003a) (q (ReplayFast.packedGroup 2 0xea4001879300261c7c15d8baf0eba109409d8cd3179a108c3f04001800a000c00089f90011001e000800d0016001c0078117002e1e6c0348011002a129440e4017801a003c37b8117000e034c00280030002002c2458011084a01b40428765155a172c2d380c7054a0bd40e981df0ab62f8413185750b02) (ReplayFast.packedGroup 0 0x1000e0e9c3e0800300261c7c071801e8007000400387c1074e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292856 : (runProg 6 (evenMask 217) (s2292856,get4 s2292856 0) p2292856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h50 h52 h58 h59 h60 h64 h66 h73 h90 h113 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4118,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 Z1908 37),(R u57 Z3124 57)⟩,⟨(R u71 Z368 71),Z1189,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3524⟩,⟨Z628,(R (R Z1468 u30 30) u157 157),Z2411,Z3926⟩,⟨Z794,Z1606,(R u50 Z2765 50),Z4008⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4140,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1973 7) 37),Z3211⟩,⟨(R u26 Z456 26),Z1215,(R u37 Z2278 37),Z3666⟩,⟨Z683,Z1535,Z2470,Z3948⟩,⟨(R u1 Z819 1),(R Z1656 u128 128),(R Z2802 u114 114),Z4045⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1112,Z2054,Z3322⟩,⟨Z515,(R u57 (R u26 Z1245 26) 57),Z2348,Z3824⟩,⟨(R u7 Z722 7),Z1560,Z2594,Z3968⟩,⟨(R u26 Z878 26),Z1765,Z2847,Z4065⟩⟩,⟨⟨(R u71 Z332 71),(R u7 Z1148 7),Z2135,Z3420⟩,⟨Z575,Z1384,Z2373,Z3907⟩,⟨Z764,Z1584,(R u37 Z2710 37),Z3988⟩,⟨Z935,(R Z1868 u108 108),(R Z2906 u128 128),Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4124,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1000,(R u101 Z1933 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z389 1),Z1196,(R u60 (R u44 Z2226 44) 60),Z3551⟩,⟨(R (R Z646 u69 69) u73 73),(R Z1473 u157 157),Z2418,Z3932⟩,⟨Z798,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2769,Z4013⟩⟩,⟨⟨⟨Z153,Z4146,Z153,Z153⟩,Z1060,(R u101 (R u71 Z1999 71) 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z462,Z1221,(R u37 Z2291 37),Z3701⟩,⟨Z693,Z1542,(R Z2485 u128 128),Z3952⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 (R u1 Z1672 1) 37),Z2813,Z4050⟩⟩,⟨⟨(R u7 Z304 7),Z1125,Z2059,Z3327⟩,⟨Z529,(R u26 Z1296 26),Z2358,Z3867⟩,⟨(R u71 Z736 71),Z1566,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3972⟩,⟨(R u50 (R u26 Z882 26) 50),(R Z1813 u97 97),Z2858,Z4071⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z1163 71),(R (R Z2165 u105 105) u108 108),Z3445⟩,⟨Z586,(R (R Z1391 u89 89) u123 123),Z2378,Z3911⟩,⟨Z771,Z1589,(R u113 (R u101 Z2732 101) 113),Z3992⟩,⟨Z945,(R u37 Z1882 37),(R Z2910 u128 128),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4130,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1016,(R u101 Z1937 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z398 1),Z1201,(R u60 (R u44 Z2235 44) 60),Z3632⟩,⟨Z653,(R (R Z1496 u89 89) u125 125),Z2432,Z3938⟩,⟨Z802,Z1637,Z2777,Z4035⟩⟩,⟨⟨⟨Z184,Z4152,Z184,Z184⟩,(R Z1075 u69 69),Z2025,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R (R (R Z491 u66 66) u73 73) u90 90),Z1225,(R (R Z2325 u105 105) u125 125),Z3754⟩,⟨Z702,(R Z1552 u90 90),(R u121 (R u113 Z2529 113) 121),Z3958⟩,⟨Z864,(R u50 Z1726 50),Z2830,Z4055⟩⟩,⟨⟨(R u71 Z319 71),Z1129,(R u57 Z2080 57),Z3382⟩,⟨(R Z545 u73 73),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2365,Z3897⟩,⟨(R u71 Z745 71),Z1572,Z2680,Z3978⟩,⟨(R (R (R Z915 u66 66) u90 90) u114 114),(R u44 Z1820 44),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4077⟩⟩,⟨⟨(R u7 Z343 7),(R u71 Z1171 71),Z2170,Z3472⟩,⟨(R Z596 u108 108),Z1426,Z2382,Z3918⟩,⟨Z777,Z1594,(R u113 (R u101 Z2745 101) 113),Z3998⟩,⟨Z952,(R u101 Z1889 101),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4135,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1020,(R u101 Z1941 101),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R u26 Z446 26),Z1209,(R u60 (R u44 Z2240 44) 60),Z3645⟩,⟨Z665,Z1528,(R u44 Z2442 44),Z3943⟩,⟨Z806,Z1649,Z2793,Z4040⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4163,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1097 u30 30) u150 150),Z2049,(R (R Z3263 u123 123) u125 125)⟩,⟨Z503,Z1231,Z2339,Z3816⟩,⟨(R u7 Z713 7),Z1556,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3963⟩,⟨(R u26 Z869 26),Z1734,Z2837,Z4060⟩⟩,⟨⟨(R u71 Z327 71),(R u7 Z1139 7),Z2126,Z3388⟩,⟨(R u44 Z559 44),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2369,Z3901⟩,⟨(R u71 Z751 71),Z1580,(R (R Z2695 u114 114) u124 124),Z3983⟩,⟨Z924,Z1856,Z2888,Z4085⟩⟩,⟨⟨(R u71 Z364 71),Z1177,Z2188,Z3505⟩,⟨Z605,(R (R Z1443 u90 90) u124 124),Z2394,Z3922⟩,⟨Z787,Z1600,Z2757,Z4003⟩,⟨Z966,(R u101 Z1896 101),(R u57 Z3112 57),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4119,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 Z1910 37),Z3129⟩,⟨(R u71 Z369 71),Z1191,(R (R Z2222 u105 105) u123 123),Z3545⟩,⟨Z629,(R (R Z1469 u30 30) u157 157),Z2412,Z3929⟩,⟨Z795,Z1614,(R u50 Z2766 50),Z4009⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4142,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1051,(R u37 (R u7 Z1974 7) 37),Z3225⟩,⟨(R u26 Z457 26),Z1217,(R u37 Z2281 37),Z3670⟩,⟨Z685,Z1536,(R (R Z2482 u108 108) u128 128),Z3949⟩,⟨(R u1 Z823 1),(R Z1657 u128 128),Z2806,Z4046⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1118,Z2055,Z3323⟩,⟨Z519,(R u57 Z1248 57),Z2349,Z3825⟩,⟨(R u7 Z723 7),Z1562,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3969⟩,⟨(R u50 (R u26 Z879 26) 50),Z1773,Z2850,Z4067⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1149 7),(R (R Z2142 u58 58) u170 170),Z3424⟩,⟨Z577,(R Z1388 u89 89),Z2374,Z3908⟩,⟨Z765,Z1585,(R u37 Z2714 37),Z3989⟩,⟨Z938,(R Z1869 u108 108),(R Z2907 u128 128),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4125,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1002,(R u101 Z1934 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z392 1),Z1197,(R u60 (R u44 Z2229 44) 60),Z3609⟩,⟨(R (R Z647 u69 69) u73 73),Z1487,Z2420,Z3935⟩,⟨Z799,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u50 Z2770 50),Z4015⟩⟩,⟨⟨⟨Z155,Z4148,Z155,Z155⟩,Z1064,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z479,Z1222,(R u101 Z2304 101),Z3706⟩,⟨Z696,Z1546,(R (R Z2486 u108 108) u128 128),Z3953⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1677 1) 37),Z2815,Z4051⟩⟩,⟨⟨(R u7 Z305 7),Z1126,Z2060,Z3328⟩,⟨Z538,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2359,Z3868⟩,⟨(R u71 Z739 71),Z1568,(R u113 Z2636 113),Z3973⟩,⟨(R u50 (R u26 Z884 26) 50),(R Z1814 u97 97),Z2859,Z4072⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z1165 71),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3449⟩,⟨Z593,(R Z1392 u123 123),Z2379,Z3913⟩,⟨Z772,Z1590,(R u101 Z2736 101),Z3994⟩,⟨Z947,(R u37 Z1883 37),(R Z2911 u128 128),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4131,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1017,(R u101 Z1938 101),Z3204⟩,⟨(R u1 Z402 1),Z1202,(R u44 Z2236 44),Z3635⟩,⟨Z656,(R Z1497 u125 125),Z2434,Z3939⟩,⟨Z803,Z1640,Z2781,Z4036⟩⟩,⟨⟨⟨Z185,Z4158,Z185,Z185⟩,Z1076,Z2028,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z493,Z1226,Z2329,Z3756⟩,⟨Z704,Z1553,(R u121 (R u113 Z2532 113) 121),Z3959⟩,⟨Z865,(R u50 Z1728 50),Z2833,Z4056⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1132 7),Z2086,Z3384⟩,⟨Z546,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2366,Z3898⟩,⟨(R u71 Z746 71),Z1574,Z2683,Z3979⟩,⟨Z917,Z1822,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4078⟩⟩,⟨⟨(R u7 Z344 7),(R u71 Z1172 71),(R u44 Z2177 44),Z3475⟩,⟨(R Z597 u108 108),Z1428,Z2385,Z3919⟩,⟨Z778,Z1595,Z2753,Z4000⟩,⟨Z954,(R u101 Z1891 101),(R u57 Z3106 57),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4136,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1021,Z1958,(R (R Z3208 u125 125) u128 128)⟩,⟨(R u26 Z450 26),Z1210,(R u60 (R u44 Z2242 44) 60),Z3651⟩,⟨(R (R Z673 u30 30) u142 142),Z1529,(R u44 Z2448 44),Z3944⟩,⟨Z811,Z1653,Z2794,Z4041⟩⟩,⟨⟨⟨Z247,Z4164,Z247,Z247⟩,(R (R Z1098 u30 30) u150 150),Z2051,Z3317⟩,⟨Z505,(R u57 (R u26 Z1239 26) 57),Z2343,Z3820⟩,⟨(R u7 Z714 7),Z1557,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3964⟩,⟨(R u50 (R u26 Z873 26) 50),Z1749,Z2839,Z4061⟩⟩,⟨⟨(R u71 Z328 71),(R u7 Z1143 7),(R u44 Z2128 44),Z3390⟩,⟨(R (R Z567 u28 28) u140 140),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2370,Z3902⟩,⟨Z754,Z1581,(R (R Z2697 u114 114) u124 124),Z3984⟩,⟨Z926,Z1857,Z2889,Z4087⟩⟩,⟨⟨(R u71 Z365 71),Z1182,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3506⟩,⟨Z609,(R (R Z1444 u90 90) u124 124),Z2401,Z3923⟩,⟨Z788,Z1603,(R u50 Z2758 50),Z4005⟩,⟨Z969,(R u101 Z1901 101),(R u57 Z3116 57),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4122,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u37 Z1911 37),Z3158⟩,⟨(R u71 Z370 71),Z1193,(R u44 Z2224 44),Z3547⟩,⟨Z635,(R (R Z1470 u30 30) u157 157),Z2414,Z3930⟩,⟨Z796,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2767,Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4143,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1054,(R u101 (R u71 Z1988 71) 101),Z3231⟩,⟨(R u26 Z459 26),Z1219,(R u37 Z2285 37),Z3692⟩,⟨Z687,Z1540,(R Z2483 u108 108),Z3950⟩,⟨(R u65 Z840 65),(R Z1658 u128 128),Z2808,Z4048⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1123,Z2056,Z3324⟩,⟨Z525,(R u57 Z1250 57),Z2351,Z3854⟩,⟨(R u7 Z725 7),Z1563,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3970⟩,⟨(R u50 Z880 50),Z1787,Z2853,Z4069⟩⟩,⟨⟨Z334,(R u71 Z1158 71),Z2161,Z3427⟩,⟨Z580,(R (R Z1389 u89 89) u123 123),Z2375,Z3909⟩,⟨Z768,Z1586,(R u37 Z2716 37),Z3990⟩,⟨Z940,(R Z1870 u108 108),Z2908,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4128,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1004,(R u101 Z1935 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z395 1),Z1199,(R u60 (R u44 Z2231 44) 60),Z3610⟩,⟨(R (R Z651 u69 69) u73 73),(R Z1494 u89 89),Z2427,Z3936⟩,⟨Z800,Z1633,(R u50 Z2771 50),Z4016⟩⟩,⟨⟨⟨Z163,Z4149,Z163,Z163⟩,Z1067,Z2011,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z487 u66 66) u73 73) u90 90),Z1223,(R u101 Z2311 101),Z3746⟩,⟨Z699,(R Z1547 u90 90),(R (R Z2487 u108 108) u128 128),Z3955⟩,⟨(R u113 (R u65 Z853 65) 113),Z1712,Z2824,Z4053⟩⟩,⟨⟨(R u7 Z314 7),Z1127,(R u57 Z2067 57),Z3352⟩,⟨(R Z540 u73 73),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2361,Z3895⟩,⟨(R u71 Z740 71),Z1569,(R Z2645 u123 123),Z3975⟩,⟨Z891,(R Z1817 u97 97),Z2863,Z4074⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z1167 71),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3469⟩,⟨(R Z594 u108 108),(R (R Z1393 u89 89) u123 123),Z2380,Z3915⟩,⟨Z774,Z1591,(R u113 (R u101 Z2738 101) 113),Z3995⟩,⟨Z948,(R u37 Z1885 37),(R u57 Z2925 57),Z4106⟩⟩⟩,⟨⟨⟨⟨Z88,Z4132,Z88,Z88⟩,Z1018,(R u101 Z1939 101),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z440,Z1203,(R u60 (R u44 Z2237 44) 60),Z3641⟩,⟨Z659,(R (R Z1498 u89 89) u125 125),Z2435,Z3940⟩,⟨Z804,Z1644,Z2783,Z4038⟩⟩,⟨⟨⟨Z186,Z4160,Z186,Z186⟩,Z1080,Z2031,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z496,Z1227,Z2332,Z3757⟩,⟨(R u7 Z707 7),Z1554,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3960⟩,⟨(R u26 Z866 26),(R u50 Z1729 50),Z2834,Z4057⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1135 7),Z2117,Z3385⟩,⟨(R u44 Z553 44),Z1341,Z2367,Z3899⟩,⟨(R u71 Z748 71),Z1577,Z2692,Z3980⟩,⟨Z919,Z1845,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4079⟩⟩,⟨⟨(R u71 Z361 71),(R u71 Z1174 71),Z2183,Z3500⟩,⟨(R Z598 u108 108),Z1437,Z2388,Z3920⟩,⟨Z780,Z1597,(R u50 Z2754 50),Z4001⟩,⟨Z958,(R u101 Z1892 101),(R u57 Z3110 57),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4138,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1022,(R u37 (R u7 Z1962 7) 37),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u26 Z452 26),Z1212,(R u60 (R u44 Z2243 44) 60),Z3663⟩,⟨(R (R Z678 u30 30) u142 142),Z1530,Z2463,Z3945⟩,⟨(R u1 Z814 1),(R Z1654 u128 128),Z2795,Z4042⟩⟩,⟨⟨⟨Z287,Z4167,Z287,Z287⟩,Z1105,Z2052,Z3319⟩,⟨Z509,(R u57 (R u26 Z1242 26) 57),Z2345,Z3821⟩,⟨(R u7 Z716 7),Z1558,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3965⟩,⟨(R u26 Z875 26),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2841,Z4063⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1145 7),(R u44 Z2130 44),Z3412⟩,⟨Z573,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2371,Z3905⟩,⟨Z758,Z1582,Z2700,Z3985⟩,⟨Z928,(R Z1865 u108 108),Z2895,Z4089⟩⟩,⟨⟨(R u71 Z366 71),Z1184,(R (R Z2218 u105 105) u108 108),Z3519⟩,⟨(R Z621 u5 5),(R (R Z1446 u90 90) u124 124),Z2404,Z3924⟩,⟨Z790,Z1604,Z2762,Z4006⟩,⟨Z970,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3117 57),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4123,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u37 Z1913 37),Z3166⟩,⟨Z386,Z1195,(R u44 Z2225 44),Z3548⟩,⟨Z641,(R (R Z1472 u30 30) u157 157),Z2415,Z3931⟩,⟨Z797,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2768,Z4012⟩⟩,⟨⟨⟨Z141,Z4145,Z141,Z141⟩,Z1058,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u26 Z460 26),Z1220,(R u37 Z2287 37),Z3699⟩,⟨Z690,Z1541,(R (R Z2484 u108 108) u128 128),Z3951⟩,⟨(R u65 Z843 65),(R u37 (R u1 Z1666 1) 37),Z2811,Z4049⟩⟩,⟨⟨(R u7 Z303 7),Z1124,Z2057,Z3325⟩,⟨Z526,(R u57 Z1251 57),Z2356,Z3866⟩,⟨(R Z728 u143 143),Z1565,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3971⟩,⟨(R u26 Z881 26),Z1799,Z2855,Z4070⟩⟩,⟨⟨(R u7 Z337 7),(R u71 Z1161 71),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3443⟩,⟨Z584,(R (R Z1390 u89 89) u123 123),Z2376,Z3910⟩,⟨Z770,Z1588,(R u101 Z2729 101),Z3991⟩,⟨Z943,(R u37 Z1874 37),(R Z2909 u128 128),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4129,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1012,(R u101 Z1936 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u1 Z396 1),Z1200,(R u60 (R u44 Z2233 44) 60),Z3613⟩,⟨Z652,(R (R Z1495 u89 89) u125 125),Z2430,Z3937⟩,⟨Z801,Z1634,Z2773,Z4034⟩⟩,⟨⟨⟨Z164,Z4151,Z164,Z164⟩,(R Z1072 u69 69),Z2023,Z3257⟩,⟨(R (R (R Z490 u66 66) u73 73) u90 90),Z1224,(R u101 Z2317 101),Z3752⟩,⟨Z701,(R Z1551 u90 90),(R u121 (R u113 Z2525 113) 121),Z3956⟩,⟨(R u113 (R u65 Z856 65) 113),(R u50 Z1724 50),Z2829,Z4054⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1128,(R u57 Z2076 57),Z3353⟩,⟨(R Z541 u73 73),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2362,Z3896⟩,⟨(R u71 Z742 71),Z1571,Z2679,Z3976⟩,⟨(R (R (R Z914 u66 66) u90 90) u114 114),Z1818,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4075⟩⟩,⟨⟨(R u7 Z342 7),(R u71 Z1169 71),(R (R Z2168 u105 105) u122 122),Z3470⟩,⟨(R Z595 u108 108),Z1425,Z2381,Z3916⟩,⟨Z775,Z1592,(R u101 Z2742 101),Z3997⟩,⟨Z950,(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4133,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1019,(R u101 Z1940 101),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u26 Z443 26),Z1205,(R u60 (R u44 Z2239 44) 60),Z3644⟩,⟨Z663,(R (R Z1499 u89 89) u125 125),Z2439,Z3941⟩,⟨Z805,Z1646,Z2788,Z4039⟩⟩,⟨⟨⟨Z187,Z4161,Z187,Z187⟩,Z1083,Z2033,(R (R Z3262 u123 123) u128 128)⟩,⟨Z499,Z1228,Z2335,Z3813⟩,⟨(R u7 Z710 7),Z1555,(R u50 Z2560 50),Z3961⟩,⟨(R u50 Z868 50),(R u50 Z1732 50),Z2836,Z4058⟩⟩,⟨⟨(R u71 Z322 71),(R u7 Z1137 7),(R u44 Z2121 44),Z3386⟩,⟨Z557,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2368,Z3900⟩,⟨(R u71 Z749 71),Z1579,(R (R Z2694 u114 114) u124 124),Z3982⟩,⟨Z922,Z1848,Z2886,Z4082⟩⟩,⟨⟨(R u71 Z362 71),(R u71 Z1175 71),Z2185,Z3501⟩,⟨Z599,(R (R Z1442 u90 90) u124 124),Z2392,Z3921⟩,⟨Z785,Z1598,Z2755,Z4002⟩,⟨Z961,(R u101 Z1895 101),(R u57 Z3111 57),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4139,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1023,(R u37 (R u7 Z1971 7) 37),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u26 Z454 26),Z1213,Z2276,Z3665⟩,⟨Z681,Z1534,Z2465,Z3946⟩,⟨(R u1 Z817 1),(R Z1655 u128 128),Z2799,Z4043⟩⟩,⟨⟨Z293,Z1108,Z2053,Z3321⟩,⟨Z512,(R u57 (R u26 Z1244 26) 57),Z2346,Z3823⟩,⟨(R u7 Z720 7),Z1559,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3966⟩,⟨(R u50 Z877 50),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2843,Z4064⟩⟩,⟨⟨(R u71 Z331 71),(R u7 Z1146 7),(R u44 Z2132 44),Z3415⟩,⟨Z574,Z1373,Z2372,Z3906⟩,⟨Z761,Z1583,(R u37 Z2703 37),Z3987⟩,⟨Z932,(R Z1866 u108 108),Z2897,Z4093⟩⟩,⟨⟨(R u71 Z367 71),Z1187,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3521⟩,⟨(R Z625 u5 5),Z1447,Z2409,Z3925⟩,⟨Z791,Z1605,(R u50 Z2764 50),Z4007⟩,⟨Z971,Z1905,(R u57 Z3118 57),Z4117⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292856 ok2292856)
