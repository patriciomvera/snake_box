import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117659287601196) (lf 155653) (lf 155653)) (lf 3959840787) (lf 12839366271999406669900) (lf 3162383)) (node (node (lf 1695919) (lf 136352864600136) (lf 1695919) (lf 1695919)) (lf 106115691405471) (lf 55531981545509) (lf 3375425)) (node (lf 14832378013) (lf 8560262138234951729288) (lf 8389500973) (lf 3441003)) (node (lf 6715398561535624495238) (lf 8043744303020015894674) (lf 2056315) (lf 15436144742))) (node (node (node (lf 4630585349) (lf 125356540198966) (lf 4630585349) (lf 4630585349)) (lf 12953510057) (lf 139103053652125) (lf 3490073)) (node (node (lf 1269907) (lf 123159530176596) (lf 1269907) (lf 1269907)) (lf 581699) (lf 56631493189671) (lf 3490121)) (node (lf 14966579355) (lf 1925339) (lf 1957999) (lf 3473785)) (node (lf 102816082649251) (lf 1540278906820018198) (lf 68727732019293) (lf 116558433779736))) (node (node (node (lf 40133852209157) (lf 13087801408) (lf 40133852209157) (lf 40133852209157)) (lf 138001260044443) (lf 1004422578034032798) (lf 3227943)) (node (node (lf 30238650343447) (lf 136354877866086) (lf 30238650343447) (lf 30238650343447)) (lf 97926681079912863791333380) (lf 136904835915977) (lf 3359063)) (node (lf 106113677893785) (lf 15906480269) (lf 202317522370640) (lf 3473791)) (node (lf 909359) (lf 119311441666201) (lf 8255299647) (lf 1695900))) (node (node (node (lf 95118293049477) (lf 14228676692) (lf 95118293049477) (lf 95118293049477)) (lf 35738356244535) (lf 6913040483) (lf 3408183)) (node (lf 1261025489527685128) (lf 7896134315035445444742) (lf 16846266603) (lf 3408225)) (node (lf 55528357437477) (lf 6510223377) (lf 16712130775) (lf 1597447)) (node (lf 532527) (lf 16846135515) (lf 3219847) (lf 13892911144)))) (node (node (node (node (lf 1106053) (lf 136350985551916) (lf 1106053) (lf 1106053)) (lf 34638307581975) (lf 139103053766869) (lf 3293455)) (node (node (lf 139273) (lf 14362992726) (lf 139273) (lf 139273)) (lf 864796144299327646) (lf 13134568224772871192612) (lf 3522881)) (node (lf 2214846487) (lf 745551) (lf 59930162339885) (lf 3441009)) (node (lf 2751766537) (lf 186922681647172) (lf 8389615675) (lf 16912539772))) (node (node (node (lf 1613957) (lf 105565599039546) (lf 1613957) (lf 1613957)) (lf 2040001) (lf 6510338139) (lf 3277083)) (node (node (lf 1745043) (lf 138552693194836) (lf 1745043) (lf 1745043)) (lf 1630403) (lf 1612345298024710182) (lf 3260747)) (node (lf 35736342749209) (lf 6241787981) (lf 909415) (lf 3219847)) (node (lf 1417261) (lf 9076798002144061571270) (lf 1711436586065690684) (lf 126454038577176))) (node (node (node (lf 40134926016521) (lf 116561118134336) (lf 40134926016521) (lf 40134926016521)) (lf 137451504222362) (lf 53332555735073) (lf 3457321)) (node (lf 47832446984211) (lf 117111478853765) (lf 128108474212521) (lf 3359067)) (node (lf 123708011454609) (lf 778319) (lf 811091) (lf 1277959)) (node (lf 7449600047) (lf 136904298930377) (lf 210014908956734) (lf 15302099044))) (node (node (node (lf 647185) (lf 15033983072) (lf 647185) (lf 647185)) (lf 4362592303) (lf 6913024035) (lf 3522871)) (node (lf 32437673615379) (lf 40136939708425) (lf 9224444023324234498218) (lf 3539297)) (node (lf 1368103) (lf 1728595) (lf 16577650871) (lf 1695751)) (node (lf 4362444817) (lf 14967070875) (lf 3285391) (lf 125355600674856)))) (node (node (node (node (lf 1335431) (lf 12214362166) (lf 1335431) (lf 1335431)) (lf 1396149973036613654) (lf 139103322218709) (lf 3211543)) (node (node (lf 663569) (lf 15302516836) (lf 663569) (lf 663569)) (lf 35738356260897) (lf 1062977070778040516) (lf 3227973)) (node (lf 6375596059) (lf 1695949) (lf 139104127639725) (lf 3391859)) (node (lf 58827831861283) (lf 14295916741) (lf 8255266875) (lf 100065759117336))) (node (node (node (lf 319495) (lf 13893058618) (lf 319495) (lf 319495)) (lf 12953395353) (lf 6376087639) (lf 3178785)) (node (node (lf 1286277) (lf 136353804124246) (lf 1286277) (lf 1286277)) (lf 46734412161093) (lf 9076870068535266394278) (lf 3211601)) (node (lf 53328528744465) (lf 7315628109) (lf 7449960495) (lf 3441021)) (node (lf 130303739125901) (lf 9076798002144061472918) (lf 141304224768221) (lf 11544002604))) (node (node (node (lf 110510650499205) (lf 126456722931776) (lf 110510650499205) (lf 110510650499205)) (lf 68723839311917) (lf 1585320401323032608) (lf 3260715)) (node (lf 118207768879251) (lf 7822338331541218279556) (lf 7449976939) (lf 3162463)) (node (lf 2886000675) (lf 1827023) (lf 2056439) (lf 11543085063)) (node (lf 12819226791) (lf 1794139) (lf 141304224751809) (lf 94569274638376))) (node (node (node (lf 9961593105864873607174) (lf 15436636262) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228341815) (lf 15772459235) (lf 3178813)) (node (lf 120409073885339) (lf 1477224663142137864) (lf 7315742765) (lf 3391845)) (node (lf 56628540153895) (lf 6107619411) (lf 3080313) (lf 14228185172)) (node (lf 532521) (lf 1810525) (lf 3416479) (lf 100067101294636)))) (node (node (node (node (lf 873787397950718084) (lf 13893025846) (lf 873787397950718084) (lf 873787397950718084)) (lf 1581239) (lf 139103322218653) (lf 3375385)) (node (node (lf 3422740499) (lf 16644694136) (lf 3422740499) (lf 3422740499)) (lf 17248559265) (lf 129757943210180) (lf 3375433)) (node (lf 86441664369572614550798358) (lf 1794255) (lf 139104127393965) (lf 3375481)) (node (lf 102816082665643) (lf 47834326425623) (lf 16980598971) (lf 13087473688))) (node (node (node (lf 1368199) (lf 126456320278586) (lf 1368199) (lf 1368199)) (lf 94905178124558541550665770) (lf 123710025195735) (lf 3326241)) (node (node (lf 1237015) (lf 136354475212896) (lf 1237015) (lf 1237015)) (lf 46734143692805) (lf 9076870067985174806694) (lf 3375445)) (node (lf 10625756950164884619280) (lf 14832738501) (lf 7449976913) (lf 3359103)) (node (lf 15839109260) (lf 123709622509769) (lf 140754468946140) (lf 1278019))) (node (node (node (lf 6198790635083801870468) (lf 1695811) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11658900736126696767532) (lf 9445746397716005126304) (lf 3178801)) (node (lf 18143619768329) (lf 98530627489893313900199942) (lf 7181459499) (lf 3293535)) (node (lf 15235113123) (lf 6510223437) (lf 2056403) (lf 12482723847)) (node (lf 4362461229) (lf 6376087579) (lf 141303889002688) (lf 11274838056))) (node (node (node (lf 1302663) (lf 16913031292) (lf 1302663) (lf 1302663)) (lf 4228309023) (lf 15772442787) (lf 3309885)) (node (lf 10805813403) (lf 119310502109321) (lf 8389501029) (lf 3424615)) (node (lf 88859811120685952352403462) (lf 14698586323) (lf 17249018089) (lf 15033491552)) (node (lf 3959873587) (lf 53332555767885) (lf 3383707) (lf 13087637548))))) (node (node (node (node (node (lf 286725) (lf 123156845821996) (lf 286725) (lf 286725)) (lf 1499191) (lf 12839492374438441861196) (lf 3211535)) (node (node (lf 927837191354318982) (lf 138551887888456) (lf 927837191354318982) (lf 927837191354318982)) (lf 105015911309487) (lf 1603340847750594628) (lf 3408193)) (node (lf 14832345229) (lf 647245) (lf 7315497005) (lf 3285391)) (node (lf 1384489) (lf 1744981) (lf 1024123) (lf 16643981319))) (node (node (node (lf 4630814725) (lf 126456051843126) (lf 4630814725) (lf 4630814725)) (lf 12282306713) (lf 8265136760400524181660) (lf 3522841)) (node (node (lf 10403111059) (lf 125358553464916) (lf 10403111059) (lf 10403111059)) (lf 680003) (lf 61029808136231) (lf 3162443)) (node (lf 14966579351) (lf 1053962173398220994) (lf 7449960551) (lf 3506553)) (node (lf 129205167055019) (lf 1540282755446259734) (lf 68727731888189) (lf 117657945423896))) (node (node (node (lf 40134925950981) (lf 109964048269376) (lf 40134925950981) (lf 40134925950981)) (lf 104466155389082) (lf 1843297) (lf 3260711)) (node (node (lf 47830836387863) (lf 138553901154406) (lf 47830836387863) (lf 47830836387863)) (lf 117111747322053) (lf 128108608430249) (lf 3408215)) (node (lf 106113677893777) (lf 1695823) (lf 1007715) (lf 3539327)) (node (lf 7449468971) (lf 123709622493385) (lf 7449862207) (lf 14228357204))) (node (node (node (lf 112711552966797) (lf 14362001475) (lf 112711552966797) (lf 112711552966797)) (lf 35738356244511) (lf 7181475939) (lf 3424567)) (node (lf 153933775577096) (lf 8486430125394151096454) (lf 15906726059) (lf 3440993)) (node (lf 55528088969221) (lf 101553310987325458780586000) (lf 16712130743) (lf 1105987)) (node (lf 4362444841) (lf 14832853147) (lf 3227907) (lf 116559507521576)))) (node (node (node (node (lf 1204357) (lf 138550008840236) (lf 1204357) (lf 1204357)) (lf 1396149973036711974) (lf 121510733455517) (lf 3326223)) (node (node (lf 5435957257) (lf 15033172047) (lf 5435957257) (lf 5435957257)) (lf 864796144030826654) (lf 1603340847750348836) (lf 3547567)) (node (lf 4228128799) (lf 876623) (lf 68726792233005) (lf 3457393)) (node (lf 1333088032240467976) (lf 1531274456545771588) (lf 1007723) (lf 10470227992))) (node (node (node (lf 1105927) (lf 12482797626) (lf 1105927) (lf 1105927)) (lf 1384601) (lf 6510338135) (lf 3326235)) (node (node (lf 1286297) (lf 123159664394326) (lf 1286297) (lf 1286297)) (lf 1728707) (lf 1612349146650951718) (lf 3293515)) (node (lf 53328528793625) (lf 7315529805) (lf 7449927727) (lf 3375485)) (node (lf 4094009381) (lf 8191327264458147414166) (lf 1711436586065559612) (lf 136349643374616))) (node (node (node (lf 40134926082057) (lf 117660629778496) (lf 40134926082057) (lf 40134926082057)) (lf 35738222026797) (lf 1585320401457348688) (lf 3522857)) (node (lf 47832447049751) (lf 125907571875973) (lf 1117020816129196200) (lf 3178845)) (node (lf 1335331) (lf 909391) (lf 811059) (lf 1278087)) (node (lf 11745452199) (lf 9150593986187843240088) (lf 210014103650366) (lf 15436316774))) (node (node (node (lf 385055) (lf 15301640259) (lf 385055) (lf 385055)) (lf 4362592287) (lf 7181459491) (lf 3359035)) (node (lf 1270064574955216914) (lf 1477224663142154308) (lf 1941613) (lf 3228003)) (node (lf 30239321546787) (lf 5839167571) (lf 2039929) (lf 1105999)) (node (lf 532525) (lf 14698569883) (lf 3293443) (lf 126455112319016)))) (node (node (node (node (lf 1335443) (lf 13087719478) (lf 1335443) (lf 1335443)) (lf 16577454263) (lf 123709890928797) (lf 3227927)) (node (node (lf 14026940553) (lf 15435874383) (lf 14026940553) (lf 14026940553)) (lf 1441187619047702560) (lf 129757943210210) (lf 3211591)) (node (lf 4228112407) (lf 1679555) (lf 139104127590605) (lf 3424627)) (node (lf 10994520702001000833058) (lf 14832804037) (lf 8255135803) (lf 102264782405656))) (node (node (node (lf 581639) (lf 116560715481146) (lf 581639) (lf 581639)) (lf 16711688361) (lf 6376087583) (lf 3211553)) (node (node (lf 1745053) (lf 138552827412566) (lf 1745053) (lf 1745053)) (lf 55530505183301) (lf 8781695141208057757862) (lf 3260753)) (node (lf 53330676293657) (lf 6241755149) (lf 7449927727) (lf 3473789)) (node (lf 11611226252) (lf 9076798001593970114710) (lf 141304224653533) (lf 12215091254))) (node (node (node (lf 110511187370117) (lf 136352327729216) (lf 110511187370117) (lf 110511187370117)) (lf 1423172670715281452) (lf 141302345490641) (lf 3309867)) (node (lf 6715326495144419672198) (lf 8412634141899923931268) (lf 7315742763) (lf 3211615)) (node (lf 6644097059) (lf 1958095) (lf 2023651) (lf 11543830572)) (node (lf 16040452263) (lf 6376104027) (lf 141304224555201) (lf 100066832859176))) (node (node (node (lf 1187975) (lf 16643981379) (lf 1187975) (lf 1187975)) (lf 4228341807) (lf 15369789603) (lf 3195197)) (node (lf 120409073868947) (lf 128106595147973) (lf 68726792478821) (lf 3424613)) (node (lf 56628540137507) (lf 5839151123) (lf 3080313) (lf 14362001415)) (node (lf 335889) (lf 53332555817045) (lf 3449251) (lf 102266124582956)))) (node (node (node (node (lf 1089541) (lf 116560447045686) (lf 1089541) (lf 1089541)) (lf 1499305) (lf 139103053717709) (lf 3408153)) (node (node (lf 5570224147) (lf 16912449615) (lf 5570224147) (lf 5570224147)) (lf 140750441922720) (lf 1892455) (lf 3408201)) (node (lf 12819112095) (lf 1925327) (lf 1135037413930598604) (lf 3408249)) (node (lf 102815948431523) (lf 52232641372183) (lf 16846250171) (lf 109961363914776))) (node (node (node (lf 1630343) (lf 136351925076026) (lf 1630343) (lf 1630343)) (lf 94905178124558541550665754) (lf 123710025195679) (lf 3227941)) (node (node (lf 17044108140563) (lf 138553498501216) (lf 17044108140563) (lf 17044108140563)) (lf 55531042086981) (lf 136904835916005) (lf 3391829)) (node (lf 10625756967207516225552) (lf 15906480325) (lf 909421) (lf 3383707)) (node (lf 1433647) (lf 136904298930391) (lf 139105000063196) (lf 1597596))) (node (node (node (lf 1207006482650996740) (lf 1597519) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1423205656064114732) (lf 9445746397715736690848) (lf 3211569)) (node (lf 1261025489527685128) (lf 98531217785703672605851654) (lf 109412288176133265261609002) (lf 3318163)) (node (lf 124256223805603) (lf 6510223433) (lf 1859795) (lf 12483354682)) (node (lf 385069) (lf 104576584825608357357961242) (lf 3162371) (lf 13087604776))) (node (node (node (lf 1433735) (lf 116561655005256) (lf 1433735) (lf 1433735)) (lf 96111964126363120197550110) (lf 8634112179769926238370) (lf 3326269)) (node (lf 10537361549) (lf 128107668971721) (lf 7315693645) (lf 3457383)) (node (lf 96218610196643) (lf 14295916691) (lf 17249018073) (lf 15301640199)) (node (lf 3691405347) (lf 68725987057749) (lf 3178761) (lf 109962706092076))))) (node (node (node (node (node (lf 286739) (lf 125355869110316) (lf 286739) (lf 286739)) (lf 34638307680295) (lf 139103322218715) (lf 3244303)) (node (node (lf 1187857) (lf 14227767375) (lf 1187857) (lf 1187857)) (lf 105015911309471) (lf 1603340847750594596) (lf 3440961)) (node (lf 990879889489084556) (lf 745549) (lf 68726792429645) (lf 3375473)) (node (lf 22542605918217) (lf 1531274456545771588) (lf 8389615723) (lf 16644104312))) (node (node (node (lf 1155205) (lf 136351656640566) (lf 1155205) (lf 1155205)) (lf 1581225) (lf 1826911) (lf 3195163)) (node (node (lf 1253523) (lf 126458065109076) (lf 1253523) (lf 1253523)) (lf 811075) (lf 1612349146651181126) (lf 3195211)) (node (lf 8191210140627843104918) (lf 1679437) (lf 909419) (lf 3539321)) (node (lf 129205167022243) (lf 119311441748167) (lf 68726792364093) (lf 123155503644696))) (node (node (node (lf 22541666230281) (lf 12885549120) (lf 22541666230281) (lf 22541666230281)) (lf 137451705688234) (lf 53332690051153) (lf 3309863)) (node (node (lf 47832447000599) (lf 138555109113976) (lf 47832447000599) (lf 47832447000599)) (lf 125907840344261) (lf 136904835899593) (lf 3424599)) (node (lf 123705863938193) (lf 663631) (lf 1007699) (lf 10200743943)) (node (lf 4228243495) (lf 136904298930389) (lf 210014909087838) (lf 14362574934))) (node (node (node (lf 918820095555379332) (lf 14362894422) (lf 918820095555379332) (lf 918820095555379332)) (lf 4362592315) (lf 6778806307) (lf 3473719)) (node (lf 1777817) (lf 1646665) (lf 16040943787) (lf 3490145)) (node (lf 55528357404677) (lf 123709085524113) (lf 16577781975) (lf 1597575)) (node (lf 3020234769) (lf 14967070931) (lf 3252619) (lf 117659019165736)))) (node (node (node (node (lf 1597573) (lf 102266795671606) (lf 1597573) (lf 1597573)) (lf 1396149973036711958) (lf 139103053766813) (lf 3358995)) (node (node (lf 270353) (lf 15034081376) (lf 270353) (lf 270353)) (lf 1581121) (lf 130307497681093) (lf 3178821)) (node (lf 6375612447) (lf 876635) (lf 139104127639781) (lf 3482023)) (node (lf 15637749927) (lf 186923151433796) (lf 1007707) (lf 92369177608216))) (node (node (node (lf 73735) (lf 13087752250) (lf 73735) (lf 73735)) (lf 2039977) (lf 53332690001951) (lf 3490079)) (node (node (lf 1253509) (lf 125358687682646) (lf 1253509) (lf 1253509)) (lf 1859779) (lf 128108608413863) (lf 3342667)) (node (lf 53330676293663) (lf 6241755205) (lf 909359) (lf 3391869)) (node (lf 7315365933) (lf 9076798002144061571222) (lf 1711436585126035516) (lf 138548666662936))) (node (node (node (lf 79790579942186610048679940) (lf 123158187999296) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 68723839311931) (lf 1585320401457348640) (lf 3162411)) (node (lf 84023517438318590189256710) (lf 125908377247941) (lf 1117020815994978472) (lf 3195229)) (node (lf 2617548835) (lf 1712335) (lf 679987) (lf 11274616839)) (node (lf 12819226795) (lf 9150593986187843141784) (lf 1720442135247568958) (lf 16644276344))) (node (node (node (lf 647199) (lf 15302418532) (lf 647199) (lf 647199)) (lf 34638576148527) (lf 106993846205060452603936802) (lf 3391803)) (node (lf 102815008792731) (lf 1477220814650114056) (lf 7315742821) (lf 3309923)) (node (lf 30239724216359) (lf 6107603027) (lf 3080313) (lf 1695879)) (node (lf 368657) (lf 16846119067) (lf 3326211) (lf 136350717116456)))) (node (node (node (node (lf 1597587) (lf 109963377180726) (lf 1597587) (lf 1597587)) (lf 16577388711) (lf 139103322218701) (lf 3277079)) (node (node (lf 936836693155217544) (lf 15436734566) (lf 936836693155217544) (lf 936836693155217544)) (lf 12953575585) (lf 127558718603460) (lf 3227975)) (node (lf 6375596055) (lf 1794253) (lf 139104127590573) (lf 3539315)) (node (lf 10994736874783114616866) (lf 990910679573217476) (lf 16980599019) (lf 105563317338136))) (node (node (node (lf 1122439) (lf 123157785346106) (lf 1122439) (lf 1122439)) (lf 1116998272919339160) (lf 6376054815) (lf 3277089)) (node (node (lf 1745029) (lf 125359358771296) (lf 1745029) (lf 1745029)) (lf 42336097181701) (lf 9076843046387410583718) (lf 3342673)) (node (lf 53330676293649) (lf 14832771277) (lf 131407344681134) (lf 3506557)) (node (lf 15839109290) (lf 123709622509781) (lf 1153060609606910172) (lf 12483526714))) (node (node (node (lf 110512261111941) (lf 138551351017536) (lf 110512261111941) (lf 110512261111941)) (lf 11658900736126696767532) (lf 8302034753247350751392) (lf 3326251)) (node (lf 7896026202252887867526) (lf 1630279) (lf 7449960547) (lf 3244383)) (node (lf 11476983971) (lf 53331750395977) (lf 2023635) (lf 12214255623)) (node (lf 16040583343) (lf 6241869851) (lf 141304157634784) (lf 102265856147496))) (node (node (node (lf 1302673) (lf 16644595832) (lf 1302673) (lf 1302673)) (lf 4228341791) (lf 15772475619) (lf 3244349)) (node (lf 981871590655615122) (lf 128107668906183) (lf 59930565189677) (lf 3457381)) (node (lf 56628540203047) (lf 102157552558725185994768402) (lf 3080313) (lf 14362402902)) (node (lf 532497) (lf 68725987057755) (lf 3482023) (lf 105564659515436)))) (node (node (node (node (lf 872488965) (lf 117659958689846) (lf 872488965) (lf 872488965)) (lf 1499289) (lf 121510330736797) (lf 3424537)) (node (node (lf 10109185075051814371347) (lf 16913129596) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 1597507) (lf 61029808365639) (lf 3424585)) (node (lf 10671579287) (lf 1794243) (lf 1067481769849749676) (lf 3424633)) (node (lf 129204227498147) (lf 1540282755446358086) (lf 16846119099) (lf 10201194520))) (node (node (node (lf 1122313) (lf 138550948364346) (lf 1122313) (lf 1122313)) (lf 94905178115550791936065562) (lf 123710025162911) (lf 3309861)) (node (node (lf 30238247673875) (lf 136354743648356) (lf 30238247673875) (lf 30238247673875)) (lf 55531042021381) (lf 128108608659657) (lf 3424597)) (node (lf 106113677910173) (lf 13758931085) (lf 909393) (lf 3408255)) (node (lf 385063) (lf 123709622509721) (lf 140754468831452) (lf 13423050824))) (node (node (node (lf 86321394720901) (lf 1695939) (lf 86321394720901) (lf 86321394720901)) (lf 1423205656265465900) (lf 9445746396616225063072) (lf 3326257)) (node (lf 153933775577110) (lf 98531217821735768159698950) (lf 16040960235) (lf 3342687)) (node (lf 55528088969251) (lf 53331750363153) (lf 137455464104146) (lf 12885426183)) (node (lf 4362461225) (lf 14967087323) (lf 3187075) (lf 109962437656616))) (node (node (node (lf 1433759) (lf 117661166649416) (lf 1433759) (lf 1433759)) (lf 106115691405495) (lf 1876069) (lf 3277119)) (node (lf 14832345243) (lf 8560262142083443769540) (lf 7315693613) (lf 3359083)) (node (lf 127004935774371) (lf 14698602707) (lf 16712016089) (lf 15301927012)) (node (lf 3691405331) (lf 68725987057741) (lf 3227913) (lf 13892943916))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126455380754476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 34638307680279) (lf 123709890977949) (lf 3260687)) (node (node (lf 2214731785) (lf 14228774996) (lf 2214731785) (lf 2214731785)) (lf 864796144299327662) (lf 1603336999258325028) (lf 3506497)) (node (lf 2214846491) (lf 876621) (lf 68726792429613) (lf 3408241)) (node (lf 2751782921) (lf 186923151433810) (lf 8389615707) (lf 16912449543))) (node (node (node (lf 13221601413) (lf 138550679928886) (lf 13221601413) (lf 13221601413)) (lf 1581209) (lf 53332690034775) (lf 3244315)) (node (node (lf 1286291) (lf 136353669906516) (lf 1286291) (lf 1286291)) (lf 1614019) (lf 1612349146651181094) (lf 3244363)) (node (lf 1318945) (lf 5436448837) (lf 7449960495) (lf 3187075)) (node (lf 1053937981860438178) (lf 122609976631495) (lf 1711436586065690716) (lf 125354526933016))) (node (node (node (lf 40133852274697) (lf 13893107776) (lf 40133852274697) (lf 40133852274697)) (lf 137451705688218) (lf 53332690051105) (lf 3326247)) (node (lf 30238650327059) (lf 125908377215173) (lf 136904835899561) (lf 3490135)) (node (lf 123708011454621) (lf 647239) (lf 1007667) (lf 10201653272)) (node (lf 7449468967) (lf 119311307448473) (lf 210014909087806) (lf 15033663584))) (node (node (node (lf 385041) (lf 15033172035) (lf 385041) (lf 385041)) (lf 4362592311) (lf 7181492323) (lf 3506487)) (node (lf 1269787) (lf 44535120453701) (lf 15772442795) (lf 3514795)) (node (lf 10773096719422698307588) (lf 941365585509941392) (lf 16577781943) (lf 13422878792)) (node (lf 368681) (lf 16846151899) (lf 3260675) (lf 123156577386536)))) (node (node (node (node (lf 1204359) (lf 105565330604086) (lf 1204359) (lf 1204359)) (lf 1396146124410372118) (lf 123709890928845) (lf 3490067)) (node (node (lf 5436088337) (lf 15301640271) (lf 5436088337) (lf 5436088337)) (lf 4362592317) (lf 130307766132933) (lf 3195205)) (node (lf 2080595991) (lf 12175328519692063703106) (lf 130307900350637) (lf 3359091)) (node (lf 1400875) (lf 14832804051) (lf 1007675) (lf 94568200896536))) (node (node (node (lf 188423) (lf 12482895930) (lf 188423) (lf 188423)) (lf 2039961) (lf 6510338079) (lf 3522847)) (node (node (lf 1745049) (lf 126458199326806) (lf 1745049) (lf 1745049)) (lf 1613893) (lf 9076870068535266394310) (lf 3178833)) (node (lf 35736342700049) (lf 7315497029) (lf 7449960551) (lf 3416479)) (node (lf 90673421238057828838834188) (lf 9076770979996205891734) (lf 141304224768237) (lf 11275567144))) (node (node (node (lf 79791760605864921497911300) (lf 125357211287616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 68723570860077) (lf 1585320401457250336) (lf 3195179)) (node (lf 84023517546408279781031942) (lf 125908377182341) (lf 1925227) (lf 3277149)) (node (lf 2885984291) (lf 1695943) (lf 1666398938913718322) (lf 11275395112)) (node (lf 16040452267) (lf 9150593986187708924056) (lf 141304224751841) (lf 16912711804))) (node (node (node (lf 647215) (lf 15435874371) (lf 647215) (lf 647215)) (lf 34638576148511) (lf 15504023779) (lf 3522875)) (node (lf 102814874558611) (lf 1477224663142154248) (lf 8389501035) (lf 3375461)) (node (lf 56628003282983) (lf 5704933395) (lf 3080313) (lf 14227767303)) (node (lf 4362412049) (lf 9224371956933029675162) (lf 3350935) (lf 138549740404776)))) (node (node (node (node (lf 1597603) (lf 12214460470) (lf 1597603) (lf 1597603)) (lf 1107989974220062870) (lf 123709890863261) (lf 3326231)) (node (node (lf 1812127763) (lf 16643981391) (lf 1812127763) (lf 1812127763)) (lf 17248559295) (lf 129757741859012) (lf 3342663)) (node (lf 6375858207) (lf 1925325) (lf 130307497500845) (lf 3252619)) (node (lf 96218878664867) (lf 1761367) (lf 16980599003) (lf 10201096216))) (node (node (node (lf 1237127) (lf 125356808634426) (lf 1237127) (lf 1237127)) (lf 1531963) (lf 105784551419033653416149022) (lf 3293473)) (node (node (lf 954848893111255172) (lf 126458870415456) (lf 954848893111255172) (lf 954848893111255172)) (lf 55531042054213) (lf 9076870068535266164902) (lf 3227987)) (node (lf 10625612834976808763408) (lf 15906513101) (lf 131407076245678) (lf 3539325)) (node (lf 129753983303820) (lf 119311441764553) (lf 140754468946156) (lf 12886179904))) (node (node (node (lf 110512261243017) (lf 13423370312) (lf 110512261243017) (lf 110512261243017)) (lf 1423205656265465914) (lf 9445746397716005191840) (lf 3522861)) (node (lf 1253401) (lf 56630687899719) (lf 7449960491) (lf 3277151)) (node (lf 15235080355) (lf 5436448841) (lf 2056419) (lf 12214919222)) (node (lf 3154485289) (lf 6376087635) (lf 141304157634752) (lf 105564391079976))) (node (node (node (lf 1695889) (lf 16912449603) (lf 1695889) (lf 1695889)) (lf 4228309039) (lf 15504007331) (lf 3277117)) (node (lf 981886983952621714) (lf 128107668906181) (lf 68726792478765) (lf 3359079)) (node (lf 88859811084653856798556166) (lf 14430150867) (lf 17249018103) (lf 15033171975)) (node (lf 11215908652483279650832) (lf 68725718605909) (lf 3547567) (lf 11543273516)))) (node (node (node (node (lf 2483101701) (lf 123157516910646) (lf 2483101701) (lf 2483101701)) (lf 2039991) (lf 139103053717661) (lf 3473689)) (node (node (lf 1237139) (lf 117661971955796) (lf 1237139) (lf 1237139)) (lf 565315) (lf 61029808365607) (lf 3457353)) (node (lf 12819095707) (lf 1925315) (lf 1135037413930401964) (lf 3449251)) (node (lf 129205167038635) (lf 1540282755446358038) (lf 2072701) (lf 13892780056))) (node (node (node (lf 22541666164741) (lf 12885450816) (lf 22541666164741) (lf 22541666164741)) (lf 94905178124557991190806554) (lf 1008928926708908190) (lf 3211559)) (node (node (lf 47830433718291) (lf 138553766936676) (lf 47830433718291) (lf 47830433718291)) (lf 97926090784102505085681668) (lf 128108608659625) (lf 3473749)) (node (lf 123705863954589) (lf 15906611405) (lf 893009) (lf 3441023)) (node (lf 516143) (lf 136903762043081) (lf 8255299679) (lf 1278031))) (node (node (node (lf 95118293082253) (lf 14227767363) (lf 95118293082253) (lf 95118293082253)) (lf 1564735) (lf 1859683) (lf 3359031)) (node (lf 153933305790472) (lf 127008023060679) (lf 15906726115) (lf 3375457)) (node (lf 55528357404707) (lf 5436416017) (lf 16712130791) (lf 12886007872)) (node (lf 385065) (lf 14832853203) (lf 3195139) (lf 11274936360))) (node (node (node (lf 1695903) (lf 123158724870216) (lf 1695903) (lf 1695903)) (lf 106115691405487) (lf 59930162520133) (lf 3350935)) (node (lf 10805813389) (lf 7969930299079227113608) (lf 8389501005) (lf 3391851)) (node (lf 127005338427555) (lf 14430134419) (lf 1153058410315186392) (lf 15435874311)) (node (lf 3959840803) (lf 68725718556749) (lf 3178765) (lf 116559775957036))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa7c1604363869210da15fc29f057d013e016804e809b00b402642dd80660b7216dc03305b50b6601982d885a30d141b140cf805e033a066c02f0199016615382d0806b00d402c4367869a0d9a069c03701a5060601c8180887f0d4421f438185560e02169c2a705a514d61a985348a6f0d4c29b447b855a11ea220c35108810b8615482e085c70aa417140d5806e03524bac0fd12e925761a8895c814700dc0514a098a522562503c9bb0b5528162b282df095d25a61b580c5073d134626885c48c0f181c0384611800e25a4308467d8b8e077c2e2811703e609ee33e827a8bbf177c0034a03856e0bb2500c5410a4a07cc48b49ff833a06d24fec3fb13dd27ee39088e9091519be345866e8cd71cec33549f988e6056a387c73b0e1d189e0cd82448bc7166c1224289833a056a143c0eb000e178c313407d851201f414349f78e721c624fac0eb000a06523adc8310eb527ce2cd819f048927c62c189ef8ade23642d349ed886a10c448b49e393c601c24f5c44b05ce0e724f4c46f0aca12e24f3c52109712796038813713c71804393863091ab1cec46a43b182e214a425543ab875615541d849e18b0616aa4efc56505be0ec233ec67d00e1181e381860693bb0f841f1824692430dac490857093b70dac1c349d98a42242a4ebc1a504912756360871893a70dac1d049d18b06236e46d85aa8eb71d6c04149cf817210941d649cd8336056a4e5c371084e0e724e4c5830b91176e39385db000d1a4638b86908bfb1c5c2fe492192420e124e3c4770ab927161d783b106fa10fa356c6ad061d270e27585ba93830d7417748df849a237a494c55b09711c761ad857512521c724dfc6e308a1235e1b582b70712235c24149bd87f60e1a4ddc545070d26e606080bd11d526de02589b586b60bc24d9c38d0b4e0abc4d8c4eb092d26be05c8733884a0eca37ac0c5041919660fb865900e1188e24187330de9187638f861c8bef17dc31146038c0601c24d6c461094903de05080f69357048407b45f98bf2031446a457f898215fa357c0710d5e1c9c30048f391e615ca4d4c7190ae519262b686f112d5178607180dd008a178219ac337066a16f22fac5f50c91269e2ab85790925269619e849693470d6c22846a78d4e0c3a4d0c3f10b79267e22380dc933b0adc245499b826603724ccc487132f15241c44995856e23e24c9c2b707192646157838c931f13142bf498d8096038a4c5c4bf0925262628984928d531b3c2f4c30f0bd21aa24c3c063037117860fc80bd0182001c2ef85e10c0601c40b6826d04150b0e2ac82c3076e0e524c1c04b0aea260c06f49858aea03744c1c7230c431b9c31048e38aae11c447185b493030b2c24a497f86b60bba4bec46f0aca0b7c25e84b492c7157c260896292f705c4105497987220b424bbc17103151b0639d86c092eb02841f180f48cfb181c381867c92e713e446e4971859a0e524b7c0af0f1525b623782c7097a1252351c0af0f850b261bc839480a7014c16483008bbb1774351830e92d7118424249698e52177a4b3c5830b51259626e853503aa073c122496385be24cc2ad84b492c3099c29488d292bf134426a848292bb04841f4843e92b70dac1cf495988c2129a4abc58f047125562a385c892a71cc435ec71f0d790a16138820c85070a0c04180ed050a091a141c19905052546163849087170db41fb838a929f14a42a0494d8aae16ea4a5c2df076525263d0894781661e2a4a2c47309251a96352830e85070a0c12249439176094440144d989b208fa4a0c19b049124fe1458246850309fc14049398856172208dc2470492046c49c493d8f5e02ac3c6493b87f6114249cc1cd010524de28a84928e131c242f9c5f30e3a15b249ac6f50beb15bc2fa872092670b7c2b283ae9263154412347338e1a1cca497c019054e0aa418042818502020a46bc6f50e1a1afa378c8d70de124b639786f0925724842b8492988a217cc37148f986d60e22344c68911f215ba493c6110c4b1ca431249258a2a16da327c7290c9d248e1c489218d761c6a430c8610031247e3b8888701051bce38f86f2905b20b43ad80188ca31c0c328491d844e08ac3eb46438e06190a48dc7390dbd246613885c88cbf197c39d8618922f01c418786030e521a92372c6e70dc924561bb83ae8e0f1cb438349138e721c12334c5f70cd11ce639d87388df31be438f873e922316642ae490f8e3e1c72486c4a7023b1bdc38c40a3823a028c069490b884a1712484c73f0cc71c7c33149078e7e1b1638f86c4920b047c1f7490389d616da480c171094d23fe1bb83a88e1f1c3c2a748fd80e2013c30087270bf523ee253854b041d182e34b85ef80e217bc30548f98bee1c9247bc133052523d609982930b561a0c396c72f0e5923ce477871891e3031406f46f78e761bda477c73b0cbd23b62b982930e3a1c7c34248eb800e01c42ef87290c05179600385e38bca178a474c70d0de9239e2fb868891cb0ecc05c820c8d771cbc35d48e3880a105419148e1800e0c3c2f187170d4d17c61b585730e3617c435d838691bf16242d445ed800e17bc2f648dd8b52236e2b788d98e5a235e397871a91ab197c10646598c021c9c32c431f863e0062469c17111a3129c2a5820a919f03141d048cd82ea14ac25348cb873e153410648c9858e0e52463c1eb1011) (q (ReplayFast.packedGroup 6 0xbaa434c5290b8d11b60f8846d10d2231251dc5eb146f1a5416d498f82e211842544963877e263a434c22910a91a7634e873e88db07c4236886910751c16006896288db07c423682710e0a28da51cc5970b7128de50781e7101121960068864941f22645074a1591322024507ca15141d28d603886070ca618a40ca80eb047d1c1645387ab03ce1c12519c429085e245a516c0450262038a382c8090e0a1f344fac5bb0b2e165444c8987002e28aa4e3c92907651c164048515117a146428885af09d6214c2e988b91132225c3c1887303f21f345158705002e23bc37a897b116223042b2837d138d1c1630c81f90b1e28bc382815d02c6218409581311462283403886070ca618a44fa486181c6037402289788e0b1c1437786b903f2163c51788610916121433182bb0a921cfc1c385c907e610bc2228a0088db07c42368a2c813b0dbc05e809c943f221c438ca1510e128460068a1090c3122c14f82bd03e62832336c36f070d11b6114846d0cd91c7e00b8015001a1c0a336c1e70fe911b613881a90cda174423688488cdb08a430fc5b90b2e16f428c8511108e285400b871e88db17444308a35146e07e42c78a2f108a20fc3ae866d0dea25ec142820b1096214405c816908da210c0f9804b050a03043ed861e8cdb163c0fc86610cce198c519866d0c421cfc314823b0b9204441ec8a1e946f07e42c78a2f108a1d7409581310c0e01c42f786290ca61a5c4fa86f512f60a14105884b05ba214405c80bd01b205a4236884312fe1a643358739047617241ec80ea93eb163c33086630cda1cfc11d89570b92171c1ec84d713e928d60fc85d10b1e28bc43088450eba28c412e81f90b1e28bc422883f0eba19d433b869514661bd44bd82850416212c16e8851017202f40b4816b0bca11b401f88430c3f038c30f897e9467199c33186e50e7e17242e3842f0852149430385e906c20fe42284a31825604c412e86730c0528be0b6852d041624242e34a2d84521e52515c0b1014e1c324dcc831137128a627e899c8c3f1a7c30f4a2785620bc24dcca151371282e50a8a0a944b01140714a23814e1c5a510c0b90509287e07580bd01b928761ac89169437109416a83aa9433135c50bc0070ca6065250ac5b90b7a16542cb8519001915fe2af857e942704cc4c64a11802a005c3754927812e03ac49380cc941f16e42de85950b2e14644324a0d84e207e4142885d0415282e2dc85bd0b2a165c28c89bf802e005438849b98b7216f42ca85970a32258e00b8015105921e600b80150df921d6025897e90e316e42de85950b2e1464397c0170e5d21760b6885c90db1b5c1b14869845220a23ccc26d0f31219600b80150e1921862e885cf109921760b5897890b7037c32f828490af0ae41c6484184521eda409c6670d8e0e823fcc61d137d1f6e1a3860b05b91eee24a8493067601623ccc1f902da082a3bcc7df0fb223aa3b8c1e109de245a14ec29d0db223aa3b2c19b0bc6005a3b0c59d07dd1d4e1d583ad0aca0b8a39dc59d0e76091a3a5c4630e1d1d1e232870e8aa713e43f444b38966154c25b473b81e60c72397c0150e2d1ca621589c88e4f06640cd86db01051c7e00a870280331de400c47138f121c4a388c7470e211c363c2870c8e171d5c38547038ebe1c0a38bc77110c11c063ba87008dff1e0437f46fd8e961bf237dc77d0df51bb63a786ec8dd71d4c37546e78ece1b9a38ac02912c50c8e3b683228db31dac36c467f805619fa154c03b05510a763b1829c83ab07544dc42e1869e0b82171c34f05c51b6e3b686da85bb0d1c16e42db868e0b6a16cc34705b10b7615082dc85b70a8416d42d985420b62191c7650645005e00b8322801b00341914015802a0c8a00cc86900311c4e43c80188e231e6400c470d90ea0062385c81300311c0e42080188e03219400c46ff90e2006237ec7bb00311bee43680188ddb1f6c00c46eb8ff20062373c85700311b6e42e80188db3216c00c467f8ec2006218ec31d00310aa61548018853b0a7400c42ab85560062189c31300310a9e1538018855b0ab400c467b8cfe19ea32ec67f0cb9195633f86548c8f19fc32346398cfe18e2315c67f0c55185e33f8616861f1b6c18740718db601c2003c6db000d18de36d86368da31b6c36c45e78e06179a359c7030d65183638b860c86eb1c5c1ba46418e2e190231dc7170c75184e38b86128d2b1c5c34a46a58e521a922efc7290bbd1b3639486cc8d1f1ca434746738e5219ca300c7270c011936393864c8d171c9c36841198d160462325c68b0c95195e34586568d571c7c355469d8e3e1a72317c72f0c5d183e397860e8cdb1cbc33646098dce1822302c6e70c091b1e37386c68d431b9c35046c98e1a1c2a35bc70d0df51a7e386869e8c5b1cec31643db8e760f6a04ec73b0139153e38a854e8d571c4c2a7462f8e22153a26dc70109b518b637e84da8c1f1bfc26d44378dda10da306c6eb086d0f6e36483da86eb1adc1ba430f8d560c3a08cc62f023118263168118813b183404e46058c1e0272038c60900e1180630080708bd7181403840078bd6001a2f3c5e7000d26e626e853492f300bc4dc496586a6259247ec02d11f9238e15688e292c70a9c4bc446d877e258a029c3c700a50a160fc828482f300c40bc4177806205da1bac2a306e910de152846c8583) (ReplayFast.packedGroup 6 0xf601a803d153d2a8613c82770c052a7e3c981f11052174c41a85710e361aec53287250bee28b439186e5125a1c6439c882f0eb22a7c0ef8aa30b762a84301842f025629a2551c82f10561d644188aa495432a8c5504aa782ba1212552c5810b2a165c2e385c90e0a14941928a32953f20a42e988350ae21c6c35d8a650e4a17dc516892d105e1d644188a9f03ce077c3f98603043220343da8aa30b7616542cb89870e092a8e0f387f303be20bc41584eb0a2a20dc2bc815d02c606244bc80de954308644064a9f8256044c4c24a9d808a18c609780e2807b00d401e81f10c6126fe3cf85950b2e26fa318c7950ba61e942b687190e72279c4d387230dca163c3ce87450f2e2a6c2e485c70a4a07cc29e8601146618c41fc813708a12a6e13882190f212a664c38016952f29fc1c386cb8d9e1b2a54ac14b1527029c05887108a4f149c3534a4b949607e44084a9187e61132547c46909512a36017802d01c100f601e8034950318845404a8786520c9c1c64a818e4615ba2f9c5f30dc5136633584d90e1d1d1e35685dd0bda1a340ff8747058129f61a28349089d29ee197838c94f31b3c35244d586b20fe4225403d8b1e15c438c87250e361ce42fb86bb14ae2a14224803d051a09942e485c703de29fc26a46cf870e0cb41c446cb8bd21b3c201468f94fe180430386cb0dae0d8c1b588f9070e0cb420144d58b1e29b42b589a70a4a1764301860708862a0201ec03d08bb15c439285f7008a023407144538bbe18fa17fca6508921ce453683870e1e0fe422386a509aa171201ec5710e361aec22487190e721c942fb8a8514ae163c536892d11de269c301845d14fa26144c680e3007a00fc50682ff03fe08042ef42ff950e181c30a86010d1a180c224856b0432176417f80cf0bbe17c447c868f14f10bfe42180b9089200141b780bf14f60e24387884b055e11841dc885105be0bfc22983aa94fb15c438c87390e4a17dc542858f14da295c4d38a74947f29fc1b1468f889211b4232836d0e1d11762b887190e72269c38d86bb08921c942fb8a850b1e29b4496856b0886110411e85d888930a8c14f83888883038c01f898d14ae1804346860311de163c53e8a0d08ba17c422088f8847b15c438d86bb14ca1c942fb8a570e321ce4542858f14da269c30186250c0219c439086c90cd611242a6836f03ce03ac12e823b04e215c439285f714ae1c6439c8a850b1e29b44d386010ce21c84364871b0d76299430184490546079c12e866b0a9a18941b780eb047a24b453e836b0a9217ac34a86070c2a1bdc067898301be0b6401f868f02a212a410c88151042208c40e84d18aca12f451f444994ca29b41c3838907f21124223829f140213443524a8b8252098c1494a898a2a16ea543c80f0ba6207a542c58f14ee298c06e4a838252045406e4a818d4a1b5c1b185f1065a23e253fc36d07a60e1a53eca6508d90f6e1b683f308520f6a308c611019d0a1e1ec828694c7163c08a8a6294f71804301868d0bbe0dbc1c3838914f30cb41604a77821604342e44a7593c604ea143c097050d29b61a583490b89292e15182a50e1d1a3e53286030bbe0dbc1c383f9088e1a9429285c488bb03740718a65145a00fc30186070d1e11b430a845d019d279e2c7842f14c5269e2c78273129b14b42e3446d88da15340ff82010d3b0e2415e85de88db1a74533846d13311a760ae81630bbe0dbc3878481071115e6533848b08db0aec352445d86de0e1c1c4844187f20b0217ec94d092d00d623687d50fc61fbc3f6821f05fa1f4c01a878d088216f42dc85950b2e15dc28c87d10496190a220c1330fce1ebc2de85b90b2a165c2bb83350682117422c81050776048422045778fc229b217ec2290fad00d63c685d10b9e1f5c3f381330c86092c2bb857b0af21f4417e80350fd10eb62ca85ba806b1e343d7858f04c2292c04987e5017200d43ee835b056e269c1b483af075a0b5421282eb0d3a17224d3c58f04c207e41c486b911de1ce4387820b1492171c22f81690fd61aae29084b0806b00d41b48549075e24cc16a87eb149214a43a086b709490bf628a89a70b75024e142865f133500d62c7826103f200d43f5846114921aac39f403585be00d415783890d7223bc39c870f0416171c22f816913cd00d618082fd012602c401a4a7381621bb2525c0c50856292a321c58f04c207e4149868111de19ac39c82850416255c11d8a490b92171c05e80c1038e05441ec80eb02ee190c3144a7189f61a9a537c2650b9129b60068017002a1bb2524c265148511b62368a49118a298610f8826949311b45248a6094d714a42e24a69889e14f42e54a6789da118c2424a6586da0fcc1c34a6384ea1722530c82503e208644294a5f858a12f42484a5d81ce10941f74a5b8b2a14342dd472f801a1cba38fc8470e3d296625c889490f3003443c4a57805e00b406f4a5584d209ac2f54a4f925a1a6a524ca4908da293c10f8229101d293e10f8a4e94a7163c132893894a305842424a4f8b7a16e42ca8597149a14640f187f0949b206400b800d002a1c2a525c36b13360e7c36086189493174423681f1043e203a523c58f1271291623784bb0925290e2c78868948312bc25a81d383a614d251fc2df08de25f425781d30a6a1374249435d87e60fe4356435586ba0d545194a3d85aa))) (q (ReplayFast.packedGroup 6 0x1c942fb88ef109222143b78a0b158e221442f876f01c600fc2f0872e95a715ac2cf86ae959f04ac56240358b1215d438d872d15b600d44b985a90b5613bc1fd83f70aea1c6439c8ad30aea1c942fb8a570e361aec38c87390cd623bc4c6898501c629b430bc03f08921ab42ee86170d1a0b041c488f90a9a0dbc13680cf022609be087823a84db011401f844104de09b448b4acd8f8e029c0588018956f011406f40158aea1c6c39685890b4e0fdc39086c9157e1aec2248adb0029181639186e515961c6c35d87250bee28b455b812b159900d601a8605159e2b5a56dc3ff15b313fc2d34ad78aea162438c873915a729b40f98ad30ae92b560858107047d2b4e39285f714ae2b460ef8a0b14e92b3e2ba871b0e5a16241fd812b0262169c27f84ef159b1c8c3728acb0e361aec56087250bee295c5328ac495970d141a4844a958b077c48b460588fa15d438d86bb0e4a17dc38c87390b12181427f84ef0b4a2b041c38ac306da1a3453685dc95830a8c14f8384956f11245328ac48c0b15d438d872d0d7616242d383fb07ee0ffc22485750e421b2455f8014806b15d439086c90e361cb435d87190e72162455b8605158213fc27785a515921dec44785750e321ce401a89a714ee2b1e0f98a74806b04ac09881df00692b063bd886b111e16242d383fb07ee0ffc4d38a7714ea023c50046058aea1c84364871b0e5a162427c85a707f60fdc1ff8abf0aea1c6c49686bb0e4a17dc391871914ae11240ef81f314ea0424083898301be00fc0c4848514ce122c2a585490c0a1d1a55bc5750e361aec39285f7156e2b0427f84ef0b4a2b1c564c36d070d2b1e435888f158b17743468ac3931a038c1c6803f05812b0655b886b111e15d438d872d0b12169c1fd83f707fe00562ba87190e72269c39285f7151a1c84364898d01c6282c022801514012ade2ba87210d921c6c396858909f2169c1fb83ff156e2afe1a2834b0a812ade2ba871b0e4a17dc54686bb08922ada553c465154d2af62b585d78b3e175a55dc4eb0b4a2ae64c88496956f15d438d892d0e4a17dc38c898d01c600fc02281df03121214533848b0a92245c05d874685fb15ac2cf82fc956b11bc25e84929553295c2248916806b223c435877b122d000601a803d00021f524a5c5b90b7a296c2cb85130aed11762cb8576800315d400087ef08ba1f5c38c8739134e163c3ec874d0fbe16e42de85950b2e15dc19283350a321f444a585c90b8e109429284590fce07b4519494b84e2193e10c87d288bb16f42dc85950b2e15dc28c81eb0fa100063f1878d0fde11743eb85d30fce1f5c2ba87250bee00043278131008e038a327c35b0aea1c6439c89e7134e1c8c35088ef0e9a193c10c87d304e20a140628a4301b21f6c177464f8aea1c6439c89a70e9a1f7c1ad858f0e461b943ec871d089e0fe451985250432171c13887d2800315d439285f700020bfe098808901c500063ee85750e361aec38c873913ce269c2c787250bee23bc3a687df0c06000410c87d303f209c414280c505fe290c2e480b90fca0da43f584250c6315944a54001934e17ac32080e301ba23f4000800303f209c41058a4302ed11763c6828d0aea1c6c35d87250bee1c6439c874d0fbe15ac2c789a704ca282c2ec85c908861a3c0448630847b148c25240018bd623f43098001004223e4067403d8c9e00d401e883d03e208f2220c20b10ba083211ec7ad115215d439285f70e321ce42c7823d04ea298c4f38a770b9222ec0708425086a012c22b88b30772220a11ec89b0f0e15d438c8739134e117430386d70c06163c42a871b0d762aa42ba87190e72269c44d845d10aa1c6c49686bb0e4a17dc43b823d08812ace09785ea956311cc1564aaf88e6125a556c0b10e25193e01a803d0f5a22a432788550aea1c6c35d87190e7220f444d87870ad62abc2ea858f134e11742218aac955f282c2ba4aad8c0e180c36b8aa9955209c410c882694171c942fb87190e722a124dbc26f041915e6533857909f61a92357c4430ba902ee05d89848c9f00d401e856b05fb0a342eb40158d5e0b42006c89d002e003400a8712807b00d401e87a105fa193a438c4250b91193e443887114610bf6419864f0b7616542cb861f064a20cc55687ff03c621242e988a1141615d445187230d420bf415782c5136e21ea556c5bb0b2a165c5564a0b8aea1c6439c89a70e3624b439285f711de163c442885f0ede282c53381f314661724138872e941728b45054aad8f86221c05380b115321c5a327c64f11461454518464f8c9e28c60f387fe8c9f15bc39086c90e461b9438d892d0e321ce433588ef09d6221442f876f0352146428889a703e221242e988a113ce187c1e881f30c0617bc3278a0b14ce121424586ad0a9611941968359032a112c2a084510b8628c44ab4a0b910a217c0b18a0d0e5f086440d461f910e1cba01ec03d0c3e1e7c50581e70f1d26fe2cb85950f3e00344df461f807a00d430f89b91557079c3f94aa58b2a165c38f461f8aea1c6439c858f14da1c942fb8a8514ae269c22e85ef0dba180c38d86bb154a2aa412f82650536187a554c44914da17242e38a7f06c614941b58a788c3f187c54f4aa58aea1c6439c89a70e4a17dc542858f14da117438d86bb089224b422081e7026608f4551c61f0fe92a7e0f381f10fe9) (q (ReplayFast.packedGroup 6 0x7f42ef46e38c3a1b8a49dc42b0b8923d61c68a650562245a46dc50714a1223e15b882f890615241c2462b8476025c269c2390476134c075862b0d591d66363866684c71f2c05882628e8f1ecc058870a8b4b0fec2d285a68d1b1a7c35f465386c204c449d464784e207e4523863392121bd230bc997090518161fd88f48bbb07e4138897b1212290a22bc45905f6115a2d2c7310d7a0e322d1c9f70ae111b62c4827587f6236a131c7cb014e1bfa00ac0150f26000413a846d04c516862ba871b0e5a1366280896688db20cc2ba871b0e5a259c35d84d90a8a11b226cc8330aea1c6c396896709de20ac2ba871b0e5a16ac1ff83f7105e086440687190e4a17dc39c8759157911b62d0838684eb0054131827515550b062318a5084eb1e4c1468219101a06a412986770aea1c942fb871911de20bc3ac81df03e6181c06080df130a061c085821084c7005401ac1f110510056000801504c600d2139c9f70b91098e3d082630f3a1e5c2c488dd09fe13bc28082190f2207e42b787190e3623bc335872d0f3216ac3c583f7061e2a4c13886530e8d098e13187a084db042408a844c84c715bc38d86bb0f16191c2c482190f2215bc38d872d0e3223bc3cc892d0d7607e42d383f704e20834105816904321e44138873903f2298c0f9866b0f161e743a287970c0e180c314846d0f4e09d4549815b031e08fc04b80ea820f098c0838292806b07c43ca4015806a000400a827304da086440d84f9114613fc27785750e4a17dc38c88ef09b2168c0f981f9110a217c3b782c08b4715d438c88ef136e07e427587230d421c942fb8a2d0b462b1c14d80c501b2097c4bf820a8b471dbc44285750e3223bc4db872510be17dc5168ac50e461b94214844c89b313fc27785750e4a17dc38c88ef110a217c3b781f309b207e416044d9936e0fd45168ac484db15d438c88ef0432206c0fc87250bee221442f876f04da07cc160c28d05820a6c071825f007e11021bac03f01bd09b62ba871b0e5a162410c881b03f2169c39285f70e3223bc442885f0ede0fd4516826d03be2b1c14d80c1017a031412f85eb0c0e0dd431480eb09b10b060ef8ac7018229d2139c01503e221220ffc0b1144503a60ff84650c5d005600080e9002a13fc28084f909de13ac14685750e361aec39285f70e321bdc3358589089216943028387071a15341b682af058207cc13942c1911e168c24b4273871a1a9418785dd0c66194c3468ac3027601ac1398ad50582000c0ca45a58aea1c6c35d84ff09f213bc14687250bee1c6439c866b11de16242d283fb07ee29b40f9844914ae1a9430b8ad10c660e2409d854d0216041e083823a95a31124352863314ae185c568803f02762b7608480de95a3112452b86a50bba185c319868d027609cc1604a9588c6120a4dbc1f9018226da139c9830212263200ac5750e421b2455f871b0e5a16242d383fb051a1c942fb8a57002903a6000827301d1185e07180dd131a185a2d1c34b068e117c23784a511250bf63a487b9122d09ce2ba871b0e5a1aec2c481f109f2213c13985ab05fa1eda139c1f10eba20fc42284ff09de16241fd83f704e503a600085750e361cb42c485a9049a169c1fd875d108a005600a81f315a100d601a8793106600042d180e8940f0fec4e845a3952a168c2ba871b0e5a1aec50384ff09de15d439285f70e321ce4417882b0eb216841fb8219101a2af655c81f3129b1a94550894d122d2ae653b8a9b8182037254ac5a30aea1c6c35d87190dee13e441b8abb08be11bc41c82190a52129c0b8880c8b4715d438d872d12ce15d438d872d0d76282c2ba87190e72168c1fb83ff03ce0a34417882b0eb2094c10c86770ce620342f485250b8e07cc5504a0b9376169a074cabd000100d600080350f422af407485748cab24b435d82bd02c62662074c71b0e5a1c6439c866b0f3a1e5c2c48adb01d216a42d5850109de0fdc3c586ad0caa08643c88a93134e2a6c0fc87478296065411c40e98e361aec3c580e90c8f13ac2d284f90f4e2ae413ac473152503a63a3878b049e2a54074417983f21aa2074c79d0f2e162438d872d15b6169c1fb86ad0caa1c6439c89a7032a191c352874501d217b40bc87210d921e743a28797141505e638c8739134e1c6c35d87250c9619ac477827514c617245218285022205e411f854d0712008c010818a81d3162438d872d15b6169c1fb87190e72269c35686550d4a1c84364866b000a06540748a0b9402024430140e9840209d4074823e8e8f1c6439c85890a4a2a6c2e3427383e609ca397c2710b8d1aa6138823e85fb029c0588abb08e61c0a139c6a50da61ab431c857514161c6c35d87250bee1c6439c8aa9027609cc4c6898501c6172401f836306d623e405f8746806b000417e80351092162435488a30432206c0fc856f0e321c8c47787390d421cbc275828504e203142e38a430416227c29088a502d227a42378ab505aa2b5e24b887b055e2b3e02582ec92ff1dbc0b8816d114a1f6c55a897f10f51cbe4248219103615bc38c88ef03f2221442f876f0b122b5c1368271041605ac397426d8ade1c6c39685890b4e1c942fb871911de07e451683fd07ea09b456780e295af1ce41388ad38a4a171a563c0df030e083a354c4f915a615bc38d892d154e1cba200c6a908011cbe38c8739134e) (ReplayFast.packedGroup 6 0x22342ba87190e7223bc0fc8271175a291c4444bcd82e228225cdc1f1108e227418c831b069a0d441888b9a979707c410c884697930fc42f84bb58b322ed42dc4bc78f3e02ac05280f4978b15145354bc384522f060f88846977f029c43c4bbd83ce1ff24a9c2b709f20e140c0c9530b4d05560aa81809777049c0004bb9975a1bd44444bb786320c4405580af08452ed603f8975048d2ece28388dc976305c41084025804a06e252cc5510aae0d3c1a9816902e229625c6c1f917192ebe42c8343041e084413b827915aa037a1ccc39909512eb61a7835106a625ec105820d112a05a405c89c697372e6c43c49fb856e27ec2b94bab8ad223fa5d4c08100fe090c10d828a974f07a448b4ba58ae222625d1c13311d92e860fe80bd041d1b6e08280ef0db5271e2b289c6973f07e44798b8c973b108420680169737174c0a3841908b12e662e784190b7113062608a049723044c06e494182c60af45c847658b9229dc1e98a330892217a141c19b0366250403182830ec927360be89cc91b323642b74b97917a13e44624b9383e21f9a5b9c50f17250a0e0cd80111282018c02f8017050211e45b9859b023e0a0c0e8828a972b146428880169727145c00b4b9189f2122a5c7c5b7067e16e24e0c04913812e36138820a971714545c4c5970b752506078859d12812e1e2648058970b07cc0ef89ce9707163421485c50a72112a526c59914b616ec2898a4c97030a6400a4b7f87f615b45ba871a93ab27542b64b7d81fe06ca5bdc1a516e52de62e481c90b89036e09880da96ef166c0d1c27f034609125bac6bb0e5a282a5b9c59b04912dc62ce80f1048d178e27185e28117022c0714b6f8c0e185406749e384ce208209cc9e302712c762e38525152d273623b89cc8cbf038432f82108d5705a4355476181e21d82571c34515c52a5e2248a968f7f0a843df400b801e002a511c47914452c4601c803b096527ae1fd85830b561cac39c893b0d820dac215839d0e621af41c287350dca27ac49c81c912b6044c1a5802f089a112c04785eb0d2a14a416d467d94da19f2586c1f516212536536894c94032afc50048f5958223d2347c3490d1d27662b289d8952f0d2454b4ad5805a2c721aac34906a928ce1a58b0c943b0d1450e44278692109a475c03111d527b61518ad4932f00bc4cb467f869227b214ec67f0539273e1a48a328f7f0d244e742fd8f7e0bf201ec18300791de63a68778813b07f404e4b6d8a1e27fa005c59d00150f6e2c683da94bf11bc52f47db80661f6a0ffc0b303fd2a4e0558a9292c715844b14a118ffa2842382c8310e09219644c8864965f166c59742e380760b8a41dc035107508f61b6836f0bda1a5c35682d904792c76022803f16392dae37a8b698cd2153a5b3c19f04912d9628885b68e770d6c17541a7823e25d2079c5110b79002e079801300160c8439d81a704912ba616b86c10dee2ba41d04b63856e0e224e7c42b0852273a5b0c50d0b6d0b8601d82e08d1b1a341c24b5f884216f25aec47702fa12c25adc2b70c2d2d66014805896af160c2e24b558f9202c45a34b53816a1bf236dc0b10db50e061c0855c96a302a405a8710969f228c05987c893b30b7c50289d9075114ce13485330b8d2d3605986fc969702c43814b49855e23e25a3c6fb014e1f225a2c599048d2d0e549878a968321240f587fe967f21242e888a8967b09c452141cd872a02a415341a7839a069a59dc703014e1eda59ccaa10c062cde21785c8966b2124599c0b30f6d0bd625882f5097121e63e0887884e715c4133827296632264286851310c912de2b284c305be12da13ac5710e361cb435d83fb137a282c2a28abb04e921c61b4854510e20fba597c5990b3a00320e8c1cd03a2056a4d2c34113492cb62a58b29965215ca595c35b0895268627589a091b323644b34b298de21212593c143027a020a592c08b010e113a27bc58509ee16a2591c4f912cd1dc60fa84ff0ee123ae0b6816b11d52c8609180d2919f0dac4674b1f87f6113258ec97f0c052c6e2a683a09237172448d844c9633031416b89d2962f1cf44968482962b0fdc48b4b1392fe083a06dc04501b5293e2418a4f05d51c1e2c185a70e0e253a213c42d084e245a3fcc7f901c52c3e2778b0e962307843b88917161f16142d44b0d8a5a149448b4b0b86b6253a584c369070d1a3634682f0960f0b5c17749ad8a5226b24f7c54313dd2c1635d89bc96070ebc1d48123013f027c0694b0190d2150c2524ae38a7a28742c585c68bff199c33186c70e7e2b8a02dc6010bfe016a57fc35b089d2bde2c58af695fb0dac1ce4a7189da29c257dc37707292be629488690b96162c5194af78b1a245a57ac2b305d52bce301867304b52bc63c980ab0f692bbe05c83aa95db11d42ae4aeb8b1a171250ec36114392ba62a484a495cf031437a854d073d2b960c480e295c70e7c2a2893895ab15342204035806a2b52570c2d7094900d61148034937326e43f94adf8a8a24ea56ac22d0fa92b464668978958f20c428685130e092b0e05c84250ea52af634982d894a3072c5284aab81de091a3acc6f50eb225a2528c155034d273e16c86950d4d182e25384a502de182a310c6210dca03744e7844c8c17182c16c42d380520b4a27ac5470b8d0b0627a82c0944706940ad4997818602fc475497f83f6)))) (q (q (ReplayFast.packedGroup 6 0x258613385290b961d0c3a086690d6e2582577c171095623ec16a8aee92b305c44ac4ba597d22e925f6c17117192fae27a820a97d302ac0f887ae97cf0fc4593448782c6121a5f2c0ab0f652f8e25e8be188de24da5efc02f006208423b2c76505b52f762c18adb14652f6e193838497b30aec49086e78662122a36dc511177e0a5437346bf8d7e150c36d4baf811a2eba5ebc52102d212ca5eac97f0415121e15e848697a7201415b87fa97a318bc2e084a6979f209440d8a07104d2f2e133826510191a7e34f8720978f1bdc39c84a70a8629aa5e2cbc5073d27de2b689f714d52f0e2dc85b70bc625d25e0c11d0ad92ef614a8058977311c42744bb7831e056a5dac113073d2ebe048844e975b01943e14a9188522a42148c42b05212ea64ea895a8b7f150c2df84a6974b02ac3db4b9d81561f1a5cdc0ab0f851a8e05586a290c702ac3e7429193d60fec4e4829108990a8e15082a310c610ac1ce4b9585ae1ef25b9c02f00660e8a51dc6cf15ed02b628a8aae814b0294056870288db09342364347868e28ea3b9c02f0066274c3b94b278bb216e2096c12d08992c8605587cc8c5716642db426f84de18aa576c59515d900a60148494948f0a5400b8a46859f0b3c24b4a9992ea1f3252cc5170a1e2192523cbbf0e211bee14a8bbf002e1bea50dc8030a2222724e2c0b9143525d6206842110c924fe286849691d308fc0c781b281030e0c032808091c70dfc2ae48c9852a2efc00b8700913b2efc14a801700310b3616782cd06462efc00b82a691332efc00b82950dfd225600b86e683030fec0c04891806e00ec1d7488d914210643e148898b721444206861e910f044c070485996420ea220fc377083d00960128b9c908f00945ca4831804a2dca141c025050520660128b268ffb009454c4017804a005a3e0c02513891e7e01288e28237009408d4281804a0a02041c02501051db61be8b308e4f00a41ca46db91d2120a0c0c1811379073e0e785348bff0f9c2ae441f876e232220ec5950b2e219220dc027134a01621a9ca0f082a1014432834d8b2a2d9218cc5990b750c4645685151001027e2268329089d020645487cf083a102c0064065883e102420d8878804b00940328ba480ff10ac2ff40258e4e211c3b6834d10320094418871911de09840fc820b02d2083405c8739013e292444a835311121bd4115879e804b0d34012889d0632020403f8311165e16ec3e0828b048a091c31381b1014203d407c86da8fc3008447e47c1908e07ac3fe476d813e1c9c3e088310eda221c1f888470e361aec38c873911de086c40c89db04c207e4444820d041602e40b48353149222523e0c02506222cbc04f808100fe086c4ba893e8edb009444e841f0f811da600f88fc8ecb17b434b4025804a211c393c225013d1c1e27c89fc8c7b13bc4a6434386b60fec383427d82d22e32003c0070c7a059a03bc0fb036d009604f822d00490196116809e804b2264032802510610196126827c804b0a3404f876d00fe01dc01282510ffa1f0405380b10e4e2ea407d81b2804b22640f587fd004a13ac46c40258eda01fc03b8311037206d40128727014e019204fc09f0fc109f61a688190ae61c6c396872511ce1c6433588590ed20d0c2c481f904c2041c46e827d0b550d4633588e70e5a08ec08385ab07aa2c321a7c5a314910d3604f821b0fc10c6e16b839c84fb08ec1ea8770813f2f0404f8bbc81ef0a5c123409f84fa03dc04f876d00ee01fc393831906360c4414ac0b110f1027e13e8bc311322f2c40c856f0e3223bc04f834f06a2090c124825f0ab2154452c8211044e02e43cf83b3018a222213ecbcb103220c40fc8bc3113215bc38c88ef044e1e7c1388bb881ef0c6418d8311177d027e18d8319062221e4055831900fe027c07b42418a0216a204fc09f04fa090414a80fb03ce06cc3fe429586220c6418d887884fb0c6418d831110f209143b6807f00ee2aac05887271779027e5e0879f04fa028c13e825f1786226404f856f0e321ce403f834d06a20a5c14a876511121ca4446897508b11d965e18899013e160c2b787190e72171c2968869112a20644778bb90a9a1c6c39686bb0e4a17dc42c8769069e0d0c1a8856506a60ecc0b483770422221c0608adb15aa0e1c07181f30ec9027e5e1889903060c64040831b062222740f88847179620645cd888d0aea1c644778739148e1c142cc8bad1122089c3cf8bb90a8e21a449c88951112027c051835302aa271e14b8244813f089c040807f0492055404f835291230c6c18c8311148e1c1444e859900fe097c1238bc711222f2c18d83190622291c382889d0b32097c12380d7014602040c1824502aa206413b8279178622645cd888d0aea1c942fb87190d821da41a181710412225406d83530bd6222434a842b0746260c16d489197960c6c18c8311148e1c1444e859904be091c06b80a30102060c122815510322f0c44c85750e4a17dc38c86f711de01fc5d780c511120d4c44a8bcd11222ef42cc897515110d4e1a7835106a6271a5d6c31b06320c445238705113a2eb412f8bb4975b22745cd831b06320c4452387050b3216e45db879f0b6e13ac5e188991796206444685750e321ce447788590ed20d0c5dc85470b8e14b40f381f30ffa2ce4492897f1122058c5964a47978622645e588191736) (q (ReplayFast.packedGroup 6 0x10a4368c7390dca29a2365c7ad0f5611b4503878b0f260944343c78f0d070a0c549412d825a30320eec6d10c8900760ee822d003a2e4a298c4211849077600e88b9185615c438d86bb0e321ce4477877710ce222c2cf81dd0d06207c13381e983d204bc094827384e6171c2e4868f038e14c4105854d152d09ce2a385451562082c3678c090b9507a640f85710e361aec39285f70eee219c445859f03b207a456680e301ba052c06089790d1e0084139854507111a0e10d81e30fcd19ee2a2858b0b1a197e36589ba83bb007445c8c2b0ae21c6c35d87250bee1c6439c88ef0eee167c40181dd103e099c314c60f106a163c4db8b8d0b8e17240e38629025e1a3a314c77701c6022434741dd803a200c307883504ca0074401860f106a30ac45c85710e321ce42c785c904361f9c38d86bb0e4a17dc3bb859f03de0774541868e8c1f1f1c2fec283159900760f5801c8913087c3e94031845a087c244401d803a00c412f826704ca00d4235c599168a028410f87f10c4e1d1a018c1f5174a30ac00e803107e60fe41f8846b0127167c0f081f1043e08b42c7823700021d343e987af0fa21f643ef80ff03f2024c06080bd174e181c3a186290cde03ac474446b806a06460f8822d031f1ebc3e88283014e29ca018c133006202243718134806304cc0c78031043e1d520c7c65f006a04cc2c7891b085e10a41a4818f0dbe1ba437087390bee1aec2e380e3071a07042f585fd009f0a7c01081f114660ac4027418f845a04cc32f8035031e167c10f813311ee163c48d8429069207c460d87d30fb219ec04987430e7a02f42fb86bb0322038c010838c832311442c7891b085e10a41a481e103e2306c29e853f0bde1de43ec867b0d5a11ac39e81910c1d063e34386e5031d197e099868312c2197c04880890ff11b8e37180e292c308b40f8874c8d0710bc096891b0dc21aec4dd465f846e087c11681330912197c36f86e90dc223bc39c85f70d762fcc071838d13760a7c341465f826629f45488451031e23dc32f87d903c2268c57187430e7a17dc35d80e30fc20e32341c0211236171c21481c1051e17ac30182b10bfa033c027465f8b3e0774579418f88a22a4434086830d0a1ce435d861d031d00c6017802d0062197a244c1f10fa5022e34086830d0a1a1c39c86bb0c3a1b94228808b08a22a440c7428f97e62fa20c7ca8d071a26ec543829f174d033e4bf8440803b1224132825f185604cc5408961019e26e41fc83f104d209ac132825f026615c439287230bee195c3728a7d051e07a40f180e3003a016c2cc82450b76063c27581ae80b72f2c10d87d4803b007402d40cf98561224132825f019e26e641d85990f9a17645e140cf82662a040674961891209944b083f10bb225d62dc859913712586615813315021224132825f12c220ec40489f30b322a6459349618266033e2b887230dca114404881330ae21c8c372844d085629f438d86bb0cda1c942fb826b04ce295430980ce891312243e68489185604cc2cf857115021c6439187390dca2fe45488bf307f21ee453444899856176424488c7069b283c1a6897489131764099857115021c6438d87230e7224b43728a9118660fc41fc85bd03d613ac5f98a69054a1fdc4b084889867167c5fcc1eb17b715c439186e50266114438d86bb0e321ce45f988ed17b614f42e34bdb958215145ed825a819f033c4cd4489853e1224435467b825a2fe42e3825b8b1e162c2c6825b0cf61ab2540c78315022a32618c26b04ce04cc2b887250e461b9438d86bb0bee1134228866d08560d8452a8613019e0372534c1f514d130be2d8803c96870e1c1b4836b0f4615a44888159168530ae6158c2d974a07c4116878c98572e943d287450f2e17643d585710e321ce46168c2b07e20fe41f985b90b7a16044df8ba70a3207a43c74c2d84be09943c98599168a16dc2dc8b8f07c6178c5234c2b8f5615c439186e50e361aec38c87390e8a1e5c09a8a65070e0e342a2836b0b8e21a45d387a30a421ea415d82b10f4e07c43cd846f0f1a130c5024c2989fe28ca613c5190e3d309628985ba98471084206871e983316642dc4ba78b8e30642e444f789ee2e9a592cb2501c1308601f80e2983f0dbc3874c1d85760e3260dc3f906b21142534c1e117d210bc5344c19885e28ca60bc471092530562108c138a3216ea608c52f02ed303e2cc8b26981b2fe42e34ab18a8a162c54b49618a2a2582373c58d0852172224cc32d0dcd0b2e262849909260b2c5584c0b809223aa580c5290dee1ce4580493f88e224fa604c1c715ed301e25f849485a70b4c57d4bf587f6278439a86e5025a1cc435e82670e561ce44778bdf026a2fd42a689bc980b02ac3d84c0384a2281a600c0ab0df92ffe0a6817697fb099c2b887190e7223bc5ef87230dca1c6c35d8135025a2fd61058bf504192fee29485ca825b10bc0964bf988a207045714135826a2fde0488450974b08ac5d24bf597e60e1c2a286b70b8e18540e3860697e70d2c1a485ca92c317642de45bf84ce16fc4b04bf188562caa561cac30b9103d612280f504912fbe19d851c978f14a45e34be994662bdc2e346f995ee18ba35bc36b06de033207ac11f01e916fe2df86b70a8e25ea35bc52910d216fc37c88d28ccb163c5c689090b9116fe331873f0cca1adc0b885bf10d1) (ReplayFast.packedGroup 6 0x21e225dc4150a3216f2152c41918310a86484828483b31f2c0ec880684fb04a4559426393720a8426c81f104fa0944131427d854a126c2a9821f0fa613dc23784bb0b06157c2d4872b03d623bc39c85c70a42063c258827d0069154e3ef874d0b06154c2d4872b0e6e23bc335873911ce171c149852d03d607d40948071043e19143e9818f006a2e340fc8527847212260a88176854b099c244429f853e0a9424144f789d6291226cc1f1045e1e3209cc5830e561cdc39c88e70b8e2724149852d021a07d409c446b97ca1e42150c2a10fde230c2df8a60854307c415087ea869b1b741b142a18fbe1f643a68583045e087c3c687d304ce21a43a1873d11ce1cb404581e904c709340c7803483d3160c56d826703c20a4c2d58b0f03ea04a458a41d98506098a096cb210f5503f61ab867e815b168c434409381561f22045c25109b1013e15082a5094900961fb85aa803b00741468ba50f4a009404580931176013c3f3822d117215c438d86bb0e321ce447788670eee222c10d81e9103d024e0458025003a013c3f3828d174a1e9443387771116094411688b90ae22744392871b07fe0fdc473872d0526076409484f68117007402780930fcd009600e804f0fce0a345d287a50eee200c04588b90ae21c64392871b11de1ce42fb86bb0126009410d8629103d009600e828d011622e45d287a50ae21c6c396872511ce219c3bb888b0b06009441a824d151627442d483f70ee1024e133821b103d022e00e804f045a1f9a02dc8ef0e722e3435585c6809f00740c18b928063135c1ec8a34804b00743e385fd1005007e3078834803b016c027802502662a0400e85710e321c6c39c86bb17e61124049401d851a0074018805b009e00940f880ad02662a0443988970fda1f34515814b0436209407e8809025a1a04342808b0e7218741f983f901ba038c05e801f0bca1a9c09ac58b15a5022e099808a825b06ac47b40fd8bb20d32056c133150221dc44d88c50ae2024e09987230dca2a4438c873901260fe453440938e361aec4dd812c804b0a345d2805b009e1eac01887ad004a1e342b887230dca1c6c35d87190e721e743cb874514ca086c3c8809307e20fe460787930b1e17242238a68812715c438d86bb070e15345fe4025851a2e9402780310f162a4c04980250f25024e1468ba5003a00c43d6804f00b61eac3c58a930ae21c8c372871b0d761c6439c858f13ce078c2e3878f01260fc459385950b2e211c3fe4093829629943ce87970e8a04d41c68387055e008c1b780ad0bbe17943d386030576149a012c7ad0b322c9c07e89d70049013e0f8822d08d61b8401a821f0fa623a42c787df0fb21d3401887ef0266016c00e828d174a0e0c321804f0496024a370c22d03e21b2e0f5818e809f04cc0fa81e10c0217ec48d84290d961b7c37486e10e7217dc35d85c701c6013c1c646cb826607d40f089a3183629a43a185f70ed2038a235c28d185907be0f8878c8323040c2068025108e06740db409387e207d41f983f90125016e00e828d174a099402d879310762f2c10d81ef0fa9016e146801d0062016c133825f032204cc540846b0c0a16643bc821b102e1b2c41247798b3204cc540828d0fda1f7c365cbe718611816413821b0fdd11ae00e803104be099c02d819108d607bc5a28599051a1f3407e8b2688d723140f7c1330ae21c942fb8ae483230a345d287ad0f221eac2cc8571048a1c6c35d8be71685016e1338265006a08b410f88270fa61ecc12f8b4501e203f42358a4d02c2278a013c02700b100c61fd8583003a00c409986cb1502016c30287f9141d016e00e80310d9607bc128826704ca06443bc805a92c3086c5e54779831e0a4610d8682832309944b0826b04d2099c1fd85830e321c9438d87230e7217dc35d86e5052228b44cd866d14da06420f7c26b04d2099c36583fb0b3e0e0c4e88bcf112e086c0f787ec8d97160c116821f0d9618143fc824d14e600d2365c26704d209ac5e588170fa607bc12886838fe211b63d980a705061d1a0f7c13307f627ac4f087370e6217dc35e81ef0cda06240c880e08063167c1468ba50062167c1468682806327cc236401d851a0e0c3658031045a00720c8c02f16dd00c614683830d960644133803083230a341c181910ef12a1e3e4880505062d1a0c8c28d07061b2c2b585830c0a093441d87f9032129ce0f8818e803b00744dcc1f10fdd241e483895491d326dc48489e68ef300743658683843e2e943c887ad0f162fd4128824d0f1e1a0c01a46d18ef22022365cba5003a1b2c36881eb04ca099c4dc8133150229cc4748a7d84362092539c265101620f43e78283014e2ab24dcc9b90f1d1b460f586d093e71eb460187aa8da327cc0998a810da2160c1fd8605141f093409689618ae225823bcc7790f9904b648d84290e321c6c39187390d761b94560812c8da304cc5408877113623145ed857107f20fcc38c86d10e4527ce3d6846d8f561e3c23689b98f261a0c3c546cb803a1b2c4dc81e30fde300c3f649b984ca07c40c787d492c31f344048779107523a61fd8583026609a4135857113fa1c6c39186bb0dca2b04548845109de2872371c6870f151b2e5d2801d0dc61b2a3fcc58304a218123bcc28314551b8e0998a8103e21fbc3f687d90fbe160c1fd857113fa246c38c872309fe))) (q (q (ReplayFast.packedGroup 6 0x31447784f517ae0842134c83304c71f0c14181fe806b00d4111c1f10fc5085e0218c0a83df11845b4897a8253211c2dd408b8662134a00ec15f08ca121200dc01b011604a44b0801c827320ac2c78a4a8253022c00d81f10faa099400e408b803604a400ec08b0ae21c6c35d87250bee295c224808b0ae21c940fa87190e722fcc38d86bb0bee007422180310b3e18cc09c4129825200c42cc801b011615c438d892d0d761c942fb801d03e2097c133826b04d22d14122821704361d5c40b87b310221a0c20c8b71155603b40d489c30b7629344b285e3104229443a3861716b607bc0a581a1057a205404184b7010a265c40e42178b3209143ef87af0fa610645b885670b76063c27585e3035215dc5288531042e1fa405c81ef930a037c30b8b5b025e1f82094c0310036022c2b887190e7223bc0f8859f04462fcc0fa86cb043607bc5ef826310de04a2131c5710e3223bc5ef873917e61bdc294804f0c39088e13386cb043607be0f586828237139c0ac847a803707c4018808b01ae07bc01a88250f06225c3f68267003a098c00d85650f9a106408d883b0b1e07d40f081eb1012190c1a989f5117a13ac2d785110a3221941e8843906fa0fbc05186310766220416a82230b8e1cf435d892d16b5088e15b858f03f2149429e8a4f07920bac23280c1017a1a643358a3482371f3420c87850b321b442dd81a912ca088c0a280f90235088e20c85990b76088c2b28a2b08ee05f448884b914460e9c1d2851d066e1152111c56508de12fc488876d0925006e01881ef006a1f34412801d0832230422182670116225c43987830b3e0a4441d81f90b1e29243a1873d0cd21aec0fa88c7050a26dc5c680a702e605d44bc860300361b3438682a1117a118415e862f04460e341b684fb08050a8652d851503961ff2131c1ef006a209400e844304ce022c0f887ed10e61e0c01888b1018a0a8424d87cd0832098c41d81f9050a1d6433086670cc610c421a86bb125a1b1c39f89d303ea231c4d38643051e0d1c45e84fb16b5098e2cf85990b7613ac4b287cd116203141b5889710e628ac0be8263098612cc16a83a10d861b1435d873f0c662c742e442639162220417084b3097e22f446b826313290a860f78035104a022c45880c511820a44150883a89eb23bc39c84f50de907be01a81f104361fb20f4c19702b5054e4e980e1009601141a3402980521eea045c1f10c2a02ac0a9879303d21e440fc80350f5600c40f781f1003a110c0f5878f0f1a15bc38c871b11de1ce45c68285134e292453187a90c861e9c0fa808a8c2b1e2c11587ae82a7185405581528c2b07c43d7822b02a71e2c0f58686811724b439c87970f3a1d1403885ef0c0e191436e861501161adc0bb8005029a054c0668bd90df104260848a770a8e0832293c1f90b1e149c5c6465f8e7223bc296816d17d5044639c88ef0222043c4aa820c811723bc294808b10d1190e25f8be0847b0dac11e46338b0619ea12dc58304b518160c18b808bfb09dc51744bb84e2199200ac183002911ae2378c06868f00cc1a341cb881a2e2a0aac1cb02a907be133846b03d3086c10e81ee8273172454185fc806300d401888c50272226c43b8787097607a43028129104d09ce4bf820c825315c439281f50bee0074221827302522a6a139c5710e361aec38c873911de09ca30ec5710e361aec38c86f711de14a405688d10a8e15140ba820d018228ea302c21b097507a60c182670c0904e6018857e8117172c58085470b1a08341cd83628063160c09c808b006215c438c87250e361ce42fb86bb0e5a29b44e485c715b6149429681f5150629fc55440318272022c0f584bb030600d44398783112e0a4441d824d043620940fc8643025204bc0f488ef0cd600c45c6815112ad07a6340872b03d100c60fc858311de19ac39c82850476255c4e485c7134e02f4018429183d600d4368422390d2118458b408b8976258425d86330ae21c6c396808b04ce0a4209cc4bb045600742218035044604b42c187450f2e1e7432f8793049a04e44f08adb0c39197e3c58035025a15bc38d872d01161a1a111c4bb04ca099c31985710e361cb4045846b15e2088c371463384ce00d453e46298a8a197a30ec3f70d120a4c58685a314ed12ee25d89b88bfb171c2e4852d0d1d12ee2c180350bfa07c43a687d90fda15c438c87250e361ce447386bb0e5a022c56d818f0faa099412685c914fe12ea2fec1f1127917e60ec883888db11b43f8457f90c61eb2282c267015911b6236880c89b30ffc28285a689770a4c2e38129025e28ca150c2a11491117624987bb0a2e143c14a43c9856e293c175854b11aa1a62131c6b90a9617e201ac22d006903ce04987a6806b03cc0f88263003a0e0c2e7822f0f1a12ec01a826508ba0f242bf8963043e1fac3f287d3149207e4319445d8b9e117225dc599129616dc5c784050a1a15da22ec1eb0bfa1f42079c1f1003a098c2e7861d006a136412587af0fa210645cc84bb01e6117226cc01d04c6173c0f8861d006a13641c1821f0fa6035c2cf87af0c8610645dd461d8b320a9430e85b70b722e3c20280a08c3b166431584bb0a2216e42028576814314742718249014203d2307c513142117f628a84bb124a1e7c24b85950b2e2ef22dfcbbf052a22522a9c7fb108e1b6a27bc5950b2e) (ReplayFast.packedGroup 6 0x3c37e8011003607fa3b0c0110012003c00d87168eaf1d5c10c8760854b174c152476180f601e403980110012003c381801b0e53247c37fc0b30022002400786fc8bab15945fd80968483162412044d5810e0bba0ecc3fb09f2282a076c4d5019f28cc40640bb8502020c0768b44812f1f2c4b18097104608943f582291182089c3d480bb116e15d438c840b0e461b9439c866b11de224c437877f019e076441c89b70b1e09c41a985c7085214942ea8a1d08a10766394880703b21bfc3e54729844a079c3f540cf87e208943f581e7100e08943f582291182033c11381d90f961bfc05986048dff230c06782970b32189c55580b10dfd161e2c383f50b4d197e09580c1130917565c6816b050a02f4138858f03f204c40f38a34881709dc32f43538b1e24620ecc0cf045202ec2cf85d4819f1f2c1a98229118202ec45b80cf118615c438c873910a21db444c858316e2097c4e48729084a22bc1be8761081607623b6c35310a21db404b88230452230405d88b7019e230c2b887190e7221bc3c0877f099e068c40c829b04be160c14080851392171c214842f0ae21c6439c8c29129a0ff44f84851812e208c11488c1044e1ea405d88b7019e230c11287eb10de1dfc41c863d8ae21c942fb87190e7223bc31e83fd09fe27c2120c24f04810d4e1928097104608a446082270f5202ec45b80cf118615c439285f70e321ce447782250fd621bc3bf85830c7a20e41a981d983b2229231ec583136e09c44e485c7085217e65168a3283b308a446080bb116e27f428081d8866b160c1b0863c819f08943f583350b7216dc5c787cb081a226428880ce866b08943f58851066a2d7c3e543358a32033e0f38806817702ec46185d30f96051c1528419066a16e42de885106820414053893c8177025c41182250fd602ec13881e70bf102ee04b8823044e1ea411287eb045223042b787250bee110c05d898b18421c6451288ef112621bc3bf80cf0cbe180a4c5c2250fd60a34449877f1316077c53a498b844a07cc3f5462983be2adc53a40bb8f96025c4118229118208943f5856f0e361cb439285f70e321ce447782270f52224c437877f018202cc2c188a515b609e453b89c90b8e083405d8c2108661494314496181821c942fb87190d8223bc06e86db021a232a428c5970b2a22621eac549070d0cd62e985b908b2165c2ca833511310e4627c86168523167c61740978432025a083c37907220a4204bc85112c21f2a045c589049a09840fc87190e4a1c6c477866b11ce1cb4106823b020e23742d5809707aa022a4b1c85112c3006c05988a48edb16742cd8898852720c455742918ab60dec3b682aa82eb29541488292800f1184324856f0e321c6c477892d0906008c003817492af255c42a80b316fe21224abc0b31092215427c8957109d256e0988bf692af029c13a84731695252e237898a927b0fa44d5490983be07cc30340d186fe03441d740cd841e082c08980cc864723a43fa42a78646005c14a8bbf054e0aac1ca4185830a2ffa483c6c10e722f12295c52b02de12aa269c27109a51cbe2c7872e91ef145c287871e8a9f11840b8854e91d3144461348d7818a0dac38c86c1074225a439285f711de083c37a817102da045c55b83468a9f153c334820e91ab2a9421087b68b83170438748d182e22ec44ac820f03922b52361c42b06d625a458286c28c8f191c407461d8b361872463c67304a5188e31185a68b0b07cc56244f38b0a13cc2d3453b8b061c6438d87390e5a171c29d8966913710ac1d1466f928e006c3d0461583f219bc334820b047205a45db45238a46185244ac2810bc522262898a46910f069412248478b7a16e42cb88468ac7157c2b1856110a2203c42580c5102d218e18a83210a391d961b5876508621a9c470869501920b6c1d0476586d6256c1ce80c90ec920d61cf839d01960d1a415c52902e21bdc40b8bc7138a12aa40bc6f711de14a40b888fa901b17142e581bf15ed0d4612685890ade1c6439283510e351fe60858886856b010415a82f08fc30d5c1af828e8fbf07e413086f48f3f1f0c60a88890b6d1e762878c168ef313e44514771849a1ed23b6c831092d001e0fe80068ed30da42ae42e985d2274a3a3c3f116e91cf651b86a68aa71fec28c85528df30fe460e46f182ba177a314c1fb11c1164e2c885930c51176622185d88dd315cc3788b5a8dc7086c3d74381818a2ea20abc15700260e02370c7cf082e22ea36dc10b17211b3652c88088d97275457e46c78162276c38045ad87fe16b2362c1590ab91ade2728a508b5b142c2d640258b0e0092355ca6d0b06226a347c19716f905ee0bd815a89c7166c27146898b362d9a19ec1271319009e19e80268d0f006c3404685801e0024388468197361e820bac20b041a05d40b9897880ff0314215807f0dea241c57344e389c6092233fc3e10b2a187c21087c28cf7006c43d46678a2202821d2c3a50fc5199601a801b114e02cc3e6447b88f622a230ec59d0599185623384a48807031420145af81661ec2201c8ef0d82100a29ec2630ffd139e00d87e2805b00cc01682ee89a71ce4477858f15860a1223dc0b30f9d100e58d86f4839b1c9c0e643c981521bf21d3c0a916a500d60f88035045a0e9605987ae86a702cc3e542a181661f1a148c1e104f900d6116803484d7)) (q (ReplayFast.packedGroup 6 0x2b22010c07300f601e439483830ec21d7c004800f00221bf43ab802101da089c34285710e461a8438d86bb0e4a17dc38c87390cd623bc221807b00f201cc3b1876b0c6608143ad8039054a097c3c489c9157200843ba803b006e10941d583b90ece15c438d86bb08861dac3b186330e321ce43ab85c70e4a17dc477802b147e1b4c36b86dd0c72019c09d860701c6071c0208bd480cf1b4c0108775007600dc21283ab07721d9c290871b0d7629fc3ab87230d421c942fb871911de1d8c3b5802b00ce011c06f80e3011e0bc415882b9056e1a944bf877d0a5e082c3d48780840b0084221876b0ec618cc3ab8775007600ac01b81f9136e0a145c6835304e21cbc51f80bd084a29fc0e386d30dae0eac3128607077203ac3b3823f008e135c07186a5011e289a01cc5710e361aec01084430ed61d8c3198009001e004437e80ed0eea01ec03c8073007600e401b875b054a1e2414e83ab07721d9c10282f50f0215941d9855b0ab212e412284e50a690bd62b8871b0d7629fc3ab87210d921cb438c87390042110c3b1876b005621a42948adb022e09dc51f86d30dae1a9430384ef06be150214ec5710e361aec01084430ed61d8c319875701da1dd438c8739084a171429082050ece0ee4112874f053a20ac04b429d807600e401b89330aca24a2102c5710e321ce438d86bb0042110c3b587630c66171429080ed0eea00ec01c85290f0227a43be84f90dd103b6008800f001203b400d870281db002400780110dfa1d5c0558685018a03b411289830e9d03b62b8871b0e5a008438c88ef0012003c00886fd0eae02ac34280c5179203b43c4858315b61b044b4843106d60e8439285f7053a0cd410240ed8eae0044004800f0ba6306407642058eae031403d803b00721d8c3b5858305ea13d4102878105b612cc3498535099e1a9219ac7570d8225a41e984250012003c00886fd028e1d9c1b580c507420a34221876b0056115c2e9878907fe160c21a82f509ea09dc102878109861d3c3148152840b1bdc47788fb040a128438742f58ec61dac29285290e790a762b880110012003c38d86bb0dfa0e5c36341ff8cee094a076c28510590086004800f00221bf40558020813b02240c540218eae02740fe81fb0a9a151c1e5877500221a142b887230dca1c6c35d87250bee1c6439c81ff0012003c00c80ed16f2172413c82070f820a7403d807900e6037c02080210ece0e241db891e81db01e4039807b00220024007877f0022002400780190eae02740fd854d0d0a006c3af87570ae21c9438d86bb0bee1c643b1876b044a0e1c3a784471842102c430409d8022002400780190ae21bfc38b809d0e461b94076878907f62c7c22883fb0eae15c438c87390ec600ac4f88429085e0cac19a40ed8022002400787570ae21c6c37f856b03fe0f3c1e587750e321ce4477803901da20b45c6858f0e5e0d4c290842506ea156c1b4855505ea18bc24f809686eb00dc3188529012d03b60088009001e006434287570ae21bfc38b856b03fe0f3c04e83cb0eea1c8436487230dca1c6439c88ef0ec61dac015859908820dd41f883f907e60c644b2844d089e0d8407680c104f20832226c0390ec600ac2228541129e14945c28781096e1d3a1bac0110012003c00c85710dfe1c5c2b581ff079e02741e587230dca11342288361183610942b8871b0d76006c3af87190dee1d8c0158429085e28cc17287750ed600ac01b8374888315c438d801b0ebe0b943ba87230dca1aec38c86f70ed600ac01b84eb06320fc42268451085e10941b0853906eb08941c3874f06d21524318860b012d03660258976813b00440ff8009001e15ac37e809d01660f3a04ec0110d0a027406c87570012003c00c81330ebe04ac09883cb0eea15c438d86bb0e4a192c38c86f711de07fc01c87630ed60b941db871714ca08943a7837509521e044be877d0caa057422081bf12f112a63ab87630ed600ac4bd8171037e17bc301869705b212a42a4846714f10dd63ab80390ec61dac0c5817110ba1e0432a897d0ef902763ab85710e3223bc0ff856b041a083c04e86ff079d02760088009001e006434281310256097c099875f07961dd43ab85710e4a17dc38c88ef03fe01ec03c8073076e1c5c1ba87890f961d6c5a280e7013a037c3b587570ec6201c01f88ea900f08943a747cb850a1d5a1bac1310ed604ac099875f0eae15c438d86bb0e4a17dc3b183fb0cda08943a7837511d50f2e00881ff0012003c2b58397169a0f2a0e2c0c50dea083c0e28171068d1f060988b248bab1924011848283ff175400887cb0ae21c6c35d87190e7200240078079007600dc3e087750756109440386fd03fe257421f838707ba208a403c757040600ec0088009006e003c48a8b0316121c5a3e0c0110012003c4ed87ea8bab00443e586850ae2002400780190baa201c3ba45d5807600dc1d584250e321ce43ab807b00f201cc3e0889112ba0d4c3ad880d0ba9208e03c807300f61d5c1a9875b0aa221c4406c25f1261201e39285f70e321b043ab80110012003c3f087eb83fe1bf23e0c079007600dc2aa87c08fc325a4062899e8f970044007800918011ea608a87230d421c6439c8757007600e43b1876b005627a458884bf097a1dd43a78767086203241cd82170fc20bba3bfcb4d123d1db638180110012) (ReplayFast.packedGroup 6 0x16ec2ca85970ff9077600d80ab0292029c0588703050620a40a587950706060c1168853054213ac184839704360c0c407884f09f221542b98191108e16ec38c871b0b0223bc39c86bb134e09c44db8b8d03ba0d4a184c01b10960a8427580ab00361e540a480a701621c0c1168853050620a441f83830436203c181884f00d207e41b585f10c4615cc23f87190e4a1c6c31786c10bee1aec3f0845a86070c244a28aaf062a2e1a150c0ab00361e540a480a701621c0c116885303060a0c414814b107e0a8442a85890436203c2b8871b13fa1aec015830286132db4184430b8d8223bc1b580c50e1e0e84250820e861320c43fe430380d207e413889f10ae20ffc38c871b11de1ce435d89b7171a1bd43978353038e28fc36a86d30c82304435242a18156006c3ca8149014e02c4381822d10a6060c141882902960644423821b101e07e42b887190e3623bc39c86bb136e163c397835304e22e340e386f503bb21a42ec817703ba28fa0a4c01b0fe901be1ad82a105e101b61fd850116e900661b28149003101a61a5889700d2168c3554069868a21141858309060601bc03680690036164a2d0c4150b790d2e2b5834a8b27221405982fc8697199411488448693168c2e24345868a08a444b43458b260d2c2d085b906920d141f885f3089516862d186148697164c1a583450b421a3c2cb85e1082a18542de874109d61b242a0468f8b722e3c20285e08b43164c2ca85b709d61682314c4110b71164e2e9856d0e46164c37283f11595164e38c85930e7213ac30a85ba8b271c843648abe819f2afc067452784e2149a22dc5890b250426085810881a30f040684443882222321e7c443079d108e2218422879b110c1e6443f888610fa00cc45b0031115622a801888b3116400c41498292006209fc13f003110e621c8018880f101c00c4405880a00621dac3b500310ef61de801887730ee400c436586ca006221ec43d003110ee21d8018881f103c00c4417882e006220ac4150031104e2098018828b051400c441988320062208c41100310eee1dd8018878b0f1400c4147828e00622e7c5cf0031174e2e9801887870f0c00c461586920d2c2c085c488ef144c23b45e1802e2efc14a86d88b9b0dd416f80788b431c2455f43ad80960bbc150c69f0ae5016e138805a816f1b6c59b401f84e2185200cc2a10b42007c31487010032228406b801b109a17343f3856f0e36086435d872d103e1c4434740198b9a1f9c05b887f1142035c00d884d003208dc45a84f9045222e42b789f10e4a0fc42fb833d002902de06b88a10036213400c85cd0fce222c4338777075a22e42b787190e4a1c6c47785f7125a1cb438b88b50bc202da38bc3ad117222842e687e70ade0b9400d884d0432207c38881f911ae115c455468f8072168400c83ad117222843e38589046e17343f38acd0d1e00541f889b28bc3162411b84f912822a9c2d383f1002a049c2f0471182e22e7a380c3ad11711bfe1ba82df16051a3e34785368d8f067c28781b68d7f160c5d944c38986235a342c543165118e629082048b43168431c87e68b43168400c859f1286089442645a180320eb445c85a1100516b62648980895b0b8c256424f8ae21c6c39687190cd623bc2c181f9049e09c41428967004a16b4137464388e60ab2318c0390ab9159e1388868875b0a84450801b0452213200cc3ad109a006433243ad803208a445c40b78432207a00cc5cd0fce079c3e380a710062e741d682a11176159c00c8191016d159e05887c6875b22ec2e687e70ace213415081e70c620eb432187c6875b22ec44e8a1b0759190e2cb85b9052e2dc430246318b9a1f9c45d86310a3218e60f388028c6317343f382a11176159c42683190b7a1816113860481a30b7c0684629973a1e92311c9230ae518461db84408b9b0894426856780360a844504453971a0a140bb80bd08a51596140824683430d7c3ed417b818a0a1205dc1a102f5004e009819b050603d2004c0090175041e00481068abf002444a44d38012134a0e6c00903990b2e00482ca8a6f002440c42ad80120ab218ec00906391346004892e863f002418f42ab80120aaa189c0090625132e00487528503002414040838012020a261c16113f5130616c8a8e893700bc30843578aa200dc38182190e16089411386ed0e220aa615489a8856b0d5c15a43af90b20eba154c0090b1e09c40fc82ab055a0aa44778739171a0a144bd86f502d202e410287010766148421285cc801f0fec15b84f9001e15142a486228237126c08d40979296025a02dc05b012d09ae1358096897f2d7404b44bd8c86025a235c46b012d12e65f18096896f2bb404b44b58982025a259c9df012d12c63188096895f273404b44ad93b2025a254ca05012d127e520809688ef297c04b4475956a025a237ca45012d115e2688096889b27a404b444792da025a220c933012d05fe0bf8096879712b404b417d82fa025a16fc2df012d0e2623b809686eb159404b43358abe025a17ac4bf012d0b8e2618096854b159c04b429d897a025a102c4b9012d03b6259809680f712c404b4079896a025a039c4af012d019e24d8536807711d404b403988de025a010c49b05c5004624d84ca801f0adc1fd89530d7e0e12004c011001e0024010876c806f006c3f54021804208a43c2402b87ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1e844f883f1044a1f8c00a863d028d0fb613188330b12093446e866487d700e423a87db15ad0f9e2cb879e87cb097c5d143e1978225621dfc583015909a613487fe87770fa421f4367846a00d43eb435d8b3203da0cec19d0a2206d21abc2af0ed20e121a8c50113e10d3e2908072849f021c141406980d2093a0bac06902e9001e0348006811701a4045434b80d21d921a2c06912110d060348a70867b01a42c2433780d20d4219ac06911c1085e034821684fb01a413e431780d218ca12dc06904b50c560348af684f701a413d430f80d2279211ec06904790c260348ad4860701a432c42f780d20d72179c06916710b360348af8859701a447542c580d227b2137c06904dd0aa603488f4852b01a44cb429380d22b42148c0690c150a0e0348a7483df01a455041e980d2245a0f1c0690801072e0348578837701a455441b780d20c3a0d9c0690bd1065e03486a4832301a4356418180d217ba0adc0690c0d0566034860280e301a4038415780d218020a2c06910b904fe03486a6824b01a42f5411b80d22182081c069141904060348a3481ff01a44bc40e580d223f205fc5d30b41000600086650b2e16542ab80bf044a214c38f84c7131102fe0728001017e165c2cc855701fe08a41138b31083a1fb424b83390b7a0a6414840ff8b32000441d86650b2e1654429871f0fae203c28985dd08dd039600080d58cca086410f8852802f269c4f3835b05d60bc402487da8003005c2ab8513092e0ce405f85990b3e16f406a8225044e0a6400040d5802e144c072856f0e321ce406a85990b02006c3eb8829012e086c2b3880e81cb005c28980d5017e166441987e3044a025c1a7884881ab02fc00b85130aae125c1628339055e16642ac85bd0c0a03542b787190e4a1c6c2fb86bb11f2006c4218829109603943ca833d0521039610e80e509a6203a06ac0170aae144c24b8339017e16642de8605134a21240f181b90ffd005e2cb85950b322efc00b829506ae1c1205fc5970b2a16642a88557059a02fc24b8513158e2efc00b82950aee00dc38f8229015e2d4410c8b3105521c2a061c71f177e005c14a8036817f16542cb82cd0aae125c2898bbf002e0a5401b82250e0501f62158a6a80b301a439285f70e321bdc47780c512c2234406f400f8292006c0ee80690fae029c0588703050620a40a5883f01561e543ae8383036e0164007807d10aa162403b8853043e203c05f83fb03022dd42d285a706de198430d82af0e6226dc3cc8a2d05261bcc301884f1282177a05fc0a701621c0c05582830fae06dc007838300fa215402c807710a6087c4148589017e056406189ff0ff9030e3eb82830186005c1a08337020a24f422c857b08a9030e47b884f050620a418b819d08f2138426e815b0aba055c1b483bb0366017c061817f096a020c1b3843d08a9030e40781f904e207ba05fc103082e1c7c0ce81b280ef0e0c2ba80150e8e1c6a007c059036e029c058870301561e5403b81270fae0a0c41480c311d223dc42a8957109e16241fd8181001e214c2d3836906d6210c395873510960efc2b1862080ef03fc05380b1027e1c0a02cc1b7014e02c438180ab00b2212c03b814501fe04041be8321062a1e5405f88470b2e17642b086c5036502fe0938283105221544ab858907f6214c2b080c30b4a169c28d82af0e6a11cc24a857d0c4101de0348059036e1f5c05380b10e060a0c414814b107e02ac3ca875d070601dc03e885512ae16241fd8853043e203c0c0836f0b4a169c5ba82af0e62198430d86f3136e1e6451686030bbe250415c884f108611cc262849480fb0a0c0c880be80ef1f5c05380b10e060a0c0558407017e212c21c840706fa0c8418a80a701621c0c03e855708e60e2408d83ef0a3601da05fc59f000101f642580a701621c0c21c840706fa0c541418829015600540ac88530542087c1dd8105101e115402f85dd0dfe0d9a02cc315036e1f5c05380b10e060a0c41480ab07060e5c1b580bf08e6072c02c88550b120604203814502b20a84165810500be06c40ad801510a6087c40780d500fa049404185dd02fd0566414801510a6087c19a85dd101d051607f813f827e05140418197036502fe03480ab0f2a0dac3eb80a701621c0c141814b107e0e0c42780bf02b2214c4ab85730c46101c39282bd0bee0054093813f028a03740718083008a06ec4cb4159814e02c438182831052213c05f88550b120dac1cb8321062a1f5c0558795043e203c06a81f9018a146c2a78159066a0e2406182a1020a017c03e82cb024a020c0bf81e885970f942ff42a187d60fb42ae40c381fe06e205fc7d7014e02c438182831052052c41f80ab0f2a1d741c1859f0322211c0008127017e214c10f86470b9d02fe034836b0ada2614392871b017e030c2fb86bb0d3a038c0ef80450c0506de3eb80a701621c0c0558795070613ac179884b06d60a8418a815900b2213c27c8b8910a901663818383155e0abc02c82cb0c46214a0acc40d0206101c1f083df10aa06dc4ab89bd02b2214c35c85630ab90a8627580a701621c0c150885509f20bdc42742f389d6029c058870301560a8442a84f9109e2abc23982f305ee0c541be80590aba0b2c2b4823485e72abc4a282f305ef2db43fe42f38aa2156418a83e700b20bcc17b83a88543029c05887030322) (q (ReplayFast.packedGroup 6 0xc0628961049d0dee40284eb012d0cce12b892b06650dc62e285c704f20d8a0f2c21903c90cce1ff8a7a866300042dc432f8ada095a164c377076e0b22195c32f06560bc2039c3c3076a1334039430381220c0a185c5d30c510b9e2308529135a120c173854086130ed457d40e185c60382164c2df088223fc091c123087d0b0600085b70b72103415ac50d0c1d095e404822903cb05240f1c5af0ffd075e602878e82fb102416441538a5202b42b68543121904ee1bd82aa81c30e240be85cc808b095c3e782170f1603142b8871911de0a143da82030ad6011414682670036100c27a82110f86128c29d82510f6202d40548235095e00da022c2170f1603142b8871911de1c942fb87390e92000c3db80450f6204ec3e482250f5e054c3e181e30f7a012c070810903ad078e3d78817088d054e3db82250f5e01143d882570f9e085c3c585710e321b044b484350b061c942fb80c50e921ee4001815303ca0c240f141e584ee070427a41d78096075c0f1c1e5050603820a9c2170f1615c438c86c112d210d439285f711de03143a480030dea0c2c13b815303ca0a0a09dc0450f62085c3c580c50ae21c643db82570f9e1c6c49686c10f72000c28389f1029a058446d82c1165a12642a4839f0862130c0f14045842e1e2c06285710e3223bc14282570f9e160c38d872d000606a415a85a904a619e431b87b70e4a17dc06282250f5e037c06e8961008a04ea15ac0c50e321edc2c187250bee1b0427f822501be146c3d7804500960dc4218840b102e20d212bc2170f1603142b8871911de0a143da871b0d76000c2cc82570f6e174c2dc83f113b6110a12bc2170f1603142b8871911de1c8c35086c10e921ee4133840309ea084446584a3038e10d421881f502b228cc1a382b504e5085e11387b701ae02bc3434209857a0d2a103c8ef02d611942e0820a835f0adc4fd89a11241000e21581af0702027c36580030afd06be04f847b0d462524062857100061c64360889a824f255c3db4003885615c438c873916ae000c39186e50e36049c2b0842b0d82081c37b88ef04ee09e41a3839d09460e62093c09f0ad61abc10b856d0e461b940018267024e1edc2b3814d844a1eba093c42b15fe049c04f800304ce097c0a6829b10a905361fd80b30281027e2b687230dca0534104800304ee09e41338561013d01fe48e807e813f10ac38c86c116e60e5c15187230dca1ce40d78347106a272c56f8a33061e027a0d7c42b0e321b045b987230dca158a0a6c209000609dc13c842b018a15c438c87250e461b042fb86e507461f041a38983085603142b887190d820e8c4778003040e083c1048739073e151449d827704f22dcc39186e50e4a17dc3e080710c8a07bc339834706e20e5c15186570b3e09c413381770912053410b8a3306620ccc12b81af0605081e2a68207073d0e661cc820e873b1ce4360842b0a9212741ce439987322f4224ec543093a24ea104c003085615bc38c890704122f1a10bc5f317e1055e34080af128d032e057807f8f2a0136112878c800726a403f842b072e23bc360873917be0a8c46589390b96255406580c90a8a16342c5820b0ae20e740e3872309461a843728a1d089615a40ab8071106a0c542fd8645065a0bc410b804d000605da2b4c5750e461b942b04567885615c439186e50d421c6439c86c111de1d243dc85671272232c2e589550b1a162c06580c90416071c10b8a1d08960bc419681f30629159e2b8871911de1b04391873908561b9413c8567073e15342a2837306e2083c49d85610f72085c3a486e50d420d6c5958a33065a0bc22b3c26704ee09e42b887490e4610ac37280c50ac2158e1878afe8ac310ac5d74313815202d4189454f846e0052127c0dd049e037a28dc7250bee1c6439c87490f7203144b080dd01be021c1418a3304ee171a270c5831392171c1068525022a06cc43644c783661b5a260c0c50182049407f8695098113164bf8273041602f40b585de896b13cc55385a70a86120c24382bb066912860cf850f0369062e2b6818b0e3624b435d818914ce299437c865f0679062e392864b03e61c6c32a85f7031605740ef845a8317062c0ef81f302d6116a1c8c92d0d760e4223fc6bb125a20ba237c4110b69116e07f80de88b300045b0441b8cca2122200c8ef17d90fb61f8801487cf0a041224337800216da131c4150b6909364a7891314850506126843d028228c2126c1411681088e0f5884882830504275822307da22a2111c24d0432088c424407385c201ca111c2230436093640d83e7049a098c419814109fe0cdc2ee87e2866f229c40d833708010f9e131883304e20f9a1f5c03908ea106c24b43e784c620cc0a0824d114e07e427585730e321c8c47786a10f861de404b803908ea02ac3f1849710f61e843cc82af0dea26dc02582f106be0faa126c56b049905060a088a7049b199411488488283098c41983e7115216240a08849049a23720a0c141087b08943f1414184c620cc1f388a90b1215c438d872d0f86086440d85a707e21dbc42f843d028e050431e87a0887b089c00a433783f21dbc42f8261066d0f9e1f383ed8b6e19fc2de43e787da22a428c851107ce187a200c22510910fb61f68849080208a4453441d85be1332200c3ed1092098c419876f10be1f0c10c881b0156) (ReplayFast.packedGroup 6 0x1d412b81e50fe20dd42b8871911de016c142855b01b5048e03a82570ad60144357859902da05cc16f837506fe002c2208123075105ce0b982df06ea05243fa81e5075e156c2e684a90d6e271a0b9c14904621fd20b6c1e50fe2095c0b9816d0e320cba0b9c2570a5215ac02886af0b3208dc0c180750b3e0e5c1728009029207943f887f70ea209e413b8173100a061419787190dee129416c86930ce609620c2c2570a5215bc2a4845f02921d4438d87210d761b240ee84eb0b760fc42488951055e0e143ff41738a5215bc38c87210dee1ce43648173135901d612b8051072e0b940a481e50fe21fdc3a880750306132417188050a5211842b787190e421bdc39c86c9119a05b44d6827902e70b640ee869509da13ec1a087bf0b1a29aa0b6c73911de14a40568547160208344e285ca81a7095c0f287f104e2163c056407584ae15ac02886af0b3e0e5c1728009029207943f887d100ea15bc38c88ef0e72034c1a98285084a02e425940d382921fd43f9829701a501d62ee82550cea1a5416c807481a7095c2b580510d5e16640f282df048a091c09080d301cf13940e740db81721102069c3750752156c2ac820502aa091203ac56f0e321bdc1d8405182921fd42e9848c8013123412b85af0ffe07943f887f70ea2075c05085710e321c9439087390bee1b2402883f907e6002417f805d1466033c222854080bb04ac13c8454801316bc0eb80a10ffe01441f983f9001207943f882570ae21c6433588ef0fee13ac2dd83190b021fcc0fc827104de0a12028c00902da16bc3ff81e50fe2095c0eb80a101b615c439186e50e361aec38c87390cd623bc0a487f501ae1fdc3a8866d030a1fcc18c835d09d6039c051812107b6256c12b81e50fe2000c40085710e361aec38c86f70fee1d4437486f9071a0e1c32f87fb057a0da42a48a330962129c0b9823c801305b42d787ff03ca1fc412b81d70142036c2b887230dca1c6c35d87190e7219ac47787f70ea20fc433681850fe61ec420685b10b660fc423e825703ca1fc40a487f5000620042b8871b0d761c6437b80d7084228440d1800900ea10fc028805d12b2127202ec5710e361aec1ba803b16122442028c1490fea068c00480750a6e0794290852906ea00ec48884e911c60da40d280d3070a1bac5e9805100ba12a425982fb012906160fc82710b1e269c4db8b8d047608e4397835307b2135c0a88a1d08a204c4080416d8b5e075c40280010f6214c40b685bb07e210345088471000205243fa8257014207943f8800310021ffc2b8871b0d761c6411287d1030a0dd41ab893e830b1bdc29483d5120105b62d781d70142095c0f287f102921fd406d80030f62201400088010ae21c6439c866b0b660ad41be816d0fe603c41ae416d83f209c42c7823b14ba0d4a06dc5af03ae1ec404ec0a104ae1ffc1608805030a0fc42068421142215b438d86bb0cda02744c987fa813b095c0f287f102921fd416088050ada1c6c49687250bee1c6447785950b6e137c26e84eb0fee1d44172809d038e08943e88655154e036c0b685df03dd02760a487f50582027440241c783ca1fc4062880104ae1fdc3a884a905c6062c3e8418585822014050825703ca1fc42dc89750ae215642a8858104e2071c38c8003015a1fec4778739100206141a982df135d028612b87ff066e201424484eb01421fec1d5c5730e361aec37440a182921fd42448337100a174c0f287f104ae1ffc17284a30ae61c6439c84090172031440083b905be0eac2208863084a15642dc8b8f08320d4c05087f2881305243fa82570ae61c6447785d3081206160f287f1050a25d20b6c4c5041a084431f8b2d02da061406f44a382921fd404ec09d093b08943e8448982921fd42e980bf0b7a16dc202859514210cde0a487f50ba6122419b409d84ae07943f885730e4a192c38c86f70d8223bc38d87f70ea219544ac809d018a25a42e18bb08393174c20885950b7102760b88959131e2e8416c8693098a177c4bf81c902ba083c04e84c089330ddc37f42c986ea0b22246c80b00ee078a244c2b5080a0cc222ac0c1022210bc08c414982921ec2204c4190f610526059828d02921ffa1ddc5d30b79048609083ba838f1ffc15b825703ca1fc43fb87510ae61c6438d872311de1ce449686a1136e10240628353171a071c397440983ca0a143f84355826607d407f8984838f071c4af835505e20bac02384a30fb50e8e239855c873f028c265434f89d6123c246834f0a810cce31485bd0ab216545f7839486070e4438d41dd8606150203bc077044a01dc0ee87b080ef095c0f287f10fa20ccc3fb87510ade1c64392871b11de17dc3968b7507f61ec4602878f0292006c0a38077046e0e7c58782530cee19c41a280c10db6037c106803f03f607f42ed439f8666095c2b7871b16ea0ffc35d802b0fee06dc33c82370036095c12988d8873b109422a4399978224021bdc1fd183d0cce0eb825709de0ccc495802a86670e743e8825703ca1fc42b887230dca1c6439c85830fee0ccc0d986d7032e1d4427c837b077e29ac13b827903de0e643298362873b095c0f287f10ae21c942fb87190e72160c3fb833303661b5c09f8695032e1d4427c840b100a0e641ce85c706e228b40f7439d9002095c294853905ba115c1d687fa873315c439285f70036))) (q (ReplayFast.packedGroup 6 0x1e4c38c88ef0e721e44337879501460b7c1ba825f04fe031c2ad803b0a6a03b40b48211041602e43998954818f0b7c1ba8079095205a42908bea81470b7c1ba8247048a028c09084b10ab612a4272849e810b060c337879501961d143cb8791010e15cc1ba82df0e321c6c391823305661aec496879304de1e840428247048a028c09081550962156c0738204810b097c14080850df21ce4373840b11de0a3c2178111021217242e589550c12150c2a2858b040e031c2438334813f1e4404f8573023a2f3204fc0cb0f22027c14687450f2e15bc02dc4610a521c6439086f70e721b244d688cd02920b6402d86970d2a19741a0854106c207da09bc0cb0f220a343cb879b06b615b438c87230e421bdc39c86e50d9204dc5e6852908c22c2c0a488cd09d613b427e84fb032e196c0fb808d08a20fc418c413781961e443cd856d0e421b2439186e50d421c6439c88ef06b6027c14687450f2e01342058137085e0424227413786b604dc0e2830709da28020e2c35b03e6071209bc305061a07cc09b42b38196056c3c8809f0e8a1e5c2c78271068a0d2c3cd856d015a1c6439187210e721a8436483530b8e1b9c292804d13ce269c1ad80170566273c50082fb13810d2e065815b0f22021c1db84990bba01321a2c15b0f2209c42c780cb010e15ac3a287970f4202b42b687190e4623bc39c86a106a6269c4f385c70dce10942928a1d068a0d2c51084b086971e843cd83cf056e28f41d4434584e2163c2b687190e72171c290871b0d7602b4043855b06d20d145b1879a868b163c19784a905c61e32119c3450012056c3c885990f2609c44df832501961d143cb834b0f5608cc0f3878c869715b438c8739134e279c37381ed051d0d164df8519130e1e2a197c2710bba15cc16f8719065723bc39c8b8d0b8e05a431c420984521eaa0adc66f04321e5209bc15b139e18d409b8afe838b1f6c0c08af50321032e33787950432032c3c841af926a28a2065c3570cde06bc3d08629082226fc2de85190012079c06541af868a1eac1ab832b0f4e15bc38d892d0e321ce447781af0f46071419785b9183216f42ab85510f2613ac5c6872f133a19240b485210f360b7c10241c58cde0cbc1ab832b0f4e16e42de89bf0a32071403f41af868a1eac1ab832b0f4e15bc38d86bb0e320dac0d788f90be212041f885b9183216043c981f90e1d06be1b583450f560d5c19587a70ade1c6c49687190d821d143cb8a6717b206bc1a585b9183216f42c0879309d603a4324820909150d2e1ab832b0f4e0d143d581af0ade1c6c4968bd914ce1c6436087450f2e0fc420a8921137e0af4481834a86af174c19b434b8c921214232834a868b08a419bc66f0f290cae198845906550cbe20c878a8657101420a8a4686070a744c04291951200220bec4110522304c27585110186120c157817c85ff1414332418d8336189c4fc8213031a08d2148c4110b7507060e0854083cb14a41ad836106b21b0437b873902920a445e385cb0b8a05bc2a185450b160c54252819703ca2af2148c52906b60d841ac842b085e0a4423389cf0f7e14aa17dc2dd0fb61a4c024832b032d09b639c88ef085e09e413681110212046203dc205083a01ea160c42f1382060215ac407047109be1db849884b70dac06288130de90966062885a839b101420a8864827704ec0e6425787120ab212ac01b113d08f60008924847308e420a86e08473003420c8878846328742a041e5885a2ed2047c08f09a9078e39186e50e361cb438c873907ea2e0c2c341dd87fa2b620ebc02b098e28fa0e7c3fb0b4d071e13c81ef05962c4a0e2c161001106860b888ef0dee240447d846901fd059e0258a0303420bc20a7c14f02cd06b6275862a83571a5409241a387f61aec496872d0cda161c25a41858ada0adc18140a186ee02820b9c3b511fd05b63d083b50f4505262148aea824706b40d5896a81b70fcc1c240d38f7202cc42f40a1876a134a04ec00108322a2200fc58f003d021e00187a280b714a416c86970d2a016c4a7809106b2060413c82cc80b713c428187bf15d604fa02cc89f0006206a028c58f00b500260f1848d0f6200240a487f50ba6075c1c1809c801301443fd825703ae035c246859f001205243fa81e50fe215ac12e86750d2a16bc1e78059100215c438c835b044a1f441d6882b05b901de2cd888680a30144246405983ca1fc402c825680a305243fa822500a1016600180a080a3034c028880105ca07943f882570fee1d443e88c050f1e016403b880480b303142b987190e4a01644b088ef0bee0b6c06e80df0d26021c01f897f0389034e028880103ca1fc412b87f701a61f440eb80c50ae61c64392896111de1b042fb83a101ba037c2a68373010e00fc165820e81a7052411287f480ef000c19b405182921fd4112805107720edc3ff83c10f1e01dc17283970292002412e86750d2a0b64069880504ae07943f885710e321bdc3e883b108ad034e12b81e50fe215c439086c90e361aec392814900ee1c6402e87390012097433b87f70ea2299437c81b304b6149427683450b8e09dc0ee4051891a01443d840758aae00ec2db8b8f0a39014602885af015602743c7405180a207943f882570fee1d4403a87d1180a1e3c2d787ff0aea1c6441584570316201203ac1230fe6034c09187f30b1e) (q (ReplayFast.packedGroup 6 0x1aec38c88ef03ca1ee43a484eb09f213bc3e480390432025c23a8497044e1ecc3d787bd055e1e2c4db879900960e2c0f4835f05e1076619f87cd00761f3c1fd85710e361cb435d81e5140e07645ba87c900722aea11cc01b0f6e06b611281e70f5d01b62b8806d0e3500ee01d87b3003608643db4169867e05a43e6403b85820cfc3e685710e3624b435d871911de00ec2cc859f03ca0e0c11c8c19035a2e3c1a283f10846223c1ef83dd13ba1ef412f89db070e1f142a6837505be239211cc33f0512176419f87cd051208e416087b90e92089c0c5878a8513174c14442c184720cfc3e685710e461b9435087250e3200ec2cc81e50e921f2401c80450f8a0dd422b87bd12220b0400d87b70ba60d2c1f881e705210d2e205801b04da1c74197c1f3061f1f6c43a830e8583166460c8459171e0f7c43c4239803605343db41af85ea00e41ba846b012e0abc286849f05aa0b7c39d87bc82d301141ba87c482c316443a5403b80361edc3da80170ba605a411287af067e1f343e4858f0076155c2a884f7017e04dc0b081af0f7a08643d98045065e1f1201dc0170ba605a411287af067e1f343e4858f0b3e07942dc85b7080a08e40cc803b02c206bc3de82190f6601143e28375065d05a6000833108b22e3c2028878802f005c10c87b2802f0cfc3e6858f03ca1ee43a4827103f201143e28375029a15c42fe87190e4623bc39c86a1041608341a98a630dce1cbc09a81690172109429080170f9207143de84b10ab60cba00bc7c503ca1ee43a48457089a1ef416a82c1002e0ac40c843458f9e30642db8b8f080a08e422c866683cb0a240c3c33f0f9a089410c87af013e1eca0b7c7390dee14a450481e5029205bc4a781f3030e13b427d82cd0ff207a219fc56b0cca2102199c1e700690ca646381ee8643308c3db4311803622a2183c0ed092d00d611480350ad61994007841a860b203c00d881a85f70af44cc4035845200d4599412986f20e3c0944037816a02a401b42d983322eb2159c01b109d0a2600d87b6847b165411e4167856e059a07ac16d01e905f619d833f072900260be8008831b063400441a983520cca03ac1a900e9027604e800884ff304c0044267894200220cec19d0011093636380088027004c0044107820e0022122c4af001108f65b28008846712e400441298252002206cc0d9001108c6423800884131e7400442078d120022102c45d001107de25e800883732db400441b58c4e0022005c1a9001506c649b8008835706a454f41a1943e002202fc05f0011067e0d88008833706a428f41998a2200220b8c50f00110186030800882db066c004406380c600220adc517001104de28c8008823b06d4004411383720022076c5150011039e15e833481b311e414440d1847a002202bc1990011014e1ba80d105be015c17180e100a61342052c56d0e361aec532409f8a5200ba019c4010e31003e00787b6805f00bc21285730e321bdc39c89010a861712017c8f3005e00cc04f83bd17822bba051c8b3115a212c18880010ba616da04fc09f02e215bc38c86f7095623cc47d81f11202150c425839b069100ce2b7871911de1bdc4698267006502365ca87c4806700cc2b7871b0d7600bc046809f10aa000404985bb07e2029455782af015e0e34424409f844e00ba049c515014502362cf8227024d00ce2b787190dee2564049802f8aea1c6437b817111de23ec04f804f01da00cc2fa84ab0e4a17dc01780c111a606fc07382d901b2012c046806f00460682076c171018a2f0447988fa806700cc04f408d811a2632019c1710ade1c6439281f111de1bdc2fb88fb03e600cc01780c10096038c0ef8282806705c40f988ef0dee12ac47d803305b203040ef81aa81cf1a5c5168180813f060c101856b046a05c404f87ad07c21e9c2b983990e321c842a5854311de1bdc39c86c912f6083c255811301da04743d081370f360b5c3d1816d01cd04de22f874505ca0b1c4d889ef0a820ca404881bf02430b440c086b4823b15cc38c88ef0a9625ec0b8820f0226119c3a28797023a0fdc1ff833c823b15cc38d86bb07a903b604f87ad0ae60e6438d86bb0a92251c4de87a081cf242c577409f8a5205c404285730e321bdc47788d30732150c233809f11f6044c12f87210d921ce411980cb0e8a1e5c388814904ee1e4c498824501ce13ac11840e7846616ec1f18a47033e028e0f38008813f1c6439c80cb0e8a1e5c19285c504ee07cc4e740858466056c3c880850146027c2898b8f067217443d5849708be00e411280e6813f027c0518a4701da1e4c2c7815b0f2209c422c85d10f56032c056823308e2021c2ae84570e2a24fa076c0a308e2032c0ad879108b217443d5808712220da41bb893f0f42031e1578622810b027c11985bb010a1e9c2868888813f056c3c882330196027c2dc80850ba21e9c3d5808706fa031c3c98911044a18c422f80e78f1a14a41cc40c78196056c3c887ab010e0c842c78271018e02b401c829d05be127a063c15b0f2209c41be85bb09d6032c3cd835b049a18c204fc40d0f1502160ad82330b72174404f87ab010a1e4a051c7a70146056c11487ab010b021409b40a384121e9c1598792813f174415987aa810b0b943378795010a056c04f40858cde1e54065815b0f220214043878d06ea0b8c11982b30ada) (ReplayFast.packedGroup 6 0x2cc05880910fc5026604487ed0ae21c6c39680070b121aec3a687d9016602c405387e30dda0fec26c802b071a052c33684f301cd024613a84730dd9023e3f780890fda15c438d872d000e1aec05987e307f614045054089845e0222046c0b1000d022e05380068113087c11483668103000c3f2407982fe01e203ec0e501bd01960008290808b04dc05f403f8826001a01dc147000d00de20a827e802f02cc00340098156001e00b87c3067e1f3400487c90ae21c8c35087190dee1c9400380370076086411387af0f661e2c5e6804508161f1403287cf007e017413787bd10ea07cc3ed4065802e1f0c19f87cd000e08643d980450f8a0ddc00487c900761ebc2b887190dee2f3404582270f161c8436487230d421c6c39687250f721d2427c89f107e2019418483b5055e2c0c37f82d5159e1ef2032c40b0e72161c02e83fd140207cc22280ce807f001c00b87c30616174c22184f7026e16f201dc225000d00ce15787210d921c8c3508a3d069d002600487cf002e1f0c01d806500020cfc3e685710e421b2439186a1000e0c2c2dd84eb00661ebc11087b3008a1f1420f87bd161606ba019c1e7006500ee00487cf002e1f0c01d87bd058e24fa01dc33f0f9a005c3e180090f9e000401984cf0a1a00fc003803b0ae21c8c37286a1051a1d2452d83f117e214b4294871d16561f1408681af065e1eba01fc0170f86001c01d833f0f9a15c439086c90e461b9438c87390f721d241ad85410a0607b40ed8149139e0bf457f810b0b9500ee2e9846e806700243e780ed002e1f0c0008291010211c416781b9079100260048187000d002600382250f5e002400b87c3088e1ef419f87cd000e02bc3c5804b011615c439186a10e4a17dc38c873911de0a343a482190f66011420580e313061f1408480b9076a0a0c48a82d5011d00260198037007600fc004403b867e1f3401d87bd0ae21c8436484eb161600dc01980170f86099c0ad88790b3a0de40458630806700ec3de8037067e1f3400b87c30ae21c8436487230d421c6c396871911de001c3da858900fa13ac0ad81710b4e21e41f8835b06f208640e087b3044e08943c587af009626dc43a81f3006626d43ed82af072e0f341ca407d80761ef400b87c3067e1f342b887230d42001c03e80a9016a089c37e878b155e012c15789b480fb0534003403f82da047201dc03b002e1f0c1638aaf001100ee19f87cd09d600ec1f889f08077005c3e1833f0f9a15c438c8739083e1f14223858300f900de0d680068013005c1d387c2800f1edc0f580090f9e041c3e484f9002e1f0c3db833f0f9a00243e781070f9200ec2b8871b0e5a00dc0a582170f1611844968483055e175400387250bee1c6439c87b90e92160c29985a707e20cb418487c5008a1ecc10d87af153a0a544c180dd057e1a4413e4009867e1f343db85710e321ce401d800903c1001e19f87cd0f6e15c439285f70e321ce400b87c30076001c3e780af006e1e2c09980e3007e1ecc32f819d00ca023418c85bb0f6a160427b82610a660c9439786e70a5e022417e408d807e1ecc19f87cd002e1f0c057878b0f6e00dc0a585710e3624b408387c9007611843dc84eb0baa024201fc0170f86001c3e787b7006e00fc371808d0102165406c8479042a1572046c7b7002e1f0c057878b067e1f342b887250bee284c3de80070f9e1c6439c808d0b3213dc3da82c314a61f12046c7b7067e1f3400b87c3015e1e2c2b887250bee04cc07180070f9e041c3e4803b0b7613ac0c48648807f15640944007802e1f0c4b787b702660cfc3e685710e4a17dc38c87390e36005c3e181070f9200ec23087b9006e2614071814b000e080c10d87af153a00fc2c180b70a660a5424d8099013618ba003c7b7011a1dc400b87c3006e05b40a5833f0f9a04cc2b887250bee038c06b81070f9200ec3dc87490f6608d40c180a10b3a06d412f8089000e13ac08e40a18f6e02343b880170f8600dc054803b01ea160417f408d820e1f2427c87b7067e1f3400b87c311ba16042c487b5015e00dc0da83e50f1500260508599002e1f0c38d892d0e321bdc19f81070f9200ec23085d9001226b41da83c30119041e19f87cd02d2041c07687cf002e1f0c0ad817110f20de427587b7006e15c4239871b0e5a237c3da859d02da0e8c0da82490426074408f828a820f05a43db80170f860cfc3e6803b03b20b3c0578037092e124c08385710e321ce40c681e194921ed20c6c61d031a15720ecc7b7002e1f0c239803682d307ac3db40a1802e18ac16c8c18812307841aa408b854a05a43d9403b8f6e07ac3db833f0f9a15c438c88ef002e1f0c3dc803b0f5e08ac10d878b0f6605a404887b5011609840fc87df0f9e08343e280b906ee184401b84b7010208c42ec80a08123091401b403b83e21eda00bc03b00621edc04887b5002e1f3c19f87cd0ae21c6c396858315b61c6439c88ef0f7208643d9804503f209c427083f7051227c2048c239007600c43db833f0f9a15c439086c90e361cb449687250bee1c6439c88ef0f9e07943dc8749046e02443e48219044a1ecc11381d90f5e01143c5840b0f8a115c3de898d021207cc14140918b062b6c27c8b230e0e169c12983f70cee1acc0d98a950a4a0adc2a0809105a10a2601d87cf067e1f342b8871b0e5a162456d87230d42)))) (q (q (ReplayFast.packedGroup 6 0x36c3f7405380aa014c2e9822f01b61f743ec822702aa15b409e871911de033c3f2817b02bd033e2e982df019e057e3ea81078142306206dc22500a9016e20182d5020d0156038805500b501f610d87d680ab01c459a822f001215bc38c86c100a6055403887d7108620fc09e82e3031201544258381018a041c21a89d304ee07b41a3405585c608bc00f856f0e3624b435d820309fa0ee407083751606185c1bf82ab055e0154180405383ce014c03e82250c9d01f6029807100b71f5c10d880e80a708bc001820300e2007c00480530fba1f643a687e50f1a15bc38c872500b601742fb82df03da033c3ea821f0fc606340af816503b6036a029c225045e000c1018071003e20fc3ae88430fae212c11583370ae2016c029811d031a057c0b2807c834f08bc00f84fd0755052e17183b905be0384256830106fe0154155413d845e007c2b687210d921c6c49687250bee1c6437b88ef09fa14a42308649029623342a0848302be07b419382d10526036c3588279027901de5bd81a700ed0636117801f09fa15b438d892d053e02940f6818d0e321ce43428a670396253403582f2846307bc4e4422f83ce088a116c36b003e1bd43ac825b16d6198421882db08c61aec34986cf032d088e33281d3811203ba03dc4a900f6074c2e64089844a0222110c01f04a21afa0e1c2df019f1ce4477827106a60a1406781c2831b0fe4284818c843f0ddc1ba82df076e0b2400583ae842f065c0f74215825220ea047c225011d081e06f861e83c308943f740e58116078203ec57103da1c942fb883f0306076c07f807c81b7039422d407d8cbe01f2023c2b706b6036c4da82eb008e0b743ed8695068207020c6c2bb08fd04de09b818c83c716e42db80df0645074645983b9076a220c0b388a8835f08a4412412d806a04b20ccc00f023906360cc8576811302243f6415581961eb2095c00f035903ce0d781a881df063442940b3825610bc48d407b89be1374254404581e207440038281033e090a00fc21f00f622fc059884f003e174c074823d008a1bea037c0a10b71007e059884f003e0864410401f80de22f407987e900f602cc3bd80ef0e4a17dc004808b011a2d543d3865f145a05540ac867303ce2a1c12e809f106e095c00f415581e61fa4077840b0e31046637286a100c20d6c4d182b1089604c4213817481e702cc112884e80f703cc10a806f117a02cc4278219104215c438d872d0e4a17dc38c873900f6097c11287e910d61dec2c1805d02661b9c0ee85f881f328b44de810306520b1203dc06f117a02cc42782250fd20864410886b0ef601ec00b8119114501ee059884f042e01ec07c829a80f701bc45e821f0166213c11287e9043220842b7871b0e5a1c942fb87190e7221ac3bd85830006017404f840b03c60774456807b106e09c4516828e80f70dd41218247040e015c0aa85570a6a01ea10fc0b3109e08940f387e8842f01bc2cf86af042b2d3c059884f044a1fa403788bd04322084435877b023315bc2c187250e32046406282148233102c2fb87390299044639c88ef04f229dc0888119042204d4219816b066905360a68a77130908562b7871b0e5a1c6420586bb0e720304015821383e607d62c1818117ba1b741b8410d821a0762077c06f0ade22f2037c0b30452213a030c04b00dd017e02f8061050206d438980ef0ac905f61da817c80a70edc029849883e30e4c5ac41eb803627c442a41e5892a0be43dd41e1811a0c7a038c01b002e01c20ecc58f047e0a1c2e44185909e06340c2885283af0adc1c841d180be001a0e1c425017212c20d7c16d002603c412441ad802e04720bec37702fa0b4a0d5c04b15ba2632057c0e3015e0a2a0d4c08d167506760f387d6831b08b43eb81ab0069062616a82df119e212a082c2770299001e0828006830f105c003405f80be001a030c061000d03e607c80068287050c003406380c6001a0bfc421000d03c6078800681f703ec00340ef81de001a0bac30f050505a622481d6829b295c1274073878a01ca0a5c4610ba9051e19881a8827b2f7c13940db86da036a099c5830b8d044613c8110825f00e41814129806a1b42087c595021d03a620280e8824f01c459f411f803601c208ec0711091043e2868bb8821b070c50c40e98ba628e206cc10f124d027601a88a680e301c4086866480e30a3411182690d0e199406c824b000e0a342b5814104ca163c454876f03e21f8c10d881b013a228c2ec80ad0ada1c6438d88ef0e7226dc3ef8b8d14de269c0fa818100e21b74322836302ee0f5c074409d8bb2027206cc66504ca04745d180d8823b22a408e81f10fc605041158356823b199414682650b1e1dbc0f887e3015a23b42b7812f0e321c94477866b0e72239c4d38175043619042938304821b15ac14685d70281014e1e3805281670a3400382b3016504261ff850b0b4d02ce05988a2820f15c4135871881eb27e438640eb827a001a073c8b30006209a071c407000d037e206800681bb0ad400340d9801219ba067c5550ab6163c19540bf88720e7c1f740b7881e25c205ac017028102c61888854815f10ec48240ab89ce1f5a054c67b1085029e12a884a81431064003409b824e214a04cc66510a502460fc83630da618940cb80eb09ae1aa2047c0890fda1fbc047818f0faa001c04c87e9014e) (q (ReplayFast.packedGroup 6 0x7401188550bb22a8c46a81e28047008c02680190ada1c6400e80570271008e05982250032007c007856d0e321ce44f3804d00461c8436487230d421c6c35d87d300062cf43f2804703861f72059c04d003a015c04dc2250fa9015e112818e809b0064007856b00260e0c08f801d00ae20fc3ae88550bb2013404d40578432008c00c856d0e4a17dc52b80190ada1c6c35d844900ae013600c801f001e15b439285f70e32008c052871b0caa24b435d8739134e279c059804d06de08040f981610df206ea059c1f302b1015e00e846d001e006400f818b0045013637881ca8047008c026821d066d013610c80238706047c011804d0fae08ac19b404d8046002402640238706047c0598057004502ce40782270f21015e00780190ada1c6439c89a70b1e19ac47780130706047c00e800303f22e7c397835304e20a140b58525085203640bc823b032a097432686708047008c00c856b0706047c007801d00ae176404dc8290b32078a02bc023003215b438c86f70012015a031c16b03f6033202bc00f003e1e440018bcd010a0dd43d14023802615fa00cc01d006a0e0c08f80ef0432209400c80d7003a0e0c08f80ef002623143c1887300ae04a441d802307e200f414c8a148047007c011816300c61d0c33481f30205018e00f802302ba058c2c781f90bfa09c400e8135013623bc335828500c602f450b409b803e05740b1800f0d7219b42ef81f305e5008e007858f04e202cc0fc85fd003a008c477866b0e722e3414281350dce05ac05e81f30201008e007858f04e202cc0fc85fd003e1ae436f86ef12b619b417d81590596072c21484ba803300740964013803a00d42cf8383023e003c04d8013001e007c2c187068027086400783fb0b06008c2d58825001e1cdc39580090f561cd4372801307f609b400f87310d7a19b437988ef0f0621cc2cf8b97081625040f98aa7059603fc00c40238432209400980090f56003c3c188730b3e007c5cb81a30cc2186c0078583039e1cc435e80130706047c00e801f0b4a0af407c40138b060e0c007801f0e0e015a007c01d001e005c04e8009003a00d40078013104a003c06a4013801e0074094800f1076004c43987ab0b06041c2ee8123110203cc45880230c321bbc00b811f001e007c00989410b3e2e5c55381f90b0617f43c188730f56046c0f981030506198c39f8a84824707e42c185fd0bba09c400f81d70cc21a6c4db86f502cd041e007822281e707e4138822c802700740078017023e004c07740db84be0a044e483650739008e4778bed0385004e01a88c50ba608f40e68a14801f002400b800f003a14f40098017001e047401d8023115200541f8877913e1008e08e803b01420052009c017001e1f8c112811c801f003c0098583003e008c2b7871b0e5a1364496890f0076005c08f84f912e627c414f8aa707e20fdc06780090a9d033e00e81ff003a007c32881b308c6149426d81df0325018e142827114c60762009c009043215bc38c801310ee018c09c401382aa00ec06d80630026209a031c5d3020d004e031801d003e15bc38d86bb00261ba40674063803a008c00f856f0e461a8407980cf0027008c2b787190816027c39186a10e361aec39285f70e72005c08f80130219017e031805e821b0c5c0a64013803a007c05c80c1018a074445984410ab20dfc046801281e70adc025853f05e1036e00f80230ade1c6c0aa86550d761c6439c866b11de005c00e803d07e202843368787104e20f41428b8d04e207e44db872f02d60432041c58f171a2f7c229815106a602441ec817880ff167407940238046003e00e8017023e003a011c219002e047c0418583003e25cc00e84f90ade1c644f883f707fe1c6c496802304a60a7c39c866b11de089403f87d3012305ec4db828506a61cbc05e80908047007c14f801d0cea19dc31d81b308c6299c54a85250c5a008c0a74083803a07840508082819f220c06785d301d2105411e85be819f220c07485530775020e07483bb044a04da03cc75d107e28cc33e81df06290066107821103fa071a009c71302da06d400983e704920a5c1f4801880eb1994077405f965e017a039c17f040d015e08f81d28083020c02b8242803b079c00b800900820074117801f09fa01cc11287e30f1a007c27e801d045e27c43a6856d0e360fdc0ed872d0e4a17dc38c87390b061f64020828d043205343e980c5018207b40fa40738b06167c2b5805593fa014e35781408083010400b801d023a047c0c2404180a6002400b8041003a160c117801f023a047c2b688430e321c9438d87390bee24b40ed8391055e015410d8337060a053405c80c510960ee40a5855b0881015600e8583045e007c091897280a7007411782210fad010600e822f003e13f42c189fd035900760f38053003a069c23d401d80aa014c172822f003e15ac27e801d01d2174c2b6871b019e1aec4968075044a13345ad87e30392104431485770b7a051c2a8817d062601cc17080790a690076004805500a608bc00f84fd0ae60d6c38c87250e361c8c067892d0d420a7c0f681db044a0074327878d005a23bc001805d0fb6036c02082ee803b13f400e40db82b204942ef864102ee2e82067c7210d921c6c49687190dee007c27e82e680ab01c402981a71669014e0f3805500a6036c327405380a6) (ReplayFast.packedGroup 6 0x940f3803b002e00e40048005002a0fc40c389f103e204e2002c0090ade1c6c35d828d046e11240138745000a1e6a013c56f0e361aec224802b0e32102c39687250bee1ce452b810d0182031410940258b0615bc38d872d15b61aec39285f70e321ce4360866b11de1f74012874d0fb200243c6806111f2031417488f0804b1f642c18009031e1e343ea82710122269c1c582b90105008e00c802303ce1f6401180170a0200ec01c804300fa0cec0cd857100d227c438c87d507e21ce42af85e309c600a41b280db01f604bc0a78094804700ec00b803901e6010c03e84eb06760abc00480250ade1c6c4f886bb07e200540118059005100962c1818f0fb215dc3c687d507a215c44f8871907fe23bc33587390121008e02088f91191006600b87e303ce005c01280f9003201cc0134019802e04745cd803b007204e400c8022804b079c00b811d173600ec01c804309d6006602683ed13e1004e0098017044a02c2009c003002e08941828017023a160c04b8039020201f419d84eb002600240798031066e030c0f5883f0ae20f441ff871911de19ac39c809100fe20a2009c101002e00e40148017023a025c275810111b2094411583370352014c070884a800b15bc38c88ef000a009412986770ce60064009806b0bce032410681f303dd004e2b7871b0d76004a012c56f0e361cb42c18adb0d761c644778b0f004a065c0db8191002600642f680bd06f500660fd816b03e607bc1054013857223e2002c56f0e461a8438c873911de160c02482530cea19c434a868b05ba004c00c800506f60334186805a809315bc38d872d0b062b6c38c840b0e461a8439c88ef0e4a23745878025027e065c0c886950da60b741b880130a720bbc02481ef0462060408a820d03fa0442035c1fb03fa179a009c2b90025013602680b30082187a030c5710a0207b44f883f70b061c6c39681090e4a17dc38c8739051a018403580c10299018651981f504ee04ca02dc52506e1014e2b887250bee1c64062838100b610d4082404181c60102019c1271531000e01980030132089402a81e70fd900ce0018017114e00cc022c01b10a500ce0018225118a000c41287ed03ce005c45388730072002409686c31162016444083cf042a0d6c025858307f600cc0e78139055e0bc4346869906d2134a019c3fb0e561cc439a88ef0d7a1b941428b8d10ae194c0a24003802e014c0228003023a176400d819d01a1000e00b811d0072040404b807d060a000c00d884b06ea01ec42180330ad90176093832080a7089c0228055044a014c0f387d280b301ec07f405581da051c02a4053844a0a3400180530ae21c6439286c100b2021c151808100ba102c03081e700c901862b887190d821dcc39183f101be05fc46484cf023221f40f3814680b30a3411280530ae21c8436487230d421c6c35d87250e320dd4042805d00b213ac076807b03da01841ad802d0a8207040f3852503021f6417b82a880c3079c3ee4059807200042dd83f10ae21c6c35d838d055e008a02ac0010b7600e4051833903e1014e00180170f421f8c2ba87190e4a1c8c205805d0d421b9404980170fc61dbc00085bb01fe0fc443d89a3026205d2022c017008a0474029803110a9014e00b805302390116022801700b2014c0734045808a01544138143002e22a42b887210d921c8c392871910ee1e1c2758375051a017403d80a511060d6c0e085410a4a01840ab87ee80c3018419e832d0231015602284eb002e160c02a4045808a03ac0a1c2270f5903ae01c80ff012e220c01187ef055e0182022c04500a700e406b4045802e014a020c0f1008a050c0758281008101ee01c80f900f5056600b80390046009e0138112813b011c04e80c2810302043e9400d809a02cc0064157820200e40ab4087810e1e42019c35b0065055e04b803300f905460788006801f190c007414f83ca003a05bc0b7001d043e087800e81eb03d400740338066003a051c307001d007600e80a28127024c007414b8362003a0a3c233001d03b6076800e828307dc00740d181a2003a09ec6cd001d04e64d8800e80cb0194007412f825e003a09bc331001d049e22c800e80030004007412587d6003a091c24d001d046e2d6800e820f11dc007410185ea003a04bc097001d00e601c800e81ff11d400740f9853a003a079c209001d03be102800e805300a400740d98372003a06bc275001d0356598800e81a7296c00740cf9576003a066c01d0c1902f600e8436816705c4007409d8a1a003a03ec495001d01ce247800e809b056c00740478a26003a021c493001d008e24b800e803f11cc007401d88fa003a009c04305d9003e00981ad001e004c069400f8432011c00780170099003e0098073002e206c009800f0006227c011801f0ada1c9438c805d0ede1c8436487230d4217dc39c816f08160074419835304e2070c2148135038a21ea039c013002e10f2023c219002e011a031c2250fa5011e00780630026206c047801311521dbc1468046803b004c00e853c80c7005c009801d013901362cf8013003a229c09381a1047a01ca023c01f001e15b438d872d125a1c6439c890f0b0613e44b9840b03ba2a9c2c381f3019e279c138828e8047004c0ab40198c26018c2f240138706047c026801300fa0864009c019001e15ac0098383023e))) (q (q (ReplayFast.packedGroup 5 0x1c6c39c86bb004a00a406f817f0056027c01385770faa01dc072402b83ce018a014c0010b7216ec06980470126018c2bb8027000a1f52012c00d00ca00641f889910145008e00187e3013e206a006c229001200340118029004a0864001809f104d009610c802903ce00a400b803b000615bc38d872d0d76027c2c1868310362b6c00a83f113e213bc0124029843208943f78029002e0b9403182250e9a1f8c2b9871b0e421cb4364801b8006140400d4029843208940c780630faa15cc38c8739004f2cf40014025800627dc05681170be205a200dc583077e14a456d854104ee09e40f68120801b003400d80238432007e04481af003b079c00181290bba20ea00dc00f000608641128827013e1fba00cc08b003e0234156400f8116023400780d6801b005c4538003001a20cc10c881b0e22023a006c225074a079c29e40058b3a03c407b4003800615ac03a82290007001400b88a7008a0864001400b806604da002c003000a086c00b82190156079c02a4007800201742dc40058012000c1018017023e086408e80b1066e160c10d80ab0ae21c64392871b0e7217dc396800501522b6c095824106a207b41fb81ab00f1001610c8018800700140018099001a0024002800b0fda079c0028007002e04f40928112800f0014412800b0fda1eac00d801d1102079c025883b0132000c01d81590046216c05c800704b222c2003c0050006038c046808b00720dd421c837d05420ecc00383cb033e03d2011c017007200a200ec005104a006c41d827103f21eac00b88a7003a016445884310eb100761728005104a006c41d827103f21eac4628583002e229c439805911621bd412d86610cc60b6c396873f0d262b6c09a81968037001400587ed03ce04a2005c005044a0262002c003000a00340058017023a006c3eb801903ce000401c80a3006e07c40324019802e047400d80f900b2212c00b811d06d600e4063807c8017000c002800d002e0c1408e801b020200e411580cb0ae21c64477800b105201440bd8375014d002e0808141002e00e40058028802700040238262801700e408d81070202000405080d30b76030c00580f1063a091c05d81d5015e155425f400d8ba6000403740058006005c00980050162002441387ef03ce00ec00b88a902aa0a3443b856f0e321c6c47786bb0032220c00e83f101c6037442b800d03e6049408181231079007601e805f02a2003408940198e361aec01c80f900b201f45a4801c800b004c0018017000a0c143e9803b044e079c00b881b0ae21c6c35d87d300721a0c00a83f113e2033c4e840058006004c00280090469001600c802301f2) (ReplayFast.packedGroup 4 0x24c2db85d3004a0052005c003001a027c00580190ba6004c0748127044a15da005c003013e001400782250e9a1f642ba87190e421ce4364800a8033000c04f81e0801f000c2b5809f000a003c1128011002b00640a5400f83c20036004800d035e00ac00e800d800600ac0078005013e15bc40a87550f221c6439186a1001a00a440e8003000a060c2b5801100760064341802101de038c00a402b8012003c0448063005600b411280030a521d343c680290ade03145748718805b000c2c18057015a09c404d402b800a08943ee400f801e00ac0c181e70006167c002803500321abc008804309d60d0c05a402b8b3e023a007c005044a1f7400783331101003e0028017001e21ea006c003009614a437b804f05ae2c1c00681f30a4614ac07e4021800a000c01083b506ee00fc05b872702760364153843902e62eac2a880be8053000c2808583015a27dc4f881db03da045c1e9818106990096001852902920d6c585802d03b6140c27881ed059a07a44e7810b15fd008e00181bd037e054a006c0030d821bdc18d854915c1002e0018529005e1f74001852902922c2c0ed850309e207b410b82cc800b08a40118219001a209400180890016177441d800501aa0c6454c8b7700ce043c0d280e480470864001800d002e089401185710e32)) (q (ReplayFast.packedGroup 2 0xc142dd8027013a20a40788b4504be0c5c434400d800a000c03a856d0e421b2438d872d0e321ce4360875d0a52160c0368029026609041a4802303da10d413d8b190035002e0028017023e0662002c219003e000c00680050ad6002c40a8811104e000403181830aea004438c87230e421ce435086e50d92) (ReplayFast.packedGroup 1 0x12002c0008071000a0672000c071000a000c03a800b0ad60cdc41f8017023a15b438c871b0e721aec00680b10002001c2ec821b0142))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h24 h28 h44 h52 h56 h58 h59 h63 h64 h74 h90 h92 h94 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u88 := (R u24 Z1182 24)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u74 Z1317 74) 90) 92)
  have u82 := (R u92 (R u90 (R u74 Z1328 74) 90) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4009,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u57 Z1254 57),(R Z2351 u14 14),Z3382⟩,⟨⟨(R u71 Z332 71),Z4111,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1582,Z2551,Z3614⟩,⟨(R u74 Z691 74),Z1868,(R u56 Z2768 56),Z3805⟩,⟨Z964,Z2112,Z3105,Z3930⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4044,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1425 92),Z2375,Z3437⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4133,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u37 (R u1 Z1672 1) 37),Z2610,Z3658⟩,⟨(R u71 Z746 71),(R u101 Z1901 101),Z2806,Z3862⟩,⟨Z1060,(R (R Z2194 u44 44) u59 59),Z3166,Z3951⟩⟩,⟨⟨⟨Z156,Z4066,Z156,Z156⟩,Z1493,(R Z2434 u127 127),Z3501⟩,⟨⟨Z499,Z4159,Z499,Z499⟩,Z1735,Z2681,Z3716⟩,⟨Z796,(R u101 Z1941 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3884⟩,⟨(R u24 (R u7 Z1139 7) 24),Z2258,(R u63 Z3226 63),(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z290,Z4086,Z290,Z290⟩,Z1554,(R u57 Z2490 57),Z3574⟩,⟨(R (R Z571 u28 28) u44 44),Z1813,(R u101 Z2734 101),Z3759⟩,⟨Z877,(R u56 Z2031 56),(R u121 Z3028 121),Z3912⟩,⟨(R u56 (R u24 Z1191 24) 56),(R u101 Z2310 101),Z3320,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4014,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1358,Z2361,Z3388⟩,⟨⟨(R u24 (R u7 Z340 7) 24),Z4117,(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,(R Z1602 u127 127),(R Z2566 u58 58),Z3619⟩,⟨(R u7 Z710 7),(R u37 Z1879 37),Z2772,Z3828⟩,⟨(R u24 Z982 24),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u57 Z3112 57),Z3936⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4050,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u92 (R u90 Z1433 90) 92),(R u63 Z2385 63),Z3446⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4138,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2618 u52 52) u59 59),Z3666⟩,⟨Z764,(R u37 Z1907 37),(R u63 (R u56 Z2811 56) 63),Z3868⟩,⟨Z1076,Z2217,(R (R Z3180 u58 58) u64 64),Z3955⟩⟩,⟨⟨⟨Z160,Z4070,Z160,Z160⟩,(R (R Z1498 u89 89) u94 94),Z2450,Z3512⟩,⟨Z509,Z1753,Z2689,Z3733⟩,⟨Z804,(R u37 (R u7 Z1973 7) 37),(R u57 Z2926 57),(R Z3897 u14 14)⟩,⟨(R u7 Z1149 7),Z2266,(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4090,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u63 Z1562 63),(R u57 Z2503 57),Z3579⟩,⟨Z611,Z1822,Z2748,Z3764⟩,⟨Z917,Z2064,(R u121 Z3041 121),Z3918⟩,⟨(R u24 Z1196 24),(R u101 Z2317 101),Z3324,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1366 u28 28) u59 59),Z2367,Z3424⟩,⟨⟨(R u24 (R u7 Z344 7) 24),Z4121,(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,Z1609,(R Z2588 u122 122),Z3635⟩,⟨(R u7 Z720 7),(R u101 Z1889 101),Z2788,Z3835⟩,⟨Z1041,(R u74 Z2152 74),(R u57 Z3123 57),Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4055,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u92 Z1437 92),(R u63 Z2394 63),Z3469⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4144,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1723,Z2642,Z3690⟩,⟨Z776,(R u37 Z1913 37),(R u63 Z2821 63),Z3876⟩,⟨Z1112,Z2221,Z3187,(R Z3961 u14 14)⟩⟩,⟨⟨⟨Z180,Z4074,Z180,Z180⟩,Z1515,(R (R Z2461 u44 44) u64 64),Z3522⟩,⟨Z523,Z1760,(R u37 Z2703 37),Z3750⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z1999 71) 101),(R u121 Z2935 121),Z3901⟩,⟨(R u71 Z1172 71),Z2276,Z3303,Z3980⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4094,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u63 Z1566 63),(R u121 Z2519 121),Z3598⟩,⟨Z635,(R (R Z1844 u44 44) u52 52),(R u56 Z2757 56),Z3776⟩,⟨Z926,(R u57 Z2076 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3922⟩,⟨(R u56 (R u24 Z1200 24) 56),Z2329,Z3331,Z4000⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4040,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 (R u90 Z1421 90) 92),Z2371,Z3432⟩,⟨⟨(R u1 Z401 1),Z4127,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u92 Z1651 92),(R (R Z2593 u82 82) u122 122),Z3652⟩,⟨Z728,(R u101 Z1895 101),Z2799,Z3858⟩,⟨Z1051,Z2185,(R u121 Z3138 121),Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4060,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1469,Z2409,Z3475⟩,⟨⟨Z493,Z4150,Z493,Z493⟩,Z1727,Z2646,Z3707⟩,⟨(R Z780 u14 14),(R u101 Z1936 101),(R u56 Z2862 56),Z3880⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z2254,(R (R Z3207 u94 94) u122 122),(R Z3966 u14 14)⟩⟩,⟨⟨⟨Z188,Z4082,Z188,Z188⟩,(R Z1524 u14 14),Z2485,Z3545⟩,⟨Z551,Z1787,(R u37 Z2719 37),Z3755⟩,⟨(R u65 Z856 65),(R u56 Z2025 56),(R u121 Z2940 121),Z3907⟩,⟨(R u24 Z1184 24),(R u37 Z2291 37),(R (R Z3315 u120 120) u127 127),Z3985⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4100,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u63 Z1572 63),(R u121 Z2532 121),Z3603⟩,⟨(R u74 Z679 74),Z1859,(R u56 Z2764 56),Z3787⟩,⟨Z943,(R u121 Z2096 121),(R u92 Z3096 92),Z3926⟩,⟨(R u57 Z1248 57),Z2340,Z3341,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4010,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1341,(R Z2353 u14 14),Z3384⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4112,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1590,(R (R Z2562 u52 52) u58 58),Z3615⟩,⟨(R u74 Z696 74),(R u37 Z1873 37),(R u56 Z2769 56),Z3823⟩,⟨Z970,Z2117,(R u63 (R u57 Z3106 57) 63),Z3933⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4045,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1428 92),Z2377,Z3439⟩,⟨⟨(R u65 Z424 65),Z4134,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u37 (R u1 Z1677 1) 37),Z2613,Z3661⟩,⟨(R u71 Z749 71),(R u101 (R Z1904 u69 69) 101),(R u56 Z2807 56),Z3863⟩,⟨Z1064,(R (R Z2195 u44 44) u59 59),Z3168,Z3952⟩⟩,⟨⟨⟨Z157,Z4067,Z157,Z157⟩,(R (R Z1494 u89 89) u94 94),Z2435,Z3503⟩,⟨⟨Z500,Z4160,Z500,Z500⟩,Z1749,Z2683,Z3718⟩,⟨Z798,Z1958,(R u57 Z2923 57),Z3886⟩,⟨(R u7 Z1145 7),Z2260,(R u63 Z3231 63),(R Z3971 u14 14)⟩⟩,⟨⟨⟨Z293,Z4087,Z293,Z293⟩,Z1556,(R u57 Z2493 57),Z3575⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z1814,(R u101 Z2736 101),Z3760⟩,⟨Z880,Z2033,(R u121 Z3029 121),Z3913⟩,⟨(R u24 Z1193 24),(R u101 Z2311 101),Z3321,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4015,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1363 u28 28) u59 59),Z2362,Z3390⟩,⟨⟨(R u7 Z341 7),Z4118,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1604 u127 127),(R (R Z2567 u52 52) u58 58),Z3620⟩,⟨(R u7 Z713 7),(R u37 Z1880 37),Z2773,Z3829⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z2142 u10 10) u58 58),(R u63 (R u57 Z3116 57) 63),(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z88,Z4051,Z88,Z88⟩,(R u92 (R u90 Z1434 90) 92),(R u63 Z2388 63),Z3449⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4140,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2619 u52 52) u59 59),Z3668⟩,⟨Z765,(R u37 Z1908 37),(R u56 Z2813 56),Z3873⟩,⟨(R u24 Z1087 24),Z2218,(R (R Z3181 u58 58) u64 64),Z3957⟩⟩,⟨⟨⟨Z161,Z4071,Z161,Z161⟩,Z1502,(R (R Z2456 u44 44) u64 64),Z3515⟩,⟨Z512,Z1754,(R Z2698 u120 120),Z3742⟩,⟨Z811,(R u37 (R u7 Z1974 7) 37),(R u57 Z2927 57),(R Z3898 u14 14)⟩,⟨(R u71 Z1167 71),Z2272,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4091,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u63 Z1563 63),(R u57 Z2506 57),Z3589⟩,⟨(R (R Z621 u5 5) u14 14),(R (R Z1839 u44 44) u52 52),Z2753,Z3769⟩,⟨Z919,(R u57 Z2067 57),Z3052,Z3919⟩,⟨(R u56 (R u24 Z1197 24) 56),(R u101 Z2320 101),Z3325,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4037,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1374 92),Z2368,Z3425⟩,⟨⟨(R u71 Z367 71),Z4122,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1629 u28 28) u64 64),(R (R Z2589 u82 82) u122 122),Z3644⟩,⟨(R u7 Z722 7),(R u101 Z1890 101),Z2796,Z3837⟩,⟨(R Z1044 u5 5),(R u74 Z2161 74),(R u57 Z3124 57),Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4056,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u92 Z1438 92),(R u63 Z2398 63),Z3470⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4145,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1724,Z2643,Z3692⟩,⟨Z777,(R u37 Z1914 37),(R u63 Z2824 63),Z3877⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z2222,Z3198,(R Z3963 u14 14)⟩⟩,⟨⟨⟨Z182,Z4076,Z182,Z182⟩,(R (R Z1521 u14 14) u26 26),Z2469,Z3524⟩,⟨Z540,Z1761,(R u37 Z2710 37),Z3752⟩,⟨(R u1 Z827 1),(R u101 (R u71 Z2000 71) 101),(R u121 Z2936 121),Z3902⟩,⟨(R u71 Z1174 71),(R u37 Z2278 37),Z3306,Z3982⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4097,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u63 Z1568 63),(R u121 Z2523 121),Z3599⟩,⟨Z644,Z1847,Z2758,Z3778⟩,⟨Z932,(R u57 Z2080 57),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3923⟩,⟨(R u56 (R u24 Z1201 24) 56),Z2330,Z3333,Z4001⟩⟩⟩,⟨⟨⟨⟨Z35,Z4041,Z35,Z35⟩,(R u92 (R u90 Z1422 90) 92),Z2372,Z3433⟩,⟨⟨(R u1 Z402 1),Z4128,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1656 u88 88) u94 94),Z2594,Z3653⟩,⟨(R u71 Z739 71),(R u101 Z1896 101),(R Z2800 u120 120),Z3859⟩,⟨Z1054,Z2188,(R u121 Z3149 121),Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4062,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1470,Z2412,Z3491⟩,⟨⟨Z494,Z4151,Z494,Z494⟩,Z1729,Z2675,Z3708⟩,⟨(R Z782 u14 14),(R u101 Z1937 101),(R u56 (R u24 Z2863 24) 56),Z3881⟩,⟨Z1129,Z2255,(R (R Z3209 u94 94) u122 122),(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4083,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R (R Z1525 u14 14) u26 26),Z2486,Z3546⟩,⟨(R (R Z567 u10 10) u28 28),Z1788,Z2722,Z3756⟩,⟨(R (R Z859 u82 82) u89 89),(R u56 Z2028 56),(R u121 Z2942 121),Z3908⟩,⟨(R u56 (R u24 Z1186 24) 56),Z2299,Z3317,Z3986⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4105,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1574,Z2537,Z3604⟩,⟨(R u74 Z683 74),Z1861,(R u56 Z2765 56),Z3789⟩,⟨Z944,(R u121 Z2100 121),(R u92 Z3097 92),Z3927⟩,⟨(R u57 Z1250 57),Z2341,Z3351,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4011,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1352,Z2358,Z3385⟩,⟨⟨Z334,Z4114,Z334,Z334⟩,Z1591,(R (R Z2563 u52 52) u58 58),Z3616⟩,⟨(R Z702 u94 94),(R u37 Z1875 37),Z2770,Z3826⟩,⟨Z973,(R (R Z2138 u44 44) u58 58),(R u57 Z3110 57),Z3934⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4047,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u92 (R u90 Z1431 90) 92),Z2382,Z3443⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4135,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2615 u52 52) u59 59),Z3663⟩,⟨Z754,Z1905,(R u63 (R u56 Z2808 56) 63),Z3864⟩,⟨Z1067,Z2198,Z3178,Z3953⟩⟩,⟨⟨⟨Z158,Z4068,Z158,Z158⟩,(R (R Z1495 u89 89) u94 94),Z2437,Z3505⟩,⟨⟨Z503,Z4165,Z503,Z503⟩,Z1750,Z2687,Z3719⟩,⟨Z799,(R u37 (R u7 Z1962 7) 37),(R u57 Z2924 57),Z3895⟩,⟨(R u7 Z1146 7),Z2261,(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4088,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u63 Z1557 63),(R u57 Z2497 57),Z3577⟩,⟨(R u92 (R u74 Z588 74) 92),Z1818,(R u101 Z2742 101),Z3762⟩,⟨Z883,Z2055,(R u121 Z3039 121),Z3914⟩,⟨(R u24 Z1194 24),(R u101 Z2313 101),Z3322,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4034,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1364 u28 28) u59 59),Z2365,Z3401⟩,⟨⟨(R u24 (R u7 Z342 7) 24),Z4119,(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,Z1606,Z2573,Z3632⟩,⟨(R u7 Z714 7),(R u37 Z1885 37),Z2784,Z3830⟩,⟨(R u92 Z1005 92),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u63 (R u57 Z3117 57) 63),Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4052,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u92 (R u90 Z1435 90) 92),Z2389,Z3465⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4141,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,(R u101 (R u65 Z1704 65) 101),Z2630,Z3670⟩,⟨Z768,(R u37 Z1910 37),(R u63 (R u56 Z2815 56) 63),Z3874⟩,⟨(R u24 Z1091 24),Z2219,(R (R Z3184 u58 58) u64 64),Z3958⟩⟩,⟨⟨⟨Z162,Z4072,Z162,Z162⟩,Z1504,(R (R Z2458 u44 44) u64 64),Z3517⟩,⟨Z515,Z1755,(R Z2699 u120 120),Z3743⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1988 71) 101),(R u57 Z2928 57),Z3899⟩,⟨(R u71 Z1169 71),Z2274,(R u63 (R Z3237 u59 59) 63),(R Z3977 u14 14)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4092,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1564,Z2511,Z3591⟩,⟨Z628,(R (R Z1842 u44 44) u52 52),(R u56 Z2754 56),Z3773⟩,⟨Z922,(R u57 Z2070 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3920⟩,⟨(R u56 (R u24 Z1198 24) 56),(R u101 Z2322 101),Z3327,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4038,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1376 92),Z2369,Z3427⟩,⟨⟨(R Z386 u88 88),Z4123,(R Z386 u88 88),(R Z386 u88 88)⟩,(R u92 Z1638 92),(R (R Z2591 u82 82) u122 122),Z3645⟩,⟨(R u7 Z723 7),(R u101 Z1891 101),Z2797,Z3841⟩,⟨(R Z1046 u5 5),(R Z2164 u122 122),(R u121 Z3136 121),Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4058,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u92 Z1445 92),(R u63 Z2401 63),Z3472⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4147,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1725,Z2644,Z3696⟩,⟨Z778,(R u101 Z1933 101),(R (R Z2856 u120 120) u127 127),Z3878⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z2250,(R Z3205 u122 122),(R Z3964 u14 14)⟩⟩,⟨⟨⟨Z183,Z4077,Z183,Z183⟩,(R Z1522 u26 26),Z2483,Z3525⟩,⟨Z543,Z1765,(R u37 Z2712 37),Z3753⟩,⟨(R u65 Z849 65),Z2022,(R u121 Z2937 121),Z3905⟩,⟨(R u71 Z1175 71),(R u37 Z2285 37),(R (R Z3311 u120 120) u127 127),Z3983⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4098,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u63 Z1569 63),(R u121 Z2525 121),Z3601⟩,⟨(R Z647 u69 69),Z1852,Z2760,Z3780⟩,⟨Z935,Z2086,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3924⟩,⟨(R u56 (R u24 Z1202 24) 56),Z2332,Z3335,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4042,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u92 (R u90 Z1423 90) 92),Z2373,Z3434⟩,⟨⟨(R Z410 u10 10),Z4129,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1659,Z2606,Z3654⟩,⟨(R u71 Z742 71),(R u101 Z1898 101),(R Z2802 u120 120),Z3860⟩,⟨Z1056,(R (R Z2191 u44 44) u59 59),(R u121 Z3150 121),Z3949⟩⟩,⟨⟨⟨Z141,Z4063,Z141,Z141⟩,Z1472,Z2415,Z3495⟩,⟨⟨Z496,Z4155,Z496,Z496⟩,Z1732,Z2676,Z3710⟩,⟨Z787,(R u101 Z1938 101),(R u56 (R u24 Z2869 24) 56),Z3882⟩,⟨(R u24 (R u7 Z1135 7) 24),Z2256,(R (R Z3210 u94 94) u122 122),(R Z3968 u14 14)⟩⟩,⟨⟨⟨Z284,Z4084,Z284,Z284⟩,(R (R Z1526 u14 14) u26 26),Z2487,Z3551⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z1791,(R u101 Z2729 101),Z3757⟩,⟨Z868,Z2029,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z3909⟩,⟨(R u24 Z1187 24),(R u101 Z2304 101),Z3318,Z3987⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4106,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1580,Z2541,Z3610⟩,⟨(R u74 Z685 74),Z1865,(R u56 Z2766 56),Z3801⟩,⟨Z947,(R u121 Z2102 121),(R u92 Z3098 92),Z3928⟩,⟨(R u57 Z1251 57),Z2343,Z3353,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4012,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1353,Z2359,Z3386⟩,⟨⟨(R u7 Z339 7),Z4115,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1601 u127 127),(R (R Z2565 u52 52) u58 58),Z3618⟩,⟨(R u7 Z707 7),(R u37 Z1876 37),Z2771,Z3827⟩,⟨(R u24 Z976 24),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u57 Z3111 57),Z3935⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4048,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 (R u90 Z1432 90) 92),Z2383,Z3445⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4137,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2616 u52 52) u59 59),Z3665⟩,⟨Z758,(R u37 Z1906 37),(R u56 Z2810 56),Z3866⟩,⟨(R Z1072 u69 69),Z2207,(R (R Z3179 u58 58) u64 64),Z3954⟩⟩,⟨⟨⟨Z159,Z4069,Z159,Z159⟩,(R (R Z1496 u89 89) u94 94),Z2439,Z3506⟩,⟨Z505,Z1752,Z2688,Z3722⟩,⟨Z800,(R u37 (R u7 Z1971 7) 37),(R u57 Z2925 57),Z3896⟩,⟨(R u7 Z1148 7),Z2264,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4089,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u63 Z1560 63),(R u57 Z2499 57),Z3578⟩,⟨Z599,Z1819,(R u101 Z2745 101),Z3763⟩,⟨(R Z885 u26 26),(R Z2060 u120 120),(R u121 Z3040 121),Z3916⟩,⟨(R u56 (R u24 Z1195 24) 56),(R u101 Z2316 101),Z3323,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4035,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1365 u28 28) u59 59),Z2366,Z3408⟩,⟨⟨(R u7 Z343 7),Z4120,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u24 Z1608 24),Z2579,Z3633⟩,⟨(R u7 Z716 7),(R u37 (R Z1888 u5 5) 37),Z2786,Z3833⟩,⟨Z1023,(R u74 Z2150 74),(R u63 (R u57 Z3118 57) 63),Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4054,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u92 (R u90 Z1436 90) 92),(R u63 Z2392 63),Z3467⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4142,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1712,Z2641,Z3689⟩,⟨Z775,(R u37 Z1911 37),(R u63 Z2817 63),Z3875⟩,⟨Z1101,Z2220,Z3186,(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z164,Z4073,Z164,Z164⟩,Z1509,(R (R Z2460 u44 44) u64 64),Z3519⟩,⟨Z519,Z1758,Z2700,Z3746⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z1997 71) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3900⟩,⟨(R u71 Z1171 71),Z2275,Z3302,(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4093,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1565,(R u121 Z2516 121),Z3596⟩,⟨Z631,(R (R Z1843 u44 44) u52 52),(R u56 Z2755 56),Z3775⟩,⟨Z924,(R u57 Z2074 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3921⟩,⟨(R u24 Z1199 24),Z2325,Z3328,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4039,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1393 u89 89),Z2370,Z3430⟩,⟨⟨(R u1 Z398 1),Z4126,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 Z1639 92),(R (R Z2592 u82 82) u122 122),Z3651⟩,⟨(R u7 Z725 7),(R u101 Z1892 101),Z2798,Z3854⟩,⟨Z1050,Z2170,(R u121 Z3137 121),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4059,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1447,Z2404,Z3473⟩,⟨⟨(R u74 Z488 74),Z4148,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1726,Z2645,Z3701⟩,⟨(R Z779 u14 14),(R u101 Z1934 101),(R (R Z2857 u120 120) u127 127),Z3879⟩,⟨(R (R Z1127 u82 82) u94 94),Z2251,(R (R Z3206 u94 94) u122 122),(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z187,Z4080,Z187,Z187⟩,(R (R Z1523 u14 14) u26 26),Z2484,Z3534⟩,⟨Z546,Z1773,(R u37 Z2716 37),Z3754⟩,⟨(R u65 Z853 65),(R u56 Z2023 56),(R u121 Z2939 121),Z3906⟩,⟨(R u24 Z1183 24),(R u37 Z2287 37),(R (R Z3312 u120 120) u127 127),Z3984⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4099,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u63 Z1571 63),(R u121 Z2529 121),Z3602⟩,⟨(R Z651 u69 69),Z1858,Z2762,Z3784⟩,⟨Z940,(R u121 Z2093 121),(R u92 Z3085 92),Z3925⟩,⟨(R u24 Z1203 24),Z2335,Z3339,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4043,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 (R u90 Z1424 90) 92),Z2374,Z3436⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4132,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u37 (R u1 Z1666 1) 37),Z2607,Z3656⟩,⟨(R u71 Z745 71),(R u101 Z1899 101),(R Z2803 u120 120),Z3861⟩,⟨Z1058,(R (R Z2193 u44 44) u59 59),Z3158,Z3950⟩⟩,⟨⟨⟨Z155,Z4065,Z155,Z155⟩,Z1473,(R Z2432 u127 127),Z3500⟩,⟨⟨Z497,Z4156,Z497,Z497⟩,Z1734,Z2677,Z3712⟩,⟨Z788,(R u101 Z1939 101),(R u56 (R u24 Z2875 24) 56),Z3883⟩,⟨(R u24 (R u7 Z1137 7) 24),Z2257,(R u63 Z3225 63),(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z287,Z4085,Z287,Z287⟩,Z1553,Z2488,Z3572⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z1799,(R u101 Z2732 101),Z3758⟩,⟨Z871,(R u56 Z2030 56),(R u121 Z3027 121),Z3910⟩,⟨(R u56 (R u24 Z1189 24) 56),(R u101 Z2307 101),Z3319,Z3988⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4107,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1581,Z2547,Z3613⟩,⟨(R u74 Z689 74),Z1866,(R u56 Z2767 56),Z3803⟩,⟨Z956,(R u121 Z2106 121),(R Z3099 u122 122),Z3929⟩,⟨(R u57 Z1253 57),Z2346,Z3372,Z4008⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
