import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2456864 : Store4 := (node (node (node (node (node (lf 155653) (lf 130303739076749) (lf 6778806307) (lf 3342673)) (node (lf 5435957257) (lf 32988906012708) (lf 16846282987) (lf 10469629980)) (node (lf 10537353356) (lf 106115691372719) (lf 974951) (lf 15435874371)) (node (lf 10773348927598900822020) (lf 1712333) (lf 3195139) (lf 10773348927598900822020))) (node (node (lf 2483200005) (lf 16040468655) (lf 486445941139456036) (lf 3244397)) (node (lf 5570224147) (lf 531458844581576726) (lf 15906676909) (lf 125355600674856)) (node (lf 14966595743) (lf 35738289143856) (lf 8523833435) (lf 16913129596)) (node (lf 6641602578041397330052) (lf 53331750395921) (lf 3244303) (lf 6641602578041397330052))) (node (node (lf 40134926082057) (lf 11879702701) (lf 131407277777095) (lf 12886007872)) (node (lf 1252017190694215698) (lf 105565532881064) (lf 17114718439) (lf 100067638165556)) (node (lf 53328528744465) (lf 1153027619828400288) (lf 68727664902204) (lf 53328528744465)) (node (lf 127005875314855) (lf 6376087579) (lf 3178789) (lf 127005875314855))) (node (node (lf 253969) (lf 3557187603) (lf 7047258185) (lf 548888)) (node (lf 120407060603027) (lf 1423205656064065564) (lf 1007735) (lf 125356540198966)) (node (lf 15235063971) (lf 630851) (lf 572022031244836926) (lf 15235063971)) (node (lf 6789194545579406164104) (lf 12913153249393756454942) (lf 3326269) (lf 6789194545579406164104)))) (node (node (node (lf 1161964990027153412) (lf 1062946280693907596) (lf 15504023779) (lf 3342675)) (node (lf 2951695242168969035784) (lf 101716973740197) (lf 9224444023324234498218) (lf 126454307012636)) (node (lf 4228128799) (lf 140200686117023) (lf 7986798647) (lf 1695816)) (node (lf 99517413499043) (lf 1679501) (lf 3285391) (lf 99517413499043))) (node (node (lf 1351813) (lf 12819226791) (lf 15638241507) (lf 3285391)) (node (lf 15944596496403) (lf 7010591510958326464662) (lf 139104127590573) (lf 12081004596)) (node (lf 14966841503) (lf 106115691389105) (lf 2072827) (lf 15435874400)) (node (lf 56627600613411) (lf 14027432081) (lf 3178773) (lf 56627600613411))) (node (node (lf 92368171745412) (lf 97318390276241) (lf 9076870068535266394278) (lf 1695879)) (node (lf 819742003734659206) (lf 104465551409306) (lf 140203773452463) (lf 13893009460)) (node (lf 106113677910173) (lf 1876173) (lf 140754468946156) (lf 106113677910173)) (node (lf 8486322024707295297670) (lf 68725987057755) (lf 3227943) (lf 8486322024707295297670))) (node (node (lf 1302673) (lf 1482931) (lf 15638257893) (lf 786456)) (node (lf 14698111123) (lf 69823350956087) (lf 1007667) (lf 12885450816)) (node (lf 15235113123) (lf 1794253) (lf 9445881521099734106302) (lf 15235113123)) (node (lf 8560118009301034107016) (lf 17114587295) (lf 3211591) (lf 8560118009301034107016)))) (node (node (node (lf 1204359) (lf 3288719399) (lf 15504007331) (lf 3277149)) (node (lf 11879587985) (lf 12148162724) (lf 1639370194860933196) (lf 98967321215016)) (node (lf 6375596059) (lf 17114325167) (lf 2023655) (lf 16912449608)) (node (lf 95119098552453) (lf 778319) (lf 3178761) (lf 95119098552453))) (node (node (lf 1630343) (lf 1450033) (lf 1892455) (lf 3187075)) (node (lf 29139004497941) (lf 9076653868811560468630) (lf 1957999) (lf 1409096)) (node (lf 53330676293663) (lf 141300197744801) (lf 2056427) (lf 138553766936676)) (node (lf 56628540137507) (lf 1827015) (lf 3211543) (lf 56628540137507))) (node (node (lf 86321394720901) (lf 11879686289) (lf 9076870067985174806694) (lf 16912539772)) (node (lf 18143619751945) (lf 137450900242586) (lf 17248919761) (lf 138550545711156)) (node (lf 1335331) (lf 1630279) (lf 17181941996) (lf 1335331)) (node (lf 468400752277372964) (lf 68725987057693) (lf 3211569) (lf 468400752277372964))) (node (node (lf 1433735) (lf 12282388643) (lf 128108541542568) (lf 17046683672)) (node (lf 51131384569877) (lf 69823216672799) (lf 2023651) (lf 125357211287616)) (node (lf 55528088969251) (lf 1925339) (lf 9408965512754617893054) (lf 55528088969251)) (node (lf 15772000427) (lf 53332689952801) (lf 3195211) (lf 15772000427)))) (node (node (node (lf 1089541) (lf 7449468967) (lf 57731139264549) (lf 3342687)) (node (lf 1204243) (lf 30239992635415) (lf 15906726061) (lf 11274879016)) (node (lf 3468267126628559306774) (lf 9371810785588483047582) (lf 8523849851) (lf 15301640271)) (node (lf 99517413499013) (lf 1827023) (lf 3244301) (lf 99517413499013))) (node (node (lf 40134925950981) (lf 1369121227842846736) (lf 4353927054535982596134) (lf 11275395112)) (node (lf 10182836931262867980292) (lf 106115288703145) (lf 13503584176538449985582) (lf 15302230116)) (node (lf 35736342732817) (lf 869299194036617376) (lf 68727732019261) (lf 139654889193596)) (node (lf 100616656707747) (lf 135254830006422) (lf 3195163) (lf 100616656707747))) (node (node (lf 95118293049477) (lf 12953460881) (lf 57731273498665) (lf 1409048)) (node (lf 17593863929864) (lf 68723839311901) (lf 1071986469257216176) (lf 12214403126)) (node (lf 6644097059) (lf 57179973951558) (lf 572024230805094494) (lf 6644097059)) (node (lf 128104447402149) (lf 1826911) (lf 3195197) (lf 128104447402149))) (node (node (lf 927837191354318982) (lf 1482805) (lf 7449960547) (lf 100066027552796)) (node (lf 88521223397517) (lf 12953575607) (lf 1859763) (lf 589891)) (node (lf 55528088969221) (lf 7315529805) (lf 17249050817) (lf 55528088969221)) (node (lf 97318390292645) (lf 53332488618016) (lf 3342667) (lf 97318390292645))))) (node (node (node (node (lf 548869) (lf 792728653582860428) (lf 7181492323) (lf 3195219)) (node (lf 3288604689) (lf 32988906012692) (lf 16040943787) (lf 13892812828)) (node (lf 10738704524) (lf 106115691372703) (lf 974903) (lf 16912449603)) (node (lf 95119098552483) (lf 15906513101) (lf 3227907) (lf 95119098552483))) (node (node (lf 11074084997) (lf 11745452199) (lf 57181383442468) (lf 3309933)) (node (lf 10403111059) (lf 531454995955236886) (lf 16980484301) (lf 126455112319016)) (node (lf 10671579287) (lf 35738289143840) (lf 17114833147) (lf 17046683727)) (node (lf 8412526037914533249156) (lf 53331750363153) (lf 3260687) (lf 8412526037914533249156))) (node (node (lf 9740205152083120300036) (lf 11879702697) (lf 135805726941351) (lf 1105987)) (node (lf 1252030385236402194) (lf 12819194011) (lf 16040911023) (lf 105565196386356)) (node (lf 53330676293657) (lf 581699) (lf 68727664771132) (lf 53330676293657)) (node (lf 6715398561535624495238) (lf 14967070875) (lf 3227941) (lf 6715398561535624495238))) (node (node (lf 385055) (lf 3691405347) (lf 7047258153) (lf 589848)) (node (lf 14698127515) (lf 1564735) (lf 974947) (lf 126456051843126)) (node (lf 11476983971) (lf 745539) (lf 141304358756543) (lf 11476983971)) (node (lf 8560118009301034123428) (lf 12913288357382577569822) (lf 3211583) (lf 8560118009301034123428)))) (node (node (node (lf 1106053) (lf 1062944631225090188) (lf 15772459235) (lf 3178845)) (node (lf 10805715085) (lf 101167217918116) (lf 1941613) (lf 138548935098396)) (node (lf 6375612447) (lf 12819292335) (lf 17114783975) (lf 786504)) (node (lf 125905692565667) (lf 1695823) (lf 3293443) (lf 125905692565667))) (node (node (lf 1122439) (lf 16040452263) (lf 15638241445) (lf 3309935)) (node (lf 29138736029715) (lf 9076653869361651925158) (lf 130307497500845) (lf 12215222326)) (node (lf 1318945) (lf 106115691389089) (lf 17114816747) (lf 16912449632)) (node (lf 30239724216359) (lf 114912791199888) (lf 3195157) (lf 30239724216359))) (node (node (lf 1155085) (lf 11879686313) (lf 8781695141208057757862) (lf 1106016)) (node (lf 18143619768341) (lf 137451705614506) (lf 9372022478413690945710) (lf 12080382004)) (node (lf 106113677893777) (lf 1679493) (lf 140754468946156) (lf 106113677893777)) (node (lf 1384489) (lf 53332555816989) (lf 3309863) (lf 1384489))) (node (node (lf 1433745) (lf 12148170915) (lf 128108608659625) (lf 15301640216)) (node (lf 981871590655615122) (lf 69823350956079) (lf 811059) (lf 12885491776)) (node (lf 8338730055520019054755) (lf 1925325) (lf 9445881521099733975230) (lf 8338730055520019054755)) (node (lf 163834346455083) (lf 1144036915530023070) (lf 3227975) (lf 163834346455083)))) (node (node (node (lf 1335431) (lf 4228259887) (lf 15772442787) (lf 3211615)) (node (lf 14027071633) (lf 12349513892) (lf 1639378441399517260) (lf 100066832859176)) (node (lf 4228112407) (lf 17114325151) (lf 16577781943) (lf 17046683720)) (node (lf 125905692598437) (lf 909391) (lf 3326217) (lf 125905692598437))) (node (node (lf 1122313) (lf 35737416622121) (lf 61029808365607) (lf 3219847)) (node (lf 29138736029701) (lf 106115288719541) (lf 69826438324327) (lf 1409103)) (node (lf 18143888220177) (lf 106115288670369) (lf 2056411) (lf 139653278580836)) (node (lf 56628540203047) (lf 2023647) (lf 3227927) (lf 56628540203047))) (node (node (lf 95117487743109) (lf 106114751733905) (lf 1908841) (lf 17046757502)) (node (lf 17593863946260) (lf 1126004372394033306) (lf 15638077617) (lf 139650057355316)) (node (lf 2617548835) (lf 1468216364308684866) (lf 2089087) (lf 2617548835)) (node (lf 468396903785332744) (lf 68725718491165) (lf 3244337) (lf 468396903785332744))) (node (node (lf 1433759) (lf 12282388627) (lf 1925227) (lf 92369446043676)) (node (lf 3394345040695296950284) (lf 11732417495893667069982) (lf 2023603) (lf 126456722931776)) (node (lf 55528894275619) (lf 128657491869900) (lf 17249067261) (lf 55528894275619)) (node (lf 15772016811) (lf 53332622934096) (lf 3244363) (lf 15772016811)))) (node (node (node (lf 1409359877) (lf 7449600047) (lf 59930162520101) (lf 3342691)) (node (lf 1543675923) (lf 34638307581975) (lf 130307900350637) (lf 11274936360)) (node (lf 10805829787) (lf 1581121) (lf 8389615723) (lf 15302516836)) (node (lf 125906229502117) (lf 1958095) (lf 3326221) (lf 125906229502117))) (node (node (lf 22541666230281) (lf 1369129474381430800) (lf 4353900032388126785574) (lf 1409159)) (node (lf 1237015) (lf 105565532897460) (lf 16040943847) (lf 15436447846)) (node (lf 53328528777233) (lf 1153027620231119024) (lf 68727731888189) (lf 53328528777233)) (node (lf 127004935774371) (lf 1794139) (lf 3277083) (lf 127004935774371))) (node (node (lf 112711552966797) (lf 1466419) (lf 7047274569) (lf 12080021528)) (node (lf 1270064574955216914) (lf 68723570810909) (lf 1153052362329948336) (lf 12214460470)) (node (lf 3615787041520735256611) (lf 57179504164872) (lf 572024230805094462) (lf 3615787041520735256611)) (node (lf 101716705222823) (lf 69825498701915) (lf 3244349) (lf 101716705222823))) (node (node (lf 1187857) (lf 33538661834789) (lf 16040960235) (lf 105563585773596)) (node (lf 87971467575436) (lf 12953575599) (lf 137455464104114) (lf 1695811)) (node (lf 55528894275589) (lf 5436448781) (lf 141304291885248) (lf 55528894275589)) (node (lf 130304007577771) (lf 1859683) (lf 3178833) (lf 130304007577771))))) (node (node (node (node (lf 286739) (lf 1062946280693907620) (lf 6913024035) (lf 3227987)) (node (lf 5436088337) (lf 29140413874196) (lf 15772442795) (lf 10469769244)) (node (lf 1302559) (lf 140200686117047) (lf 8523800679) (lf 17046683715)) (node (lf 99517145063587) (lf 14027432077) (lf 3252619) (lf 99517145063587))) (node (node (lf 11074117765) (lf 12819226795) (lf 59380406698020) (lf 3211631)) (node (lf 12013756563) (lf 531458844581478422) (lf 16980484269) (lf 138549740404776)) (node (lf 12819095707) (lf 35738289045536) (lf 16980599019) (lf 17047347326)) (node (lf 1368103) (lf 12396576851988690042896) (lf 3293455) (lf 1368103))) (node (node (lf 92918464454789) (lf 12953460911) (lf 131407143297191) (lf 1105992)) (node (lf 12282159251) (lf 12013887643) (lf 17114718383) (lf 12080144436)) (node (lf 53330676293649) (lf 680003) (lf 563017030879117372) (lf 53330676293649)) (node (lf 8486285992611741450374) (lf 16846119067) (lf 3326245) (lf 8486285992611741450374))) (node (node (lf 1216014783430770704) (lf 3691405331) (lf 57731139051561) (lf 647192)) (node (lf 10671579283) (lf 35738356211759) (lf 974899) (lf 138550679928886)) (node (lf 12013854883) (lf 12175328519692063703106) (lf 140204578824415) (lf 12013854883)) (node (lf 8560081976655523119240) (lf 17114587355) (lf 3277119) (lf 8560081976655523119240)))) (node (node (node (lf 1204357) (lf 1062946280693858444) (lf 15369789603) (lf 3195229)) (node (lf 14026940557) (lf 12349513906) (lf 68726792478821) (lf 139648446742556)) (node (lf 2080595991) (lf 12819292319) (lf 2089207) (lf 15301640264)) (node (lf 125906229436579) (lf 663631) (lf 3326211) (lf 125906229436579))) (node (node (lf 1237127) (lf 16040583343) (lf 15906676901) (lf 3342703)) (node (lf 29139004465171) (lf 9076653869361651925142) (lf 139104127393965) (lf 12886310976)) (node (lf 35736342749209) (lf 141300197744825) (lf 17114816731) (lf 17046683744)) (node (lf 56628003282983) (lf 6107586579) (lf 3227925) (lf 56628003282983))) (node (node (lf 1207006482650996740) (lf 106114751766673) (lf 9076843046387410583718) (lf 15301927012)) (node (lf 13745439023113) (lf 137451705614490) (lf 17248936169) (lf 125356405981236)) (node (lf 88521290514576) (lf 1876101) (lf 17181942010) (lf 88521290514576)) (node (lf 22542605918217) (lf 68725718605853) (lf 3195179) (lf 22542605918217))) (node (node (lf 1695889) (lf 12148170899) (lf 15638257833) (lf 15435874328)) (node (lf 1286173) (lf 69823350956063) (lf 549504032302579762) (lf 13893107776)) (node (lf 1351717) (lf 1794255) (lf 9445881521099197104318) (lf 1351717)) (node (lf 11745468587) (lf 53332690051153) (lf 3342663) (lf 11745468587)))) (node (node (node (lf 1335443) (lf 7449485359) (lf 1053968771944571042) (lf 3277151)) (node (lf 14027202705) (lf 1499191) (lf 15906726117) (lf 105564391079976)) (node (lf 6375596055) (lf 140200551833775) (lf 2023607) (lf 786511)) (node (lf 99517145063557) (lf 1712335) (lf 3178765) (lf 99517145063557))) (node (node (lf 22541666164741) (lf 35737416572945) (lf 61029808136231) (lf 1105944)) (node (lf 29139004465157) (lf 101717107974313) (lf 69826438291503) (lf 1695916)) (node (lf 35736342732825) (lf 141300197695649) (lf 2072701) (lf 138553901154406)) (node (lf 10846928735012546469922) (lf 1630359) (lf 3277079) (lf 10846928735012546469922))) (node (node (lf 95118293082253) (lf 12953460905) (lf 7047274597) (lf 10469212184)) (node (lf 13745371906056) (lf 35738221977629) (lf 1153052362330144976) (lf 105565330604086)) (node (lf 3422855203) (lf 1468229558850871362) (lf 69827243663455) (lf 3422855203)) (node (lf 468400752277372936) (lf 12839366271999406604316) (lf 3309873) (lf 468400752277372936))) (node (node (lf 1695903) (lf 1466531) (lf 7449976939) (lf 11544002588)) (node (lf 3394471143134332141588) (lf 11732696719620923834398) (lf 2056419) (lf 138551351017536)) (node (lf 29139809902597) (lf 1679437) (lf 141304359002305) (lf 29139809902597)) (node (lf 15771984035) (lf 53332622934048) (lf 3260747) (lf 15771984035)))) (node (node (node (lf 2483101701) (lf 11879702695) (lf 59930430971941) (lf 3178861)) (node (lf 5570207763) (lf 279253416822489110) (lf 139104127639725) (lf 13892911144)) (node (lf 10805829783) (lf 35738356260913) (lf 8389615707) (lf 15435874383)) (node (lf 125905692565637) (lf 1712209) (lf 3162383) (lf 125905692565637))) (node (node (lf 40133852274697) (lf 97318524526761) (lf 4353927054535982366758) (lf 12080701492)) (node (lf 30238247673875) (lf 101717040857256) (lf 17114718443) (lf 16912842876)) (node (lf 53330676293661) (lf 1153027620231119008) (lf 68726792364093) (lf 53330676293661)) (node (lf 100617059377319) (lf 6376104027) (lf 3178785) (lf 100617059377319))) (node (node (lf 918820095555379332) (lf 3691421747) (lf 7047274537) (lf 12214255640)) (node (lf 10671595675) (lf 1423172670715232284) (lf 1153052362061512880) (lf 13893025846)) (node (lf 11208532131) (lf 468418346611163144) (lf 572024230804963390) (lf 11208532131)) (node (lf 128105521160359) (lf 53332690034719) (lf 3277117) (lf 128105521160359))) (node (node (lf 2214731785) (lf 29140480991253) (lf 15906726115) (lf 10469531676)) (node (lf 10738704538) (lf 12953575583) (lf 2023543) (lf 786499)) (node (lf 10773132748219717271556) (lf 7315628109) (lf 3162371) (lf 10773132748219717271556)) (node (lf 130303739125925) (lf 6913040483) (lf 3211601) (lf 130303739125925))))) (node (node (node (node (lf 548883) (lf 8707655931444491223180) (lf 106993846205060452603936802) (lf 3277139)) (node (lf 5436219409) (lf 32988905898004) (lf 16846250155) (lf 125354795368476)) (node (lf 2214846487) (lf 140200686117039) (lf 8523800631) (lf 647240)) (node (lf 125905424130211) (lf 1941709) (lf 3260675) (lf 125905424130211))) (node (node (lf 1155205) (lf 16040452267) (lf 59380608049188) (lf 3244399)) (node (lf 97866870866067) (lf 105015777091735) (lf 15906480301) (lf 139649252048936)) (node (lf 14966579355) (lf 35738154827808) (lf 16980599003) (lf 15301640288)) (node (lf 30239321546787) (lf 12396644407632502292496) (lf 3326223) (lf 30239321546787))) (node (node (lf 79174032212100) (lf 106114751766697) (lf 9076870068535266394310) (lf 1105999)) (node (lf 12282224791) (lf 16845725851) (lf 140203773485287) (lf 12080185396)) (node (lf 87046201075363972919820304) (lf 811075) (lf 68726725247036) (lf 87046201075363972919820304)) (node (lf 8486322021408760414342) (lf 137453853434010) (lf 3211559) (lf 8486322021408760414342))) (node (node (lf 1187975) (lf 12282405043) (lf 7047028777) (lf 1695768)) (node (lf 14698143899) (lf 35738356211743) (lf 1007715) (lf 139650191573046)) (node (lf 15235080355) (lf 1695949) (lf 9445881521099734106334) (lf 15235080355)) (node (lf 8560118009301034123400) (lf 14967070879) (lf 3350935) (lf 8560118009301034123400)))) (node (node (node (lf 1335429) (lf 1433647) (lf 15772475619) (lf 3244381)) (node (lf 14026940553) (lf 101167217918116) (lf 68726792429645) (lf 11544100904)) (node (lf 4228112411) (lf 17114325175) (lf 17114783927) (lf 15435874376)) (node (lf 99517413531813) (lf 647239) (lf 3350935) (lf 99517413531813))) (node (node (lf 1368199) (lf 8781505959783715651750) (lf 1062977070778040484) (lf 3252619)) (node (lf 15944596496389) (lf 9076653869361651826838) (lf 9298226494919463764140) (lf 1409091)) (node (lf 53328528793625) (lf 141300197744817) (lf 2089211) (lf 126459138850916)) (node (lf 56628540153895) (lf 1522266157645053970) (lf 3277077) (lf 56628540153895))) (node (node (lf 1207006483456303108) (lf 12953460909) (lf 9076870068535266164902) (lf 15436144742)) (node (lf 18143619768329) (lf 137451705548954) (lf 17248919785) (lf 126455917625396)) (node (lf 105563922088080) (lf 15302492292) (lf 16980590828) (lf 105563922088080)) (node (lf 26940786647049) (lf 68725987057741) (lf 3178801) (lf 26940786647049))) (node (node (lf 1302663) (lf 1499315) (lf 15638241449) (lf 16912449560)) (node (lf 33537319477269) (lf 69823216672815) (lf 2056439) (lf 12885688384)) (node (lf 29139809902627) (lf 1925327) (lf 9445881518900173848766) (lf 29139809902627)) (node (lf 11611234467) (lf 53332690051105) (lf 3162443) (lf 11611234467)))) (node (node (node (lf 89070240841860) (lf 4228243495) (lf 1876069) (lf 3318163)) (node (lf 7674638256168252833928) (lf 34638307680279) (lf 16980484331) (lf 11274838056)) (node (lf 6375858207) (lf 140200551833759) (lf 2056315) (lf 1695840)) (node (lf 125906229469349) (lf 1695943) (lf 3195149) (lf 125906229469349))) (node (node (lf 40133852209157) (lf 1369129474381430824) (lf 4353927054535982596166) (lf 10470088732)) (node (lf 10182728842672787832836) (lf 106115288719529) (lf 13503516619794991923246) (lf 1409120)) (node (lf 53328528777241) (lf 141300197630113) (lf 68727732019293) (lf 139653412798566)) (node (lf 10847144907794660253730) (lf 14966907031) (lf 3326231) (lf 10847144907794660253730))) (node (node (lf 112711552868493) (lf 11879653521) (lf 57731273498697) (lf 11274616856)) (node (lf 17593863946248) (lf 68723839311925) (lf 1153052362330144944) (lf 12214362166)) (node (lf 6644080675) (lf 126457663250566) (lf 69826438225983) (lf 6644080675)) (node (lf 468400752277356552) (lf 12839492372788972978204) (lf 3178813) (lf 468400752277356552))) (node (node (lf 1695919) (lf 1466515) (lf 7315742819) (lf 98966515908636)) (node (lf 3394471143134332141580) (lf 11732696719070564040734) (lf 2056371) (lf 139650862661696)) (node (lf 55528894308389) (lf 6241787981) (lf 17249067201) (lf 55528894308389)) (node (lf 1053937981860438178) (lf 53332622835744) (lf 3293515) (lf 1053937981860438178)))) (node (node (node (lf 1409392645) (lf 12819243183) (lf 59380608049250) (lf 3195245)) (node (lf 1812127763) (lf 531458844581576742) (lf 16980484325) (lf 11275075624)) (node (lf 12819112095) (lf 35738356162593) (lf 8523833451) (lf 15436734566)) (node (lf 125906229436549) (lf 53331750395977) (lf 3211535) (lf 125906229436549))) (node (node (lf 40134926016521) (lf 106114751783085) (lf 135805726957799) (lf 12214919222)) (node (lf 30238650343447) (lf 105565532897448) (lf 16040943791) (lf 17047060606)) (node (lf 35736342700049) (lf 1153027620231053472) (lf 68727664902236) (lf 35736342700049)) (node (lf 127005338443943) (lf 6241869907) (lf 3244321) (lf 127005338443943))) (node (node (lf 918828891648401540) (lf 3557187619) (lf 57731273269289) (lf 12885426200)) (node (lf 10537361555) (lf 1423205656265465884) (lf 1153051262549885104) (lf 12214599734)) (node (lf 11476967587) (lf 57179973951496) (lf 572024230268092478) (lf 11476967587)) (node (lf 128105521160357) (lf 69825498701855) (lf 3309885) (lf 128105521160357))) (node (node (lf 3288473609) (lf 33538661720085) (lf 15906726059) (lf 10469572636)) (node (lf 87971467575436) (lf 17114341567) (lf 1040503) (lf 15301640259)) (node (lf 10773348921001831055364) (lf 486439342660231180) (lf 3187075) (lf 10773348921001831055364)) (node (lf 130303739125901) (lf 7181475939) (lf 3244369) (lf 130303739125901))))))
set_option maxRecDepth 524288 in
private def p2456864 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5a41ec63d002d1ebe32780168c6f18dc00b47598c9a005a319c653002d18c631c80168c5f18ec00b46298c8a005a30fc64906e5186e32380168c2f00c400b460d8c86005a304c02f0eb10d5e1cb83568bcf192400b4355871e0d521a9c38f06a50d561a1835486a70d0c1a9458d8bce16322f0c5e70bc117162f385c48b6f179c2db459b8bce166a2c9c5e70b250d9630b836480cb185c03240098c2e00222c3c6290b0d0ebe31783ae8b9318bc2e445c38c5e170a2d9c62f0b6516b631785ac8bd718bc2f545a18c661682303c6330f5d160631985808c0b18cc30f46038c6618322ecc6330bb116ae31985aa8b2f18cc2cb459d8c621672203c61b080d0ebe30283ae8bef18241d745a58c0e0eba2d0c603075d0d962fb836480cb1694032459d8b3a01922c5c5a100c900262c580088b0f161c004458d8b1a0022414c82910791f3613787cc8f6709bc3d94837849e20da2f8c3930be11e2e137878a9053093c41447c188aa1f02185c26f06151e5e1358796875f0d141d74407868e101a25cc39309710e961c683a4896f0e4c25b43e387220f8a1f0c39107c10e9e1c683a6902f0e6c40b485f861e217a3cac26b0f29011e015804687570e541d540c9805a03223acc2230eb1071601781c4838700bc0e141c9805e07221f5c39907d5132e1cd84ca838f00bc0e340498056012240ac22710291ee61cc87b88ed700b43b5486387fa10e2430c4e10a850b3e16780648f7f00243df85b0905315dc414485f8a1e14bc2b845a384c2097c0ba858285e7168c17941bf837e08ba2c0c581001121761ec880c90b701140f04859835e074a42bc34709d9215604081d6843f024410f4853881a05aa428c4eb0841213e06282ac8afb00240bf857d0c621702426c42109d60a12120c251048201e2425c1ef0595189629882ca8be30d9425b85f10c661892424c515018e0ab2423c2db0a852116016802f0ca6143c158484384de210629881f1059512f625e8568907f146429f483b8cae05dc335447b8a6211ec23f883b0ad120f641b8828907713cc165483985fe15b241bc52f05fe09142bb87c301ba0b2416684f304ea20542b448358aee130426b45bd8b7a0192419c4f3077116f62ce86310b79179617a85a38bca0192167c6290b450b2616784f70591187627f861c906305dc35c482f84ba1d52416c25d053d20ae171880d0ca61dfa414c2ff067d209e095833e904b09743a847d3837a0aaa3b0c4b10ab50c0e27f87d2855f0b8c05d82ae86030c0c18080788adf15bc233845b0d4515be3b08698862f18e42338644862b0c5418b80788adb15bc277856c90470e6c1ca84dc904309bc166481f8f6a0a0240ec4e50505206e28c85429033102440348178812102c2654815890607da409c1ef02d5204606f80fc901f1ed4141480d8a321572405c6310afa0022404c2e3053d201e28584c1088d2016285841109f5200e123833a90030f442a147ff85720a4a3fec2d70ded17e62fc83648ff702c414147f9834a0ac23fbc25d05451fd61d1835c8fe709a414847f18a621f1a3f7c26705211fb617182b08fd713cc14547e9817e02f42c247e782ee1d123f2c3d907711f8e126823f00f1167e2cf80648fc30ff421b47df83820aaa3eec13d064d1f6e0cd82908fb311a4217461d8a061b9a2f9c5f306c917be1b2861d0bdd1f5e09b87d5808203623e9c5010e6d17d60b682848b130d942c485f48fa3016c10647cf808203523aac5090ea91f3615882cb059214cc3e5c12301d51f260d7845f03a51f1e13782f905990bde03282f70bcb168c31485e48b53002405b857d0c6216a23e2c2ff0ad1090e12180788f27148c3c947c384b2091403c457f8afe17bc1b247c187fa10823dfc6330b011ef628c85408f4f15442a6849709461e9a3ddc07f00fa0c923dcc12707860faa2b0c35b01020d622afc56109c2157a3dbc4e509d215723dac4e90a851ece185807901ba0c34166430b83da0c2a3d8c40d085d1ebe2f8836486170c2c165428f832e0a3a3d6c18f0ec51d0618887408f5707bc16847a98a5214bc39c477f85f61dfa3ccc2cd05a2047c3cc47a78a4e0dca3d2c307061201e23d1c1e702ba07a23d0c2f905591e7e16b866e8f3b07bc102479b85ae1af23ccc22500f11e5e0c482908f2b06241454793898215a23c8c3fb08451e3e13b80a68f1b148c2a6478b855a1e2627782cc8f0f14a41664785860a143c2b4478387fa1154211478184ce0a2a3bfc2fd00f11df627982ae843f087c08f80788ef70614145477985fe0b322dcc6330b711dde12582550d59173631985cc8eeb049c075477380ca0d942cf86330be11dc6291854a8edf09b4146476d8a5213ea3b5c123014603223b4c3d90ab11d9e0d784388ecb1284128820d011a137a3b1c26905151d8622e870e8b230194021859d0c6216423afc509087213ac151475d811e07922d3c5ed0b1f01942c785a68eb70f441fa475982c607223abc24f067d1d560d7829e8ea712840cd842e8e77142439d475182ee0a023a7c14306451d3602a820c8c3b15fc249c61d09251d2e09e83228e9311bc12b81e9011e137a2c2c00900ca1604319859e8b0700242c285828e8f0974141474584ba0a123a1c00906ca160c31785f28e830c4c03c473f80ca08e42ce86310b9d1cf616182088e7706bc21c84eb053d) (ReplayFast.packedGroup 6 0x10ba4f2c2f904de0aaa42dc19110b524c61ed893090930c04424807893c703141dc49e1874605141fc49df87460fda4eec0df0201276e4d8897293b30e8c1af49d78cde196c16b865e93ab1ee41dc49d38a32156243cc13707a20fe2011c1e30046079a3f8c249008a06440f4412384de0be415682ab037a06e44e8824704a601e443c81230fe207da282c50505d612d42ad477b84d61dea4e8c9910671089611281f687830f0406d49cf85f20cea4e6c307139713142b449c98a0e23742cf89c787be15724e2c26d10c9270e1cd83990acd27060a187d4937f02cc01b80d8908f14641e888468c2f09c430b49bd801a00540d149bb85b60b5437a49b98a3220023bec26905991a0e341837285531df415449b78a5214cc4704229844a08a40b549b58a5a143427d49b382ee098405582849363146c246854087970f2c1ed83f4935f17cc2d2851f09d9244e1ff891292eb0f4416d80b1101d0f361e6897492c30b6c1438281015a02d4274825f0f6a160c2a083cd07a625824d6c0ef01e20fe240fc3d105b6207a4d5c11707ed26a610983f907ea021c08b858a934f085410884388f2715cc2858792934b13ac3a8499b82e605ec444899a934702b414149a18502267e2758422933b05cc2c1499b850602b42c049998a4615cc2a6475388d21d4a4cbc4a30a9d26460a58990932b12ec20784489327092c3e84991829201e24c7c4090942064c217481988d22062094c4c10a16159c094856880fb020403e83f68ff709743fd498d84ba0a024c5c24b09ad26260a98280930f0b94173873e930b050406b49838356069c2c249819252167a4bfc3a3112d243e48780d692fb0b9c17281d303aa05e40b882350fd2167c4bdc929054525e6204840d039125de1e489758a3a150a4b9c5430a820df44b8c3c90be525be190832712820b940a2877292db08d40a2832692d702c41434969850e0a044b3c0b3111125962cf858b0b022224055828290a32144140496392aa107a4b0c48d0be5257e0bb842692bb05b4143495b85d60bb43b949598a3615022d1c2870b460a0a157c323055e035a4abc1370eb52556273853e92a7010412e8509035e1f24151817502de1fa24a8c16d0521253e16a8322929b103c27d494b8a421562110c4df09aa0884265494981621f5a45bc177116d251e0a183248013002416f45498a5215224a2c1970ffd250e216854e92830b9c49fc131064524f62c085e906a524d61118934927705ec1424939926e21a4425c275109524de13b80df059924ce2838932926b058c0fb424384ae090a499c25d05d20a823d0c26f0f4124c61a985eb0be524be01a80af01b124b6274855a925709c413980169253098c1328580924f06bc0ea492585d2141c2ae4923849e0d02490c22b0385247e146829304da09ac0cd891d833e18ba23cc47909d91d4e20487529237041c08a83f49233086410a81d0922f08542f8491587fe107a477c80b11dd244e2f984010b05244633e8772921f0a6c0ea490d84660bac190490b80b2040a484c16f0b01239e2cf80650b02175411d88e6920f030c06b462389220d94311490581060362481c235027e0c9a480c12f017e035a47fc15709d923f6020835c91f70e341c883f291f303340e948d98802236247bc6b30d5e1dca47ac5290a9923ce2ce85cf8b9e08ea478c29f112e0a82477c5c1030123b609f858a91d700d40bc81d691d304b419148e783ae054c0ea48e5826e034a471c50f04ce0acc18282aa91c31c841b94549893e1522099c03b0266036244fc4a5113d227644e86ac91bf050c19348dd85e20bbc2cf48db82ee213246cc17108410a2e13382b30515235e08980d291ab074400e81d491a701040e948d1880a10ea117c2010205071e0e3822e919f099c159828c87bb0f741fa45df85220a4c13382be801300242ef48cd871a0e441fb48cb8af215cc37b44a98952153a464c235027e0c923dfc7bf0185042e084810b0ab916f62de814690af0d1442b48c78d3a0dca292c5250a9d23160cc829291870e941fb48c1873a0fda45fc3fb084122f60d288bb81760ac245cc2eb05da162a45bc3fd08b2108245ac3a50afe17ea459c6c906e522c60a181350d0922be36e8372915b0e8c1cf88a4915714240d7845907fa10ea454c1a503a5229e2528550914b0f6c1ef8772914700ec0a080d8914300d40e9489f8d6a128c1b947a78d921e9a44ec54d0a4e1544256849d11371bb41b9489980ca18ac25b48978356069c3f445a7871e169c1aa489587a204f407a461b8e4e118c34f46198dfa1c542c243e18a32203419183210a86042c1de83e10106163c30c460d8c1a186c2c2462583de18941b9489384ee21041b9489185fe0bf41f5488f8a660f1a197c2c3065e0822446c40b09f521c613b88709117038c29987c69113097c1308582910f14cc07387c6910b0e1c1c48208910714cc43982cc910309bc187887f8a5e0b2a43ec045012d08fe11f824d10f11e26279878890f70f6c2fc85890b4a163420084ec90f31dfc03c80dd059121de13a82d090eb19cc0bb8686889f0974150444b889613c4227487381d2005a438c275002d21be0f681ef0bce01e202ec02700b921b640585830b8217cc247817e90d7082424c8372905315dc414464b8c96005a434c651002d18d631a801690cf18fc00b48658c82)) (q (ReplayFast.packedGroup 6 0x20263e0871a900f1374208c24f0d6907a60ed88390e36072c0f4848b072e0db403b839907361ad42528a0314861c94404871f100e27cc208885f0385202637687c102da05dc36482690a02293c274851703ba1b7416581af1011290e245836d03b620e435a84a51406146438d84630dda150416b86c904d2273e4a884269073128435a47f982ee074a3c0c5771071076e34e86b503b6128438d8a43139e1c7a0fdc0df0bcd07761cc839b0a32217c39241db8d6a12841b684a514061a74125848b072a0e6c52484dd08da076438f87810d921fe4125839b072a137423681d903b607740d2807707321b740e48165105a0b8c2b6872503f60cec376478184960e6c1ca84dd08da07640ed80770f021dec0e44a498d3a1ad45248a4d0d91292634e8a4903bb140428181dc949b09a40c782908f5b0ad43d64a49834a1ad4250871b06da1294501869d049607a4245836f06ce292439287bd05ae0b6c376868314a2293436e4a5183820adc17c871f06720b241fe845501f22902526c48b06da1ad42528a0309421c6c52487250a3214fc38b83c904ba20b415182e305de29441ff84ed0142109452685f694a30d9c1b6836f0d6a129450184a10e36122c3de82db0d0607a416480df04ba146429f83cf07921a7437d838b0bf229343e082850e3e17c404d82290ab2179c00c887a949b1bec0b9817b0b1a02f43334a498df60e2c1cc839b0aee1bb438b82d70a82151c4d884e90a3a0f3c14082830bf205cc0bd885f0b1a1b74523c09b0545208e1cb84ff0a021c9440c871e83bb1c7c0e086dc83b707740ed882283d30db41b7889f03d1290e23689f283d31ad40f484a10e36273e1fe848b08aa107a4e1c3fd083d24d6218847090730e641cd88389027099405e82a28ff31c6c1cc839b04de217c39281fb0dda273c15982b70d9222dc34e41fb949a1ef20f4c36f06ce1c7c40984af03fe07ec0fe871b0e42122c1cc839b03d209bc289885f0e4a146449a8453099e11b4384869d0a7e270c3768a4305f204ac19d86670566010406b86c902ee02ec3fc81d293870e6c1cc885f0e4a122c3de826f03fa293249ac39b0a2609bc1cb89f3088e07041fd869d08c610840bb8a4890270dbc2508469126a27ca0f4c6dd0e421c7c245836f06ce105c25781fd03f607fc4e1869d08da0e6c1ca84dd10261c9428c89f3034a0e5c1b6836f07320d9c29f8a5105d21bb438b83d10d06040c095833503d2199c0198a4694a3140c416829f0d92096c148481393e60694281839707320e6c29785770a16201c2b886ed09f20b8c4098a4f8a82293616b8a4985221b224e1c36f06ce105c25781ff03f607f40f7871f0e42122c03b81cb038627cc2678a490e4a14bc28589c294931c7c38485190a8214fc52486ed05ae292e3f986c894930e5c1cc8a430256199c0208a4781ae291605d85110771290e1b6836f06ce0cfc161871701fe0f4434148778482129c104481389d20a7a152c72f02ee1b3a14ec2a509ca0a723d5c14b0205189616b86d4845306ec409400f83de08a416480dd0026003c3d588770c4929061048203091628f60b6842090ef090444242298452040c009800f0f5607bc114821f10d5104e16b87bc845b08b41924319893628f2116c14306421e7c32d422983de004c00787ab04ea016c02a83730efe1d0420988770a6204943d98319045208b41008488947f004c00787ab0a52153c256849d06e521ae10484a710d528f625583728feb00fc3fa4a3b81fa0404045805e947309a41464a37816a22223d5c0e30a6621c43d54a3580fe036243fc2ff10fd288e17d82c88e7b18fc36e873d02961dfc5114855810e2152511c73d0dba18fc0a487c31322288c3554a338a5e27321c1c4dd0706135a511c1ed0592038c07c8a3304111cf6355873d0c7e040c02d805901fa21c4511473d8d56093c31f86dd0efe015407f873d01c628ce2538499115d288e07188af0a62288a518c2e3101928be23781e4945b01641064a2b8aba086c2ac4a2980ca18aa513c2fb03e60b2a512c02501f512f629584bc944724dc16581f510cd21de2988876944312542174a1f83da080a50ec5331437038c1664051829601440814a1982ee21b250bc0d701b2285604d80c294270b3c2da80c294230b5c4b44a0f891e28361e78546941714644d887bd0a86123c1e4877292cf0b5c143828112ce276a504c17502de160a502c189033221a2409c2750822060c409497d835e1424020897d1409281e12e8509035e0a8a502c1af0a1201043aa82a50f9207541318179046a08cc3f44a03894e12644704a0181c604024ffc1f1093212ec24449fd81c6223a4fdc4a50d7d21ee42b887a93f300ec4c249f7807a1fd2498c34312610896008822493eb00bc018844a93e70e5c1cd844a90f70e4443d49a9919a26a24f8c2d50fb922b61c888ac914b0e444524931872224c2091c2b70245264e234898e92231a04488462584ea189244ac4a71325216e16c8894844b14cc11242498492216a4e6c57713991f6620487d893c714544f149ef8d6a0dca4dbc531136d01761c4805c86af00c41ab49ed820603f402c80df0c6527ae0b181c4930300ec01a898093d307c4168490985060a0405a890893cf05ec21148838e4a0dca22bc3fd08ae1082112c0e904ee005400683711106089416844f189e2) (q (ReplayFast.packedGroup 6 0x1404414860309fa18a439488230dbd18a628185010c0613f431486f30daa208e20487a98a5e208a314c501028618a43878667106d18a627f850309fa10243d481430a0613f441b862910c313ec4da852b10930d241b948378a02119c0208327046a08cc19180d702261b662d3835a8c531b641388273069a18a23d4c2d70c4a1ea44114831861e1e4a415c409104520a64cc8602904709bc27d460389fe1a9c27f85030a021bdc391870509ca13f439681430e26119c02089c101ae26fc05880ab0c06079c193828112060c8c119816f02262592301c0bb0a6a0d7c1ad839f06a20d541dc85e90bda0f6430185b707ea0f5c06183bb020a0faa18ac3150ad615a41f484c500f1202608980d68ffb084c4b247eb81c20f1a0e1c15d03851f8e26084488f8720c434747b384ee192a3d2c3f9077a0f8a036c06d10ed1e660368a3e863301b418c478180da21aa007c06d001d1dfe03689d0824701b4091474b80da21223a0c06d1321090e03682428e4301b4449471f80da1f8a11fc06d047d0dce0368372860301b4180421f80da087a18ac06d06291c6e03687408e2f01b43d2470980da20da37dc06d10511bb6036882a848301b412046dd80da1f0a364c06d0f311ad603687b28d3b01b43bf407980da01e2333c73505ae1bca312c6250dc919263cd86ac8b5f26ec34582d70cf5079e3fe8738812b023c04a81e68b0b27e406b812f11cd152e207853113fd135605d87a088af1efc06b441187ea0ddc1fb439b894a153a1ccc2b914710e5e2f082de872b0adc4f2436f815602cc2c641e1808e0782147c2b5051d0db60a9858486cf05b421341fd8b0e16bc05c40f185b625aa077c0f101de0fd20edc5150555056e0fe87f2816f28dc14340778802056a036c0b707360e5403b806d09aa136435a87170cce1c84118836d06de0e641b3839b049e092c376857b128e237c17182d705b21b24297868310be076c2b882bf0fd50e2e27384388307148c2b9854a80db01b40c141dd85aa1d2a0c1c721016f01dc03ac5290a9d01b635a818308221b241cb82d700ee1bec324838b06da01d4036836f06ce1c5c1e483cf07a21a0c22b84e90a2e146c0ee8281050617cc36e816d004216b44b78231040a083402c886f013224dc05b85e785c61d3a22bc18308a610443648717072e0b5c3c0869d08de11b438d871f0e120ff44f384570bcd1e060c184110d920b5c38b83970a820f3c1e488090e3e072c36487170f020b5c18d84530df60e2c3848471082e188c23b8475087206940d786dd0a2a199c160814300820aba404c4530e2e1bec1c584690e36276c0bb89a513ce222414047818df60e2c270850110461c7c38d846d0d3a199c392c17712cd0e5e16b886105ae1c5c1cc839b101e151c2a1881b0f6a145c28e851b03ba1c9414086dd072e0b8c2868570872f008416b86fb071620b4227839702a6026c436442b83361fca208c4110fe50e5e4a086fb072e0e2c19183210eaa0514119871f0ee62064247871a88230d9c0fdc42b00520d3a0fcc269057e0a320edc1f9031206640fd82c88307114c03b839507361bb40ed869d08de11b412a871b0e3e1c2426d85770af21c9438b872107fa1a74376836d06de0d9c20887810d92279c35a88470d0620240c18839832228b2404c3fd0a021bec1c5809910120a140b985810b06161c41c83c9079e26ba41cc519071620fc247848d10f6203451583f507e60424042859e90130e5c1cc825d13c61b722f3c6fb0716276c44482828307192403a806d0bce21bc0c182048823146434e86ed0822115c364878185721dbc3ff877b032a179a22bc3c907fa140437d838b13ce115c4ed89b10a82222414084ed02e6027443644578a7a09fc22b44118a321bb42a186b503d21b2413f878283d3063c3ff41db8e2e1bb403b8395073607a40ed872083d3104422986ed03d21b7428187810e4a14643338839117e156c404882d0d9223cc10a89f303a923ce12d80bf08a61bec1c5898112a2074a45fc66703d21b7422986ed0a061e043928519107202fc1c582ef117e074c0e8803b11e522fe22986ed0f021c9428c8839052e0bbc05e80bf0df60e2c0b688bf1486228c0a0803b121e021c1fc87f307920f3c364816f141209fc2c38743135e11dc3de4a43817a02fc22986fb0716239c4f9c0410e1122fe1c5802111aa228c47948398df60e2c151829d13f20bbc17889c9130224a40e9802101a9104637681e90dba114c20881a5035e1c7c234871b0e1220e436486670fce06bc0d386fb071601044d980b3120216344c185ed06aa1fd241cc39500ee0e6c26d8511072e0e6c22884f504d20e5c03a839907721dac06482cd065a1dba404c39707321d541508a450e3d201e2bc855083d3114c33387170a2a1bb403b86fb072e0e2c1ca839907360ee405d8709008207a439081dd0f9e27e406b812f119e1b2405580b30822136c2bb872509fe239c51583ef103609fc0eb821103a507a603b83950736076e2bc841109b501de41c871b00ee122c0ed84531486109a0b3c16d0fe501de0ed848b072e0dbc1b3839b10721c6c23181e9100e15e425788090e3e27cc52480770a2622fc223407793e6072c1cb80770736070c0b38511088d29260e5807702da05dc364828b0f2e070a404c71b1012290e0b681771495201e1ca839b100d) (ReplayFast.packedGroup 6 0x8441b6437b8c3a1afa07ac58d0bed02de2cf858b133602da06dc3f9010e0b3c2ce85bb0b2a036c07a80f7016a0dec02647e188aa1f824e8c153036d26960a283251347021c1fc439187260e442af499583220792278c19309e108f611e8a1e93231c0c28c885681d70b2c07582d0931f04f42f7c2d906450e8625b85f10c5a0e842c7412586f217ba075c12501d5262e13b84fa92d709dc06f89e906e525460d78862925b084410a892d053d1e760c4879c923b063448e47858f0a1bd249fc027069d1e36149876f051a09ac3c644e384ee138a490c37d084d111e226844702ba24823b6c2690eda0a441fd88f382da108a3b6c2690ed920ee041883a91cf066414848998726226221ac4350abd22fe0cf818d0c6122be4ea80a6913f14a43cd48938c3a19d2437c9a508451cae36d872a9077021c1fb416384de058a418c9b70d9120762c085c70369155627385550871200e25988ac8fdb1284120820c8fd709bc16582ab0447088c4f5479f8f7203f23cdc49f0a9d1e4e00789ec82c71e4c158816305951e6635482d50ce91e4e15882cb044607123c6c64b03321ada09dc13b13bd1e16294877187361ab2395ca09016d1b6e13089a28c531cac35b861d8a520e6a301c2ed127d179e1e882d9103502de05b82808b0b125c44f45238f361aa227eca2b0be2156207dc0df01f512a60b9858080a312a402885010cd912a6254850300a21972271c0df014d12a627181c1095213f430144e389c6014432b43e987d215aa271c4e30a5e12a2271c0510952138c28187850cb9138e291850300a2197420484e28a47072c02885228a4f0d541ad452390760144281865d09521394140883104ad138e45f84a989fe014433843e987d201e21dbc3b70ae1127629683e50ae1121e297893688930ee429383ea872b11b44c54315911a2122181c475122d095e3cf865e837711b4260844a82d705cc2c6405183761404028816b0a061b8c18184fd04ae224c091c2b7024600bc4f2425780a20adc182857510061aea0ddc16b0a06095c0dd86de84af140c0b5830300a2095c4ba81bb0cf218fc18a86ab048e064402c820303da1d0408143158d5614bc17f8229126e219a0ddc05109fa06ea12bc50302d60c0c12b85850dc9095e27e8051060605ac0e08305056e0aac27b8784804713e40e0844d0046138a0ddc1c1072905ae181805109fa1404281816b0de61e3436a416b84ae140c280830300a2138427e81bb0dc61ca4380871d06ae187405980ab08921cbc1a683150f5e06e4138840d030e05ac27d89b5090e212218ac4fd04e6278c1f288490a5622320ddc2570a060c0c02884e109fa0c5436f86d70db625d433c861d016602ac22481bb0dc1112616b862883771304236840910320d3422481bb10ce127442483b10a5a1faa24ec52b04ee223218ac30309820144236825705ae139427e81c10892112c27c840906a20c54385872708c21adc125828102da0794019835a862b0b5c27e814306460ed43f642578a061404181805109fa0c5437986d50dea0704291846d098226544fa8256862b140418183150e6a15cc3b884a50d750c560288303093a140c18a86df0dca179c3c9431580a20c0c23684c113ea127427e81c1132a112422584f504ae1cac0a1832305c60ec42b842578ae60c542b3825707ca0e0c1b9449d8a06140427e82d5093a12a43c6c1c10c0711b4260844b0e460edc42f44ad81c60dca254c7350d121aec2918799061e1ea425488430829127637286790d56148c2a784ad093a180c4574723861e09bc158461d85ae207230bc52d1091180e1f289fc88d703f4080811d0116053a181c05109fa187418181c1072a13fc396860309fe1bdc16b846b0e661c8c38284e109ca21ba301c4ff0e7214a427f89fb0a9d11ae27f830300a211ac4c786be89c709cc30b405189fe138c301869f0f1a25d433986a70a061a4c182868f0a5e24dc13787c701ba003c1858631108a014403c48bf89fa1ea23c6c4e30c0613fc35386a50b0b15d43c644e38b0a14bc271489391261cd245dc16d03a521de1ce84da90d7119c231870c89c71404271887710d6224e39489750d1121ae27188770b0a140c30188930a0625d4435867891271e1436f48778b0a140c280860309fe13f443b86e3060a1aec2bb89cd04de1d5c422874090ef161428186030e7a21ae3c2860290570e941f948238eae1aea271c585104620ac27147858aee13043c244e38e62118c0bb84e30845208e2c285030a0213f441586e510461cd2415c6030aea15322c2c4ff09c61cb42c28529105621ac399482b89fe1ce44ba868d0c3a180c35f82f91116210c424458589fe1cb4181861d0e461c14301831b09c613f43898467008220ac399817713ce26cc0eb81d3034a08442c282f904de22ea414c40d09f5189616b82828c07138427288290c4a1a5434d86970d4a1a7c16b86030d4221be14180b3015618a64b3899d13b5180e28186930a021a8c30184fd1045189627186290c4a1bc4435c1770e4b118c21146258c5220a427286250e561c9c16b87508c4b180c13c82c109c213940a1862510d62074059872500820c9c11a823306460a0406b88cd02ee05bc08986ff12c91c9638686f90e0e1c92435c4e50ea21cc2312c50309fa0b5c3128711008209bc18782ad106f02ec06b46298a06)))) (q (q (ReplayFast.packedGroup 6 0xdcc02d87d10412068c0f682c70e82289254ec72f08c621ba53fc30f0f6d16ee09a80b1129e0a0c19382ed05d6097c14385bb01b1265e17486e30e3a1c0450888b900f6163454340b7816e1ca23c3c99d142102de380871d05da0bac05b868900a22a04371826f05c627a44b387350a521e1c071854f092f265c24b837292cf14644ed899d12cd02de058813514fe02da4b4c99d12d1075e0a0803b07f2021c0eb49dd93ba1b0c54e86ac9547169c0d78a129537142c4a649dd8d5a2774378800f0c822a8c2c6834d10e2219406f8a9a93d302ac53049dd8d5a2a8c356800f0c822a94438886501be27744f48a8f0d92016c299889a954b118c0bb86ad00b2040408d842700b21904245824100520832551c00f020603f402c80df10c91f7e1df84ec804711b401187de9543038c080883100b221c2060c2a3053e044c06049d18c8218f416b8650839b07344e84a9f80b6040416380dd00d9261601e898494b3117c52c4a978d5a1ddc54b4a9d84d21e5c473846b10c92a5e007846b152e219254cc5d905b927ee28d89fa952314c427d43038a3213fc406855b06060c82499c2e909fe19943308a9112650e6e1cd866e95230c6c1cd825695030ba44994a238a1e2a0221bc5410a860df421b8622941b003c02d805500b21a7400b8871143a1c82440c74103da288a147c267051d21b608d8102841719a418d86650cc2196410584e90f6a276c1e888890caa0064007846b0c69082e330865913621994140828302da05dc0bd81731522147428c867104161d0c4368a0c841719943308099015a1954007863506960164500837303e2220410582030cba122c1188a0d12dd2a464ed85410b06106c54e41f583ea0b2a3f1c50b0fc512be1b48371095d28de2378a369043050c1fa8117119a2082541c14305b20f4440d88df04260f344ab83f9119a045c0438821859e18541f1461181da050c29a84ff0d661abc294854f0b0a0eec07189fd07b20fd420883d70c22162428f89250aba1aac171882094a7294c1454a4f8a5e24dc06f8a909493142c2608450945300a4148484584ce154c187852f0fe61ea449b88450052293a4a6c52b129927fe08a844e8557099c15982aa901305dc0eb4109821220220c2c6ab0a1a27fc0c2852293ff143435986b702860c9c3a78a9905c6261c05d883b0a5e0f641dc850d07622a0c1ab4393872628a425c48e985ce23a20c2c2d90a5e09a433a84fb0fe6061452480df090e0b4418889fe953b02742764a9b951e1b2254cc0d7064e0c8c03f8986952f064402c8839112a280454ac49906e511ae13b846a909f09cc42741bb838206ea0c3c18703c52a4e2f9851d12e52a4618881f783ee0b424cec17b1339266e0b6899a951f040404580fc8487090c12580110016004c3174a8d92aa1082545c0291335272e03c871b13952a263a386de94db0f945364a878c9e1ad435d4a858b16168c39f4a81861e0aaa532c2cd01ba0b2c0f68079143a280c1208a8087530b041564201840203840804251875209445324a83898215c2540c0290e99235e08488d68eeb0f0c3ba4a71947229c414841eb891e151a03bc1eb00ed29fe51a832694fb26c435c4a7b9226108a53cc185052127a629889e89063040407e805b00aa20c24f6c2d914f1275e18d89ed13ad29e616a86d094ef0044005863490df05dc4374a75853e0a840d981b10fd129ce23a862294e3063c15f45ef826a17ba537c6bb001e25ac3d74a6d87721dac1e343038f7a206c1be83bd060529ae13387da911b14c44464a698b3a17ec1d34a6791da168e16b85a2886f11d420184368b47284450480ab0b45299625384de947f1dbc502ca050d7928862058a2092fb24fc1a78387040d04e611a8138917f00a400b47b784de210c50e8372890b144c0e082b082d312140b4841482230314271410d822204343db82a08ef71dec45f436d84fe0db24a8c50912a123ee2bc88f481b7084c06d460191f61802232c46512f90e861c983a085c314641704125871a0492489c347122515560058a3e89c313842aa495188b22542011c4f300451fde02887f68f53143c3d4444f80a2113a416c05110591276286849c8e47143c3914a03894a280a49fc389127d298e52987628f5b1eb432d4a6184c20a0a063c02d018e01e209cc139064d253e09a894e94ab24a4150493392660c8c3a38a55131922f645e80d694bf14cc31e887109f511f623e8414827f04b409f4a5d83321fca52dc9dd00b625aa476c12d11d9296602081d492d725ac52bc53106e52956083836c94a71dbc5224a518a32156a527c161002d292e1a18347086d22fe33981950c6d065e0cb88be8fbf144c3ef4a45948a29260c78185032a18ba522c68f03320624318413f827e167a3d8c18d0f6111ae06f846b014d1eb63d6865894871b9415a86a4872308cc1c84a3f833a1fb251bc4a109bd28b6020846703ad27ee246853e93930de41fc4391872223c44fd84e9139127fe24281f693f724a447842e18a3e148417085e10bf127d611384ca8947128c2a849f3856a28e24f6c42b0cb120ae29980e310e20b32300c58f114a180441549eb842e10e24efc07d01ad275644483af09d9266e35a82510e9916ee03f801d12c90e6e294839b0cb1165629083db0ab91636299853110910db6010844f01360c84191882d0106) (q (ReplayFast.packedGroup 6 0x17ca027c15b0d9e1c74380864f016e1bcc02782fb0d4605dc0e385790e6a258435d8689049e003c152848b041e295a152c15b0d9e013c17d86a308c6257a0e3c0b70de6071c41180b70de60be4327832d048a0bec0ad82bc838f193c05b86f3065a091417d83330656052c3a081c7054909160f9814b0e821a7412241f3867a0bf41a041c78a62289c25f81f304de09d40e342a5865a0bec05b86f302b60af4445837309460bec351804f082e056c36782a5150d0cb61f4868885f702dc17d832d0d110bee17d83e98cda056c1f486ce865b0cb435d43e992ea229c39a43a18a1a1c5c1f442fb816e1aec17d8689065b1bcc12a864f153a083c4408237894e126425640fb93d225a44ed404f8e5e03ec02741878372061a07dc0b70de603ec196873481f702dc379815b0d9e193c16d86890d76003c07d805500b2016c34e87af144a24da07dc64f0de61284127820f001e08340ce80fb0f5d083e3a0888103da03e410440db9202097402889f901aa0a8c05980ab1305013e397804f09421aea027c0b70de6036c344872f065a1cd40ad86cf08e20f241e780510e3a1c0402785770e6e1ef4311847308ea274c044c3d913fa2122027c0b70de61cbc06d8689065a1cd4336847107920f3c0ad86cf13d2014438e87010c9e0e8439b85190f7a120c17186bb0c46093c3ab847508ee0cec095874113a6083c1ec83df07da0d5c38789bf093e16642e9858b009e00f44c28089017608dc1dc81cb0a2a0af224fc05113a9120e28c83c9079e056c36780510e3a1c04539855a87431a2405b86f305fe02dc379864f07421aea238c0b70de6193c40d85430a8e1cdc558848b0aee1c2423843a18aee093c238432d893e201a06dc72f05f6036c0ad86cf12ea19b217dc0b70de6056c36785790aee1cd4423873681b7152439a40b7816e0c6c0ad86cf1552199a05bc15b0d9e0bec336874f016e1cbc06d889f0e69036e17d815b0d9e19b43a780b70e5e1c0438e85bb0d12036c371864f08261634245899713361aea17dc0db02b61b3c38e87010cda077405886890e6e1b8c18d852f0c9e1aec2358a7f001e129c54587ae83bb0a0c12f82870286034c06c8323064e044c03f801d0ff9036e06d815b0d9e014438e87011501036e39b899902b61b3c4a082fb0d1227c40ee871d02b61b3c39a8689027a0f4436d83cd01b50bee0ad86cf04ba19b446f8281046205b435d832d14020bea196c6bb0c9e016402a805b14de1c6c41542fb841a129c54a402586d2280407180251475056e35d815b155609a4538429386fa0fe2100c26d014d056e0ad85790e6a15dc39b820105260cd4196872904d20bec41f83d10d12040c50e838906e50bee0ad85790e6a0a4c19a872905f60f4434487f310222a7a17dc293057215bc55586e30526140c336872902b615e439a85770e6e146415c86a30e3a1c0417d82ef035628ac2ad829d053e0f6c23a8215017a098c46a81d50e86033c4e442fb8cda1ca40ad85790e6a15dc39b881b063609e438e82fb026e05040978a990b3d0bee55586e30526140c336872902b615e439a85770e6e146415c86a30e020fe41fa837907b60f7c35d82fb091a2abc1d0803b010e243c2ad447b8a3a0f2429f42fb88561cba110c4b70c5a0f6c1ef83a10be20f3c1fc81410b1d0806149836b02b60cb41348a2509a60b2a0adc2930cda1ca455586e30a0623d439a815b0442175c344813707a2255c1fc83d9073a09a4512820105f61cdc28c86bb03e20b2c17183290ec2136a17dc87f05fe120c2b642018e5219b4344895705f6080439b42fb8e521a241e8866d026e0fe41ce85530d760bec23d45d784422aac371850311ea1cd41348a250bae0dcc3bc8a1d0e6e0b8c40683d913f9175e2eb8221144a09a40ad8aab0dc60a4c281866d11ea1cd415c86a30c9e289c3a0833f05c62ac417f87370ab612c426b84db08a60e74387882780820d7a2ebc221144a09a41498329143a0b2c1b984d383e21aea238c33f0e82131426b84db08e215b2110c64f0bae134c110447187b211c2269c6fb0a5e05240a5850d139511c61ce84d3104e0fda110c36b02b611c41c0822088e30a4c15c834908e10bee19482fa8baf0dac0ad866d0e5223d439a8689026e0f444ab83f9073a080435d824f08f60bee26d82fb099511ee127833f09b6132c039c06b00e60532100c3d90a5e0bfc286856a82b7056c25386ba82b723d439a848b0e520c6c13c871d0e02056c239847f08f608041e783c90afe175c257873705ba1ef2257c26910fd0806245820088f7122c1e882018a7e20fc558847b0e6d056e1b988f50e6a1ca40ad83d10d1209a41488201085a12ba100c29104022a923bcc26901c61de20adc48b11ea1cd441f873704d221fc0ad86ba914f229c35d4ab38422169a558c51915610bf617e86dc95630bfc39b4aaf8e0215e42bb87350e6e27ec4524aad8a1a15a2122c24506750a4e3b782929557233c555485d90ba0ee2555c7290de619b45548735154e1a243f9846b153d2aa630e86ba85272a7c1494aa79506263a54fca9f0d752a961488a9f833206243d74a9d801e295e48588110f5d28962998a56854b072c39a82a50a2e193c2a082db0d761a242998531153e0dca152c6a30e5e09e415287350e3a1c04327848b0d7625843448a9d0cce093c00785330a62) (ReplayFast.packedGroup 6 0x13a225c43108f9112621887ea82c710c40b14447888e013a1cac395009d088e2188222888b152c02742298452013a221c753009d11064c9804e887f1f6402741298252013a21ac835009d06fe0df804e885b10c42b74415900a013a207c445009d1026261804e87d3132402743b3898e013a1abc4bb009d07060e0804e862f110402742df8a16013a167c511009d0b1e236804e852f144c027422f886218220e2c4310389072621881c883f7114402741f78896013a0d1c44d009d065e260804e830710fc02740fb8886013a06dc4310829033e207804e80e31024027406f8862132a033c43106ad012e234804e80630bfc2978aac805f095423784de805b0cfc19e8247057900ae0838322802707ec148401183a201fc0e9400b8026002c0088071006200b4015825d0c7a00bc319850d07720f9416f402f80e200ac12e863d04ca098c2748503002629dc00580110c9600bc515855d05e20a5c251860d0096006c3f98645059e065c36c404b81aa00dc322402f8c8a00c41ec802d07721444027801300e200ac12e863d04b629dc0cb8290805700ac1f4806f006200b40c1854f09de1122015c0db0096004c53b8645019e18f44df800b0022192c32880670502068c015802f0062004c005802d00220fd440d83d90c6614341dc402f80e2140c4f486430c8e0f3c1e4853701f6193431187d908ee11d402784ed08b6169421c81b10b0d00ae4f4802f0056190c32380130016004423d85410a8e146c1e7862f0be628244ce86390c9a092c51741a393d2190c323801300160044245847b0a82151c28d83cf0c5e17cc25081f680cf002c00880130c9618f453b865112ea18dc038850313a218bc0d1848b08f6093c11784a70c3e27f41ec83f5082214ec033422f801607c424d897c8347004c00580110c9601c4281822f079e0f2429d81a300cf019c3228071006200bc321864713fa0f641d983e50dda0fdc3298a1d074620344e98a2b09f20bc4258877308a212cc027422f87ea0f644fe81a3849e1f4410281f10c3d036e025801314ee191403880cf0c7a26fc005801102da1d1414080b10c6e08bc18d80110026002c31e816d00e229dc31786450c96190c32381a3127e064c31c83170082036c0e9897f06bd068e038801314ee18f40b6874500160044058863702020b1c21681a2858f01c40098a770c7a05b43a2800b002202c431b8101140218bc32281a31092064c0f88639041208c451641a382da0044009800b0c5e191432681a3069e11843c187770846193c44283fb0a220b1c16284fa845f01bc0338013001600440a789d10a52153c117862e819f033c16fc2df0fe50dfe279829085bf004c53b864500de00c4017802d02da0b3c16f83b907d6065c32784c1103211443c8864c832f0b3c0b68071002205fc3c1819685bf0b3c0b68071002214440278a4502ff010442c40cf8c8a012c0388503002629dc00580110c8e033c432817f053e0a841928211017a02fc3f982cf05be01044648aa306b50b7e0088a44859f00442338461032f065c326417f80e20a5401880130016004417486330a5e143453640cf86d21914038801314ee002c008864b069e251431c8317008224041af835b0746059c02fc041145a1f2455981d28097004c53b800b0022192c0338031005a04ac09b86370096033c0bf863d039a0b3c08180fd00be24fc1e188330fb50b3e0098a770016004432581430c8201c41cc83170c721914018802d0fe605b43e481d30c9e12a42888891077107361c4810282ff01c40098a770096032c3a2816d019e002c008864b026e18dc0a080310c86191c016864502fe0ee4288850d009e194c22d81cd05c60bbc4a985990c710736038882d06be0d6c1f8843482ff01c4281801314ee012c065874502da033c00580110c9604dc31b81430c8204bc0a0812b005e00ac0bf882d039a18e416781e5048e18ea167c0710c86191c237864d127629d4236864e839b01c4321864702ea225a0bfc07100261904005801105c60a6c0bf821305de18cc31781cd0c720c5c0ea41cd848e15dc19f417f897e1e7a025c00b0022004c3258a77026e18dc0a1812f028204ac038850300de00c43218647005a0a8415182e3042e0b3c2ce80650bba17042e58645095218f4256863909a6034401b87450e8e05b40a981cd097e194c2cc83b907b21ee41f583bb01fe012c16f817f13a612cc3b9839f079e123c1bf45998026002c00884f309de0b2c50e862f03e2225430f44bf8c8e12fa269c013001600443258a7700e2140c15082a305c6085c254863d026e18dc0a1812f028204ac0188647005a035405980ab0c1a06c4327851107721e7c25fc5530bc912b603886430c8e010406d44a980160044009864b026e18dc0a18641025601c4018802f005a0e6431c81af0c9e14441dc879f098215dc52484f51559128e0a089de890702cc49d44718aee15aa199c0bf025e034a0fbc99d0c9901c631f8031005e00b413787230ca60ccc15882e309fe01c442e865080e300b40178723002609bc038806f006214a41dc87b907d60dc430e81f687d3129431d43338a2a18fa196c2d50b750bf62bc854c808b01144ca42fb8a5e15a42b582fb102a0b2c16482770ee90bee00a82750eea0b32152c86d0201013e0278728838f064411e415b8e8a12a446e40b7933a))) (q (ReplayFast.packedGroup 6 0x10fc0b684430d9601c427d82970d11020e35b8063094210fc0ce858d0d45018e0828629038e1a7c28086fd0e16019c1bb82950a2a19a40208063034a06a40c086cb010626fc06b80d90176026c1dc87bf07b20424406872d0aee158c16082a88107060436581c70d3e018c0d686690c521c5437e808314ce1bba041c6fd0e2a18a40e3869f020a1c2c334804100c606b40c086cb02661a1422e8501063615dc3968519021616f4041880907421c9a0a3c8451161018e38581c70d3e0ddc334804108ba074c0b680630fde1b2a031c1c70d3e18a438583770cd2010422e81d314b20a5438a86fd02ee05d40b7872700c61f3c06c81070f7e27a416d835d0d09018e0b7817504fe02c40558a090b7e174c1d3808307c2018c119814687c3020c2e988ed04750e9e06b87bf00c60184084832304750dde38581c70d3e117428086df035e0604365882d04ba0a8c0898669008205fc52c80bd02ea05bc109861904d7021c1af418183021c9c35b819b05220d341354181838e1a7c3c1816d02ee1942082c105038e1a7c38580410cd104161f086b7020a1b2c0e3869f030206bc53586de820b0f840e3869f08ba06040d681a9035e18a436f81c70d3e1c5437e866902661a14082835d87421a72082c70b06be19a437e89e9020a018404289bf08ad041631489e9073a1b7c1a684cb0a2a1adc25087150dfa0d740598965101604142fd8241074e137c1bc84290f7a2184396435d81b203540838a1282670b6c058872b0266036406a81070b1506060e3869f07c2117431487150dfa1c2c334804114b2074c0b6818109e613bc28685150e5a1b7c1a6835f0522021c36586a3105a097434288dd05b61b6c4844181838e1a7c385866900820f8422e850103a605b452c82310d6e12841ae8459038e1a7c385866900820f8422e862903a605b452c84170dfa13ac2738405069a0d7c043818106ee1b2c141862505b61bbc1d0868486ef09ac14841818136008440585c10bf606041d3827f06f20ddc2a2435d838e1a7c1f0845d06ba0d4421883b907b21c2c334850114b208c424084b108721d7c1fd84e70dbe0d3426588610c81120638581c70d3e19a402086b70942136c1ce835e8863071c34f870b0cd201041f0845d0a02074c0b68a5904621adc250843108b3116421c44318e16071c34f866900820f8422e85010176074c0b68a5904621adc25083fb09d60a8c1a686df06be132c062839d10c213ec32584db090210c4037822b10a519062ac872c86bb140438581c70d3e19a402086b707c2128421e8a5906ba12c4118887688b312c426d81e904190f8639383fd038e1a7c22c83e10d9605dc21143e1838e1404385869f0e4e116431487150cd2010435a88cf0d3a1bbc32089030e5a146428287bd091e0f841768a6906bd1ad638581c70d3e010436f81670f911a7637786b70c520b5c16c86cb0d0a099c473869c8c83071c31486b70a1e211434288b105b20c8c1718a5d0a5e058c425877d0146192a2ebc17712c10e8635b85d70b1a040c351819d0741131e193812b121508fe11f82028743052426984c7143d07a604681e8870b27341d041e9870a0eaa0e3c6410dde1adc0e381e90d95071e32086ef038e1b2435a82f9056e1b3c0a686d9823a046c3c546cf8c821bbc35b82b7048e0be419d81c70d0a022c33480b10d9e15dc39646cf8c52071c34282db0d6e190437782470f7a122c4ae820c8d6b1b7c31481c70d6a1a12364c629038e1a1416d86410dde1adc12386c9067219a415b80b115111b260e386850c821bbc17c86bb8dbe18a435ac2db0ff619a20e3c6410dde1ad435b800f09a617c406f80f9038e192a35ac6b7001e08de408890b0c95083e35b820f046e17c2351c6b7001e18e432580df09772a3c25d80fc8c831904334402b84ba01444c6828300560a82344c98d0dbd190618d86b70c821a240c8869c8d130c6c32086b704962254344869d8d6e003c235864a8d131adc02c8839040611fc50083728ca31fcc36546418c5222c434282d90c821b2c058871501a6072c19383230426044c51a873e85f715dc519865105f519b615c828c843b08740e1466784de288a329c25b034a288a328c4d30981193e4da88488c9b103400b4451809601c4228464785be065c2b4464580e213ea321c685095201543d5426b84d609b43254567832e159a320ca4d0d6d18fe16381f68c7b09ac53c463b844a005a19ec4a90599096619e834104b20c0231cc2750f650db614b89e4805700ac1b6461f867a087408e809100f103ae00a81ef001e03aa306c2cf09f5091616d85408017002c12241f3801607ca1d0c00b0741083e005820e8c13002c55045f1801622022ebc00b1419166600588be8adf002c532454b801620c2289c00b0fd901b6005806c8a23002c3bf450b80161d2a269c00b0e81132e005892a8993002c43944c780161c7a261c00b10e108fe005823e8603002c180421f8016087a260c00b0df509060058240897f002c36e44bb80161b22256c00b0d6912a6005869c80f3002c03c44a386a62342242c6d50e7a19e223ec3df02160fd2236c0b111c90f064d889e90f6a150c2a38281090614740b98a18813f027c1e040178016005a218c43113e905a62188168809f2a6c02740238046013a234c94d009d11463f1804e837706ec027444d890a) (q (ReplayFast.packedGroup 6 0x26841be84ac812f130404b86068c870d5c52d4397872e0e3223cc51f08f119064ee867a8c731dbc3bd87628c67095419c46298cbe0ae432b4085810a0fd22e7c475096d0d961b285ce8a9b14a4031854c810b02141f9462385d200aa30cc7950c31186e11a89268c331dbc462863686db0adc0e0836c8c230b6c2f8c6bf00da1a322d5c17501661d12251c0bf05ee0abc2f584a28187026c06185b10b5602e211fc92914aa0a7c05e81a70b0101b6007806d06d60dc44b5863303e201642cc823e80db1e4c2f8811b09a603e407181ed00da220a305c1791141124e3b788c50f2a18ca1d0c3a10925181e16d85fb8a82139c20f4097891e123416d83cd0db6025a285c51506021f4c28545f981be0e222f9ca4d0d7d17964a0896d05ee08cc17283208a8b0a7415182e70a89175e25482ca845710bc26b822b102d175617185c180f6082a15ac18f056a0704163824b03c512ee27f880c892b0f5c1d0860a891301ac1d5437d80a2267420d826109da0274141415f86fa057a1abc53301c612ea0afc475078100560388357144212542988489088a00540af85988acf0b7c2b3438994760e2408045bf83f60dcc0708a3a8b7b160c17b414f829e2a4a04bc14f012d0f860a783e08057053c0154221829e08822ddc14f15090cb60a7832c82b7053c0ad45a1829e259a0eec14f03b910de0a784368b3f053c45a459d829e1d0a2c8c14f14f5082e0a7820a8b1f053c4ad413f829e04fa2c5c14f11d90b860a782e08b13053c39f457f829e284a2b1c14f12250bce0a782f28a8b053c4c04465829e1192284c14f141513360a789da898f053c4d744c1829e2582256c14f12e512060a7898288d7053c4b7445f829e261a22cc14f0bc9115e0a788f08863053c45c4429829e23721e2c14f0ee50f060a786228743053c2bf439b829e16221c7c14f0c0d0e360a785f886ef053c2c74369829e167a032c14f00c90d960a7859c86bb053c44b42fb829e17ca17bc14f0b150abe0a787e88553053c17b41a1829e164200ac00d002a068214cc4eb053210ea152c3c509f508de0d288e2809f013c038864e841f13fc2ac414f829e1c1a105c50914e906160e5818482ff117c0bf41fb86d22122086c5070219071e17f82fa83470acc529411f823e1b62031c57900c500c6260857709a6131401840638ae6018a0a7c1a30d36053c0e384610e32110435941c7871e0e341ac41a3871e0e340c08664830714f4140418188ce23f20a7c38f071a1c1c22d8358828f23344d483cf12e104ce0a188cd05ae04cc2a3854307f20f0428e83790c4504ce0a182d7119a0c9c3a78213079e0f242c483650c2a175411c806102170f8c41d410582861d3c4b683270a86084c28e882081070e7c1e783f880c7020c03186f50ee2020c03185290de902de4f4805108da02c409b828301b20a1c3a384e904be00743df809191ae271a041c0490106050c4668091016e1a3438282d50162077205bc0910092020c0a188cd00c609e405b81050c3a1e62082c0910092020c0a188cd0c061d3c19389e904260ba4082867d08da02c406c807f14250416024808300c6050c4668091016e16ec44940b78d161c0c2d785ba8123018c05b86bd08d6003c00b805914020d2c1b981f100b2242c08080dd029e024424c820881e30d2c4db40b786f61874024861101070e6c031c063010602dc338865905ae014410589330cd61974209800f08d6122c00b858d098e067425682310e9902de024805101060b5c3a782e300c614d405b87051322096c357800f08d6210450e801706960dca05bc0490106050c02888cd05ae27a4193874f0426077405980b70a32206c17482ed0826259c1e483cf150a188c03f847701ae1efc061825f0b62168427640b7816e01240418143119a0b5c193874f0426018c35f8a8500f6003c2358793002e053c02c82a4816f012404182d70e9e0b8c03189410dce09bc35f800f08d6210c50e80170696220a041c08300c5025e05b86228107277454b869480c714d42d7857b0092018c33d868d0cfa012432a868111be180c118874f05d627a44b386750d0e2a1403d896d0ce60d241d58a3680c725d44dc867080931c2c0e3869f0cd2010402480970d96020c30d872700c61fcc0b681d3034a0b3c211835b07f60d440fd84cd0345025e31481c70106025c35b80490a6a15ec12787270d3e1c5437e85d70d0a003c1078236812f01242bb86ef0e16071c041861b0c521c9c34f8669012e0b0402086cb02ee0b5c412828103a6194c36f4049838e020c30d86290e4e018c34f87150dfa1c2c02486ef0cd2010404b86cb058205dc16b898d0b4620240e986df0466069414b83e1055d025e31486ef0e16071c041861b0cd21a7c02080630d6e1bf43c687970bbe0afc0b6828903320a5c34e81d30c96069406282b105c60c0c19181470e59012608286850d6e093c385862901061c9c03181c70d3e19a40208049067e04ac07886cb14ba09a43cb864b069e129c1c0813309b5012635b8083127e093c0e382f90952042c49182bd14ba01241a78381012d04ce26f8197062e060c41b88ae81e305dc078410b86560be43c686bb0d95041635b80ed020a1d5c32186b6820b1adc127820e8107020c35b8063094210fc0ce863881071adc031862908861b2c041868505b6163435b80630942) (ReplayFast.packedGroup 6 0x56e4fd853f091e0e32068c25d090600f4068815a82d7146441f83cf0ac613b4210816b0bed0e2604b86ab04ba140c24184610d5e02f41c480cb074e160c2c382af04e2181c0d686bf14560f6c2b184c6874f025c355825d0a0605cc2008281084206b424685390a7a1afc43d83f48713025c35580bd04ba120c28186af05061d1406c81ad02e626741f886bf055e09c4515435d8d72025c355825d09061184357868f0f8601043fc89b302fe24040d38581090217a41aa89f6806309a4018866d0d1d00c60248269002607dc35e80970d56196435c84610d5e01040128675026e0f443eb80af01ae0fe41d1829106ba22ea012c0970d561964020890108c200c43f986bf02da0094177817f06b627642d343878b920bda0fbc8f503ee018c354422593321afa0fbc269002614a42a780a5870e07da027c40d04ea13ea009c349069a212402780a507120b3c04b86ab0d7e1af427985030092004c245883f07a20892009c0970d56196435f85030092004c09b82258cea27f41ec8a311439004e04b86ab0d7e14641dd85030106004c33a89fd07b22034515855907ee0bc425983a311ed004e35f851910020b6c11286a90c5e004c3d84389814a13bc3cd4165857e1d8a052c34d0986163427d840d0c75013e296834d012e0f9428683c714da019c02780a50c5e0594228434f8b0a15420fbca29069d06b629a827905b606b433a41578d62025c355825d05020124357815705be07dc0d2882d05c6191c27a84f70a2e218430386b883ef065c35886af08a21ae43e18607058e145c0fb83b10acd055e35880970d560974140804901da1abc22d850d02ae0e240d786590d1e025c29a818500621ab21c4c45b04ba140c1408021048a1fdc2d485830196020c138814f0a82100c23a843882af05b404b86ab0a0605cc0a9815702de1ae441684390d1e11bc17184b11442185c2b441ad835a1aa2138c51b0a3a0bea00dc01b0042074a122c265148d06ee0b381d2835b00c4324418d82da05820c3c50308ba1d9a0b4c42908ad058623388d28247187c19d4097812e048c46786a88247048c17c8096824710540918515009206ec04b4123824605a435f868f02c2061c35c87c30d6212342478519012e014418d82950d5e0124303853d08fa19640208a2d03ae074c10888a505e620320c3c68f04de061c20b81610d5e1ac428a8659008206340d483c107760e220d4c37906bd063628a851900a211dc23a84390ab615640d281a9035a045c15880bb00921f3c4c280b3015616f20c3c0710b1a18320b0c4670d61048e0b481230d7e146413c8161048a19d20b0c18d0d7209bc50e81870d1e11740b0418d812e118c22a818c824705a435f87bd05b619d41378a1d04e214541378a1d012e048c34788b70d720e262c68314830f09bc04b831b0eee0adc23781230a220d340c384ef144e16fc317427182d21afc28c80970a7e09e402886af06da1a3c0b086b90f860e2446c89210842156427583ff077a0a14138838c82c3012c00a816087131a3c35786b90f862364210891909d60ffc25b82850c5a09c61b78658844309c441441bb824619644ba8674831b0db43474169812e266435e80310cea01244ba8658812f025c32c416183f627ba04bc18d0d72058404b82210d79025e356816102d2025c14a86af0376240c2d185ff086201240a188df135208cc0ca85bb079e0e944d541bb8d5e0c8c19085a304660f820c6c161012e118c0b4886e812f0a5435681610cb2063435c86b108961af432480970d7e14bc187850f0d5e01444f487870c4e26c4230868f074e0f54391838908d206ec0cb83b688d30ff421c89a7042e0c821eac1a510c607021d3c32d0971025e357805113d21e1c313860f0ba626c423080970a321ef440d85a1091e0f541de83bf0ab228ac40684b70b1610c41fe8327137e01fc276825f074d112e2a68160882b153435e43898ba6196413786ad0b160c9c191823905c601fc41b82b0865b086c10a8320831b163402486ad02c2063432c82210d7a104c324881b0d5e0cb433a8519082e09bc02883c902be15641ec851513fa0c52154c9e9103a097c4c4418d8d7e063420687a8831b05840c6822180c615220c6c34d002e012435686bd0cb22a9c088867482d3153432441618d520634358865902c21af435681690d5208841768041052a1fcc0b68a2d046a0c7c21887d501ae16cc50a428f8d5219d43f98937123908862f78675033f00943f9416982d21afa0cac213008208d408482a882d3196435686a9108a19d409a850f0d62058435e826713e61a3c23380410bde035c17180bb0bbe0ac40b688a882c314a428a86a904ce13ec358816902c20a3c4a185de82c31aa4133819502c20a420cac44b0a9d05a61338168831b27cc34741698c8a1ae4230876c82c70c3c0b140cf826a24ba014c4b5035a0bac28284e10abd0096012818d033e17e431740258d620094134816d0d5e1ae423080490cb205a435f84ff0f060b3c06789ef070e01d401486bd084e0e2428c880d0ab6123411080df12322912067c0cf152105a61348a39108a14bc286841109f605a40b084af05a20afc06f8195002d104629782df08d21054527859885c3104417043af81420eba329c26f03b5194624783c48927124c35f464f88de1b32325c34d002d181e2308541091a))))) (q (q (q (ReplayFast.packedGroup 6 0x83400943d58932004a0c4c189002506760ce80128497092c009424d849a004a1dbc79d00250ec617185c10951063e0c78012812b069404a405580aa004a1d3c2ff067507b60f680128433086410d882c8723045c4ff438d82ee1e0a101c203002506460c8801283cf14d430881e687170d0c1a3843a871300ec41d890e86bb1a2c23d83cf1221090621580128353090400941878f4a0fda065c7f30d85006e0d7845d0ebe06a42818a4b087a204c0c3873b080a11740d780cd042602fc06583530bd217b42c08377006a006c48240cb842602fc0d7845d04d6032c1b2831f0fa909ae020826a85e317a42f6858106ee006c45140cd94b2235449e40cb819a032c00d890f04260aba0d4c35d00920bc40d4865b035e117450380bb030e139c20285030cb619bc33083890e8e2004122c01b048a16a21c4c66f0cb60b6c009865509c6003c1a686348353072c14a81a9057e254448f866a8353012447d866f0a0611740c384eb035e100c20289510cd6198433181a907920f3c1c785b1071203020d4c50309d619ac330895503520e2604c8013069a1e5c31a41a9818216c43028581007206a4248435d92a219aa178c95105e107c60f88012869f051432f433386020cea192c52f059a039c264807900a6155212bc4a70025048e09182ac8333066400941458026051430e866e828b0c6c29a814505b2095c1998012828b14640248661100225dc2a187bd0caa004c0a2834f064a0c8a1a7c4ff063e0fbc2ae4145879e13fc1908327028a0fbc2c7847513a50cce32a865b001e29741348643002d0c9617182e90cba1edc137800f06ae296c1a586348607146428282eb06050bf643e807885e3227c335428f949a004a141c765002509462508012849f14043f04247894a004a112c46f09e107de16b86228253065c094856704860f6446084dc8337066c009418b8316004a0c9c1930025023e1d5809500d6023c3d181c883eb14041c541c79086004a0d6ca2b010a0da20d5c50705e210a4240897a833f14bc3e2418d849e004a0c2c2410f0105a6026859b07190566128801282af021451586008273072c31c4131848e004a067c0cf07f103461ed894a819f0ef41fb4097826205141b44025843627aa009c157019e1ab404b86ab0a061af432c816904ba0124012841700260b8c17f84a9105a0a8435f807b017a02fc28c880d0ab60f6c10c83770bee13b423c843302b2101a009c013004b1af402481690d62196401286b901a206b435f40138d62004c1a68531027224dc317853104ea07d20b4c0490d62025c35580cf0d5a1aa41cc868f0cb20104233890113b21aa40b48139019e03b40128a9906d105a606786ad07321a3c32c86b1012e1aac0d5816702c104e633a81390d7a055e29480cf05fa1ab209cc025019e1ab416d86a902720e6434741398d5e025c35580250d620b6c35482690cb2012402087d7120221e405480af07460a44240818c821b09fc0558a8d08420f3c2b14031825e0bc4086402582721aa435880250d7a033c356815706e200c20abc0cf0d5a15e41a7402580921ac409c86a9019e1ab4357826912ee055c40085430a8219d41e7866d00621a3c23980250781055e06786ad0a321afc28681c6829f118c28181af12a222ac40983530bd208fc2c08929043605c41518011094504e609c86bf012e1aac12e80cf0d5a053c35e85770cb20a0c05881570ce9053e112813982721af4358814f0a4a07da0a7c6b102721af40fb83710b0904e604b86ab04ba033c35685030d5e04e435c8747050200842c68349069a130c35880130cb202c405586751476289c06e80df00f218bc03d81510afa04fe2c081688273025c355825d0a061abc08cc5190f7a1234247828110360df420d87df05f5033e06786bd012e1aac18d814f05d21afc08c8523066628e208cc0970d56033c35e81190d5e29f409c813f00920f3c1e4846a827f025c35580cf0d7a04e4193811914fa053c17286b90d5e150c2a3851d091e0e3c09f86588273033c35e80970d56053c17486bf027208d434781850cb104e604b86ab019e1af408c8a7d029e0ba435f82e505ce04e435c8589072620944a886a904d210443f9414f812e1aac06781390d5e067c3548523005504e604b86ab019e1af408c86b90d5e19d43588139131e012209cc2e705ca012416c83d10fba278416c81390b11046602480cf0d7a025c35586af0d62004c23985310cb22a9c0a1808302321d3c0a782e305d20a3c35f85a3030a1a3a08cc675019e0c6c3248523051e0b8c0cf407784ba1fdc416811306d20bdc2e68581133a01da067c8f50092018c35480970d5615cc35f82e9033e19d409e85030d5e1964192892d021a04640678588823304f419283230f76021c4d680d8821b02fc08683df0231033e17480cf07210cce04b86ad0cb2061415f41398272151c4d883cd0ca1085e2308503114a0bbc1ed855b05f6086425a85eb10260a7c1aa82630b0600dc1ad416b825e0f72068c6af012e1aac20b835d0396085c12e85030906118428c860702d627ec29f847d091e21ec04283f307ea28ac40689d306ee0da4068862d0b020e242e781b10fed05ae1e4853d02d5085e12e8503000a02ac40980bd06661894069844f130a085c1bb806508b2172c28c81b707fa13b41d6815b079e0fbc1e284b313a5) (ReplayFast.packedGroup 6 0x1dc33b80e7059e01c444f85af0502096c2c684fa820b118433f40fb822a1a2a073c16d0cf601dc33b80c90d0e039c33e8655022a1a2c279804881cf15342d740c984a210fa03bc40100ee138c06486790caa111425c863701ce03ec062878e81f7099c3f9816d052e028c15881a502c219fa073c4b90c6e0c3415381a901cd03260e580c909c5039e10082c30992101c34140c9852a0afa03bc28f0ce501ce20481ed037d01960b7825f0501010e1d18161145a08441b2402585b6123c24685390a7a19f4028847d0032098405589b3050a106c20e84ed075a02840ad838f01a603542c985e9035a05041f8804312220d641aa84b5004a156a00cc05108fa00642ca83db01a2086c0d6808500ca1604179862b00ee06c425b401985f62224028847d071e21ec0d6400d85b60f5412b86830a6610cc00c800d008b132426182cc80330b6c32a82510d0e0064278848307aa095c34183bb091619cc0828048801b0124073807307aa0b6c12b86830caa039c09582510d0e00642788483063612141dd848b0cfa03ec0228121029a01ec08b800c808b0f5416d8257111e1a0a006c0fb0f120f5416d82570d06039c095800d003214cc219818d00a201a40498111008a032419a81c909ba04a4258840f03ce0ee428c876881f70f5416d82570d061954073812b04a21a1c00c84f109060c6c242853308660eec245867d031a046c3b583c3029a01ec0498111066a045c26e80450392103c07d83b8822f014422982c7021a1f041fe820b01a605cc01282ae82230634088401987aa0b6c12b86830a6610cc1dd82510d0e122c32a818d0f8e221c18584c9009201e400c81050ce60adc088c33b099e10aa073c3d505b6095c341853308660eec1288687091619540c6831b0672012407384850f8e0adc264867300320416231810d11b5039e16d818d067e122c32a804907aa095c34184d1067214cc1dd82510d0e09e414a825d057a120c33f8461021a21340b680e705920b3444781ff09860f9c08240e78a6610cc07384c9004e041611e82fc817316541ed8a2b05e5002e005806d0aee02e40cb82df033d033641d83648173063403685770636006c08280cd0171041625881af0396010452c8935120208541b280cf89ba0e0c03d83aa819b140c22e801b031a01b42bb84b1035e0c6c066875505460b8c089821b067e15b422c812b07b20e22066c1af10260e2c27582630876033448081d5042a0bc41a940cd835e13ac21d826310260e2c0e780cc817311740d78503071624640e9801103a200d411d84a312f61742005c295039601b412880b9057a033c2bb818d020a006c22e84b109b60e7443c8827001619fa082c04b0869033e03680b904a20a540e58105019e05b4088819708a2012c10e81c30692122426c41118a06006c22e81af071605fc48c81d3002200d42518544819f01b405c810504a210fc067801a820b19044ba86c2819f140c0d7881308ba0e2c03680b9082e050c06781050d8e01040b08a590faa186c01088ef063a098c10541058a0611740d7838b12ee0414474896d065a057c4ac8392819f0b5c2d185e481730a540e584430336006c2588165033609442bb818d09b607a4106406d809201b40a186f7026e17c2036c111019e02e403686d3009217cc35383cf07f20de408b873308c6258a067c115019e1ce208ac24700e9033e03686d30be61a9c08b873308c6123448a40b98172045c39940b980da1b4c2f986a708c604443828049019e0e6c30a82fb0b5a17ac0c387130082035c04d81150eb602e401087830a4d045608a83e2830f0e6c30a88a30faa034c2cf8187022a0fda088c37b0e71033e024806d0da6033c373837b0e7217cc46784010bbe1bdc0cc8aa7002e044434640cf80da1b4c2f98295019e1ce447a8579057e124a067c04900da1b4c2f986a70792033c0b583f507b2045c39984630e2601041d180d701760d6c1a8805f077205b41bf414f88c6053c0d7860a822f01b412086d280db01b40f3851280db01241bd873912ea1a3408b806d0ded045e024837b0e72045c353870506360c9c279857b04621ccc2378193094a09441a4822b0eba0eaa08bc049022e144e2a68738822f1c144bb85130dee0c9c3a78233046a168c41082f70bfe17941e78117032a230a289c9750be1144610987d501b2235c01e858889e727a43c384cc89e30c6c12e8484899b1334507827089df205c26c43158b1a09dc3c780e90629081e0d483d503e2081a04ec09d0b4913862378a2086af0504214432586ae1382009c325002508961128012830b0614009406d80da004a271c6190025138652d8012856b0ad400944b994ba004a075c0eb002501160228012845308a40094445888a004a221c44300250e561ca8012805b00b400944ab9216004a253c6090025129651b8012894329c4009449b8ade004a11ec23d002512662a5801288ef20e400944698a26004a220c4410025003e007801288af280c00943198632004a225c781002510f652080128867212c00942498492004a215c7f10025105649c801288231c84009432f865e004a203c88500250c2e185801288031e5c009405380a6004a0ffc1ff00250f8624d801280b3016400941ef83de004a103c20700250826104801280b7016c009405780ae004a1eec4ab002508161028012841b)) (q (ReplayFast.packedGroup 6 0x4c03a814306460b8c174811501e30034372800f04de12640b4886901e2061c1654175802604d400680750dfe01240a1832704620454007873102de1ef40b486a1091611dc3ac4135826a02c403a8327129e084c14380d90a22235c0e7801d00fe0682082c07502de0c0c08282ed0b1101d616b82d5001a05d42948075094e125a0bac2d5001a003c16b816910d201640808175030f003c0b4886901e20b14161849a82eb0b54006800f05ae05a443484ab00b2040408d8a01030905a613b8324815b02d4056859c82470acc1338123055501a61b581fa80af015c1b3820c80a701a412180530322083204bc29f0422025a07bc52f0025007e42d80f7003e0f344d88a0f02d1041628c84ff020a150a0b7c3031206168c2c584310645059602087d501ae026c2bf416386f2109a0aec3c10922147431085430b060efc47f415984de03ea044c04900a20b5c0a1832704621d3c541800d02721bfc1a1853506361be40ac80130af6264420982e904b6122c36b8515111a0224229846f06b6010434b408989be0e7404483f682b3014416b8143064e08c43a782e302721bfc0ac846708b6110434b415986860d6c1ac8041073a1a5c2378159093a0c6426c41598962292c0cb413985ae014429a813906860d1c1b180490e9e050c19382130df2118428885611342107c13e899110ae14dc410413980920b5c279412d8ede1d62081c103001903f607e800c823f031415280a680b7016c00640e381c60032088c2b70a1503ee14b844d0751039e02885070d810236320869480ef064411e40458d4a195c02282410d421fcc52282890026146434b8325001a2a9c4ab887907a21a5441f89fb0566123c349869900db0e8c10b405d89520b22022c50d0d4a011434a86570a5e0bfc02e800d12ae0f64238405d895e07b40f882ff0a5e09a450d84d3039a231a022c65706362a9c15f8845001900960b781a70e8a23e43fb401380da19c2006c045031a01dc34680fb01ce19cc046867700ba004c33c836d056e071c3198653023e06f40a6806f0116024c012848b001a1ef2012c20d03b21362009c0e70ce6023433b805d008a063403b868d01f614640098687063619f412e80490caa120c33f84610c0e0034012847b021a1d140b6812c80bb012402284a900f60be433c80770d1a03ec27f805d07221464171855b04320bdc1bb844f09e214d400986870cfa1654284815b0a7a0d741d7847881cf044403b868d01ce19e4009868708c603ec022831b0092138c33b8177104a19542d58025084d044607381cb0caa0af433f804100ee1a34073867900261a1c231804506361fcc0b680490062010c1af40e780261a1c073867702ee1e0c16781cb0222004c34380e70cee05dc02282f908c6063407d89a1001a04b649f820c8223011407382f9002626f42cc81ef02ba1f32073c0e700890236046804481cf0acc2714077808a0bfc29780130d0e01dc33984630a1a01142bb86470ad20ff425880e70a021d9c21c8677046e19e2073c0130d0e01142bb864700ee21d43c14077808a0954286857701ce12f408880770aca0f941c28683074e095c0ac805703be083203bc07700890446286819f0089039e17f8044811b0ae409c40778a5e11c2009c01301cd017602282e305fe2034346401380ba004c024405d808a01442818677119e19e2009c251008a004c339813100ee08140f68131041a11bc02e8283085e02342bb84ee802701dc12880130fe619da083c1ef04ea16342eb824d0409004e03b867f0caa004c0838679022202ac05e87ce820f19540208467020e06940ea8231040a07bc1a68636820f09bc1a6863703de214a009c655008a01dc33f8099022219e417c8013034a041a009c6790082119c022831b0cfa07540e98175141205bc2e98013025a018411d412d825a0bda009c04505f2072c10a82130192004c0fa855b0d1904b63df89f882230104233867d0b562404096816f0222075441687f7042609ac157412d82fe10fa03bc0450cfa064c0ce819b031619cc31b8677013201dc17182ff05f212a4346867900f6203441683df0caa16ac24040778cfe05b40c986730316067431b819b0cee0264233867d0caa058402081a500ee02cc0838679120204464ec8480820f031413b8515056101de0b08a2d04221d143e787d51146041c2bf402980522292022c0450d0e01dc088812982da1e0a088c7f30cee0444024867b05ae19f4022868709e6195208bc37d1341044633b854d0d1504163de85190ab612ec1de815e808b01141208676808b011444f85ae808b19ec0228673020a240c32a4105808a19cc07381110cfa19ec03b81050cf20b8c13782790cf619cc03b867d0caa0b042d184310d1a14bc287866704460b4c42782210eea0714262885e822319f433d80450ce60c8c1908233046a195409685ba802709bc297850f061610cc16681630026028c3e5410588ba14043a3898d035e00ac50382e502de05d41228903055d03a63a381af048901160228679032609442378225085e0d342068017018a0c52022c67b048219dc33e80e705ae07dc015868d05c614bc21980e907ba0f84341834d008903a629784330326192c072c27705960b340f680e901ca01e4208824300ae0832073c89f0d1501de07d81110d0e01dc33b867b01ce0b5c08289a08223) (q (ReplayFast.packedGroup 6 0x1b3402e89750cd5017602f86cd049a07dc378805d06620cdc0a5814900f207b416480e301f2112a02ec6f10512077c0c683730a6207c41ea8087041209f402a805c83ef1bc40fb81858296052403c84a903da0b2407180f9030907de37882530de20cfc10d84bf03de07da101c14b029201e407b843303da0914164827701f21664101425982620adc19c4253840212a210dc0fd0206037c12c41fb80be1534366416f80aa052c081412d84ea07ea052c1ad03a5017e02f873104a623ec378409382de23d202fc66b04a61bc409682b900be21ac350405f8092024c12986f1035a094c378812d05661b84049832b06520ae402f86a0812704b412986f101260cd415986e100920ae4350800b031a017e3868031014a122c020893f13b20d6c106816d00bd029641f83d10435024e12986f1025a0acc370804905721a84005818d0a060cfc095870d0082035c05d8093054a09a4052409381260a9e1c083aa854b136c26f84b1126a274c16783170fc90a6e28c83c907b6055a06ec0dd01f90a66134824504be12fc03c814b067d0a5e07b813503a10a2602d810284b301643ac418984b205240a584bf066504b63b18199031204b2143c14b00f109b609981950559094e200825309721d62129c31b04a609b4250425384a6100413382910332005c06280df014d094e335825305072a9c024425f81ee071412f424581ee0734122425384a61cc213ec0e301be0dcc3ac81f100b2082212fc0dd05990936007866a82af11f40ab423f8d4a1c4405f816d02ee1fcc36840bf808202fc02f835a83771a9423189f9007606ec08dc703053606bc11f85e906aa1fd4388410b84d2097c007824d021627b402c81030202046c07182c50309093613b82751079042e024800f0da2093413786c105ca0ba447486c512ee237c085834d0d99042e4d88a0f071e0f14309810a84d7065c0e8424d8bde0c8c095824c84bf14d4129c09b02eb05d447a424d80b2040a091c133033e048a122c1ed0595076e15b866f09aa11b20dec26f037a076a11ec05500b212a4219886904ee037c19e423b82060ce402a84a884730d0419d814b095108de28a866f056e0be413781110f42094c05d804908da052c19c409b81360454368800f0cdd08d603a886e845713ac4f3415986360b8c17481590d81026e08a871109fe0a3c352870304f20c6c33780490286270404d88c9128e1d3c11985df140a09b4250829502ca0f7c2ae80ef05c1026e337828f0d4a0104024814301ae270404d82eb05da0ba43f9816d145a08d42bf41ff826607fa112c16903a1088e0d6833e838718a400d865c837f070c0df807884430af419d40e781ce156a09dc4ff041e28ac09d889880470adc12a8022843b0d341678a5e801b0154006421b927e040a105c195038d080602a810283ff06540e841fb83de021c07182d083ef037416441f581ee065400941e981be21920f3c1ef10c9077e07180fc829b065422440ff833a0742076c0ed0299003607f800c8203040400641498292003202ac0550019016602c800c8297052c00640dd81ba003207cc0f900190386070800c81bf037c00641dd8aa615ea0ecc55307d501be2a9806e802715c400941d38ad6004a0e8c5690025073e1d98012839b0c4400941c58626004a0e1c309002506fe1838012836b0f9400941b187d2004a0d6c2ff0025067e1828012833b13140094197832e004a0cac30f0025061e2bb801282eb15cc009416f8aea004a0b4c2df0025057e2968012827314ac00941358a1a004a099c50f0025047e23e81ac823313fc08c405f88ce017a083c273023d012e177892c802b012c00a41058316041a078c2f90ca503ae2728298811314cc4c5408784ea03aa030c24b094900fe28a884e804f00fc30d400f80c203b408a8027001e01d4024814302d20c8c171852f069a1052030c027022a1c0c03a800d01620774024402780ea01243a782e312ea00340078251004e114c030816d144210bc42484f509f2286a030c027010e117403a804913d2050c04481dd0166237c3a782131422263414085d304be08e42c0806100fe16c44834087804e114c00780750092050c0448975001a237c3a78441019201c40b6818b0b322844140814704b611cc0788848804f003c03a8049028602244ba800d11be1d3c0138a110502051c12d8473010e1104064804b00e206740c581fb002e0dcc078c0e1059e029c08f83b5088d021e03a805113d20124044814303ba02cc013828104be16042e3836f0bda003c20b89770e9e237c50889a909d215040af84eb131a084c21b8439036a05bc0ca8352804f01d402489e901120774059800f02da032401384e7080a100c2c184ac804f01d4024805113d2050c4bb808903ba02cc007816d0192237c3a78417004e08d4043883b0afa0fe40a9843902be155c2a0851b0265009e03a804900a202240ee80b3001e05b406488df0e9e084c20b85bb020a0b9c08481cf055204cc21c851b08ea1502007c04902ea03c42a98135001a01d40a1874f064e0b8c118800f090e009c3ac813902da06444c686a1032a1c3209cc0590406083423f825706e5009e00784871402009c3ac40f182ea04d400681390092129c0a18075064e0c8c1718231022a04e4006852f01e210544c6805902da115c1064175826a05d409c804902d3) (ReplayFast.packedGroup 6 0xb7424785dd0bb2043c1cd411f8d260e6436040c1834e098c060410f87b6047a077c049001203bc4d683db10aa167a02dc05b021d021e2988086825b233c32d412385460a7413281aa81bb037425f412182060a24087c9b7047903fe08180fd00b207a2079c10301fa016406f801681db002402e825d07fa115408c80ed0a7a107a076c25d0012146402e84ff07fa13b441f89fb091e0a6c0ab82fb12620ebc12785570541036e004851f072d02de113806e8167141c214880c8143028406940a38dd202dc1a7409f837a01d2028c813017a06dc4c28386805713fc12e80250b5604fa009c2ef034100260248013001200ac02881370eb60f640c380b2809b118c43c81370eb60f4449787d71146034c48d8963091e0e942fe85970b72013404f80f28057004c01581ad01ee0c6c0c3818d0146048c14b833b0962070a028c02b0026061c129402b8026061c004804900a200ac4ab83d9016703dc0d6813503a501460288012815b03e4164408b81660712028c187011605240a58079033a0574016c18d005900ae00480130092017401580ad0cb605dc40f8187031a0142056c02b00ba00240e580130cb6198415e80ad016b09bc0964097835a072c0c3818d044100ae004802b00ba196c33080ac8057004c04b81870055025e009865702620adc016c1ad030e00b2045c187031a088a015c0510262195a004c05d0012043c015407b88c6072c451823f01a500ae00480b500260e64352400980ba02d436880090056118c0bb866f01620252015c0b50d4a00243688013009200ac058807b02da03dc0d681870d4a04c419f813503a604840da80ed08ae022c106407b8e8a025a015c0b50cdd002602e80b50da2004c024866f005605dc4d98009025e120c07f81870dca067c09981390e220584516823104220cfc03d81490296036c03c84f7036104be12d812d82de07da07fc38d0da10026368866f1366118c381831b104a16ac0128008805700ac0c3801280f71c0c0958141025e0a2408180fd06d2238402c80e10b020544434402b802602d4352805d00f605a43528131005501ee368813100a20adc372825d0cde1c0c241807b005b080c01640b58126004a04bc6e50266076a04ac99f050901ee17185c1037d01d60a4828680a30cec1a0814b037d00ae0c380f7035a02d419f81d302420a1a00fc65d001e1b02009c17500560144009800f0da2007c0e58075148628e203ac02b0026086c028c01300560124085800f003e2a9c12680510d82042c00780f7032a01ec10582cd11660d2c07f4051801e042c1268295057604b40fb824500aa01d40e4824900a101d602a82c70856014607f8100805719bc009801f0092017401584610cc500ae12581cb012e19840158051015a1eb432e402b839607fc330848f091a122c03a89a102da05ec0b98977099a16741be80990a6e00ac0e7405185b204f4193898f04260f444a089a30b1100ae02880750f6a25dc1c7802b08d6117c04a89a283a314dc028825d10ae06a20e7c12d041a015402c81f704de219a04bc1ff00ea17ea04ac31f012d004e00f804900ba0a3c32f86f50026015e23086ea80271ddc37586c312ea03dc374801303520254105826f00f607dc44d825700ad025637486c3002606a41e483cf057602520d4c53d0a6e181a04ac6d504ba120c4ba80f7038a05b40d4809504ae0f541b980e3039b06d41e341c590a2043442641a9858e01440f181a51026065e2b1841e80271b0c4ba812d01ee258c2458013032a09bc16681f701be014c00b4013825a03dc36180510dd21b5415d825d0906004c04a819110ca09dc06f81f70baa0b3204ac20d040a015402c822f03c1004e07b8169058e065c26c839d07e60f6400982e3038a073414f809500f1066631e89c50521028e0b4826a80f706540e7401f82ea012400f807b0d2a003c0858691008a0a3203dc07b003e1bd400786d10216128400786d10216028a06dc041117a0582051c13301ee12e40ca82cd0866005c05187f3056205b40d281610e2101ee00f80db0506007c06d80490216017403d8199094101ee0a182c100f602fe085800f04da02ec06b80410d8d01ee007814302161b0412f81f700f601540e8848b035208340b686c708c6010405f80d683a3118c21381a902da0834103825706e6038c08041798286118c00780410faa035c05e80bf02f207f206dc01f009202344ba86c312ae0f6407b8269051a0afc09981f5032a082c27d843301b6065a00fc01f0cad073e07182cc803f007c337410f88c603dc13487f3039e23ca00fc65f0092017408781d104ce198400f819988020a440cc801701ee065406f877c83a307e4087c65f03a2017200fc3d1027a0b644c783cd13f60c9c4b68a0f04660f14087801e83bf038c45941d183be196a0e7c3fb07fa05a427d41b18362089209cc1690272073c0e840a581ee0292129c1ad053109364f984a084370a54085800f09421b420ffc28f0cb507ee029883c805701d401541f784be07da056c2db015907ae028827b0a7613b2056c1eb098205cc0bd83cd136216740568a6083d70f4c0f541f7848a01e20efc4630469057607b81fe825b03dc09640ff81ee04b406f883c816b03dc0e680fe80bf04f41e882db00a21b6c2a1880f07f213a428d80b5073e0a040ae854680bb07ec398804900be)))) (q (q (ReplayFast.packedGroup 6 0x27dc10b858f0da9004e00780130da9008e0008011004307e43484011851e1b1a000c8fb000201743818011119e1b140118021071a1a5a010c0210021008e00087030022233c362805d06c60d84003800306da1a5c23181770b21004600485190002008c008869680471b5c00484ff00ba0d8c1b08347000e000c1a2846309da09742c881670d89004636b800909fe0d1c1a284ed04ba0a3c362400191f6012402e803508c601cc0118011119e1b4400481770002075c27f82950636016c028852102d602e202dc05d08c6058c413871080a3017401a846300e6008c00888cf0da205dc000831b00f2016c1ff84210916014203cc05d09d2036c3a8405b80920174231800903ae13fc23e83c51232156c1098a2d0e2100060118011119e1b4401a8073052a016c02e8009009205dc231892113660f5c24a860f07fe147c2d9842108ea083c1ef83ef0002127a02dc0230776115c028c05b010e040a01ac02300220084352402b80ba002427f80490a3214fc247847d13f6056c1e285b713f22854451402380121464039804909fe017400882950636008c231802b02ee26cc01a853f13f611f40eb812f091e02e41e288eb0422182a01ac05d08c601240bb83c900ea022c46d402b8636043c46780730092002427f831b0056063428c83c9079e014403c880d145600d402483cf079201741fe84630f0605b40b8859d083e0264245820d040a01640f7883c806b01740248463006a23ac08480cc80f30a5402483ef00f1014602483cf0792014402e4079801201241ef839b0b6a000436380410faa030c06b402b801213fc02e80490a3200ac29f89fb08fa123c03c820f1456021444c407980120174024846307b61b1c17d80410bd6149a015c05d00920f241e7802b00a312344d8805d08c602b2015c049079e0f2400484ff0a320bec2f584fd00920fb41aa81810d8d00060008035120d008e0048519009213fc0088295063600ac011807708fa008402883db010a02e2028c05d001201cc22a8519063601dc29f848f091627ec0c682fb00f204bc444809901560a140b6805080f30ff44f3407780ba11544e1807580920f3c1e480090a320174246853d022e0bea011c00900e600ac28c805d00220c6c011853f09160634010869908c200dc09780990156014413085f480a30834102805903de18c201bc22b0905008e02e8009009201cc015851909fe004414a831b0792008c01b80510f7a01d41ff842102e605ec13f81eb012201dc4068a2b05e6050403e80d880ef01241f780a101e901d60048049079e0f2428c84ff05f613f42f5804907da0d541ac869880a3012402e81a90d3100de02e84610d31008e15b818900460c041988200805700440d1869100430adc17c809f04b1004603980490012017427f80210dca00dc368825d090601442318177136600ac4fc811b0021014602e80210d4a01441fe84550262017402d843d03da01d4090405180421a9402d8121020205240a580df00ee01e201bc40100b612e443480df0201008607c8051023e01cc07c805106360354010801d021d008602e8455091a270a00ec049079e0f2402e83fd0012146427f839b05f60e3c2f580b3013a13b413182650b06007401b80210f05007602e845506a603ac3c1801d01ad035618d807301f20144002848b088a021c071828901fa0e640ef409d875e0274069400580ba012408783c9079e002428c87bd05ba176c2ee85d90bc2170c1cd83ff000a02cc06a842481670124004814107de02ca002c00909fe0174212817d000a05542fb84ec81ab0074010c02101b102b616e805d0bba24541cd405180e60c6c24280138012012428c84ff00ba00c412e848300260ff422a80ed09da046402883c9079e07443e0810d02e603d405e881301a626140d983ef078a12cc107405184ba002428c805d09fe01241fe84ed01da120c018883f13f604bc24780bd10260eb44c281b30789004e12e804900ba014405683c9079e004c20e81828027017423080090092097424180310a3213fc3de80d502e609fc20c84ed002603d206ac05d04ba120c3a280ab0ac61092056c05d00120974241883f025e1074055874480a30174004804904ba120c01884ff023202b4028812f07920f3c29e81c50ac605cc4ce80d4825f017400480490a3220fc4fd848f003101460248009000a02f402882ef089d02b612e800900ba04640248483006204bc1e483cf0a7a0434056412f80ba0024024825d0906146427f883f13f6123c00c829b015602f41c780d306ae113a07cc1cb01c706340c2810301fa08ec02c80df057a100400b40d58b0e131a056c049001202b4009c0bd01a6113c06a8141002502b60cb805c80ef08a403b8016810f05240a584bf095201e40f680ad041101ce039805d07fa115409786570262021c0718149029601e425481ed059203e421e408782620dc41ea853103e2021c10282090322015431a82770bad04be039805d025e04a632d81290fe504be1c6805c80e701cc17c81c701c605240a584bf00f20c2c0f68533080e0dca039c12f0cae04c422280e30292052c03c84a900e5038e14480e301f904be097865b080224fc08084b901be18d2097c1cb04f20af40c68445047208ec0a4814b066201e40f682c9080e038e0718372821f002428c804909fe01742a1883f13f6) (q (ReplayFast.packedGroup 6 0x1142cc8279002200540448036800325e4000405b8c9a0002001c00300bd01660828000805f00bc000405789c20002029c193000101460c58000809f013c000404d81920002025c0030c9d005600a8000808b01c4000404380c20002020c88d000100fe4eb8000807b2884000403988d2000201bc849000100d61a4800080670d340004031885e0002015c40d0001008e205800080430944000401d88de000200cc7490001004e09381d88023110400040098002066c2ef4005800a001e1208000800b00040388069088a08744594003882e000600880050cc2004400286e90006233c3628001009225d42a687028007004400286610022001400486d709fe000c362825d0a9a2642001c011000a1be400880050dd20d8c1b0800700060d0c02e846106b61644020816d0ffe1a5a008c049001200042f3809a800b0014000804900120044009854d0092002402e8001108e19bc05880190d4a118c0bb8094803300040048049108e08da008c0050002012400480110027028c2a689ba802300142a680490012000400888470cdd0046024805d000225d405886e50fce1a9409880010162012409b800901a602f402e825d090625d414281730b020f2c07a816d01b21f9c35284ff00220ff422a84ed0a3e0062008c033058e079438881a5007a10a44164005800a004400986c28033006420f40138f0a00241a7801313e61a52008c01d000a233c008401d800a04b4002802100260072010c6d1056628fc145401380ba0024024800107a221e441f89fb06f2004a00ec009009200040d186d10d220f4415b883f01e2122c13782f90372044401f81fa800b045400240198092000409b800907960e840928292802315e43d340058092002427f805d0002001433786f50dca1b4409b83990d4a00c4231892f00f602a40dd8481047e048a002c04900120174000851907a200141a786d5026e0fe441f8379091a255c03686ea800b000402483d100120174002883f091a123c00880130251004608f801100ba115400484ff009200041e88519026e0fe43ad83cb00da056c2e28049000204dc02e83fd001224c42cf843b0102108c0a980d9015e05f2002c00100920f44004851909fe01740028463107e122c246848f0026197432d818d076e12e431a80990cc611f409d83db02b60bec2db85eb01820d542ce803906b5004e02e80490012000427f89b908c60f4428c8137009a24bc1fc83cb08fa02a42ce8171008603ba002c00100920f44004851900ba004409b800507f220fc1cf848d12ae01b408f40118cae0e6432d40058d320e6436340018012000400286e9068e01740a2800f02161b1425089f30bbe1a5c0b68724800b04540008009006a004c00884130022004c0008035000a002403b883e800b00140008049011a070400882790026002401a805d069e20fc1e4826f04521ef407f812b003200dc0e2810d02da034c06c80bb006603ec10f82c703c9006602e800100ad004602e801108aa0ff4009841e8023001400c8013000200d414a800900ba0514085801108c6273c00481450092050c363804101ae02ec0ac822d119212ec11983df02c90046009805d000200d40048049000a00640a28143107e0f3c1e4801d13e60704008822901e61b1c01082ed05d6056405d811d130a035c12183c500660b1c1ff8a3d03c900860248009028a00d427f822d0976294410a83df0962012431f858906a227da00ec049003a1a42008c05d08c2004200cc001011a27cc3614013800200240098019001e0d3a00cc05d000a122c0098001006a008422a83fd011a092c247848d0012146403a89e7069e000424580490012017400c809904c202ac142816d041a081402c81e680430004046800903ba0e5425884090002023401a800909fe09bc1148a5105c6113406380c500a62192009c001006a001414a80090042008c000803500ba004c010848d001214640248005052a05140a1850500560fd41fc88ad0d8e27cc00e402b80ba01240048143091e12341e4853d05f6237c30185090b6601fc50b40138042000401a8009000a0a540098023869e00240248143004614f41fa83db00560bac11989468047002402e8049121a25b43018508802700140248013056a00760228a62802701240108009028a017427f8001006a123c246848b03ba1a441ca801109622944068858f02b202ec4c240058002002400285350136227403182470d86153c27b84a0800b0014009805d08aa270a009c005000200240098641069e000402e8455046a042c25086c108ca053a009c00100120d3c02e8001006a123400280090a32012400980210a0a042c25086c105d20074018822d134a1622010c001091602343618777031e066402c820c800b0024000803500ba0014231864100422364209834f00ba000400480490216128436082e9119205e43634021800200241a78001006a0174247848d000a002427f80490c821464007810b09421b04174822d01ce165448b4005801200041a78023000200d4004804903ba13fc00980050216128401086c105d200c41168a51009612c412582c7019e1622002c0010026001436a4023800200d400481dd00460d3a01ac00901361bd2011c48b00020174246848f0026008c010805d08c2002428c804909fe0e542588a51041e034417d85eb06aa) (ReplayFast.packedGroup 4 0x124000800d01250006005800d000204cc015802d030e006401189490cde198416d83d10a861cac28b82710f8e02941ba83c3009900b638889750cc5006601082b700a6010c00c82a680571b4432d818712ae0f64052400b801a02d4000c00d0056002c0c3818d0002025c011c6a512ea195a000c021003a014c021803509ae00c41d5819d00021d72005c6d10cb61b0443c818700160084011402b801a00b2011c39d005e1a42006c00d0026008402c4017805601440184013800a14540338033002e00d42658013018a278c01183c3014d003608a803b001a011c42387110cde25243524047800a1b1436886910d821b1c32d801b10f2255c25a8802801b0af40108087001900ee023801d00760014423802100a61c0c38886e50cde00c4019825d026e13d402d89bf0762039201dc01d0075011e368800504aa012c32d804710f20e74010805309b2081402b80b6808f012c01dc00504aa0084029820d0066081402a822f008e0792012c0050a0211742d58025035e006c4178a071026086408982af0b02160c01d81410bc607540a384b305e9013610583728047008c1b9400d83e6037419c84a900aa0cbc006401384e6013406289e30026029a026c107002d011646588f4802b057c00b80e103990046299804e800b0014167804d00a2))) (q (ReplayFast.packedGroup 3 0x11437a40098002197c00480248027000402980130cbe002c02286f5009200044ba80ca8027000404680118042002c00e8053007a005c0198015006d002e0038001069e006c02480010a6a002c1a781dd0046009408585150082004c01a801106e5009600086c312ea0232011c005003a00840218053049600d402b84d7075601ac037400b80020d3c005801b822a006600086d1001e1bd2005c049000214d415d834f03ba002c00c80010daa1ba434a80250d8500660008005069e00342168519001e050c00f89250d8a1a44041801b004e12cc014400d80021b1c00786ea8017001400e804304960e040474001800e) (q (ReplayFast.packedGroup 2 0x2455386610cb6000c331400180020122002c0190cdd000600080050a02002408a800b001a198432d803f0022195c160845d00ca003c00f8005026603dc0a6400f81d20012006c0010012002c007810b0286004434882c1001a02fc00286910d8205fc0fb825f02da015401c400980920004009800b0012) (ReplayFast.packedGroup 0 0x380490002045400240018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456864 : (runProg 6 (evenMask 217) (s2456864,get4 s2456864 0) p2456864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h3 h22 h28 h58 h60 h64 h74 h93 h94 h106 h107 h110 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have u108 := (R (R (R u106 (R (R Z2166 u74 74) u105 105) 106) u110 110) u122 122)
  have u98 := (R (R (R u106 (R (R Z2168 u74 74) u105 105) 106) u110 110) u122 122)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u108 (R u107 (R u106 Z2250 106) 107) 108)
  have u100 := (R u108 (R u107 (R u106 Z2251 106) 107) 108)
  have u76 := (R u108 (R u107 (R u106 Z2253 106) 107) 108)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u34 := (R u98 Z1712 98)
  have good : Claims4 f s2456864 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1121,(R u57 Z2497 57),Z3696⟩,⟨(R u7 Z341 7),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2740 101),Z3969⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z1584,(R u60 (R u57 Z3001 57) 60),Z4093⟩,⟨(R Z889 u22 22),(R u101 (R u98 Z1932 98) 101),Z3319,(R Z889 u22 22)⟩⟩,⟨⟨(R u1 Z43 1),(R u71 Z1165 71),(R (R Z2563 u58 58) u178 178),Z3813⟩,⟨(R u1 Z402 1),(R (R Z1364 u28 28) u155 155),(R u120 Z2792 120),Z3993⟩,⟨(R u71 Z740 71),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z3117 57),Z4129⟩,⟨Z911,Z2026,Z3385,Z911⟩⟩,⟨⟨Z161,(R u120 Z1212 120),Z2626,Z3910⟩,⟨(R (R Z515 u3 3) u43 43),(R (R Z1446 u76 76) u124 124),(R u120 Z2837 120),Z4017⟩,⟨Z776,(R Z1658 u94 94),(R (R (R Z3180 u58 58) u64 64) u190 190),Z776⟩,⟨Z952,(R u37 Z2291 37),Z3488,Z952⟩⟩,⟨⟨(R u7 Z304 7),(R u57 Z1245 57),(R u60 Z2661 60),(R Z3946 u76 76)⟩,⟨Z632,(R (R Z1525 u22 22) u29 29),(R u57 Z2919 57),Z4044⟩,⟨(R u65 Z847 65),(R u37 Z1874 37),(R (R Z3236 u64 64) u191 191),(R u65 Z847 65)⟩,⟨Z1017,(R Z2404 u43 43),Z3604,Z1017⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z1126 u94 94),(R u121 Z2516 121),Z3706⟩,⟨(R Z360 u136 136),Z1316,Z2748,Z3975⟩,⟨(R u7 Z713 7),Z1589,(R u57 Z3014 57),(R Z4104 u100 100)⟩,⟨Z895,(R u101 (R u98 Z1938 98) 101),Z3324,Z895⟩⟩,⟨⟨(R u98 (R u65 Z71 65) 98),(R u71 Z1172 71),(R u98 Z2570 98),Z3823⟩,⟨Z441,Z1388,Z2797,(R Z3999 u22 22)⟩,⟨(R u71 Z751 71),Z1637,(R u121 (R u93 Z3138 93) 121),(R Z4148 u112 112)⟩,⟨Z921,(R u120 Z2053 120),Z3412,Z921⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1220,Z2642,Z3920⟩,⟨(R Z540 u76 76),(R (R u93 Z1494 93) u94 94),Z2850,Z4024⟩,⟨Z787,(R u106 (R u98 Z1755 98) 106),(R (R Z3205 u110 110) u122 122),Z787⟩,⟨Z969,Z2332,Z3501,Z969⟩⟩,⟨⟨(R u71 Z320 71),(R u121 (R u93 Z1268 93) 121),(R u120 Z2674 120),(R (R Z3953 u76 76) u112 112)⟩,⟨(R u93 Z644 93),Z1560,(R u57 Z2925 57),Z4065⟩,⟨(R u65 Z856 65),(R u101 Z1891 101),Z3259,(R u65 Z856 65)⟩,⟨Z1022,(R u107 Z2427 107),Z3644,Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1135 7),(R u121 Z2529 121),Z3746⟩,⟨(R u71 Z368 71),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R Z2776 u22 22) u56 56),Z3981⟩,⟨(R u7 Z720 7),(R u93 Z1594 93),(R u121 (R u107 Z3039 107) 121),(R Z4112 u100 100)⟩,⟨Z902,(R u37 (R u7 Z1973 7) 37),Z3351,Z902⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1182,Z2594,Z3866⟩,⟨Z452,Z1393,Z2806,(R (R Z4005 u22 22) u100 100)⟩,⟨Z768,Z1642,(R u121 (R u93 Z3149 93) 121),Z4156⟩,⟨Z932,(R u108 (R u107 Z2201 107) 108),Z3424,Z932⟩⟩,⟨⟨Z284,(R u120 Z1224 120),Z2646,Z3936⟩,⟨Z557,(R (R u93 Z1498 93) u94 94),(R u120 Z2899 120),Z4032⟩,⟨Z811,Z1765,(R (R (R Z3210 u94 94) u110 110) u122 122),Z811⟩,⟨(R (R Z992 u28 28) u148 148),Z2345,Z3546,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z328 71),(R u121 Z1276 121),(R (R Z2697 u100 100) u124 124),(R Z3959 u76 76)⟩,⟨Z671,Z1572,(R u121 Z2936 121),Z4073⟩,⟨Z868,(R u101 Z1901 101),Z3263,Z868⟩,⟨(R u93 Z1058 93),Z2444,Z3663,(R u93 Z1058 93)⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1148 7),Z2545,Z3757⟩,⟨Z387,Z1355,(R u120 Z2783 120),(R Z3987 u100 100)⟩,⟨(R Z728 u143 143),Z1604,(R u57 Z3106 57),Z4120⟩,⟨Z907,(R u101 (R u71 Z1999 71) 101),Z3375,Z907⟩⟩,⟨⟨Z157,(R (R Z1205 u22 22) u56 56),(R Z2616 u179 179),Z3900⟩,⟨(R Z465 u42 42),Z1431,(R Z2830 u56 56),(R Z4011 u22 22)⟩,⟨Z772,(R Z1653 u94 94),Z3167,Z4167⟩,⟨Z945,(R u107 (R Z2222 u105 105) 107),Z3443,Z945⟩⟩,⟨⟨Z290,(R u120 Z1228 120),Z2651,(R (R Z3941 u22 22) u76 76)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1516,(R u120 Z2908 120),(R Z4038 u100 100)⟩,⟨(R u1 Z827 1),(R (R (R Z1839 u34 34) u44 44) u164 164),(R (R Z3232 u64 64) u191 191),(R u1 Z827 1)⟩,⟨Z1000,Z2382,Z3599,Z1000⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1288,(R u37 Z2712 37),Z3963⟩,⟨Z680,(R u93 Z1580 93),(R u121 Z2943 121),(R Z4079 u100 100)⟩,⟨Z880,(R u37 Z1908 37),(R u120 Z3305 120),Z880⟩,⟨Z1103,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3670,Z1103⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z1123 u94 94),(R u57 Z2499 57),Z3699⟩,⟨(R u7 Z342 7),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2742 101),Z3970⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z1585,(R u60 (R u57 Z3003 57) 60),Z4099⟩,⟨Z891,(R u101 Z1934 101),Z3321,Z891⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1167 71),(R (R (R Z2565 u34 34) u58 58) u178 178),Z3816⟩,⟨(R u65 Z424 65),(R (R Z1365 u28 28) u155 155),(R u120 Z2793 120),Z3994⟩,⟨(R u71 Z742 71),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z3132 121),Z4130⟩,⟨Z914,Z2029,Z3386,Z914⟩⟩,⟨⟨(R Z164 u3 3),(R u120 Z1215 120),Z2638,Z3913⟩,⟨(R (R Z519 u3 3) u43 43),(R u93 Z1487 93),(R u120 Z2839 120),Z4019⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z777⟩,⟨Z964,(R u101 Z2317 101),Z3491,Z964⟩⟩,⟨⟨(R u7 Z314 7),(R u57 Z1250 57),(R u60 Z2662 60),(R (R Z3948 u76 76) u100 100)⟩,⟨(R u93 Z635 93),Z1553,(R u57 Z2920 57),Z4045⟩,⟨(R u65 Z849 65),(R u37 Z1882 37),Z3247,(R u65 Z849 65)⟩,⟨Z1018,(R Z2408 u43 43),Z3608,Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1127 u94 94),(R u121 Z2519 121),Z3742⟩,⟨(R u71 Z362 71),(R (R Z1336 u94 94) u122 122),Z2753,Z3978⟩,⟨(R u7 Z714 7),(R u93 Z1590 93),(R u121 Z3036 121),(R (R Z4107 u100 100) u112 112)⟩,⟨Z897,Z1958,Z3325,Z897⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1174 71),(R u98 Z2583 98),Z3824⟩,⟨Z443,Z1389,Z2798,(R Z4000 u22 22)⟩,⟨Z758,Z1638,(R u121 Z3142 121),(R Z4151 u112 112)⟩,⟨Z922,(R (R Z2059 u100 100) u112 112),Z3413,Z922⟩⟩,⟨⟨Z247,(R u120 Z1221 120),Z2643,(R Z3926 u112 112)⟩,⟨Z547,(R (R u93 Z1495 93) u94 94),Z2858,(R Z4027 u112 112)⟩,⟨Z798,(R u106 (R u98 Z1756 98) 106),(R (R Z3206 u94 94) u122 122),Z798⟩,⟨Z970,Z2333,Z3505,Z970⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1270 121),Z2677,(R Z3954 u76 76)⟩,⟨(R Z647 u69 69),Z1562,(R u57 Z2927 57),(R Z4067 u100 100)⟩,⟨Z859,(R u101 Z1892 101),Z3260,Z859⟩,⟨(R (R (R Z1047 u5 5) u22 22) u29 29),(R Z2432 u112 112),Z3645,(R (R (R Z1047 u5 5) u22 22) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1137 7),(R u121 Z2532 121),Z3752⟩,⟨(R u71 Z369 71),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R Z2777 u22 22) u56 56),Z3982⟩,⟨(R u7 Z722 7),(R u93 Z1595 93),(R u121 Z3040 121),(R Z4113 u100 100)⟩,⟨Z903,(R u37 (R u7 Z1974 7) 37),Z3359,Z903⟩⟩,⟨⟨Z141,Z1187,Z2607,Z3868⟩,⟨Z454,Z1421,Z2817,(R Z4006 u22 22)⟩,⟨Z769,Z1649,(R u121 (R u93 Z3150 93) 121),Z4157⟩,⟨Z935,(R u108 (R u107 Z2202 107) 108),Z3425,Z935⟩⟩,⟨⟨Z285,Z1225,Z2647,Z3938⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u93 Z1499 93),(R u120 Z2904 120),Z4033⟩,⟨(R u1 Z814 1),(R (R Z1787 u3 3) u43 43),Z3211,(R u1 Z814 1)⟩,⟨(R (R Z994 u28 28) u148 148),Z2349,Z3547,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1277 121),Z2700,Z3960⟩,⟨(R Z674 u142 142),(R Z1574 u29 29),(R u121 Z2938 121),Z4074⟩,⟨Z873,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u120 Z3292 120),Z873⟩,⟨(R u93 Z1064 93),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3665,(R u93 Z1064 93)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1149 7),Z2548,Z3774⟩,⟨(R u1 Z389 1),Z1358,Z2786,Z3988⟩,⟨(R u71 Z733 71),Z1606,(R u57 Z3110 57),Z4121⟩,⟨Z908,(R u101 (R u71 Z2000 71) 101),Z3380,Z908⟩⟩,⟨⟨Z158,(R (R Z1206 u22 22) u56 56),(R Z2618 u179 179),(R Z3902 u22 22)⟩,⟨Z493,(R (R Z1443 u76 76) u124 124),(R u120 Z2833 120),(R Z4012 u22 22)⟩,⟨Z773,(R Z1654 u94 94),Z3168,Z773⟩,⟨Z947,Z2276,Z3446,Z947⟩⟩,⟨⟨Z293,Z1235,(R u60 Z2655 60),(R Z3942 u76 76)⟩,⟨(R (R Z625 u5 5) u29 29),Z1519,(R u120 Z2909 120),Z4039⟩,⟨(R Z833 u145 145),(R (R (R Z1842 u34 34) u44 44) u164 164),(R (R Z3233 u64 64) u191 191),(R Z833 u145 145)⟩,⟨Z1001,Z2385,Z3601,Z1001⟩⟩,⟨⟨Z334,Z1293,(R u101 Z2729 101),Z3965⟩,⟨(R (R Z699 u74 74) u94 94),(R u93 Z1581 93),(R (R u121 (R Z2945 u105 105) 121) u122 122),Z4082⟩,⟨Z884,(R u37 Z1909 37),(R (R Z3313 u112 112) u124 124),Z884⟩,⟨Z1106,Z2488,Z3689,Z1106⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1124 u94 94),(R u57 Z2503 57),Z3701⟩,⟨(R u7 Z343 7),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2745 101),(R Z3973 u112 112)⟩,⟨Z705,Z1586,(R u57 Z3010 57),Z4101⟩,⟨Z892,(R u101 Z1935 101),Z3322,Z892⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1169 71),(R (R (R Z2566 u34 34) u58 58) u178 178),Z3820⟩,⟨(R u65 Z430 65),(R (R Z1366 u28 28) u155 155),(R u120 Z2794 120),Z3997⟩,⟨(R u71 Z745 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z3136 121),Z4131⟩,⟨Z917,(R Z2034 u56 56),Z3388,Z917⟩⟩,⟨⟨Z179,(R u120 Z1217 120),Z2639,(R Z3916 u100 100)⟩,⟨(R u107 Z535 107),(R u93 Z1490 93),(R u120 Z2841 120),Z4020⟩,⟨Z778,(R u37 (R u1 Z1677 1) 37),(R (R Z3183 u58 58) u190 190),Z778⟩,⟨Z966,(R u101 Z2322 101),Z3496,Z966⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u57 Z1251 57),Z2663,(R Z3949 u76 76)⟩,⟨(R u93 Z637 93),Z1558,(R u57 Z2922 57),Z4048⟩,⟨(R u65 Z851 65),(R u37 (R Z1888 u5 5) 37),Z3251,(R u65 Z851 65)⟩,⟨Z1019,(R u107 Z2420 107),Z3610,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1128 u94 94),(R u121 Z2523 121),Z3743⟩,⟨(R u71 Z364 71),(R (R (R Z1337 u74 74) u94 94) u122 122),Z2758,Z3979⟩,⟨(R u7 Z716 7),(R u93 Z1591 93),(R u121 (R u107 Z3037 107) 121),(R Z4108 u100 100)⟩,⟨Z899,(R u37 (R u7 Z1962 7) 37),Z3327,Z899⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1175 71),(R u98 Z2586 98),Z3825⟩,⟨Z446,Z1390,Z2799,(R Z4002 u22 22)⟩,⟨Z764,Z1639,(R u121 Z3143 121),(R Z4152 u112 112)⟩,⟨Z924,(R u57 Z2083 57),Z3415,Z924⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1222,Z2644,Z3928⟩,⟨Z548,(R (R u93 Z1496 93) u94 94),(R u120 Z2890 120),Z4028⟩,⟨(R (R Z806 u76 76) u112 112),(R u106 (R u98 Z1758 98) 106),(R (R (R Z3207 u94 94) u110 110) u122 122),(R (R Z806 u76 76) u112 112)⟩,⟨Z973,Z2339,Z3519,Z973⟩⟩,⟨⟨(R u71 Z322 71),(R u121 Z1271 121),(R u120 Z2680 120),(R Z3955 u76 76)⟩,⟨Z652,Z1563,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4069⟩,⟨Z864,(R u101 Z1895 101),Z3261,Z864⟩,⟨(R u93 Z1051 93),Z2437,Z3651,(R u93 Z1051 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1139 7),(R Z2537 u97 97),Z3754⟩,⟨(R u71 Z370 71),Z1341,(R u120 Z2780 120),Z3984⟩,⟨(R u7 Z723 7),Z1597,(R u121 (R u107 Z3041 107) 121),(R Z4118 u112 112)⟩,⟨Z904,(R u101 (R u71 Z1988 71) 101),Z3372,Z904⟩⟩,⟨⟨Z155,Z1199,Z2613,(R Z3896 u76 76)⟩,⟨Z457,Z1422,Z2824,(R Z4007 u22 22)⟩,⟨Z770,Z1651,Z3158,Z4160⟩,⟨(R Z938 u3 3),(R u108 (R u107 Z2205 107) 108),Z3427,(R Z938 u3 3)⟩⟩,⟨⟨Z287,(R u120 Z1226 120),(R u60 Z2649 60),(R Z3939 u76 76)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1512,(R u120 Z2906 120),Z4035⟩,⟨(R u1 Z819 1),(R (R Z1791 u3 3) u43 43),Z3225,(R u1 Z819 1)⟩,⟨(R (R Z995 u28 28) u148 148),(R Z2351 u42 42),Z3550,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z331 71),(R u121 (R u93 Z1279 93) 121),(R u37 Z2703 37),(R Z3961 u22 22)⟩,⟨(R Z675 u142 142),(R Z1577 u29 29),(R u121 Z2939 121),Z4077⟩,⟨Z878,Z1905,Z3294,Z878⟩,⟨(R u93 Z1067 93),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3666,(R u93 Z1067 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1161 71),Z2554,Z3810⟩,⟨(R u1 Z396 1),(R (R Z1362 u28 28) u155 155),Z2788,Z3989⟩,⟨(R u71 Z736 71),Z1608,(R u57 Z3111 57),Z4122⟩,⟨Z909,Z2011,Z3382,Z909⟩⟩,⟨⟨Z159,Z1209,(R Z2619 u179 179),Z3904⟩,⟨Z496,(R (R Z1444 u76 76) u124 124),(R u120 Z2834 120),(R Z4015 u22 22)⟩,⟨Z774,(R Z1655 u94 94),Z3178,Z774⟩,⟨Z948,(R u37 Z2278 37),Z3469,Z948⟩⟩,⟨⟨(R Z295 u69 69),(R u57 Z1239 57),(R u60 Z2656 60),(R Z3943 u76 76)⟩,⟨(R u93 Z628 93),(R (R Z1521 u22 22) u29 29),(R u120 Z2910 120),Z4040⟩,⟨(R u65 Z840 65),(R (R Z1843 u44 44) u164 164),(R (R Z3234 u64 64) u191 191),(R u65 Z840 65)⟩,⟨Z1005,Z2386,Z3602,Z1005⟩⟩,⟨⟨(R u7 Z339 7),Z1296,(R u101 Z2732 101),Z3966⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R u93 Z1582 93),Z2999,(R Z4089 u112 112)⟩,⟨(R Z885 u22 22),(R u37 Z1913 37),Z3317,(R Z885 u22 22)⟩,⟨Z1109,(R u57 Z2490 57),Z3690,Z1109⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1125,Z2511,Z3703⟩,⟨(R u7 Z344 7),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2746 101),Z3974⟩,⟨(R u7 Z710 7),Z1588,(R u57 Z3012 57),(R Z4103 u100 100)⟩,⟨Z894,(R u101 (R u98 Z1937 98) 101),Z3323,Z894⟩⟩,⟨⟨(R u98 (R u65 Z68 65) 98),(R u71 Z1171 71),(R (R (R Z2567 u34 34) u58 58) u178 178),Z3821⟩,⟨(R (R Z436 u74 74) u105 105),Z1373,(R u120 Z2795 120),Z3998⟩,⟨(R u71 Z746 71),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z3137 121),(R Z4147 u112 112)⟩,⟨Z919,(R Z2035 u56 56),Z3390,Z919⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1219,Z2641,Z3919⟩,⟨(R u107 Z538 107),(R u93 Z1493 93),Z2843,(R Z4022 u100 100)⟩,⟨Z782,(R u37 (R u1 Z1678 1) 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z782⟩,⟨Z967,(R (R Z2325 u105 105) u110 110),Z3500,Z967⟩⟩,⟨⟨(R u71 Z319 71),(R u121 Z1265 121),(R u60 Z2667 60),(R Z3950 u76 76)⟩,⟨(R u93 Z641 93),Z1559,(R u57 Z2923 57),Z4049⟩,⟨(R u65 Z853 65),(R u101 Z1889 101),Z3258,(R u65 Z853 65)⟩,⟨Z1021,(R u107 Z2421 107),Z3613,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1129,(R u121 Z2525 121),Z3745⟩,⟨(R u71 Z367 71),(R (R Z1338 u74 74) u122 122),Z2770,(R Z3980 u22 22)⟩,⟨(R u7 Z719 7),(R u93 Z1592 93),(R u121 Z3038 121),(R Z4109 u100 100)⟩,⟨Z901,(R u37 (R u7 Z1971 7) 37),Z3328,Z901⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1177,(R Z2589 u122 122),Z3854⟩,⟨Z451,Z1392,Z2804,(R Z4003 u22 22)⟩,⟨Z765,Z1641,(R u121 (R u93 Z3144 93) 121),Z4153⟩,⟨Z926,(R (R Z2086 u42 42) u43 43),Z3417,Z926⟩⟩,⟨⟨(R (R Z272 u5 5) u22 22),(R u120 Z1223 120),Z2645,Z3930⟩,⟨Z551,(R (R u93 Z1497 93) u94 94),(R u120 Z2896 120),Z4029⟩,⟨(R (R Z809 u76 76) u112 112),(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R (R Z3209 u94 94) u110 110) u122 122),(R (R Z809 u76 76) u112 112)⟩,⟨Z982,Z2343,Z3545,Z982⟩⟩,⟨⟨(R u71 Z327 71),(R u121 (R u93 Z1274 93) 121),(R u120 Z2686 120),(R Z3958 u76 76)⟩,⟨Z664,Z1571,(R u121 Z2935 121),(R Z4072 u112 112)⟩,⟨Z866,(R u101 Z1896 101),Z3262,Z866⟩,⟨(R u93 Z1054 93),Z2439,Z3661,(R u93 Z1054 93)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u7 Z1146 7),Z2541,Z3756⟩,⟨Z386,Z1353,(R u120 Z2781 120),Z3985⟩,⟨(R u7 Z725 7),Z1598,Z3105,(R Z4119 u112 112)⟩,⟨Z905,(R u101 (R u71 Z1997 71) 101),Z3373,Z905⟩⟩,⟨⟨Z156,(R (R Z1204 u22 22) u56 56),(R Z2615 u179 179),Z3898⟩,⟨(R Z462 u42 42),Z1425,(R Z2829 u56 56),(R (R Z4010 u22 22) u112 112)⟩,⟨Z771,Z1652,Z3166,Z4161⟩,⟨(R Z940 u3 3),(R u107 Z2214 107),Z3430,(R Z940 u3 3)⟩⟩,⟨⟨Z289,(R u120 Z1227 120),Z2650,(R Z3940 u76 76)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1513,(R u120 Z2907 120),Z4036⟩,⟨(R u1 Z821 1),(R (R Z1814 u97 97) u100 100),Z3231,(R u1 Z821 1)⟩,⟨(R (R Z996 u28 28) u148 148),(R Z2354 u42 42),Z3598,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z332 71),(R u121 (R u93 Z1280 93) 121),(R u37 Z2706 37),Z3962⟩,⟨(R Z676 u142 142),(R Z1579 u29 29),(R u121 Z2941 121),Z4078⟩,⟨Z879,(R u37 Z1907 37),(R u120 Z3299 120),Z879⟩,⟨(R Z1072 u69 69),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3668,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u71 Z1163 71),(R (R (R Z2562 u34 34) u58 58) u178 178),Z3811⟩,⟨(R u1 Z398 1),(R (R Z1363 u28 28) u155 155),(R u120 Z2790 120),(R Z3992 u112 112)⟩,⟨(R u71 Z739 71),Z1614,(R u57 Z3116 57),Z4123⟩,⟨Z910,Z2022,Z3384,Z910⟩⟩,⟨⟨Z160,Z1210,Z2625,Z3906⟩,⟨Z499,(R (R Z1445 u76 76) u124 124),(R u120 Z2836 120),(R Z4016 u22 22)⟩,⟨Z775,(R Z1656 u94 94),(R (R (R Z3179 u58 58) u64 64) u190 190),Z775⟩,⟨Z950,(R u37 Z2281 37),Z3471,Z950⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1244 57),Z2657,(R Z3945 u76 76)⟩,⟨(R u93 Z631 93),(R (R Z1524 u22 22) u29 29),(R u120 Z2911 120),(R Z4043 u112 112)⟩,⟨(R u65 Z843 65),(R (R (R Z1844 u34 34) u44 44) u164 164),(R (R Z3235 u64 64) u191 191),(R u65 Z843 65)⟩,⟨Z1011,Z2392,Z3603,Z1011⟩⟩,⟨⟨(R u7 Z340 7),Z1305,(R u101 Z2736 101),(R Z3968 u100 100)⟩,⟨(R (R Z702 u94 94) u110 110),(R u93 Z1583 93),(R u60 (R u57 Z3000 57) 60),Z4091⟩,⟨(R Z887 u22 22),(R (R Z1931 u34 34) u166 166),Z3318,(R Z887 u22 22)⟩,⟨Z1112,(R u57 Z2493 57),Z3691,Z1112⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456864 ok2456864)
