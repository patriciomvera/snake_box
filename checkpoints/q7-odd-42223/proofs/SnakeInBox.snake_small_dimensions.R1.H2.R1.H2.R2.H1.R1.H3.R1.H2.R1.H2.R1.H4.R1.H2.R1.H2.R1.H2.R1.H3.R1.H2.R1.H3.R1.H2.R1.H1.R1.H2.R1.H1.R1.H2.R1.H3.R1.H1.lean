import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (lf 155653) (lf 56628540203047) (lf 3837319124235667931144) (lf 4501501009324950700074)) (node (lf 2214731785) (lf 1062946280693907620) (lf 14698569875) (lf 135255098540210)) (node (lf 14563877015) (lf 1482805) (lf 14967087323) (lf 3277079)) (node (lf 15100813457) (lf 140200686117023) (lf 6913024035) (lf 92369177608216))) (node (node (lf 11074084997) (lf 1035927981531652258) (lf 1925339) (lf 15906676941)) (node (lf 5570224147) (lf 11745452199) (lf 4353827965996922093590) (lf 16577781943)) (node (lf 1269901) (lf 531458844581478422) (lf 14832804045) (lf 3309873)) (node (lf 15235063971) (lf 35738289143840) (lf 1062977070778040484) (lf 100067101294636))) (node (node (lf 92918464454789) (lf 8560118005452542083208) (lf 13758931085) (lf 1144045712696983726)) (node (lf 14295441541) (lf 11215908654132681342992) (lf 6510288983) (lf 1153061708850118878)) (node (lf 6375858207) (lf 106115288604825) (lf 140202833862875) (lf 3195211)) (node (lf 29139809902597) (lf 55530236715013) (lf 8781695141208057757862) (lf 117659958689846))) (node (node (lf 13758505101) (lf 33538124898341) (lf 14027399313) (lf 974947)) (node (lf 10256777031044749778962) (lf 12953460881) (lf 123709622509769) (lf 3350935)) (node (lf 53328528744465) (lf 69823350956087) (lf 123710025212113) (lf 3244383)) (node (lf 125905692598437) (lf 56630687899719) (lf 128108608659657) (lf 123159530176596)))) (node (node (node (lf 1204357) (lf 96218610196643) (lf 8560262142083443769540) (lf 16040943787)) (node (lf 5436088337) (lf 1062946280693858444) (lf 414379549934633028) (lf 974935)) (node (lf 7969822190145161576584) (lf 3557179428) (lf 999920078253867162) (lf 3244321)) (node (lf 123708011454617) (lf 17114325167) (lf 15772475619) (lf 109961363914776))) (node (node (lf 1613957) (lf 216195324652584968) (lf 6241787981) (lf 1067481769849749676)) (node (lf 10403111059) (lf 16040452263) (lf 9076798002144061571270) (lf 2089087)) (node (lf 1810593) (lf 9076653869361651925142) (lf 69825498701915) (lf 3326269)) (node (lf 15235113123) (lf 106115691389105) (lf 1892455) (lf 1409068))) (node (node (lf 110512261111941) (lf 1342130966160039970) (lf 53331750395977) (lf 17248936145)) (node (lf 1745077) (lf 106114751783081) (lf 53332287332425) (lf 1148553160883421374)) (node (lf 14966595743) (lf 864792845361676440) (lf 140202833862815) (lf 3342667)) (node (lf 55528894341157) (lf 11953940561512800755716) (lf 1908841) (lf 109964048269376))) (node (node (lf 918828891648401540) (lf 33538124849165) (lf 5839167571) (lf 1007699)) (node (lf 118208171548823) (lf 3557187603) (lf 119311307448473) (lf 3326217)) (node (lf 10625756950164884619280) (lf 69823216672799) (lf 123709890896033) (lf 3178861)) (node (lf 125906229502117) (lf 127008023060679) (lf 128108608430249) (lf 123159664394326)))) (node (node (node (lf 1089541) (lf 127005338443943) (lf 8560262142083443769480) (lf 59930565189677)) (node (lf 11879456905) (lf 7449485359) (lf 14564368581) (lf 8523800631)) (node (lf 1269907) (lf 34638307680295) (lf 1567305453124927564) (lf 3211559)) (node (lf 6644080675) (lf 9371810785588483047582) (lf 55531981545509) (lf 1245208))) (node (node (lf 40134925950981) (lf 468400752277356552) (lf 7315497029) (lf 69826438291503)) (node (lf 14295441555) (lf 26941189365801) (lf 9076798002144061472918) (lf 69826438225983)) (node (lf 2214846491) (lf 106115288719541) (lf 69825498701855) (lf 3350935)) (node (lf 29139809902627) (lf 1153027620231119024) (lf 4353927054535982596134) (lf 109963242962996))) (node (node (lf 110512261243017) (lf 15772000427) (lf 1513262256791060496) (lf 15906513073)) (node (lf 30238247673875) (lf 97318390276241) (lf 48933972287513) (lf 17248821441)) (node (lf 12819095703) (lf 11946770586) (lf 1144037465621479582) (lf 3342673)) (node (lf 88255274414894044026257412) (lf 125907571875973) (lf 7047274569) (lf 116561655005256))) (node (node (lf 1302673) (lf 3984712917445207425036) (lf 5839151123) (lf 679987)) (node (lf 819742003801809042) (lf 1482931) (lf 977398781112287384) (lf 3162383)) (node (lf 15100813471) (lf 12953575607) (lf 9445746397716005126304) (lf 3211631)) (node (lf 8412526040113556504708) (lf 1646665) (lf 15638012073) (lf 125359358771296)))) (node (node (node (lf 2483134469) (lf 127005875298467) (lf 876635) (lf 1639370194860736556)) (node (lf 7674638256168252833928) (lf 7449600047) (lf 47834326425623) (lf 17114783975)) (node (lf 14698111123) (lf 279253416822489110) (lf 14832853205) (lf 3195179)) (node (lf 3615787041520735256611) (lf 35738356162593) (lf 468429893160960036) (lf 109962437656616))) (node (node (lf 40134926082057) (lf 97318121808009) (lf 14027432133) (lf 17114718443)) (node (lf 1253509) (lf 26941055115281) (lf 48934106603593) (lf 572024230268092478)) (node (lf 2080595991) (lf 101717107875993) (lf 12913153249393756520478) (lf 3227975)) (node (lf 55528894275619) (lf 1153027619828400288) (lf 131407277777095) (lf 1474612))) (node (node (lf 1207006482650996740) (lf 1053937981860438178) (lf 123709085556881) (lf 1153052362329948336)) (node (lf 47832447000599) (lf 11879686289) (lf 6510288921) (lf 3227907)) (node (lf 35736342749209) (lf 173726931255340) (lf 436900847076180048) (lf 3195229)) (node (lf 125905692565667) (lf 1026932878649892996) (lf 7047258153) (lf 126457259802696))) (node (node (lf 1187857) (lf 97318390292621) (lf 14698586323) (lf 2023603)) (node (lf 48380659310614) (lf 12282388643) (lf 6241869907) (lf 3293455)) (node (lf 10805780625) (lf 106115691372719) (lf 6913040483) (lf 3342703)) (node (lf 30239724216359) (lf 57729259986953) (lf 7315742763) (lf 1884262))))) (node (node (node (node (lf 286725) (lf 10846928735012546469922) (lf 3837319128084159971336) (lf 16040960235)) (node (lf 3288473609) (lf 8707655931444491223180) (lf 981902380739747986) (lf 2023543)) (node (lf 88520954929289) (lf 33538661834789) (lf 14832853203) (lf 3277083)) (node (lf 15101075617) (lf 12819292335) (lf 15504023779) (lf 94568200896536))) (node (node (lf 13221568645) (lf 1384489) (lf 15705260236) (lf 15906676909)) (node (lf 369322658980085779) (lf 12819226795) (lf 4353854988144777674774) (lf 16577650871)) (node (lf 1810587) (lf 105015642742935) (lf 1008927827197329612) (lf 3195197)) (node (lf 11476983971) (lf 292768064666468384) (lf 1044961022799544484) (lf 105564659515436))) (node (node (lf 110510650499205) (lf 8560118009301034123400) (lf 15906611405) (lf 16040960177)) (node (lf 14295670937) (lf 97318524526761) (lf 53332287348761) (lf 1153061708850118846)) (node (lf 3468267126628559306774) (lf 864792845495992472) (lf 123710025195679) (lf 3244363)) (node (lf 55528894308389) (lf 55531042086981) (lf 9076843046387410583718) (lf 123157516910646))) (node (node (lf 11610988677) (lf 33538393350181) (lf 15101206673) (lf 974931)) (node (lf 10256777044239291965458) (lf 1466419) (lf 123709622509721) (lf 3178761)) (node (lf 53330676293657) (lf 69823350956079) (lf 123710025179345) (lf 3277151)) (node (lf 99517145063557) (lf 179226167279687) (lf 128108608659625) (lf 126458065109076)))) (node (node (node (lf 1335429) (lf 100616656707747) (lf 7969930299079227113608) (lf 15772442795)) (node (lf 5436219409) (lf 1433647) (lf 50583441154130) (lf 974903)) (node (lf 1269787) (lf 4026966052) (lf 1810525) (lf 3195173)) (node (lf 123708011454609) (lf 17114325151) (lf 15504007331) (lf 116558433779736))) (node (node (lf 13221798021) (lf 468400752277372964) (lf 7315529805) (lf 1957999)) (node (lf 14161240211) (lf 16040583343) (lf 8191327264458147414166) (lf 69827243663455)) (node (lf 1810573) (lf 9076626847213796245654) (lf 53332690034719) (lf 3211583)) (node (lf 8338730055520019054755) (lf 141300197744817) (lf 61029808365639) (lf 139649520484396))) (node (node (lf 92919001391241) (lf 96218878664867) (lf 53331750395921) (lf 17248936113)) (node (lf 14295670917) (lf 11879702697) (lf 6510288981) (lf 17249067233)) (node (lf 10671579287) (lf 12752142506) (lf 140202699612375) (lf 3178833)) (node (lf 55528357404677) (lf 117111747322053) (lf 7047274597) (lf 123158187999296))) (node (node (lf 253969) (lf 59927477723173) (lf 6107603027) (lf 1007667)) (node (lf 118209782161559) (lf 3691405347) (lf 123709622395033) (lf 3178765)) (node (lf 10625756967207516225552) (lf 11732417495893667069982) (lf 9445746397716005191888) (lf 3195245)) (node (lf 125905692565637) (lf 14362935495) (lf 15638241481) (lf 125358687682646)))) (node (node (node (lf 872488965) (lf 127005875314855) (lf 8560262142083443753096) (lf 59930162339885)) (node (lf 14026940553) (lf 4228243499) (lf 990910679573217476) (lf 7986798679)) (node (lf 1794203) (lf 34638307680279) (lf 1567303803656110156) (lf 3227943)) (node (lf 2886000675) (lf 1581121) (lf 57731139018789) (lf 139648178307096))) (node (node (lf 22541666230281) (lf 97318121824421) (lf 7315628109) (lf 1648378493627318318)) (node (lf 1482899) (lf 35737416622125) (lf 9076798001593970114710) (lf 572024230805094494)) (node (lf 2214846487) (lf 101717107974313) (lf 69825364451415) (lf 3178821)) (node (lf 55528088969251) (lf 1153027620231119008) (lf 4353900032388126785574) (lf 116560312827956))) (node (node (lf 756688309946753156) (lf 11745452195) (lf 14027432137) (lf 1153052362330144976)) (node (lf 47830433718291) (lf 11879686313) (lf 5973385241) (lf 3162371)) (node (lf 14966579351) (lf 35738221977645) (lf 1144036915530088606) (lf 3227987)) (node (lf 95119098552483) (lf 125908377247941) (lf 7047274537) (lf 117661166649416))) (node (node (lf 1433745) (lf 3984766962290204688396) (lf 6107586579) (lf 549504032302579762)) (node (lf 963857191877664914) (lf 12148170915) (lf 1008925627771322520) (lf 3211535)) (node (lf 106113677910169) (lf 12953575599) (lf 9445746397715736690848) (lf 3244399)) (node (lf 1368103) (lf 44535120453701) (lf 1049465172316979368) (lf 126458870415456)))) (node (node (node (lf 4630618117) (lf 127005875364007) (lf 181426532859980) (lf 15906726117)) (node (lf 1204243) (lf 11879702695) (lf 52232641372183) (lf 17114783959)) (node (lf 1319067) (lf 531458844581576742) (lf 123709890928845) (lf 3309867)) (node (lf 11208532131) (lf 35738221944865) (lf 486444291670442020) (lf 116559507521576))) (node (node (lf 9740061028098951421956) (lf 6789194545579406164104) (lf 14832771277) (lf 17114718439)) (node (lf 1482905) (lf 35737416605713) (lf 5973401685) (lf 572022031244836926)) (node (lf 6375596059) (lf 106115288703145) (lf 12913288357932669026334) (lf 3260743)) (node (lf 29140078370853) (lf 1613893) (lf 131407143297191) (lf 139650057355316))) (node (node (lf 9731940485) (lf 1417261) (lf 14027432081) (lf 1153052362061512880)) (node (lf 47832446984211) (lf 106114751733905) (lf 5973286937) (lf 3252619)) (node (lf 53328528793625) (lf 1564735) (lf 436900847076180000) (lf 3244381)) (node (lf 125906229436579) (lf 1026937276696404100) (lf 57731139051561) (lf 1638472))) (node (node (lf 1140957193) (lf 130303739125925) (lf 14295916691) (lf 1859795)) (node (lf 48380189523976) (lf 12282388627) (lf 8255152219) (lf 3326223)) (node (lf 12953329817) (lf 106115691372703) (lf 7181475939) (lf 3252619)) (node (lf 56628003282983) (lf 44535120437257) (lf 7449960547) (lf 2080894))))) (node (node (node (node (lf 286739) (lf 10847144907794660253730) (lf 3837319128084159954952) (lf 15906726115)) (node (lf 5435957257) (lf 1062946280693907596) (lf 1744981) (lf 1040503)) (node (lf 14564139161) (lf 32988906012708) (lf 14967070875) (lf 3326235)) (node (lf 106113677861009) (lf 12819292319) (lf 15772459235) (lf 98966247473176))) (node (node (lf 13221601413) (lf 22542605918217) (lf 1679437) (lf 15906480301)) (node (lf 1237139) (lf 16040452267) (lf 122609976631447) (lf 8523833451)) (node (lf 14832328845) (lf 7010591510958326464662) (lf 1826911) (lf 3244349)) (node (lf 12013854883) (lf 35738289045536) (lf 1062975421309026468) (lf 109962706092076))) (node (node (lf 92919001325701) (lf 8560118009301034107016) (lf 8707854109071898083468) (lf 17248936169)) (node (lf 1482885) (lf 106114751783085) (lf 5973401673) (lf 1153061708849987774)) (node (lf 10805829783) (lf 833265998702641304) (lf 140202833862871) (lf 3260747)) (node (lf 55528088969221) (lf 55531042021381) (lf 9076870068535266164902) (lf 1490998))) (node (node (lf 13758472325) (lf 59926672416805) (lf 1008921229187940496) (lf 974899)) (node (lf 100615582834835) (lf 3691421747) (lf 119311441666201) (lf 3211529)) (node (lf 53330676293649) (lf 69823350956063) (lf 123709890961617) (lf 3318163)) (node (lf 125906229469349) (lf 179227241021511) (lf 15638257865) (lf 1736788)))) (node (node (node (lf 1335443) (lf 127004935774371) (lf 8560226109437932765320) (lf 1071986469458690218)) (node (lf 2951695242168969035784) (lf 3288719399) (lf 48384216547396) (lf 8523800679)) (node (lf 155037179559963) (lf 101167217918116) (lf 53332555817045) (lf 3227941)) (node (lf 1335331) (lf 140200551833775) (lf 15772442787) (lf 117657945423896))) (node (node (lf 1122313) (lf 468396903785332744) (lf 5436448781) (lf 69826438324327)) (node (lf 1253523) (lf 8781505959783715651750) (lf 9076798002144061571222) (lf 69827243663423)) (node (lf 120957017735308) (lf 9076653869361651826838) (lf 69825498701911) (lf 3244351)) (node (lf 1351717) (lf 106115288670369) (lf 61029808136231) (lf 100067638165556))) (node (node (lf 110511187435657) (lf 11745468587) (lf 53331750363153) (lf 16040730801)) (node (lf 954862087250788484) (lf 12953460911) (lf 53332287332377) (lf 17249067201)) (node (lf 12819095707) (lf 12752142490) (lf 1144037465621479638) (lf 3211601)) (node (lf 55528894275589) (lf 125907840344261) (lf 57731273498697) (lf 1572928))) (node (node (lf 385055) (lf 2213825486369090469900) (lf 5704933395) (lf 811091)) (node (lf 118209782145171) (lf 3691405331) (lf 1008925627905638600) (lf 3195149)) (node (lf 10805829785) (lf 11732696719620923834398) (lf 8302034753247350751392) (lf 3309933)) (node (lf 125906229436549) (lf 15436677319) (lf 15638241449) (lf 126458199326806)))) (node (node (node (lf 2483101701) (lf 100617059360931) (lf 745549) (lf 1639370194860933196)) (node (lf 11879587985) (lf 4228243495) (lf 1761367) (lf 7986798647)) (node (lf 10671579283) (lf 30239992635415) (lf 123709890978005) (lf 3260711)) (node (lf 3422871587) (lf 35738356260913) (lf 486445941139456068) (lf 94569274638376))) (node (node (lf 40133852274697) (lf 92919941079177) (lf 6241755149) (lf 1648386740300103726)) (node (lf 1745043) (lf 35737416622121) (lf 1777753) (lf 572024230805094462)) (node (lf 4228128799) (lf 106115288719529) (lf 52232909938719) (lf 3227973)) (node (lf 29140078338083) (lf 1153027620231053472) (lf 4353927054535982366758) (lf 117659824472116))) (node (node (lf 900803498022609028) (lf 15772016811) (lf 114912724066449) (lf 1153052362330144944)) (node (lf 30238650343447) (lf 106114751766673) (lf 6510288969) (lf 3187075)) (node (lf 8191210140627843104918) (lf 173727132655668) (lf 1843297) (lf 3293523)) (node (lf 99517145063587) (lf 125908377182341) (lf 57731273269289) (lf 123158724870216))) (node (node (lf 1433759) (lf 3984766962290204639244) (lf 12470404365078758055954) (lf 2023651)) (node (lf 1253401) (lf 12148170899) (lf 1794139) (lf 3244303)) (node (lf 123705863954585) (lf 12953575583) (lf 9445746396616225063072) (lf 3285391)) (node (lf 30239321546787) (lf 40136939708425) (lf 1925227) (lf 1835104)))) (node (node (node (lf 4630814725) (lf 819750800968704162) (lf 1794253) (lf 15906726061)) (node (lf 1812127763) (lf 12819243183) (lf 4353854988144777773126) (lf 17114783927)) (node (lf 10805797005) (lf 531458844581576726) (lf 15101305045) (lf 3178801)) (node (lf 11476967587) (lf 292768064666468384) (lf 486445941139210276) (lf 126455112319016))) (node (node (lf 9740205143287027277828) (lf 8560118009301034123428) (lf 14832738501) (lf 16040911023)) (node (lf 1745049) (lf 35737416572945) (lf 48934106603545) (lf 141304358953151)) (node (lf 4228112407) (lf 106115288703129) (lf 12913288357382577635358) (lf 3342663)) (node (lf 24741763391493) (lf 55530505183301) (lf 9076870068535266394310) (lf 109963377180726))) (node (node (lf 95117487743109) (lf 26941055131685) (lf 15101206729) (lf 1153051262549885104)) (node (lf 47832447049751) (lf 12953460905) (lf 123709622509781) (lf 3285391)) (node (lf 53330676293663) (lf 35738356211759) (lf 436900846807679008) (lf 3277149)) (node (lf 99517413531813) (lf 1026937276964839556) (lf 7047028777) (lf 139651399532616))) (node (node (lf 2214731789) (lf 130303739076749) (lf 14698602707) (lf 1859763)) (node (lf 396334361072549896) (lf 1466531) (lf 6376087635) (lf 3211543)) (node (lf 15100813465) (lf 140200686117047) (lf 6778806307) (lf 3187075)) (node (lf 56628540153895) (lf 57729796874249) (lf 8255299691) (lf 56628540153895))))) (node (node (node (node (lf 141839281831940) (lf 10847144912193109418018) (lf 128107668906121) (lf 15906726059)) (node (lf 3288604689) (lf 1062944631225090188) (lf 51132995625029) (lf 974951)) (node (lf 119309428007049) (lf 4026966066) (lf 14698569883) (lf 3178785)) (node (lf 123705863905425) (lf 17114325175) (lf 15369789603) (lf 100065759117336))) (node (node (lf 1351813) (lf 26940786647049) (lf 5436448837) (lf 130307497500845)) (node (lf 1728659) (lf 12819226791) (lf 122609976533143) (lf 8523833435)) (node (lf 1319053) (lf 9076653869361651925158) (lf 53332690034775) (lf 3277117)) (node (lf 15235080355) (lf 35738154827808) (lf 1062977070777794724) (lf 123156845821996))) (node (node (lf 110511187370117) (lf 1400875) (lf 1712209) (lf 16040927409)) (node (lf 1745029) (lf 11879702701) (lf 5973401625) (lf 1153061708313116862)) (node (lf 12819112095) (lf 864792845495894168) (lf 123710025162911) (lf 3293515)) (node (lf 29140078338053) (lf 11953868503918762827780) (lf 9076870067985174806694) (lf 139650191573046))) (node (node (lf 13758734477) (lf 59927477755949) (lf 1728595) (lf 1007715)) (node (lf 100615985504407) (lf 3557187619) (lf 123709622493385) (lf 3227913)) (node (lf 10625612834976808763408) (lf 69823216672815) (lf 123709890961569) (lf 3342687)) (node (lf 125905424130181) (lf 179227241136199) (lf 15638257833) (lf 139652204838996)))) (node (node (node (lf 10872832132) (lf 100617059377319) (lf 8560262138234951729288) (lf 1941613)) (node (lf 14026940557) (lf 4228259887) (lf 50583441154116) (lf 8523800663)) (node (lf 1302683) (lf 1499191) (lf 53332555767885) (lf 3309861)) (node (lf 2617548835) (lf 140200551833759) (lf 1876069) (lf 123155503644696))) (node (node (lf 22541666164741) (lf 468400752277372936) (lf 6241755205) (lf 69826438324271)) (node (lf 12147957907) (lf 1450033) (lf 9076770979996205891734) (lf 69827243532351)) (node (lf 1302559) (lf 9076653868811560468630) (lf 53332690001951) (lf 3277119)) (node (lf 24741763391523) (lf 869299194036617376) (lf 4353927054535982596166) (lf 105565196386356))) (node (node (lf 110512261177481) (lf 11611234467) (lf 1513254010118275088) (lf 17248919785)) (node (lf 1237015) (lf 106114751766697) (lf 5973385289) (lf 141304358772929)) (node (lf 14966579355) (lf 12752076954) (lf 1008928926708973726) (lf 3244369)) (node (lf 88255274378863047984037892) (lf 125908377215173) (lf 57731273498665) (lf 139650862661696))) (node (node (lf 148437157003280) (lf 3984766962290204688420) (lf 6107619411) (lf 811059)) (node (lf 118209782210711) (lf 12282405043) (lf 1008925627905638552) (lf 3244301)) (node (lf 12953329823) (lf 11732696719070564040734) (lf 9445746397716005191840) (lf 3162479)) (node (lf 6641602578041397330052) (lf 15436792007) (lf 128108474212521) (lf 1753174)))) (node (node (node (lf 4630585349) (lf 127005338427555) (lf 876621) (lf 13429720636300764741676)) (node (lf 14027202705) (lf 7449468967) (lf 52232641470487) (lf 7986667575)) (node (lf 14698143899) (lf 34638307581975) (lf 15101305051) (lf 3309863)) (node (lf 3422904355) (lf 35738356260897) (lf 486445941139456036) (lf 100066832859176))) (node (node (lf 40134926016521) (lf 128104447402149) (lf 7315496973) (lf 16040943847)) (node (lf 14295670931) (lf 35737416605737) (lf 53332287348821) (lf 572024230804963390)) (node (lf 6375612447) (lf 106115288719513) (lf 69825364418591) (lf 3211591)) (node (lf 55528357404707) (lf 9445602264933327044768) (lf 4353927053985891008550) (lf 123157382692916))) (node (node (lf 900812294652502148) (lf 15771984035) (lf 15101206733) (lf 1071986469257216176)) (node (lf 47830836387863) (lf 12953460909) (lf 53332287234073) (lf 3195139)) (node (lf 1318945) (lf 173727132655660) (lf 53332690051105) (lf 3178845)) (node (lf 125905424130211) (lf 954875284611965060) (lf 7047258185) (lf 125357748158536))) (node (node (lf 11678236816) (lf 97318390292645) (lf 14430150867) (lf 2023635)) (node (lf 18143619768329) (lf 1499315) (lf 6376104027) (lf 3260687)) (node (lf 123708011454623) (lf 17114341567) (lf 1859683) (lf 3309935)) (node (lf 56627600613411) (lf 44535120453641) (lf 7449976939) (lf 1867876)))) (node (node (node (lf 1122437) (lf 1035923583082487970) (lf 1925325) (lf 130307900350637)) (node (lf 3422740499) (lf 16040468655) (lf 4353854988144777773078) (lf 16577781975)) (node (lf 14832378011) (lf 531454995955236886) (lf 15101305037) (lf 3211569)) (node (lf 12013838499) (lf 35738289143856) (lf 1062977070778040516) (lf 1376296))) (node (node (lf 9740205152083120300036) (lf 8560081976655523119240) (lf 15906480325) (lf 17114718383)) (node (lf 12147957893) (lf 11215841098488869093392) (lf 53332287348809) (lf 140203773386943)) (node (lf 6375596055) (lf 101716973658265) (lf 123710025195735) (lf 3162443)) (node (lf 55528357437477) (lf 55531042054213) (lf 9076870068535266394278) (lf 116560447045686))) (node (node (lf 11611021453) (lf 33538393350187) (lf 123709085524113) (lf 1007735)) (node (lf 10256632915856673923090) (lf 11879653521) (lf 119311441764553) (lf 3326211)) (node (lf 35736342700049) (lf 35738356211743) (lf 436899747296051232) (lf 3211615)) (node (lf 95119098552453) (lf 1630279) (lf 15638257893) (lf 117661971955796))) (node (node (lf 5435957261) (lf 792728653582860428) (lf 14430134419) (lf 1728691)) (node (lf 48380659310600) (lf 1466515) (lf 8255168603) (lf 3227927)) (node (lf 12953329809) (lf 140200686117039) (lf 7181492323) (lf 3219847)) (node (lf 56628540137507) (lf 3837319128084159971396) (lf 7449960491) (lf 56628540137507))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f823fec3cf0925 0x1e323ffc7df0982 0xc72400c4c109b2 0xd7c401c49f0ce2) (w 0xc6a402c0dd0a5e 0x201e0fe85b10cde 0x90a404c19d001d 0x3a405c5e70426)) (q (w 0x1da0f1c1d503c6 0x1f420b8c18102e2 0x1df438e480d817a 0xafe03782bf0de2) (w 0xee238ec38b00ed 0x1b8436f480f8682 0xb7c32d46df800e 0x1dec3a1481188c6))) (q (q (w 0x204e003841b0db2 0x1b6240ac2e5060d 0x1bca36cc0070db6 0x1c03786d70efe) (w 0x205e0df85968db7 0x120434048198af2 0x207602f82889037 0xe8240fc4630ae1)) (q (w 0x70c182482182c6 0xb7c02582429047 0x201e34a8806904b 0xc6a413c3bb0919) (w 0xb5c1da482983fa 0x20b60d182209057 0x1bea417c1bb0609 0x1cf4370c06f0dc2)))) (q (q (q (w 0x16c4337831e8df7 0x43c1a648318d2a 0x1bc43be86e29067 0x1f6241ac06f007e) (w 0x61c03b48378ba6 0x20ee178830c9073 0x16c241ec4c70fa5 0x11dc257483f83fa)) (q (w 0xcac0a880f29083 0x1dfc3a04843864e 0x2116037841b0de6 0x196a38ac7750e29) (w 0xb7432a484785ba 0x212e058800e9093 0x1c62426c45d0821 0x17bc11f47198efe))) (q (q (w 0xb743d1484f83c2 0xcec11d47a385a6 0x12b2428c2cf03ba 0x11a424648538d36) (w 0x212a42bc4bb10ab 0xbcc18648598b0e 0x21760ea830c90b7 0x914121819b03e1)) (q (w 0x217e164807683e3 0x1da430c3790649 0xc920a3c29d028e 0xcb214ec20b05f2) (w 0x21841bc88638cf2 0xdd403b4861841e 0x219e172830890cb 0x21a61be869d0d85))))) (q (q (q (q (w 0x21ae2bc85cb0b31 0x21b610582f90655 0x912437c3cf0b45 0x12ba438c2cf03ba) (w 0x1cea439c3e90d3e 0x18ec361473b8eea 0x21de109824090eb 0x21e60ee82d30489)) (q (w 0x91243dc1d70481 0x1ea243ec2d303c2 0x83c03b487f86a6 0x220e1b883289103) (w 0x2216121819b0489 0x9b413a85f90491 0x83c1c183248bf3 0x22261c38328910f))) (q (q (w 0x2192445c52d0d6d 0xe141a6486586e6 0x223e17b888d821e 0x1b12448c24f06a1) (w 0xeba449c5450d36 0xe2438e489585ba 0x225e08781548e3b 0xd2a44cc69d0651)) (q (w 0x1d0420d489b8706 0x227e2c385a0913b 0xca2450c0c90f15 0x188c2d348a38d46) (w 0x21c2453c1e1114b 0xa9c12148718676 0x226e126889a9153 0x1ada447c88f00ee)))) (q (q (q (w 0x1ae2455c6650cd6 0x123232fc6bb0cbe 0x1aee18386b98ce2 0x2141ff48ad89a2) (w 0x11a424f48af8802 0x17dc2fd85949163 0x20c04083a49167 0xfbc2f483ea916b)) (q (w 0x22e63bf86d6916f 0x106a45dc5790b2d 0x1da36ac6d50e7e 0x1da14fc095053e) (w 0x167a45ec2e1059a 0x1da45fc61b0b0a 0x11f425442cb8596 0xf542d148c18a7e))) (q (q (w 0x17842d148c383ce 0x124a462c583079e 0x1dd439748c787a6 0x1bc1b7872f8dee) (w 0xbdc1b8834c9193 0x7f42ea822c9197 0x233e0fe822a919b 0x178c11e48d18b9e)) (q (w 0x20a634a882891a7 0x1a7c1f485e10b85 0x3ac19548d58b06 0x20e60ba883891af) (w 0x168a46cc0cf01f1 0x136c07d48db87a2 0x19c14448dd8072 0x106c36e874491bf)))))) (q (q (q (q (q (w 0x1d160de82308dbb 0x8ea470c20b064d 0x178c2d048e38206 0x3ac19c832891cb) (w 0x23a601c80fe91cf 0xd6c19348eb89a2 0x23be1df848e91db 0x23c62cc866d0919)) (q (w 0x23ce266816301f1 0x106a47ac4690911 0x3b419547438e86 0x23de2ef85a081db) (w 0x23e60f2833b0619 0x23ee1e685eb0b3d 0xc9a47ec4690915 0xadc1d348ff8426))) (q (q (w 0x240e2bc85ae9203 0x1da379c6f300dd 0x16ca482c2d5058a 0x1a5c18e490787c2) (w 0x82c421490981b2 0x242e0fb85b29087 0xc24486c6710915 0x24460e18866921f)) (q (w 0x244e06a80d10db5 0xc3248ac6690915 0x113420149178cf2 0x246e172831e9233) (w 0x106a48ec1f3065d 0xcd443047498e92 0x1a6431d85bc90c3 0x1b9e3bd86e6923f)))) (q (q (q (w 0x90a490c0d101f5 0x1dec39a492380a2 0x1df436980068e6b 0x11bc293849c8da7) (w 0xb7c0278242924b 0x24a60d68866924f 0x24ae0e9824f04fd 0x1a02496c60904b1)) (q (w 0x2434183492f8d46 0x247e2c1891e921b 0x1282498c665060d 0x16142d0493388d2) (w 0x12c04c49358c36 0xe341c78076926f 0x217e16d885e871f 0x6ec49cc2e50609))) (q (q (w 0x20de41b87989277 0x20dc2ee85d10f39 0x20de1dd84088f3b 0x24f61bd837900ed) (w 0x10ee21e843b0811 0x10f628185010951 0x24fe22186030845 0xc9a4a0c65b0cba)) (q (w 0xdc41d94943841e 0x22024a3c337128b 0x2206194832701ce 0x252623484bb0911) (w 0x252e2f2863b0cb5 0x1f024a6c2e50635 0x1fa23e0c6890d16 0x20a24a7c4cb0976))))) (q (q (q (q (w 0x134c3c7495185ca 0x1dd437b478f8996 0x1cbe397806e8def 0x1dd634f83e90961) (w 0x12c2385c77f0e15 0x1c1a255c4ab0cee 0x59c258c6f10efa 0xfcc24e416780de)) (q (w 0x12c403747078ab2 0x14dc29988448963 0x254e1a283b88a67 0x1a024aac6790695) (w 0x9441a541a5834a 0x243a4acc2f712af 0x3bc194495b89a6 0x1dfc3b8495d8d46))) (q (q (w 0x1d0620d86330e82 0x1ada4afc45f0ad9 0x93c1a549618a4a 0xb64163807692c7) (w 0x25963378308858f 0x1da430b49678b2e 0x185e20d873f0efa 0x51a39fc66f0b2d)) (q (w 0xefc2ce4147812a 0x25a60fe822c8ed3 0x1a4b5c0410475 0x36418f46d78dae) (w 0xdae397836a92db 0x1bf2397c69d0d91 0x1ba003c0071172 0x36424f46f78dee)))) (q (q (q (w 0xfa42de48b988d2 0x15e42d8496f8d3e 0xdf436683b692e3 0xa96152892c92e7) (w 0x20b23ffc94f0ffd 0xe1c397482d8542 0x21f62f6887c8e5f 0x226a443c2f7110d)) (q (w 0x172c45d489b85ee 0x249e2f889269177 0x22e2496c4d301fd 0x173c40c48b9897a) (w 0x201634b88049033 0x2202447c2f7111d 0x12fc38348818672 0x1bd637a806e8e0f))) (q (q (w 0x1ba378c6f100dd 0x1d1c20d406f8df2 0x1be63a984748837 0x1dba23ac75508e9) (w 0x1df437847478efa 0x1bb63bf86ec8de3 0x1d62391c77f0e45 0x1dfc3b547538efe)) (q (w 0x1b5e3bf86d68eab 0x1ce23acc77f1139 0x1dec37f47398ef6 0x1c363bd870c8dff) (w 0x1be2389c77b0e25 0x1d9403746f98ef6 0x106e3b2841a80df 0x1ba223ac76508e9))))))) (q (q (q (q (q (q (w 0x1cc438246e98e62 0x1ca639887288e0b 0x108a398c6971171 0x1dae14287658c3a) (w 0x17123b7c119001d 0xc722e0c5c10cea 0xbf41a845c585ca 0x1df633c834c8ef7)) (q (w 0xd32020c0410131 0xba436c476f8ede 0x44c465477f85ce 0x1342308098913b) (w 0xbfc17e800e929f 0x12b434f83ec92eb 0x13543c449778956 0x136c3c6497989b2))) (q (q (w 0x20f43c4478d898a 0x14fc284478d8f1a 0x136c3ee483d8232 0x255c21147938f26) (w 0x93c10f495785fe 0xc9419486a10696 0xd041d7497b85ee 0x39c4bd497d859e)) (q (w 0x25f41d782c5120a 0x8ea4bdc371066e 0xe0c03b804b05a2 0x19d4195832701ce) (w 0x93c0e9820b0356 0x1b2c2ba497d85ee 0x6fc118497f88c6 0x168421f83d69303)))) (q (q (q (w 0x1bec1f3443f8b46 0x7d40d7822c9307 0x7e40fa8912930b 0x2626179800e930f) (w 0x262e03787770c65 0x28a4c6c46d0915 0x8b2051c46d01a2 0x58407f498f805e)) (q (w 0x14c442249918066 0xefc47849938a52 0x16ca4cbc5db132b 0x7f42e789998af2) (w 0x1ce41f2499b8d2a 0x1a3c445499d8dea 0x143428787489117 0x26861df8598933f))) (q (q (w 0x3ea46dc1ed11b5 0x173c2cb49a3819e 0xd9437a49a58af2 0x14c407149a786c6) (w 0xf7c31585bc9353 0x7cc067832e9357 0xecc1bd8904935b 0xb407f49af8772)) (q (w 0xf342f0859e9363 0x11ac286848a9367 0x26de3898206936b 0x5aa4dcc00b0199) (w 0x4dc35b416b8962 0x10bc1e449bb826a 0x1b5c236848b091a 0x26f637886f30e66))))) (q (q (q (q (w 0x11a4236800701c5 0x26fe29680e2800f 0x270623584f70915 0x270e0ac813f01f1) (w 0x271615e815f0749 0x8aa4e3c75f0a71 0x10bc28849c9855e 0x14e423488570916)) (q (w 0x1bc437b87570ec6 0x1d7428845399382 0x10bc24649cb8dba 0xbc07f49cd8916) (w 0x10a4213848e939f 0x274e295855a93a3 0x156a4eac5810b65 0xe411649d78a1a))) (q (q (w 0x276e14886b493b3 0x2cc4eec0c5001d 0x8ac00a822e93bf 0x272e4e689ca93c3) (w 0x3fa4f1c9c10916 0x279e01989e582be 0x24724f4c6d9134d 0x27a248ec22b06b6)) (q (w 0x27a617382e90382 0x56c4f5c13d01f1 0xbbc198830c93db 0x27c60d9859693df) (w 0x1bca4f9c1c312cd 0x1eb24fac36906ce 0x58c1d349f78d16 0x27ee22e857093f3)))) (q (q (q (w 0x8c24fec6891161 0x19c22249ff8572 0x280e14b822e9403 0x281601781c50461) (w 0x10de136843700b1 0x1bd2503c5870b49 0x261c18e4a0982be 0x7d411549878636)) (q (w 0xbc3a24a0b835e 0x282e50586d90e8b 0x27924a2c3311289 0x11f434049e5916a) (w 0x160c2f085a0941b 0x27c62be89f0941f 0x7b40ed80b3001d 0x284e01c84029423))) (q (q (w 0x1f4244cc37d1131 0x57c1d34a1589b6 0x18bc35a4a17857a 0x286e04380fe9433) (w 0xb0220dc41b0ed9 0x38c07e47218e42 0xf140e288f0943b 0x28860f4830c943f)) (q (w 0x288e15a8363073d 0x28963a1857d0db1 0x16ca513c6390d81 0x4cc4754a298cda) (w 0x7441164a2b91ba 0xa5c148822a945b 0x28c62368672945f 0x28ce099813f0ab5)))))) (q (q (q (q (q (w 0x123251ac57b102d 0x17ec3394a3788da 0x28ee25e88fc9473 0x122242ac4bd10a9) (w 0x87251ec5950cda 0x26ac3594a3f8552 0x1aca4d5c68f093a 0x1ada520c68f0a5a)) (q (w 0x8ba521c3610d22 0x3641904a4583fa 0xbac17686d6948f 0x1d0c29a86f485d7) (w 0x292e17d800e9493 0x95c0d54a4d85f2 0x11bc2388812949f 0x28d63088a3494a3))) (q (q (w 0xf62529c66b0d69 0x295624983d98052 0xf8a52bc45d0825 0x16c42d781fb0df6) (w 0x29660e185988df7 0xf8c52dc7390e85 0x70c4b28a5894bb 0x220e17b888292cb)) (q (w 0xb2a205c3bb0815 0x68c12c42cb85be 0xbfc088834c85bf 0x258e17e896294b3) (w 0xc2252fca59001e 0xa8416f4a61839a 0x298e229844485bf 0x299636b873707c5)))) (q (q (q (w 0xd7c533c15d0741 0x29ae2c185c294d3 0x210e17983331085 0xe92536c6b10ab9) (w 0x14b42ac4a6f82c6 0x29ce1f085ae94e3 0x3fa53ac02b07ad 0x70c4d24a77844e)) (q (w 0x2424338849e934b 0x1aca261c0d90986 0x19b42d74a798d4e 0xb4157823a94f7) (w 0x29fe06784aa94fb 0x102e2cc802d0815 0x124a540c6a71089 0x11a424e4a8388ee))) (q (q (w 0x2a063528a80950b 0x2a1e37886eb00b1 0x157253aca750b3d 0x6ec1184a898a4a) (w 0x54c05280f09517 0x16d2052c4af0952 0x9c12040f183e6 0xd944224241803e)) (q (w 0xefc4b24a8d86c6 0x2a463bf8672951f 0xc1a549c73f0609 0x211254ac6f50efe) (w 0xe9a293c52f0a4e 0x2a6615e8a9782ca 0x29a41ae81651089 0x253254dc39f074e))))) (q (q (q (q (w 0xc7a54ec3610d22 0x19c42504a9f85d6 0x7e40fa86da9543 0x2a8e0c783048db7) (w 0x22b2552c2d30ca9 0xf8424e48ad877e 0x2aa6514849c954f 0x2aae04280810ab9)) (q (w 0x2ab62a286cb0d81 0x168248fc5df123d 0x2abe2c1862303c2 0x160c46a8a3f12dd) (w 0x2ace0b780769563 0x8f246fc2d311bd 0x25ba55ac2dd0676 0x2aca55bc6370b12))) (q (q (w 0x6e436c4ab382fe 0xc1433785989573 0x21d634c88749577 0x84c3508339064d) (w 0xa4414685b0957b 0x2b0638986f4957f 0x422561c3391015 0x2322562c33901ce)) (q (w 0xce443b4ac78106 0x1b4c39983c690ef 0xefc26788f0878f 0x1dc073832c9593) (w 0xd0416d82c9127a 0x28962bd8a24865b 0x2b2e246866d0b29 0x2b360e182e90611)))) (q (q (q (w 0x283242dc1db10b5 0xa9c0d54a0d8d36 0x25842844acf8546 0x3fa4b0c4670cd2) (w 0x1aca26bc03909ae 0x1a3c29685af0cce 0x218c1924ad187c2 0x79c0eb800e864b)) (q (w 0x3b617d80ec90c7 0xf72547c5db151d 0x7c08440238046 0xbe410c832a87bb) (w 0x2b562a086c495a7 0x9120a5c14b01e5 0x14c435b4ad7809e 0xdfc31f86c295b3))) (q (q (w 0x2b76151825895b7 0x113a56fc0b7001d 0xbcc42e4ae18e96 0x2b8e0f3824490bb) (w 0x18c435a4ae58092 0x52a573c68d06c6 0x6d436c40a98152 0x2ba602f812c8297)) (q (w 0x2382514ca290941 0x8412148e185f2 0x120c3404aeb847a 0x2bbe1c386c295db) (w 0x5461958151064d 0x14b444586690939 0xef41e0881295e3 0x17342bc890695e7)))))))) (q (q (q (q (q (q (q (w 0x11340b2855e920f 0x26662e6899895eb 0x2bde2c5820d0b7d 0x168c14d85830441) (w 0x7c1208029048a 0xe0c1934af98016 0x1da57dc2f7041e 0x168a4aec93d12ba)) (q (w 0x178c5354827904e 0x14b42948a5c94d7 0x2bf635180a894bb 0xc9a4b5c1df12d5) (w 0x123257fc37105ee 0x1a845354b01877e 0x29ec2504a6b8426 0x1dbc56e835094f7))) (q (q (w 0xbfc00680090842 0x47c22241198232 0x9dc13d834d0132 0x47e02e802b0042) (w 0x9de2bc85cd0b2d 0x9ee1e081cd0b31 0xd42222c3e10fb9 0x17344d0476f84a2)) (q (w 0x68c10f45cd8af2 0x295e2758a569343 0x19e452c88090695 0x2ade2f28ab69013) (w 0x20f2076c6a301d9 0x12ec4fe447f88fe 0x23ee31088fa907b 0x293a4d9c5831365)))) (q (q (q (w 0x160c47b49fd85fa 0x293e34d8aac91ef 0x2b92556c6cd15b5 0xb444b54adb8bde) (w 0x28e17680a292d7 0x237a2f0c5e11561 0xce44be48df8c4a 0x210e006884292fb)) (q (w 0x29ea557c5df155d 0x13644f64a7b8d26 0x291e34b8a4693db 0x200a261c6970985) (w 0x1a3c57848038d2e 0x198e33189609563 0x14224b0c58d13f9 0x18dc30649fd8226))) (q (q (w 0x1d9256ec2510c3a 0x7f418f47658c4a 0x2602572c2e50d2a 0x12c40b445db8bb6) (w 0x260630d84228963 0xe407e4af18c42 0x1bdc38080e29607 0x2c1e303834a960b)) (q (w 0x9fa584c1130699 0x9541a54b0b849a 0x1bc3bb425586e6 0x58401980fc961b) (w 0x1adc14c86b2961f 0x2c4e03182889623 0x2b2a58ac1c90615 0x175c565c3bf099e))))) (q (q (q (q (w 0x2c6612b877a962f 0xd3a52eca5d0b5d 0x20c07f4b1b86e6 0x44c4ba8890963b) (w 0x246601b89189123 0x1daa58fc6270845 0x18323b5c2850c4a 0xe4456782ab04fa)) (q (w 0x16343bd814d111e 0x17c21188650e3a 0x2c44882fd00ce 0x58c3c8427d849e) (w 0x1dee17289088b1b 0xe9230fc61f163d 0xb1c3b5458d8b1a 0x53413e800b1122))) (q (q (w 0xbf4127834b06a2 0x76430f8286829b 0x183c0d6859684fb 0x1f1213fc28504fe) (w 0x26dc4d342879222 0x19bc330831a8ed7 0x24604880528cc3 0xc620b4c70902d1)) (q (w 0x1da18cc3210cca 0xc7a0a8c15115f6 0x14a190c2ed01a2 0x6ec1374709803e) (w 0xccc1864891856e 0x2b3e15d86f2936f 0x176a58fc7590566 0x3ac4414b218072)))) (q (q (q (w 0x16ca591c3370d46 0x77c58944998932 0x2c960fe83189627 0xc2a593c1650dc1) (w 0xaec54b4b298386 0x8ba595c9a7152f 0x6ec1854b2d83f6 0x2cc6072832a965f)) (q (w 0x662599c0cf0945 0x2b0410341998afa 0x2b0629688b0840f 0x2bf61938afd0649) (w 0xc9259ac6df0e79 0xd5a59bc1f3019e 0xbdc4734b398e52 0xbdc19548e78d46))) (q (q (w 0x148428c84229677 0x10a42ae45218fca 0x162456e44298ab6 0x2b763fc87a90b13) (w 0x1faa59ec6230f51 0x2cfe3e987df151e 0x19960e186650611 0x2d0628b847d13f9)) (q (w 0x1ff2332c6650fed 0xa42494b4389be 0x234e43188d28927 0x2d0a5a2c87f0f99) (w 0x2d1e28e8b4388ee 0x2d262af84f70a79 0x3f25a5c7670a79 0x13445804b4d82c6)))))) (q (q (q (q (q (w 0x2d3e0cd821c89a3 0x2d460f9835b0649 0x3f25a9c28f1529 0x2a3c3f24b55827a) (w 0x18fc03b4a8f8fee 0x2d6634287fa96af 0x12ba5adc3230b81 0xbdc34044af91b2)) (q (w 0xca406780fc96bb 0x1f6c01c82f7070e 0x2d7e34586830f8a 0x1f7c5b0c3e9123d) (w 0x2d7c5b087ee96c7 0x3d418083490ff2 0x1364344868716b2 0x1f343cf866502c6))) (q (q (w 0x840484b5f8fea 0xfba010c8c51296 0x104c2048021168e 0x861e7845d0bd6) (w 0x1f8a048c7df09ce 0x244270802116c6 0x247c3f640218d96 0xc8c2df409187d6)) (q (w 0x177c31d88530d8e 0x1fe423b84dd0b06 0x2442a287e50f8a 0x1a0c33286cb0042) (w 0x1a1c5af8b5901ea 0x1fba010c68b0d12 0x2d6c43a43238d12 0x17941f487750c76)))) (q (q (q (w 0x151427087c50ff2 0x1b2c34586870646 0x2cfa191cb5916be 0x18ec52740918122) (w 0x1a2424280910ff2 0x845ac83230d0e 0xbdc444402196be 0x86010879e8123)) (q (w 0xc8e17084611281 0x21a2332c5870d01 0x1fe43bac6cd0c76 0x1a2c34380210f8a) (w 0xf4c211402196b2 0x214e34387f887a7 0xcba434c0cf11e5 0xf4c2d148758152))) (q (q (w 0xbdc43a834c9113 0xbdc1974875870e 0x84c43a48c5870e 0x1a1c34187c10fda) (w 0x129c39747c18d12 0x179c31d85c1118a 0x1f043e287f90426 0x3d434586870d06)) (q (w 0x1a02010c02116b2 0x178c2c188c3149a 0x84c5758a4c894f 0x1fb634587c48f83) (w 0x16fa43ac3871125 0x28522e3c5c7116e 0x2b400748b789a6 0x51c013823a918b))))) (q (q (q (q (w 0x9021eec04507ba 0x1da4a5c3390426 0x82c43d404d809a 0xe3e1c7888090f7) (w 0x202a04bc0970ca9 0x5e403b48818596 0x293e2f38aa4942b 0x1da552c4470809)) (q (w 0x1b22575c18502e6 0x84c1964b3f8a96 0xce41098324865b 0x252c526832a968f) (w 0x843c8494b8bce 0x293605c8a5e8043 0x1f925adcb45070e 0x2d6c3e24b5f817a))) (q (q (w 0x1a2c5ac80211262 0x24c601485a28043 0x1fb4010877516b1 0x1dd6060800e8043) (w 0x1fb620088af0075 0x3a010c02110a5 0x2d6605688538172 0x2d6e58887410d65)) (q (w 0x265a5b0c15d0ab5 0x7cc4e449978386 0x21fe43f87b89393 0x1a8459d8219001d) (w 0x2b4e3508ad296c7 0x40405680b916c5 0xd4c5974105820a 0x2d960a68b5896c7)))) (q (q (q (w 0x2a125b3c2e901bd 0x27c1834b698a5a 0xd9453340df81be 0x2dae5b2887e94cf) (w 0x156c214850d0eb1 0xe7c17188ec96db 0x90c0d682af060a 0x1a8402885e910ee)) (q (w 0x171a2f4c3390426 0xd6c31583270cfa 0x84c350888b0d66 0x14b43f748778a5a) (w 0x2dbe067883c91db 0x1f925b8c0bf001d 0x20f2560c7ef1582 0x2bc5b84b738a5a))) (q (q (w 0x171e15585c696eb 0xcbc1a582a1043d 0xd4c15b839e96ef 0x2dee163828896f3) (w 0x2df619781a30695 0xe0c19282a10695 0x18c40b286f696ff 0x2cac533865f0742)) (q (w 0x299c06f87010dfe 0xd4c4484b2b86a6 0x2dde5be8b769123 0xd9411880810961) (w 0x2de40dd89011446 0x2472511c353056e 0x1ea415b8b790376 0x2d9407586a305ee))))))) (q (q (q (q (q (q (w 0x247608284e50f3a 0x2cac5c0cb650f51 0x1fe43f78ac10a5a 0x12d4242830f01ea) (w 0x2aac1184b2b8ff6 0x4145958b5e9707 0x1fd43dc879f123a 0xa844d041058f9a)) (q (w 0x24763118b7a8543 0x264a082c0bb0209 0x268635a8ae70c5a 0x2d62595c92700ed) (w 0xce459d8b7b8416 0x3ac5c2c6a31677 0xa741c28b2a970f 0x2852595c8870416))) (q (q (w 0x2cac5ac4b8982da 0xf843ed4b2b8672 0x2e3605e84ec9717 0x1fe43f78b8b0945) (w 0xa745ac48ed91da 0x1adc5a885b2971f 0x2d4624e86690cda 0x2e4636b87110405)) (q (w 0xd6c35880f10649 0x2e145958b8c81e3 0x1fc42bc8abe970b 0xabc0438adb0962) (w 0x2b6a5c6c3a1073e 0xba45c84adb8596 0x15e433985b105ce 0x1ac43578adb0fe2)))) (q (q (q (w 0x88c0088b8d06c6 0x21c15984b095b7 0xd2a5c6c3a1073e 0xb2c11d4b93833a) (w 0x1e9c5c6835b1726 0x2b6c007820b12fa 0x1f2c19c830f01ea 0x4045c24adb85ee)) (q (w 0xb4403b4101820a 0x4160e9823b0586 0x74e2f882cb1109 0x24023ddc0bb0f75) (w 0x14a44eb4b8586a6 0x2dde17b8b7693af 0x5343d4887f165d 0x22c2ae4b9396b2))) (q (q (w 0x2e5e05e879a972b 0x1ee25ccc431078d 0x17ac2044b9b8176 0x5343d34b9d879e) (w 0x2ec3db4b9f96b2 0x2e8e03c888e9743 0x1e7c05d8b930f71 0x141e28384829727)) (q (w 0x8ba5c9cb930f99 0x4f424f4ba59556 0x2ea62308410974f 0x2d425d5c38300ed) (w 0xd6c35b4b339666 0x1141eb4b518a4a 0x17b443e88df114a 0xf845994bad83c2))))) (q (q (q (q (w 0x21ec4294baf8ba2 0xce402880ad0bde 0x4245bf8a149763 0x252a50ac679111a) (w 0x84c350833901d6 0x171e2c585c69297 0x14b424f866910ed 0x2dfe073888090ef)) (q (w 0x2b025d9cb871725 0x2f459d8bb5819e 0x285259dcbb31726 0x2cec5c983390202) (w 0x2e3a50acbb3176a 0x33c4438077070a 0x2854025805111da 0x2f45d98b930672))) (q (q (w 0x23b605e87fe910f 0x292a443cbb3110e 0x2d1c569832b07ba 0xf7610986a10672) (w 0x1fbc1ee80cf10ed 0x252c05e83390ffe 0xf765c98101110e 0x22c43ea80cf1655)) (q (w 0xa723ffc339175e 0x2d640bc816d1756 0x1e9a0b6c3390212 0x1edc3e58353175a) (w 0x22437f816882f3 0x1fc40bc83a101be 0xb42008403077e 0x128406780f102da)))) (q (q (q (w 0x3d43ea85d107c2 0x14dc2348339061e 0x1f2c3db87e10ffe 0x37e0808b9307ba) (w 0x2b6a078c353173d 0x1440b680e7015a 0x2ec43f841698b96 0x14dc06f80f102d2)) (q (w 0x1f2c3f084690ffe 0xf743f487f30f6e 0x2f40808b93170e 0x37e5c98b8711da) (w 0x1a845698a4b0655 0x1dc2e388e082d3 0x5a407280e7001e 0x1a8419c80450096))) (q (q (w 0x2dfc0b641698426 0x37c4a581690672 0x37e05d8b930202 0x1fea080cb650f55) (w 0x72455d40df81be 0x7b40ed800e82d3 0x19cc35685b082db 0x7b60438b9482f3)) (q (w 0x28fa14ec2f10d01 0xf762e185bd0336 0x12222e3c4330b39 0x6ec43347a7884e) (w 0x1ede0ae8b268f57 0xf0c20dc41b0c31 0x3823eac8bb10d6 0x1aac52e47e18dfa)))))) (q (q (q (q (q (w 0xaec1d247e98d4a 0x1f543f9c1650fe3 0x1fa435a89a10c5a 0x14a443583bf0786) (w 0xafa3eac5790b96 0x294c18d47e98116 0x25c23ffc28d0522 0xf7c53f487783fa)) (q (w 0x7f42e985b51062 0x4443b78422910f 0x13244cb476f85fe 0x206e17f881a9163) (w 0x1b82476c42b0835 0x18cc3a087790896 0x1de617e86808897 0x12fc2ea83e11551))) (q (q (w 0x155c54086b6897f 0xacc15d890d0a1e 0xd4c533839f0742 0x1b5c54b86f29297) (w 0x78e05981e292e3 0xb0c58549979076 0x28560e488668587 0x1ecc19f885d16e9)) (q (w 0xe94045855e947f 0x1d0432f4a4b82ca 0xa443f44a5d8a1e 0x2d823f4c3a50abe) (w 0x72c4354a678a62 0x2a5e0c7820494ff 0x1ea2481c5cb1205 0x2d945cd83611296)))) (q (q (q (w 0x37c3e684cb0f8a 0x72449c494b8fca 0xf661ec8a829553 0x22ca4a5c0bd1295) (w 0x4cc2584ad38bae 0xe7c1d0828d010e 0x3d42e28a9d01e2 0x252c3e187cb06c2)) (q (w 0xd4c55440f181be 0x252c0788ba08f87 0x1f2e39b83e481e3 0x4063e783530201) (w 0xc1a3e7c1b512e1 0x37c3e382e50202 0xdc36d40df81e2 0x30606088588203))) (q (q (w 0x37e07880df0f75 0x3c65348b1f1535 0x1e2a3ddc5d913e5 0x171a3c7c4d90f1e) (w 0x14a435b45c7885e 0x17dc3a147c78d4e 0x77c46f48598d6a 0x1ac4df8aaa9297)) (q (w 0x1b5c37286fd007e 0xba4580848d078a 0x1d624b8c67105ce 0x1b9433989bf8d4a) (w 0x2c04246803f0b22 0x19a456c80069537 0x23cc49688b51536 0xc240dc8a6102c6))))) (q (q (q (q (w 0x2aac357867295b3 0x1c2468a9b0b22 0xc240dc8ad906ca 0x23cc496897114c2) (w 0x2da44d4459182c6 0xf241fd83f50aba 0x1b5c36986fd0e66 0xb9c174848d002e)) (q (w 0xa3448946af8ce2 0x25c435749a9831e 0x23cc1d38361044e 0x24b441083070616) (w 0x29f41d24a9b82c6 0x1fa435a4a7d81fe 0x1b5c372803e8fd3 0x1dfc4d3885895b3))) (q (q (w 0x25c43dd8033005e 0xc24287866b0d5e 0x3fc479886712b6 0x1fa2357c9b502c6) (w 0x1eee2458a670cd2 0x17c48e47e982c6 0x1fdc17b888d111e 0x89c3f4850f0b22)) (q (w 0x58c07f83530b1a 0x1fa63e281ad136a 0xfec04281b11069 0x122c247855f000e) (w 0x6c44de4007802a 0x540e180330072 0x38c234867290b3 0x1c340e780050322)))) (q (q (q (w 0xd944d38a810dfe 0x21642c88ba306c6 0xd941b180070a1e 0x23cc1a987c50fd2) (w 0x1abc00a8303136a 0x26a2003c16301fe 0xd8418d858d116a 0x1abc1818015000e)) (q (w 0x1e3c0b188f301fe 0x37c3c88b450fea 0x2a6c287890c800f 0x1c3fa8791099a) (w 0x123a003c7e501be 0x1d6c28841cf8786 0xb411f43038db2 0x10a41e4458d83e6))) (q (q (w 0x14071852d10aa 0x2072002c4cd137a 0x19ca16cc88f05b2 0x3f22c8c77f0df2) (w 0xf143bf46af9556 0x1c3639283568df3 0x1f323c7c2950b61 0x1c9c1ac4007800e)) (q (w 0x20dc24447e98dee 0x22362eb88f0906f 0x157432f85f711d9 0x275c45d87d504ce) (w 0x14c43f447d58742 0x25c615b85da91db 0x1d6437886a51431 0x26a6227874d0e96))))))))) (q (q (q (q (q (q (q (q (w 0x1a9c1ac87290e91 0x276c15f47298d4a 0x20d407f49db8e52 0x8fa2cdc59b078a) (w 0x1e9c39448359362 0xa443f447a78cd2 0xe941d087a70d6a 0x58c2af8a671496)) (q (w 0x264c52e47a7899a 0x175c2cd47e98a1e 0x15ec35b85970a62 0x26a22cdc7e90d4a) (w 0x38c47947e987f6 0xd941b089a70dfe 0x58c2ad852d131a 0x1c8c37e49a9899a))) (q (q (w 0x3f41d380e306b2 0xd844d480850116 0x14b42af898d06ca 0x1bf626681630ab6) (w 0x2a1a4d4c09f0ce5 0xbc00240138026 0x123c4e887e89363 0xb7a3f4c4cd01fe)) (q (w 0x5344ef460b8c16 0x14e23cac79513a3 0x22d429c4a19945e 0x1a9c4e589149497) (w 0x1adc48ac6690d4a 0x297619989969397 0x1ca254dc9d10f05 0x1ada56dc7a70a1e)))) (q (q (q (w 0xaf415a8adb11da 0x23b63cf882114de 0x23b43cf82b714dd 0x23b606f80070f22) (w 0x2c063948a991501 0xd643938ba30ded 0x143c26b844e9617 0x2cf40f482d8963f)) (q (w 0x38a0f4c7a90fee 0x121c4798673013e 0x7a42ec857b0b32 0x1d4458f855d0a5a) (w 0x269c42286e10dfe 0x14345808b0b1532 0x1ea437e87c50a1e 0x13341b1836506c2))) (q (q (w 0x2c0c22741e982c6 0x1b8437f875101c6 0xd8c1b28361134e 0x7a60f4879481c7) (w 0x10b413882470695 0x156c29680e30856 0x13341ad898d0abe 0x8c2071c2b702c6)) (q (w 0x3fa138c0390bba 0x58c26688f31362 0xb642ec8a3485b3 0x1cd437f80e3133e) (w 0xd8c1b289a70dc2 0x38e1b087c505de 0xcbc16cc6a10ff1 0x8c406781f30ba6))))) (q (q (q (q (w 0x38c0198b0f0452 0xd6c3e282ef04e2 0x1e7c15b84cd06c2 0x1ee4476879103d2) (w 0x276a071c0df000e 0x1adc1d28531163a 0x1e9c1d0850f15b6 0x2a6c0b184cd0446)) (q (w 0x299c3f4855e83d3 0x8a60b184cd13ae 0x2684106c20d0ff1 0xb4540823f0d6e) (w 0x23cc07f800f01aa 0xccc05980c50f8a 0x13340f285ed061a 0x1f542cd442d82c6))) (q (q (w 0x8a4287842d0fee 0xbc415782b304ce 0xe843f983a513ae 0x7a43c884cd02c6) (w 0x27443d441e98446 0x1a8c43483288453 0x2022216c33305de 0x33c1948917004e)) (q (w 0xbbc199842d1582 0xd843c884cd0f8a 0x1ee407181e906b6 0x1972071c0df000e) (w 0x7ac48e41e98c46 0xe4c24280e2885b 0x6b441d40e38d52 0x9601283d68b37)))) (q (q (q (w 0xe4c1ebc0df0f21 0x140df83588dfb 0x1cd437f8723074e 0x3fc4d386f3044e) (w 0xd8426b88f31322 0x13344e7836506c6 0x1bf4242800702c6 0x1635480e30726)) (q (w 0xd663e283330f3d 0x38c2cd8361000a 0xe4c35483d6800b 0x58c53b8a6e87af) (w 0x38c00283d7099a 0x1adc29889da89af 0x22d43dd850f0e52 0x58c26683a501fe))) (q (q (w 0x208413183a4899b 0x58c1d084cd02c6 0x38c00283d709ae 0x1aa41c98485000e) (w 0x1aa424280070f72 0xe5c07c40058726 0x38e0ed889e800f 0x1bca002c0050fe9)) (q (w 0xa4415f43d782be 0x135e35088fe899b 0x17441f086b10b69 0x1ac453d459b975e) (w 0x2ebc2e883e10dfb 0x11a425c8aa68e47 0xfbc2f8884c8973 0x1aae35585ae8e53)))))) (q (q (q (q (q (w 0x2d9a39ac58b16e1 0x2ccc33989330a6e 0x2cca3a8c469061e 0x80a355c6670d56) (w 0x2b9c17387010e2a 0xc3c33987511332 0x1c562bc83e108d2 0x1d46084820f1071)) (q (w 0x17c41658ad700ed 0x1e54107823c8f2b 0x1dba3d3c5f10596 0xc2a3ddc5170a3e) (w 0x1f5650b830713d2 0x108a3f4c01d0efd 0xe411748099612 0x20ee0b8812c9073))) (q (q (w 0x27f2426c1591411 0x5641eb44818902 0x227e35188d687af 0x2e0245ac9ad01f9) (w 0x235e2aa87911446 0x24b43bf88590611 0x279c1cb89a7139e 0xd9446b84d30faa)) (q (w 0x270442247d586c6 0x2cdc2cd48d79386 0xbac18e459b8e46 0x3be07780768e47) (w 0x242476c2e9060d 0x1a6c59f40918d3a 0x2476010894c91ff 0x2d722e2c0210b89)))) (q (q (q (w 0x1a4c483494d8d3a 0x12e634984b8920f 0xcb248dc0211235 0x1a3c5b4432d8d42) (w 0x173e2e788768d1f 0x129a43bc1e715f1 0xbe45be44a78d42 0x4e03d8012931b)) (q (w 0x1f3a03dc693097d 0xbc451044bf86a6 0xe3e34e838e8f9f 0x173a347c4b70d1d) (w 0xbdc0a845cf8d2a 0x1da62eb876882a3 0x12fa443c695110d 0x22ac18e44bf838e))) (q (q (w 0xc7209cc13b0272 0x4ee09989bb0cd6 0x141a21fc931087d 0x294c48440ab8156) (w 0xccc45145078d22 0x1a84109832e9147 0x1fbc07587908d43 0x268605d87909263)) (q (w 0x26b605a80c7001d 0x26c617b89591011 0x1c52080c0310201 0x1aae1f080210d56) (w 0x16ba38ac3630ed5 0x39c44b476b8d62 0x11c1e88a5693af 0x135c39440478bd6))))) (q (q (q (q (w 0x13ac19c805111ce 0xae015800e8e53 0x2b1210ac2150649 0x30443749db82ea) (w 0xf0420040c18bde 0x115c3128a0093d3 0x124c05a800e8c4b 0x28062498ade93fb)) (q (w 0x3a504caa11211 0x282205bc0b70196 0x18842cf40cb81b2 0x1bc43a584509413) (w 0x19e033883a942f 0x7944db4a21849a 0x18842d349b785ee 0x294e17f800e9447))) (q (q (w 0x3e2303c60706a1 0x24c384409d813a 0x24e1e7840f0812 0x1c262148ae10ab9) (w 0x242a261c52d0985 0x10a4227490b87c6 0x7fc48944298aba 0x7fe18d831d0402)) (q (w 0x175c3ec8abd0f31 0x5a23ccc5cb0bb2 0x5a63ed87b9077e 0x1ef43ccc2f70f31) (w 0x1f943c881690bae 0xf6a3dec36106b6 0x1e0c4d886250052 0xf6e4d087bd06b6)))) (q (q (q (w 0x18963ac89c716b5 0x135c3f786ab0ff1 0x1e7c267833911ce 0xbdc3ed87b90faa) (w 0x26841ed835b0f32 0xf843b58bae87b7 0x1f7c3f184c50af2 0x1e6c19c88e709ae)) (q (w 0x1ecc3cc82f71652 0x1a141ed878b0fa2 0x1e821edc9a106b6 0x1ef41ed8787149a) (w 0xf6e4d0836106b6 0x21fc3b5cb650f21 0xf6e3fb89a107b6 0x1ca23c1c05110f1))) (q (q (w 0x17643ea47a185ee 0xbdc39487bd8f3e 0xd843e2835b0f72 0x1ca4594879a8fb3) (w 0x1f643df87b305ee 0xf6c3c8836106b6 0x1e444d08b6b1342 0x143c543db8fee)) (q (w 0x1a14354839301be 0x252447387ee8f37 0x1ee43ea83bf0f3e 0xd6c3cc89a10fb6) (w 0x1e443cd83db0a16 0x26843de87b887b7 0xd6c17b83db0e52 0x1f143fb87910f36))))))) (q (q (q (q (q (q (w 0x2aea1edc7e506c2 0x26843dc4799877e 0x1f665bc8b808f7b 0x1f6c3fc84bb0d55) (w 0x239c39484d70fde 0x1aae3cf833905ee 0x1ea40f885f102d1 0x12c49b805f00b6)) (q (w 0xe0c1c2807708c6 0xce40be83010d56 0x17a43ed41698f3e 0x5a42e585d70ff2) (w 0x2dac3cf839f055e 0x1e6c3de83010fb2 0x5a63fb879107b6 0x26ea0f8c5f10cb5))) (q (q (w 0x5a43e24383922a 0xf0c309859482d3 0x2e6a1edc6671502 0x2ec43f45e9902a) (w 0x17a45c0825b0d57 0x2e320b4c1690f22 0x155434283a10276 0xcfc2f887828bd3)) (q (w 0x5a60b487e48e53 0xc2a3c1c3cd1445 0x95c1a547d9838e 0x1fe425d859a84af) (w 0x1e8426b87ef0fb6 0x1f1417b833911ce 0x1e441b0835b0d0a 0x3943a8459b8f36)))) (q (q (q (w 0x21ec165800f0486 0x13ac023805113b6 0x12c2023c3390bda 0x1a141d085550706) (w 0x133c1cf82bb0566 0x5a43cd80470fb6 0x17a21c1c59b0f22 0xe0c3e2879b0b36)) (q (w 0x12c619f87ce8707 0x1f143dc81f31539 0x1440238729109e 0xce45d6404785a6) (w 0x1ee22cdc8150f8a 0x1ea4023859b0962 0x1e440b4879b0706 0x268459787b8808f))) (q (q (w 0x1ea2023c0470f3e 0x11e02383838ed6 0x92258ca750b41 0xa2445280258882) (w 0x17b431181e105a6 0x23aa220c79f10fe 0x38c4ef459b872e 0x76c41345e98bd6)) (q (w 0xa8c33182590b0e 0x44c584835106b6 0x17a4578861b0a2e 0x14e20edc2f10bd6) (w 0x1ad435b85e9852e 0xe940ac815f122a 0x177401c859b045e 0x8a415b81db0fb6))))) (q (q (q (q (w 0x134c002855513a2 0x198c24641db8d0a 0x2bc41dd85170226 0x277c2c380e30b46) (w 0x17b40f287c506c2 0x1a14002879f136e 0x2ba20edc4d303b6 0x1f14088888f0302)) (q (w 0x243c433800f0a16 0x53426981ad03d6 0x1fbc285847e8b37 0x215c247800f0ede) (w 0x22941dd83d1079a 0x14e223fc14d0bd6 0xe6c35a86b71406 0xe447587d502b2))) (q (q (w 0x166c23f87db0bba 0x15543dc89e7122a 0x21fc34284d3000a 0x78423f439b83b6) (w 0x21fc1cd84410f3e 0x134c002848503b6 0xa8c41d41db8d0a 0x121c2fb89e28737)) (q (w 0x243c4b386b50d6e 0x70c3ea8965122a 0x15543fb87b90bb2 0x76c34284d3000a) (w 0x27341e2830288ff 0xc2433882e7091a 0x12042114487921e 0x6b414088df04a2)))) (q (q (q (w 0x26c29289c1090e 0x5341698b13001e 0xd3c51089568137 0x26c35b835b1612) (w 0x3c17f81110f76 0x24540a682d31626 0x2a443ad409b8aaa 0x278c1e285110af6)) (q (w 0x198c246848b139a 0x1f12240c4f50d6e 0xd6c1b08b0905ee 0x1d9428b81130902) (w 0x1ee43fb89150136 0x142aa887f0f3e 0x11fc0ed868509a6 0x133223fc9d10137))) (q (q (w 0x147c41d44819386 0x2c241a7842304a6 0x11f442144879632 0x1c428483910cee) (w 0x1a6034842300e6 0xe9435a8a2f07ad 0x202427a835b0eb2 0x278a1c8c6850846)) (q (w 0x1fbc1cb89cb08d2 0xcbc06780ef01f2 0x94c0ce830d068e 0xe4c07a877d069e) (w 0x277c17880050aaa 0x7cc51a82230136 0x134c2ec82b70456 0x76c3fb81bf0d0a)))))) (q (q (q (q (q (w 0x235a077c47f0f52 0xd6c35a86b7145e 0xf0c1c8806101de 0x6fc4f38a3511e2) (w 0x1fdc17885d9056e 0x245423f87a903b6 0x134c34280050aaa 0x3be04d89df1632)) (q (w 0x1aa44048b5100d1 0x17a2034cb1905e2 0x33c07c831902be 0x290c35a852502aa) (w 0xc34097835906c2 0xbc41a7825300ee 0x1a140028555122a 0x26c3cf81d509a6))) (q (q (w 0xc6406c8624825f 0x1ad431882970c5e 0x5544f2853882ab 0xa8c03b83850f8a) (w 0x1adc4e189c106a2 0x1094030812f06b6 0x2454077879f00d2 0x3d44ef81270256)) (q (w 0x134c00285550726 0x26c178847f0d0a 0xe6a034c09b018a 0x3be21183510a2e) (w 0x5c407f828b1495 0x3bc28f812d02ae 0x121c1ad86b71386 0x1a44ef89151632)))) (q (q (q (w 0x1a1426980050aaa 0x26a2034c09b05e2 0x1b6407c857908da 0xd8434284d30e2a) (w 0x11ac42240ef934e 0x27c40ca86130ce6 0xe5c1ed80ef0afa 0x28d450f836506c6)) (q (w 0x6fc11880330456 0xadc34284d30bb2 0x272c50c86b481df 0x3bc1d2891502b2) (w 0xadc0df82310066 0x134c00285550bb2 0x184c58b40ef8d0a 0x14e402781550fb6))) (q (q (w 0x245403c84630132 0x1a1426989c10aaa 0x14e40af87f08257 0x270c09580770516) (w 0x29743e283611486 0xb2c08d8121122a 0x1fdc3d480ef0f3e 0x142aa8069021e)) (q (w 0x1a1404d81db09a6 0x8240d5406988fe 0x3be02780988137 0x1a1435a84810d6d) (w 0x245429c86b68257 0x24043cf412f8d0a 0x17fc124415580d2 0x6ae13a8273035e))))) (q (q (q (q (w 0x9b411581930bf1 0x17dc30a85d9037e 0x215c58241ab8356 0x4c000801b01f6) (w 0x4e26981ab00b2 0x1d1446e890b0dad 0x11b423485d3160a 0x105c4e686330cda)) (q (w 0x245429c86b30026 0x1d54376868509a6 0x1ce403787770e32 0x15543cf884d07ae) (w 0xd843428069000a 0xe640af836306ca 0x2382009c22902aa 0xd644ef81d5122e))) (q (q (w 0xd6c00982230f8a 0x1fa4185401386c2 0xe9c041892c8037 0x7400d8a95109a) (w 0x1ee418583070d76 0x4c0aac4d300d2 0x4ba009c36506c6 0x15544e887a90566)) (q (w 0x5641cf8087000a 0x1a1426980130742 0x2454095412f80d2 0x4bc0aa82b50566) (w 0xe7c1d0808702b2 0x1a400285550026 0x224a002c68509a6 0xa3c1d340138d96)))) (q (q (q (w 0x4ae0cc891280d3 0x162097c60905bd 0x66139826f0032 0x120c15281a90d01) (w 0x2c2452c86c30696 0x55646c898c80b3 0x3ba0ccc6891509 0xd6c00940ef8596)) (q (w 0x1b0c2a48b568357 0x207a0edc6cb0d8a 0x5c2104c1710a3e 0x147c36385710c7e) (w 0xfe41f1426f88ae 0x24213ac5b70b62 0x50441e428b8692 0x4d44f542a3827a))) (q (q (w 0xe460a08ba686c7 0xa2e17b86a10515 0x1fba08fc11f1039 0xf5e365839b9126) (w 0xf3427983ed095d 0x23dc2d085a70cf6 0x3d40f285ed15e2 0xf6e34d87f7083a)) (q (w 0x18ec2c382211069 0x23fc50682af0c7e 0x24d41ad8423074e 0x1fdc17881e50bda) (w 0x1fd40b1848507b6 0x113c1fe8aca83cb 0x1d2c308853d0aba 0x1bc442282bf0ec6)))))))) (q (q (q (q (q (q (q (w 0x3fc4da80830dee 0xf6e0b18005074e 0xf6c0e7c50f039d 0xd7c1ae87f503ca) (w 0x4aa0f2c7b90446 0x1fdc18b8313044e 0x23cc07f89cf048e 0xadc3d4834b0f9e)) (q (w 0xd6c3cf83a71532 0x1fd40b182f106ba 0x3d40f283470f72 0xd6c1eb87c50726) (w 0x1a4464412b8fde 0x1a60b189e713da 0x1a43cf88d91145 0xd6c00282f7061e))) (q (q (w 0x1fbc3dc87f502c6 0x134c1ad83d70256 0x4ae28f87f480d3 0x297a0f2c1bf0455) (w 0x121402c8227818a 0x91e178849506b6 0x2584211852504dd 0xbc458489df093e)) (q (w 0x9bc0ce89de84df 0x11a41ad834b105a 0xbc406c8689097a 0x1b2c3e282470d32) (w 0x36447987f4848f 0x2bb2123c2470f8a 0xcbc10f81a7001a 0x13c4077883d019e)))) (q (q (q (w 0x108c28f806112fe 0x2b5429286390c76 0x60423186c50d86 0x76c365807300e2) (w 0x60634e8495090a 0xca41ac8a991191 0xc3c1ad8005019e 0x1fe20edc28f05de)) (q (w 0x192431d84111716 0xb436286c90c8a 0x24cc07e852507be 0xa8c1d381db107a) (w 0x6043fa84ef02c6 0x12541ad848501ea 0xbbc34e8689097a 0x1a603487b9048e))) (q (q (w 0x12320edcb6f0651 0x1e42338913002e 0x94c0d480770d02 0x277c07c80ff031a) (w 0xbc41a5834d021e 0x134c1ad87c506ba 0x6a42528680843f 0x1b244ef834b131a)) (q (w 0xcba123c2ef0d36 0x89c123812f11b2 0x87c177869b0696 0x134c34d839706b6) (w 0x87e3f787b900d2 0x12f43e280d901f1 0xcbc305894c848f 0xd3411380a90156))))) (q (q (q (q (w 0x91c177869d0696 0xe5c1ad848501ea 0x87c3dc8069092a 0x1164168804080d3) (w 0x202403b879f0083 0x43c0b8806310b2 0x219c4968251049a 0x2d141a5834d14be)) (q (w 0xd6c1c98307072e 0xb941af835d09a6 0x205210fc7c500d2 0x1e7a003c4d3000e) (w 0x20240d6885911be 0xd2c1288867125a 0x1fd40b18307168a 0x134c1ad8393043e))) (q (q (w 0x1a4172835f06ba 0x6ac3f7421f8f8a 0xd8c563892c8357 0x1fd40b183a7051e) (w 0xc3c26980050356 0xca44a583488357 0x256440480f9019e 0x3d41cb8b4514be)) (q (w 0x1a74180835b0726 0x12e42c983c8844f 0x33c14587f90b62 0x58c28884f7107a) (w 0xa6414a828f074e 0x1cb43ad873306de 0x273400e801b0da6 0xb9c174830b0d76)))) (q (q (q (w 0x3d4183890d0cde 0xc041ad80050726 0x842348391061e 0x89c0d5806909a6) (w 0x6e10f84d300d2 0xfb42dc85bb0481 0x1b2425984ad09c2 0x2abc3fc41ab8a8a)) (q (w 0x64413a87f7043f 0x1b84489873d0372 0x1b0c292862b1556 0x1e7c06c80210d8a) (w 0xa2432782448323 0x6ac3fa819105a6 0x3643f780cf00c6 0x1e7c01681ad0022))) (q (q (w 0x2d14433892d10b2 0xbf40078307072e 0xd7c003831705fe 0x3d43e2834306ba) (w 0x1a4180835b0726 0x19fc33c82e309a6 0x1e00d82f70036 0x1d94163845b023d)) (q (w 0xd2c12680771612 0x1fea00dc34d021e 0x1e0038069800a 0xe840b183d70fe9) (w 0x18e4211411f800e 0x5c440f85170412 0x1a6c2a281918d82 0x1fbc3fa871d0413)))))) (q (q (q (q (q (w 0x1c1d081630712 0x90636587f4844f 0x1c11383a102c6 0x20843fa411f823e) (w 0x27ec278856e844f 0x9462f88810848f 0x5640af81630a71 0xc641d0839f051a)) (q (w 0x36425e8007107a 0x21d208fc11f0f8a 0x56600382270d96 0x3d41c382ef0301) (w 0x47c11381590fde 0x17ac329411f800e 0x64438e41598c42 0x57e36086c50c7e))) (q (q (w 0x1f120c8c13f0a75 0x9d63dc826f902a 0xb8c1c381810735 0x9d407a83070d96) (w 0x1c08f82270f72 0x60634b80ca823f 0x13c2113c4e112bd 0x9d62b8856f08be)) (q (w 0x47e002811f0ff5 0x29643b7838900cd 0x822033c1110f76 0x57a104c71d0712) (w 0x25fc38e428b8a8a 0x274402c838902e2 0xa8e14582f1090a 0x181c055c0ab0d01)))) (q (q (q (w 0xb2c32c42d18c0a 0x18e42a4856105a2 0x147c28b8423144e 0x57c35f825085a3) (w 0xa2c17880590e3a 0xb4415184f113a2 0xbc424280f50516 0x57e233868080b3)) (q (w 0x162128c83300ed 0x46c12340598d96 0x9d2123c69b0efa 0x91c1c4871d02e2) (w 0xfd456c42478d36 0x3ec42b8079002e 0x94c0c080a300ee 0x1df41a5810b021e))) (q (q (w 0x14940c682470d7a 0x121407a88b913be 0x1a0c17884d3000e 0x88c34d87ef01b2) (w 0x108a085c69d0f8a 0x145c09189df1632 0x16602c810b0a3e 0x4e00986cb0411)) (q (w 0xd2c58481a915d9 0x68405583508217 0xe1c1a3830d033a 0x2cc00780130216) (w 0x12141c980f5018a 0x48c123401385e2 0x6744aa83510d7a 0xc3445c89df0a4a))))) (q (q (q (q (w 0x1a743f783470f8a 0x3d400986830d36 0x16417884850726 0x1ea415989128027) (w 0x23cc07f848d002e 0x58c2698007074a 0x36429e40178fea 0x1d9c04c84470aba)) (q (w 0x1b8438e81210236 0x6a4146834b06a2 0x119c33886810636 0x20c06a802d002e) (w 0x23cc07f89b5055e 0xccc3e2868b074a 0x144ef818d10ba 0x58c17884d3000e))) (q (q (w 0x5541a340058fea 0x3d41a5819d061a 0x277c17884d30726 0x5c0d0815e80b3) (w 0xd1c3e28079061a 0x63402c83870e3a 0xbc41c980f513be 0x1600287f502c6)) (q (w 0x1fbc3e280d911e5 0x1fd4002869b0d3a 0x163dc801313a2 0x6ac4b5867f04a1) (w 0x33c3f781f30d36 0xb0c2e2877b123a 0x1c52f81df00c6 0xd0c08f87c5168a)))) (q (q (q (w 0x14180839301ea 0x25ac03380cc8027 0x1fbc0f985451682 0xc0407a877b123a) (w 0x1f141a180130e3a 0xc04003848501ea 0x47c0028393168a 0x108c02f80408027)) (q (w 0x223c5848a5f02e2 0xbdc1c3889b12b2 0x141c98b450026 0x6b453e4013823e) (w 0xd0c48e886703e6 0x1c1c980f50f8a 0x6c21140178602 0xe1c4ac8b0914be))) (q (q (w 0x1fd40b1801705ee 0xe4c5a284d30026 0x261a009c11f000a 0x219a003c007138a) (w 0x8400380178382 0x1e7c3e2800785ca 0x1f6a00dc0050026 0x147c2a2822711ba)) (q (w 0x5c421180cf0152 0x223c0488b09069a 0xbdc1c3889b12b2 0x47c3cf8b450036) (w 0xe4c07a80130692 0x24200dc0050602 0x1fd400387c510d2 0x4c3cf83490036))))))) (q (q (q (q (q (q (w 0xe4c07a80050602 0x73455c400580d2 0x4e0e48276800f 0x282200dc1d70479) (w 0xd4046404187a6 0x19e00287e480b3 0x9ca034cb0d0c69 0x3243f240ab886a)) (q (w 0x46e09a8b548217 0x47e1778331064d 0x1a241f085d10b65 0x48e2f58ba88243) (w 0x59a0aac13f0b89 0x514079415f872e 0xefc264888c82e3 0x6862f681e88303))) (q (q (w 0x127c24e80dd1339 0x6ae37e84a28353 0x1df20e0c865160d 0x118432d41df95fa) (w 0x8262ea883883d3 0x6b40e487a30489 0x8961128a96844f 0x108a123c3531629)) (q (w 0x4f407042518796 0x2192070c31f0636 0x9d61dc83b1030a 0x112436b80310805) (w 0xc648c88450de6 0x9de2f387c109ad 0x12a4460854b01bd 0x239206fc02108fa)))) (q (q (q (w 0x36c018428b8b06 0x15fc330831f0532 0x16d4297866f0b02 0xf8403d8121124a) (w 0xc62ee868903fa 0xcc2af808b0461 0x9ac138407b82c2 0x187c503408b84ce)) (q (w 0xb4606788dc8547 0xee41d9837b10bd 0xa3614689828667 0x4f4041801516a5) (w 0x3e407f83a1074e 0x164200ac30b02c6 0x82c00d40ff8042 0xd0e0228ae28037))) (q (q (w 0x25cc34e8aad15d5 0x9d21a3c33505ba 0xb8443243498682 0xd8e1d983b906b3) (w 0x9121b7c0070e85 0xc2a122c0510682 0xbdc1a54391803a 0xb741da439b86e2)) (q (w 0x11e00280468793 0x1b221e5c1610d5d 0x8b21e9c6c50c92 0xe413888cd051a) (w 0xf5e01c8968851b 0x20e11580830459 0xed41d982cf0689 0xfe630d865287b7))))) (q (q (q (q (w 0x1fe21fec5df0ff1 0x16a41f644179016 0x10962d4864087db 0x1fe21f7c5a907dd) (w 0x18ec3fc44358b06 0x11662de87f8889f 0x1fe222dc5c30ff1 0x17043fc447f8b7e)) (q (w 0x8862d482208903 0x1fe2241c5a91059 0x16a42f944878bca 0x12962f187f88917) (w 0x1fe2256c5e70ff1 0x1a643fc44af8d3e 0x84e10987f88967 0x1fe225ec58b0ff1))) (q (q (w 0x18f43fc44c98c6e 0xfa61f487f8899b 0x1fe210cc2190ff1 0x86c3fc42118422) (w 0x85e10b87f88437 0x1fe2277c8730ff1 0x16a43ce450991aa 0x147e50787f88a23)) (q (w 0x1fe229cc9b30ff1 0x247c3fc457d9356 0x162e47b87f88b07 0x1fe22c8cab70ff1) (w 0x25bc3fc45938bc2 0x16262c487f88b37 0xa822dbc8d30ff1 0x129c3fc42a18b52)))) (q (q (q (w 0x16e644087f8894f 0x1fe22ddca4f0ff1 0xcb43fc45bd8f82 0xf761ee87f8865b) (w 0x1fe22d4c5a916ed 0x135c3fc45bf94d6 0x170639a87f889af 0x1fe22e1caf70ff1)) (q (w 0x9dc3fc45df9586 0xa2e14587f884ef 0x116a2f0c33b0771 0x178e25682d90426) (w 0x156a2f2c4df0951 0x27522f3c5311376 0x6fc3b445e987c6 0x182e14d821c8be7))) (q (q (w 0x187e23b84af0d01 0x26e17e82530135 0xa6c0a2809500ed 0xce426b40958766) (w 0x135e07383248537 0xeae1a083ab10be 0x189613b804b1279 0x251c1d8837915d5)) (q (w 0x18de432834c8c5f 0x105c195802d1345 0xcae10982d90b7a 0x4222dec69d15dd) (w 0x69c193410995d6 0x137c27741a78cea 0x18ee256848089bf 0xf7c31581f30b5a)))))) (q (q (q (q (q (w 0xd8406585070632 0x1b02065c0d90d16 0x5cc45e4507889e 0x248a317c62f02e7) (w 0x161c007463d8682 0x75c0f3884a8c83 0x24f413b40c18182 0x84c19a82dd124e)) (q (w 0x8342568ab484ef 0x17ac43741d583aa 0x8bc01986f48c93 0xb6457f464f9416) (w 0x19d617d8b308cc7 0xce4048c0e50121 0x105e31284168d07 0x2bac10788e310c1))) (q (q (w 0xdbe1b786168c4b 0x16230bc6b10ab5 0x13145534059889a 0x1a7e26d8a128d33) (w 0x1a7a31ec2dd0c79 0xfa422d469f8bba 0xb741a4445b895e 0x139e27387f48d43)) (q (w 0x1fd20c1c1830fe9 0x1b443fa46af8d9e 0x5f60be87f48d77 0x1fd228ec51d0fe9) (w 0x115c3fa451b8a36 0x15162a287f488af 0x1fd22a0c5410fe9 0x15243fa45438a86)))) (q (q (q (w 0x151e2a387f48a93 0x1fd22b0c5610fe9 0x117c3fa445d88ba 0x118e23187f488bf) (w 0x1fd22b2c5650fe9 0x158c3fa45698ad2 0x13ae27587f48ac7 0x1fd2270c4e10fe9)) (q (w 0x13743fa44e389c6 0x6260c487f489bb 0x1fd22b3c5670fe9 0x145c3fa45158a2a) (w 0x14fe29f87f48a2f 0x1fd20bbc1770fe9 0x62c3fa417582ea 0x61e0c387f48317))) (q (q (w 0x1fd22bac5750fe9 0x15bc3fa456b8ad6 0x15c62b887f48adf 0x1fd22b6c56d0fe9) (w 0x15542a645738ae6 0x153e2aa854e8a9b 0x11922a8c5550aa1 0x155429144658aaa)) (q (w 0x13ce2aa84f28a47 0x229a276c55509d9 0x114c0ac45558bda 0xcce19a833282b3) (w 0x3ba229c5f10c79 0x1a4c553407180e2 0x18be19b862e81df 0x189220bc341082d))))) (q (q (q (q (w 0x1a4409c46258682 0x10620e80408273 0x1a621ebc5d507ad 0x4d409d45d58d26) (w 0x57e09a815e8277 0x2eba0d4c6970351 0x1a540ff463d8d1a 0xcae256832a83ff)) (q (w 0x1a4627581890ae9 0x1dc45e84cd0cb5 0x15d40a4818b0d2b 0x10e421146bd8ad6) (w 0x1972207c411081e 0xfa42f246bf88ba 0x164412884088d97 0x1174273853f07d2))) (q (q (w 0x13422f841084a3 0x117e272854700ee 0x10222a3c3fd0b45 0x15b2367c3e909c2) (w 0xc54090456d8a86 0x18bc4a341218cde 0x18be0c5893c862b 0x26004800d03dd)) (q (w 0x1eb2368c4570ae9 0x11dc36546fd932e 0x12cc28346cb895e 0xfe626483f88a0f) (w 0x1a0238ac73b0ec5 0x94238ec2ef05b2 0x12bc1f485e5090e 0x14543fe425188ee)))) (q (q (q (w 0x24d444445e588f2 0x62c0bb86948e53 0x10ec01146958d76 0x1a5436785750822) (w 0x117424384e107d2 0x10f40ba856c8e5b 0xf3410b8423009a 0x1b3c28485930822)) (q (w 0x11742c884af07d2 0x117a10bc48709d6 0x14241f484ab0436 0x85e10b84eb01d6) (w 0x1624004819d0055 0x24d445f861b0c1a 0x18ca004c4350992 0x13c11f43cd8ee6))) (q (q (w 0x117e2f886be809f 0x2bc05f885b001d 0xae448944ab867a 0x8244c281bd0562) (w 0x15b60fe803907ae 0x10422c4c4630ae5 0x1b543ab460d88ba 0x62c03b46338a26)) (q (w 0xb1c32c46bf82ee 0x12bc1f4843c858f 0x1b562238a888d9f 0x1cce49e818b0665) (w 0x1cd60e583c10b31 0x1cee262852d0c79 0x8c23a2c07903fd 0x150428342318816)))))))))) (q (q (q (q (q (w 0x1d46432834a8817 0x10e62cf84390ca5 0xe7a3abc5d114e5 0xd4c55d476986ba) (w 0x1174209476b8392 0x22cc03444138be2 0x16bc457813f052e 0xefc25c8933120e)) (q (w 0x265a25cc3e10af2 0x250c4ae476f8676 0x21ba3bbc6a3127a 0xd6c4a8479b8bde) (w 0x5f427585748f3b 0x7144c747a188ba 0x1eee43283b4838b 0x17616a805d0511))) (q (q (w 0xbfc31b811500ed 0x3440fa86d6822b 0x1f0617587230636 0x1bd448987390bd1) (w 0x198a2f4c0d901aa 0x2122331c3350426 0x1aec39947cf8d76 0x1ccc35d83b08e67)) (q (w 0x2912399c33505ba 0x14b40f647d5857a 0x1aec0c483b68fc7 0x14b43f18ba48fd3) (w 0x101421787408fe3 0xf9439c83cc8e83 0x197c33486a5093a 0xf3629684c11116)))) (q (q (q (w 0x157239cc0890ab1 0x1d0203ec07d00fe 0x12042e483cd1556 0x15640f9862b07be) (w 0x19a424e85ad0896 0x374455831b052e 0x1a9c32f86a51006 0x14b434584c11116)) (q (w 0xec001820480ff 0x1c5c21784050202 0x1bc0d48a810dc6 0x17242ac807f0de2) (w 0xf7c2d684810896 0xc6c24e81f3052e 0x19a435386a50c56 0x197c45580dd01b6))) (q (q (w 0x130434588031116 0x1e42001c4c30a5a 0x16ac520407f8d56 0x12640bc41018cce) (w 0x19b4080849c82f3 0x5e418f41018a5a 0x19c4189849e82f3 0x174c0808179040b)) (q (w 0x144c2ad417983fa 0x13043f18b828627 0x2240b343cd8a5a 0x156a044c55b0ab2) (w 0x834007442f8e72 0x122438381a8841b 0x5e20d4c42f08d2 0xc29684c10d16))))) (q (q (w 0xb261648aea82f3 0xf92225c3f30ab1 0x1ee2240c5fb14b6 0x1cc43de44998216) (w 0x3ea24ec52d0932 0x29042d68867044a 0x128c03786690e2e 0x3641e5891b093e)) (q (w 0xd9c1b4852d0f22 0x127434584c10006 0xf2e1a08894844b 0x1ab433981010901) (w 0x5e41e5879e8203 0xd843e6817b06b6 0xbcc2250006 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,572010484828979255),(2,5704785945),(3,1787984580960362514),(4,8671014675663201566822),(9,3984960646213118894125),(10,3579064702805016485913),(11,30240126869509),(12,663568504858268763906441035792),(13,70126146975197199670255779),(16,974901),(17,1026937276964839561),(18,116561655931021),(21,108312969625746),(24,31133418919791601765507113),(32,8634121187518869840077),(35,954832945695694908),(38,905319193217540233),(39,70125113921492577663877265),(44,29319144566479895058849804),(46,8707732492637753712773),(51,14227611673),(52,4649079464410648657936),(55,222654191878160),(56,7674750851107746095244),(61,257520848017082000808675057681),(62,436900846807162893),(63,94562362564632),(65,468396903785332753),(68,240188780772721978633261137944),(69,4021719004379605180441),(72,1148519072331407507),(73,574473397201542202150809305240),(74,77378373754333815217905815),(75,9445804952208547651729),(77,1017909734395904163),(78,396334361206792211),(81,382836206641291283),(82,74356907868128918665347224),(84,117658147291287),(85,32644428570802857571622954),(91,14295670946),(96,1031441426146467993),(101,51081801748077405184385049),(111,609132695986992818824632541237),(112,688330328327437770552456183826),(113,1062977070777671843),(118,968375087236694163),(119,3800452665933491224649),(120,262472608100382515613655293997),(127,8052418699641302172941567645597700),(128,11601985141382244847987436922487617125225444401202),(130,55616971036922052972101768),(132,65289115531160426537730184),(133,1482836),(138,106114550227088),(140,14698250387),(141,396351403905458184),(143,9076667383459068944550),(144,3800421132487614685207),(145,8449581673792694001800),(149,14832738400),(151,131403183644839),(156,571991241227755547),(157,572022027553349663),(163,12819243169),(165,14646953510047129419780),(166,1417379),(168,9076626847213192265872),(170,427876053152079903),(172,1153052361860161737),(175,2324564498155655331856),(179,2361390425161636970512),(180,1026937271796375576),(181,3542063117819367899152),(182,125906229436562),(184,963858841145106578),(185,106114751668377),(186,88521357598816),(187,106113677910112),(188,572013784035156023),(190,10805780576),(192,454916894383218724),(193,12953329760),(195,88520954880096),(196,106113677860960),(197,106113677795424),(200,12913288357932669026327),(204,423386749323616326),(208,9445764404414980137129),(210,1108009767241310371),(211,8375677594560688963747),(212,19608181983795862368436388039028564014),(213,2576158204948905229210320479182870),(224,1067482317256540304),(226,3837377653436489867269),(231,454916894584643661),(233,7416419872882348507272),(234,869294245227552870),(237,609123930094064865855935275093),(239,74658179952714309864571032),(241,12148088997),(242,3837377657285250457638),(244,9445804950007443751057),(246,436900846807425041),(248,9445804936813304217769),(255,31132127499067310207008772),(258,35666780062882018242256947),(259,30829600855720030204313616),(260,3800358068347996520473),(262,761200156045508710),(264,96218610196582),(265,100616656707686),(266,7010591510958125113494),(267,574473397164594652662899458144),(268,100616522457190),(269,100617059360870),(271,125905692598374),(272,819750800901554279),(274,684616968858951735),(275,574459795051730762488013561893),(276,1482796),(280,35893375125102029574022451082675167268),(288,17249067104),(290,70125113998057619821199513),(291,55529699713069),(296,968391031362732128),(298,129205569732783),(299,129205368406179),(311,12214304821),(312,328789163828871193),(314,1153027619828400281),(315,905329640255856742),(317,3837377684774920298501),(318,8449590665596907053196),(319,53199119402182096639008866),(323,100062336557097),(325,1062975417483559014),(326,17281708413190526589696146536373886992),(333,7010587004609315938406),(334,135255098540213),(335,131403519107230),(336,94019519832167),(337,8449590678241492107427),(338,131403183644834),(351,1807988108998335512592),(353,788225053888381068),(355,9445804952206936744094),(356,869292046204280985),(357,11879653534),(360,83018027180057),(364,16577388646),(367,128654404575399),(373,216057726263300),(385,29017651170514560356597764),(393,861635587262143584295285522464),(394,140750441865369),(396,34088551759894),(400,531454995149824019),(401,77379812740001846319915153),(402,855785096552431766),(405,55617340003330369727954969),(406,7121267468501817434214),(409,1153027619761234080),(417,70126146975193350909665413),(419,1148524020133863577),(420,1153027619291472025),(428,12953575601),(433,140750441873568),(437,2361466997901248151568),(439,269902968419188923580549472274),(449,360472),(455,9408663734191557648528),(456,37937178124293),(461,12953510058),(469,77680605177708426292412569),(483,25390246441303525124358148),(484,1153027620230996128),(485,869299193029853337),(486,38387232132428803246161937),(489,1148553159809573054),(491,3800358072196287201305),(492,68916889258322026468835528),(493,633883637795493608715499864216),(494,609136625364764877852272533606),(500,118210990497894),(502,13423403111),(503,14362927207),(508,9445791439210440949862),(510,15638241382),(517,1153061707037065312),(519,70730720718609487465332872),(521,7969898771131109802080),(523,7121267467952061620326),(525,490950639540076588),(530,1144045712696524903),(532,101553347939365898644881424),(534,1031419433027993733),(535,436900847076179985),(538,15369789542),(539,5435955662842870270853380483186692),(540,77380034168492423705805005),(541,8560284664479895593158),(542,9076793500193768792262),(543,8560320698774942449828),(544,69218825493243658984988712),(546,9371846778646071795783),(549,29319919527920164011565125),(551,17114718310),(553,905329639316308121),(555,14027432032),(556,9076870068534930620518),(557,8560307181928007909478),(558,14027399264),(559,9445795925764081000544),(561,14026940512),(562,941364485729419361),(570,14942268070955837972498),(575,9076870068534930358374),(577,100067035111527),(579,15638012006),(581,1049464070926041191),(585,990910679573217413),(588,688180),(590,572010484828921908),(594,128108473950310),(595,8449568167940607778918),(597,125907034874009),(598,15637749862),(599,16577650790),(600,71335183677961896250147016),(601,17114783846),(604,2555875795345253617333719280558153),(606,15235047526),(607,240180014621494573192085487634),(612,16040943718),(614,16040452198),(616,454910297112125465),(619,7010591510957521100953),(622,119311441764448),(623,7933059333877948137574),(624,119311441666144),(625,119311441272928),(627,119311307448416),(629,119310501748832),(630,977398781112287329),(631,7969961829224621981798),(633,977397680794959969),(643,140754602934374),(644,1031442525658071142),(648,109962437927015),(650,121510733455456),(651,14832853088),(653,121510330736736),(654,14832803936),(655,1062975419631042662),(656,15705284692),(657,995415378645057633),(659,32040113316027771239383056),(665,38387305910397901178519568),(668,1062975419899781222),(671,122610245099616),(672,140202699612256),(673,122610244640864),(674,140202699579488),(675,1031448572636463206),(676,140202699120736),(678,1144036915530088545),(679,1004422578033639521),(680,1144036915529629793),(682,125907236135081),(688,122610379268192),(689,122610110832736),(690,121510599204960),(691,121510598811744),(692,121510061940832),(693,9445732885817342951520),(694,257522660704686531363129729047),(695,9445732885817342558304),(696,9445732885816805687392),(697,9445732883617782431840),(698,9445723876418527690848),(702,40878466949001495932560044426695204946),(705,140203102093414),(708,9445732883614561083488),(709,129757741351014),(710,8560081976655387877385),(712,129207046316134),(713,69218936178212807294337126),(717,8781695138458540515430),(724,9076653868810889248871),(731,69217792367483099657945190),(732,6789226070776260657254),(733,9445804952204587901030),(734,140754603065527),(735,1031433178601300070),(736,1022416631484268646),(737,9076870068531105128550),(738,34088551882774),(739,468429892825489444),(742,463926292661215268),(743,495452590638030889),(746,463922444504809545),(749,3726571092053426774024),(751,6752301057431114416230),(752,9445602259984987791520),(753,1017922379719188582),(754,8449595192838920413280),(755,38387896309796549945917471),(756,160630559239894627827267003932194306654212),(761,3984951630217771065385),(764,737830399072475484677902450700),(771,130307899932826),(773,819752450236145826),(774,8560262138234951237728),(779,38387490386848587113291808),(783,1017931727581364326),(786,58337423097463289532391577),(791,869299743725199456),(793,477432693832450124),(795,106114818719888),(797,1071965574308085862),(798,455617247499204227614418591817),(800,125909316288644),(804,1031448573777617060),(807,17281079596588255268336518619606491154),(815,69826371108926),(816,54429986775078),(817,106115154387046),(818,1108011416508842147),(826,9076626847212990832787),(833,1148518521636069523),(839,572010484829167686),(840,77379369959587935748825184),(842,8560226105037402456160),(844,4353895523839958990921),(847,360328107062009881),(848,140750441750681),(855,141304358510688),(860,48384216432691),(861,17248559200),(862,633895425929192633554361434208),(863,106114550341728),(869,999917329072070758),(871,8154447287659701805158),(872,9445723876418326364256),(873,213857293451268),(874,1004417622379003936),(875,216056316706820),(876,218255339962372),(877,16624242828372074685399044),(878,220459195646028),(879,224852409729028),(880,224853215133712),(883,3252489),(884,3350793),(886,3219725),(888,213858098855952),(889,215507366297616),(890,217706389553168),(891,220455168622608),(892,14647169704821623529523),(893,19608344260406572436241149817239355408),(894,828762398336139316),(895,3252503),(898,3350811),(900,117269383594356077916061712),(901,3219749),(902,217707597766700),(905,3252519),(906,2875719),(908,3219755),(910,1017928976789053542),(912,14905257468874591666192),(913,14499672300780288917508),(916,8560320698775345209508),(918,633894216818887559941291032672),(919,140203706269879),(920,423386199433338905),(921,106115154387040),(922,3837377684774920232965),(925,55617339782617703767531593),(927,486445941139071012),(929,217710416576588),(930,43827361269562908573114372),(931,3187055),(932,224307486343244),(936,106114818850960),(937,3219805),(938,3219821),(939,4353927053985891147849),(940,216061149134924),(946,15906586797),(948,292766964819296303),(949,3837377668281709010989),(951,12953493673),(954,117108861247634),(955,64986884076261718724255888),(956,135255098540195),(957,391847256133115929),(958,16577446042),(959,218256615301124),(961,1044961021390299300),(966,117661167190105),(967,35667370430758769427734575),(969,1144024266716463193),(970,7416419875631530279070),(972,31435797935129352399659044),(973,8449626716386238996644),(974,860244157368016937),(976,1153042464376037472),(977,97318120980524),(979,7416419880579332604062),(981,30240126902313),(987,1842025578270933025),(989,1153027619291398288),(992,118781315487992128087465988),(993,454899300183744557),(995,572022030372397118),(997,215511124738119),(999,8781713156154108223584),(1002,31435871632023757810442248),(1004,32988905971717),(1008,14462634679850527547410),(1012,7121298997547969486944),(1014,5354813653491273922465216791248900),(1016,314468205628861285081289113617),(1017,436884902143959057),(1023,4686004453566807679023),(1024,117657945514073),(1025,3468384250457521315862),(1026,3579064714899979952159),(1027,4058752127206357917737),(1030,109961431121992),(1031,9445602257235738886297),(1033,3911115109376611991556),(1034,4026982453),(1035,3984965149814423920681),(1036,486445391383207977),(1037,135255098613907),(1041,454896551270432809),(1042,8560118005452541993105),(1044,463904850171019305),(1045,1153027620231028896),(1047,270245118056177705),(1048,4058752127205888016406),(1049,12752142495),(1051,4706053881015717925476176705003602),(1054,51682885672982),(1055,35667370430758769427669033),(1056,9076770979996407218326),(1058,3911115109377417396240),(1059,9445804950007913652393),(1064,7121258459103539544200),(1065,10872889490),(1066,47834460618777),(1067,5839167556),(1069,125906430894243),(1070,101167217844387),(1071,106114751733918),(1072,869295345141883030),(1073,125905424130194),(1074,12953575568),(1075,3691421732),(1077,56631627382820),(1078,9076626847213192241302),(1080,8560158544446727987336),(1083,8560320675683184746629),(1086,1031425481348817032),(1087,98967589756989),(1089,1107991623554752662),(1090,8560118009301034098824),(1091,67103352950386161659338793),(1096,3984789483037120610345),(1098,869299194036560032),(1099,999903581619609750),(1100,9408708773487305965718),(1101,12282355885),(1102,14698422455),(1103,7932928714643804045465),(1104,99516003549208),(1106,1044961020786090148),(1108,70124745022643749386526856),(1109,69825297104947),(1110,3726625148993857298457),(1111,3837319124235667931153),(1112,3726679198787327926313),(1114,4989943235028163053393220659781640),(1115,116561655046169),(1117,59380540940324),(1118,12953460894),(1119,129208187396292),(1121,8560320698775009304709),(1122,10872889476),(1123,8449599696438547857613),(1124,4648863263041232551952),(1125,12953510042),(1127,3837386668332997222436),(1128,3800484172986323378212),(1133,8560320698774204096645),(1134,40134926082070),(1140,396356902134743065),(1142,4026966035),(1143,454914145805574217),(1144,3837377679278167588900),(1146,414379550068875332),(1148,1031430429688086697),(1149,125909249663177),(1150,50583441170517),(1153,531485236082286662),(1154,106114751766686),(1155,463926292795432998),(1156,391847256133091353),(1159,414379549934395428),(1160,55529028624425),(1161,16624427273292065200537604),(1162,572024779084333141),(1164,31435650374687562276347921),(1165,30240126844950),(1166,34088551882790),(1168,396347005456244744),(1170,4353868500592994476102),(1172,11073413173),(1173,792728653515743372),(1175,1017931727380078770),(1176,100615448084504),(1177,4353827965997123420182),(1178,129208187396260),(1180,32989040255012),(1181,270246217769132073),(1182,106115691372688),(1183,131407546130650),(1184,9445777922363506688176),(1186,1153027619761332384),(1191,7416383839136856023180),(1192,463904850171043881),(1193,633883637500336694137533497496),(1196,129205368447149),(1197,414377898519330841),(1201,12752101539),(1202,468429891147571241),(1206,4353823444802960932889),(1208,3726571101399275610120),(1210,1466500),(1211,8191327264458147430550),(1212,109961364119641),(1213,869295345007591577),(1214,824253850907336857),(1216,130307497607372),(1218,3837170490052855488520),(1219,292172589650920822259486687236),(1220,99517815996548),(1221,4095654622002202001424),(1224,436897545118228497),(1225,38387305919409498479771664),(1226,3837377679278167629860),(1228,4353895527687310065702),(1229,463926291654434857),(1231,1837526928593756245),(1232,1482776),(1234,486445391383273513),(1235,1783495275789672464),(1238,1745058),(1239,9445602261634725028000),(1242,53332421574741),(1244,954862087989035154),(1246,2028458863504411474464868082515972),(1247,1769984480800096332),(1252,797228950245154852),(1254,48384216547405),(1257,3579082731499056005151),(1259,8191210153272293974169),(1260,3837251552646923583513),(1262,12148031634),(1263,1482914),(1264,468400752277372933),(1268,31435797948640151952490501),(1271,106115154485412),(1272,486445941138989091),(1273,486445941139087401),(1274,1765480877145907216),(1275,100067638698036),(1276,436884902009765913),(1278,990910679573217442),(1279,3837125451857222836232),(1280,8117540287063797440674),(1282,3837377657284981891077),(1288,15369412773),(1290,55529028624429),(1291,3542139695506580029456),(1293,396343706921345032),(1294,5638727773255976118991888419274760),(1295,3837377679278167367685),(1298,3726688208735562776580),(1300,292185285143085369019565654038),(1301,382846103252623385),(1302,48518931464351934650942240337627774980),(1303,499956736397221924),(1304,4501537032622934736915),(1305,436899747295649815),(1306,481942341511651369),(1307,48384216432659),(1308,4501537039771236974642),(1309,50583374045209),(1310,32644834507276465109377092),(1311,954856040003436596),(1312,572024230268117079),(1315,391847256132993049),(1316,119687567279481713177509904),(1320,3911101602428839280644),(1321,12013813892),(1322,68916889258320926755881160),(1327,12752101508),(1328,55528894382085),(1329,8707854107422362206348),(1330,3173164278886158188548),(1331,4685909894469522038815),(1332,436884902009823263),(1334,38387490386846387553165344),(1336,4685909894469522219088),(1340,572022031244836955),(1341,33249297426088779860983830),(1343,463926291520135173),(1344,4686026979260921790480),(1345,990910679707459780),(1346,4353854988144777797702),(1347,2804112281280459153412),(1349,3837161484503136673800),(1350,38387305887873854989656080),(1351,1026937268172398633),(1353,3984965149811873849380),(1354,2213848004916177666052),(1356,436884902009708561),(1359,14499672296930857369604),(1361,270245118056128547),(1362,7711207445555250233352),(1364,454896551404675117),(1365,436900846807162889),(1368,4685909892270431715390),(1369,12953436321),(1373,3837377668281373466660),(1375,4353900032388126613551),(1378,65288746528717261757423752),(1380,468429892288585764),(1382,55528894308371),(1383,14462540114705189806110),(1384,38387453524891685003911241),(1385,499958389288804420),(1390,15771418668),(1394,463901001746030614),(1397,106114550341785),(1400,15906676954),(1401,32040260867454665727688722),(1402,3579082729848782200849),(1405,1107986675685253289),(1407,1107991623554752678),(1411,130307900031154),(1415,3579064689608527888401),(1416,572024230804963375),(1419,59380406591561),(1421,106114617524378),(1424,3726571092053426774041),(1425,118210453495961),(1426,463904850170945558),(1428,55529364168745),(1430,3837386664484639416328),(1434,179772432990212),(1436,224854423347244),(1438,15906676780),(1441,1031445275377049801),(1442,105564659490869),(1444,7099155351487940967603626408411166),(1445,15053110669932885622814),(1446,3579064702802667421704),(1447,819750800968704165),(1452,1327257),(1454,135255098540215),(1455,1253460),(1457,35737685041193),(1462,118780872923781789647544352),(1465,572010484829167638),(1466,12148031641),(1468,292768064196681769),(1469,100616656707737),(1472,1253420),(1474,292763115857453088),(1475,118209782292633),(1476,11678261401),(1480,16322195845417702990692356),(1483,92369245077544),(1484,32946327961800136819097604),(1485,1253428),(1486,8449581680390435315910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf9452089bf0e6d 0x28e452041018202 0x17743f844818d4a 0x40442283cb0f3e) (w 0x6641ad850f0a1a 0x130423484810a5a 0xc5c0bd81790352 0x14b43e687e5107a)) (q (w 0xc1b3836906c2 0x1274172868b0982 0x2f41124003844a 0x36c24f40038006) (w 0x1174329410188e2 0x45e08b834e82f3 0x24a0ccc6950ae1 0x1aec1e440938bd6))) (q (q (w 0x89659c87488353 0x139c1e4c45d0ae9 0x127623188648903 0x130e15d82b30de9) (w 0x1da2d5c47b001d 0x105a0bac18702ea 0x1dd43f2432d865a 0x12c49e83ae882f)) (q (w 0xeac312823b0bf7 0x18921d5cb7b0672 0xb261d583330592 0x8d4025893d0649) (w 0x42211ac2c90672 0x9c164410990c2 0x1aec2c4893c8667 0x1cca1d5c1890fd2)))) (q (q (q (w 0x1f7c312c7e70e76 0xbec07280ed1132 0x1892355c32d0672 0x67c44f87df068e) (w 0x8dc1968339001e 0x2f435580270592 0x67e1648237101a 0x67a084c3390211)) (q (w 0xdec26b419f8be2 0x66c442885f046f 0x23120cdc2c90672 0x66e0cf819b0666) (w 0x2bac1648233075d 0x67e1b88339041e 0x121422984ed0e65 0x15d2119c19f0336))) (q (q (w 0x154c280893d08c6 0xd1c1d587e90d76 0xce411b885f0312 0x1f4a199c233033e) (w 0x11121d5c7eb132a 0xd1c1d5893316e6 0x17241968687035a 0xce411b885f0486)) (q (w 0x8cc08480cf033e 0x75c0cd83330996 0x217c12185f10592 0x66e0cf8339046e) (w 0x66c013c027001d 0xb24119810901ca 0x3b4436802681cb 0x67c07280eb0d46))))) (q (q (q (q (w 0x17ea013c2c90672 0x8e419c82350206 0xc92013c2c9004e 0x6c16580e7070a) (w 0x1f4200dc3390416 0x2c422080e5808e 0x2bc01387c90446 0x3c17d838f0fba)) (q (w 0x3ae02580450036 0x2c407280910fb9 0x1f2405787b106a6 0x3ac43e87a5004e) (w 0x172c3eb83390b92 0x1f5c00d88530ba2 0x2462e485d10b96 0x3a072cb870fdd))) (q (q (w 0x13ac30640eb8686 0x2bfa076c5f100a2 0x2102081c2f703be 0x5c4194410989ba) (w 0x19fc33b847b08ee 0x1c6230807082e3 0x11a425b852d0af9 0x67e2c3879a8337)) (q (w 0x86425e848708b5 0x8ce1cc88e88433 0xb9c17483911731 0x8d61828abb1526) (w 0x23b45c882e71545 0x16cc14b82028473 0xa441cf42c98b5e 0x137454142918532)))) (q (q (q (w 0xa46148863485f7 0xed2196c6390b79 0xbe43324333917a 0x7cc168832e868f) (w 0x60c28e848085a3 0x1aec22f438f8d76 0xeae0bb88bc8723 0xec20a2c14500ed)) (q (w 0xeac1d84095812a 0x27621d5c6bb0766 0x1aec1dc44418bba 0x114e4fa8986888b) (w 0x20fa22fc2ed1461 0x151a230c68b0ba6 0x133415644b7886a 0x42634d8108855b))) (q (q (w 0x26226bc44f0d91 0x1a020c2c18505c2 0x161c3bc44ed92ea 0x151e0ad89d28a03) (w 0x50a0b4c00502d1 0x15f606a81390a62 0x267a2dec35f0639 0x17f451c45c98dc2)) (q (w 0x179627385e48bf7 0x153a229c6d708a5 0x17a2282c505029e 0xa640d9831f0106) (w 0x1cdc3e086d705d6 0x173c4cd832107c6 0x6ce2ec868b03fa 0x8165238205063d)))))) (q (q (q (q (q (w 0x153e0ad83690af9 0x4321b9c3730699 0x28c382809d0262 0x95a04ec8130e92) (w 0x98c40a413185fa 0x1a8c1a3425790ce 0x15f60eb819e868f 0x1d6204bc09708c9)) (q (w 0x18d403487710a56 0x26642d782971326 0x9941d345fd8af2 0x175c2ca859904d6) (w 0xa643c7460d8af2 0x199645087848c4b 0xe7a33fc6fd0f2d 0x57434386f30c4a))) (q (q (w 0x2e5c3c046ab82ca 0x1e4405e8a3e8d93 0x143424446fd8d92 0x1b5c23986fd0913) (w 0x18340b186ab0eb2 0x99413586110c26 0x6fc0e481cb036e 0x175c26a85990b2a)) (q (w 0x2bd4546426b8af2 0x18d428983a308e7 0x1d243b8875d0f6e 0x2a1a1d1c7590dba) (w 0x143640283a702ca 0x11c42fd809f0941 0x9cc0db850d1722 0xe8c30885ff1176)))) (q (q (q (w 0x9ac1e083bd077e 0xf842d78297124a 0x175c26a89070af2 0x4fc34c42738d0e) (w 0x11c4037850d8942 0xa5c1648b910e2e 0x183634383e10b5e 0xbac355c4710bf5)) (q (w 0x201407886f30dae 0x16bc14b89250c1a 0x3c634384d507c2 0x149c3ae87b70625) (w 0x22ec30886dd0e92 0x9cc15d80f1031e 0x9ac1e083bd077e 0xf842d78297124a))) (q (q (w 0x175c26a89070af2 0x98c45d40f18d0e 0x185c558418f84ce 0x1d743db86350a26) (w 0x1d6436e87490ee2 0xc5c3f986f284e7 0x11c436b8b91100a 0x135434380ef0946)) (q (w 0x1aac36c431387c2 0x144c1d2875b0622 0x1bcc1018af502ca 0xc4614b84d50e22) (w 0x2bd42fd82ed0c19 0x1d4c36b851308e2 0x63c189852f0622 0x22ec0db83c101e2))))) (q (q (q (q (w 0x241c14b82730c22 0xef41f085af124a 0x13542bc826b077e 0x9cc51a86870bae) (w 0x249413583bd077e 0x15e41f085af052e 0x1a1c2eb84d5120e 0x144c533884481e3)) (q (w 0x1dc43ae82bb0c6a 0x9ce3ac86dd0746 0x1574176c1410741 0x57453482c907e6) (w 0x232188c68709aa 0x594189c44d1556 0x14f4379807d0576 0x1354388875f0622))) (q (q (w 0x1c8c05085fa80fb 0xc461f982c905d6 0x14f42ad85590732 0x1b8437a87670e26) (w 0xe8e57a86d70c5a 0xe8c0ae82ed0ab5 0x1d4c2898af50032 0x22ec0db807d0dda)) (q (w 0x17fc31680f10782 0x9ac1df83bd04e6 0x135434385d70af2 0xef41df82730c22) (w 0x2d2a03ec4d504d6 0x156c1d281410dc2 0x14f4188855884e7 0x1edc37a87670e26)))) (q (q (q (w 0x2bd4139839702ba 0x18b43a986d70a26 0x5740b286f284e7 0x15741f982c885db) (w 0xc4a188c14106be 0xe9418886f30a7a 0x9cc388875f05da 0x18b445d81b704d2)) (q (w 0x63c1e085790c22 0x175c26a83bd00fa 0x9ac1df80f10d0e 0xe94289847284e7) (w 0x1dc4176875d0c6a 0x63c13987590dba 0x9ac1de83bf00fa 0x13dc2ae407d89aa))) (q (q (w 0xc4e57a844d04e7 0xe8e3b989a70c69 0xfcc33981951331 0x156c2ae84fb09f2) (w 0x13542bc852b0622 0xb22226c6870bae 0xfcc3398999032a 0xd842ad855d09f2)) (q (w 0x113403486b10d5a 0x10642bc83a30e26 0x135434385d70626 0xe940c783a08593) (w 0x112a164c26b0592 0x64c339899909f2 0x15e42fc826d032e 0x64c0e486fc8327))))))) (q (q (q (q (q (q (w 0x1a9c35b83970732 0x1a454387190a52 0x5740b2816305da 0xefc03e84190592) (w 0x135413583bd0782 0xe5c2fc407d8d0e 0x2a1c38c86a70d6e 0x5741768069108a)) (q (w 0xdc1fd85fd0aba 0x8ac2ed85ad03ee 0x1f40df8a35056e 0xef42eb868709aa) (w 0x29e203ec26b0782 0x13ec2ac41938a52 0xbac101419789fe 0x13e42ac426d832a))) (q (q (w 0x1edc5a542c989fa 0x144c2af855902ba 0x1d4c0cb87590d4a 0x9744fc86fc832f) (w 0x180400988bb04c2 0x19cc16487590c22 0x25c42d883c104da 0x16bc1f9819707ea)) (q (w 0xefc1de80f100fa 0x1a1c2eb857904d6 0x2d3437e401389aa 0x11d4050824704bb) (w 0x9cc2af40a18592 0xba404f825c84c3 0x28433981950dae 0xefc0cb80130e2e)))) (q (q (q (w 0x16c407883c1077a 0x16bc1fa897107e6 0x1354135857900fa 0x2b3a009c6870bae) (w 0x28617683a714d2 0xe9404683110de5 0x80c050818f04d2 0x1b7430888bb036e)) (q (w 0x157c13085130eba 0x25c4009871105da 0x16bc2d883f307ea 0x175c34384d500fa) (w 0x9ac1de83bf0af2 0x19fc19f87ac8027 0xbac3f0407d8f0e 0x80418c831b013e))) (q (q (w 0xd4c33280e500fa 0x1b41e086c9073e 0x15e431283a502c6 0xefc07880130566) (w 0x1b634385d704d6 0x1b40df81fb0455 0x4e2eb80130566 0x1d62036c5d70e69)) (q (w 0x12e203ec6110c26 0x1ada046c485008e 0x18d429a86a706ca 0x22ec50b861100fa) (w 0x15e434385d70b5e 0x1d1c3a682b307c2 0x4c1de84510e96 0x292423780ee813f))))) (q (q (q (q (w 0xef437286e700fa 0x35c42240a18c22 0xf8407784a308de 0x1dc429a807c81e3) (w 0x3c4299829100d2 0x100c30880a10076 0x175c2d788bb031e 0xf8426285790d0e)) (q (w 0xf041de82b3056e 0x1282034c86b013e 0x1b9c36c803b01a6 0xec52485d48077) (w 0xf84262868714a2 0x37437a403b877a 0x1a6425184710db2 0x27e1f084c50d0e))) (q (q (w 0x1b6418e835f0de9 0x2863388471092e 0x2842fd81210941 0x1a1c2d7803b013e) (w 0x1314483860d07c2 0x1d3201dc5d70af2 0x11440a0813f0e46 0xec2018a17013e)) (q (w 0xf8426283bd0c1a 0x15e42eb8687120e 0x72c0db82650b2a 0x175c15b82b300d2) (w 0x285a01dc0130af2 0x2b4c3098a510a1a 0x175c2d7859507fe 0xf8426285790d0e)))) (q (q (q (w 0x16bc14b81b70026 0xf842eb86870af2 0x13142eb88af120e 0x1a653f886b07c2) (w 0x1ea204fc2d70f51 0x22943d440a1935e 0x2c4421786f281a7 0x4fe0ba85728243)) (q (w 0x4ce09b81331005 0x88209bc12b0845 0x7843d44163910a 0x65e0ec87a8832b) (w 0x4da0dbc45d0d21 0x4ec0a141378a2e 0x14c41b48a330272 0x45e1ba81168273))) (q (q (w 0x4ee2f781e10489 0x240a09fc45d027d 0x2cf432e41438d0e 0x67a0e5c2af056e) (w 0x11ec2d583eb10c6 0x133c3c5419f88ee 0x9042a2850683b3 0x25604a832883c3)) (q (w 0x8061fe86210871 0x1a52101c3e10285 0x2992122c45d090e 0x1fda12ec20913c2) (w 0x1bc39042618b9e 0x9ae04388e884cb 0x15b4135823304c9 0x8ce14780d50ba6)))))) (q (q (q (q (q (w 0x1b5c370802f1435 0x8cc1f187370e7a 0x7f412e828f01aa 0x17ac20842338ba6) (w 0x9ae25a88b708ba 0x42429286b30f25 0x12d43c6847712ee 0x1e4029826b0126)) (q (w 0x1cf436b86e10022 0x12d426d83e30e6e 0xf7c12e828f0466 0x33c06a86670b02) (w 0x20c423085b5100e 0x174c111868b0642 0x24e3c8826103fa 0x7f42e980d91061))) (q (q (w 0x160411988068213 0x13642da832108c2 0x1e4434581090126 0x24e0fe85d31062) (w 0x98404984ab0f71 0x8ce40a87cd0213 0xb5c144806314bd 0x174c403835b0f9a)) (q (w 0x9763d482610c46 0x8ac041828f04c9 0x9840d6825c84c3 0x201c0fe8831027a) (w 0x4243d7425d8ba6 0x24c05d825d0376 0x1c9c12b83548213 0x8ac041828f0dee)))) (q (q (q (w 0x4f4119825d0212 0x174c40381fd1062 0x8ce5a4855c8213 0x2aa00cc6150031) (w 0x105429e85590866 0xfdc11983970032 0x1b8c3758249007a 0x1bc43b1871b0eda)) (q (w 0xf8a00cc6f700de 0x21401b82330e2a 0x8bc00c8165006f 0x1f5200cc2b713c2) (w 0xfdc5164037806e 0x8cc07083e30002 0x1d8c380870f0e7a 0xdc37b806f0dc2))) (q (q (w 0x1c2c0e8406f83fa 0xe64176822b13c2 0xd741b081fd00de 0x2161cb830680df) (w 0xfdc40a8395045d 0x1d8c39e823307c6 0x21401b86f70dc2 0xd8409e81fd0ba6)) (q (w 0x64037403786ba 0x173c04980f5006e 0x20c409e868b0b6a 0x15fc2c0866f03fa) (w 0x4241ae836108c2 0x1bd200cc5d3100e 0x278411786d91556 0xe643788708806f))))) (q (q (q (q (w 0x36c24d8037057a 0x4241ae80190062 0x16d4403813d0b02 0x174c345883108c2) (w 0x2d0c3f2401983fa 0x201a018c7ef0fb6 0x6b432440378ba6 0x1f4c06187b510ce)) (q (w 0x173c26587eb0fbe 0x118404984d50aee 0x1ea2037c0190982 0x1a6c3fd40858546) (w 0x132c3f288410157 0x20c42da80cf07be 0x149435981fd0ba6 0x6425a806f110e))) (q (q (w 0x6623086670d16 0x1fea037c3e10b69 0x64120803706c2 0x17ac2858836806f) (w 0x1f6c275845d036e 0x1aec25d846900de 0x8bc01b81ca8187 0x1044061802d0f9a)) (q (w 0x1fdc5ce85eb0fca 0x1f6c275845d0b9e 0x174c34587ef00de 0xfbc00c809303fa) (w 0x11742f5865c805b 0x151435987fa806f 0x118444386670a4a 0x6401684e30d16)))) (q (q (q (w 0x21c117402d8126 0x552037c1670102 0xa6448e40818282 0x9343d44093852e) (w 0x273400e809c8187 0x7633486a5091a 0xac436c811b0de9 0x26140de8b250572)) (q (w 0xe41eb856d0412 0x5041b6409d83fa 0x16cc1f187310d62 0x1cac39b80050cde) (w 0xae432740db8532 0x36c18f80d51226 0xc840de86d70532 0xf8a070c1af03fa))) (q (q (w 0x198418c85b301b2 0x6bc36b873701c2 0x3860fe8321037a 0x2c9418f82eb01b5) (w 0x20c517802f0bd2 0x134c04e80e1045a 0x7f42e98321005a 0xcc4ff409d8d16)) (q (w 0x36e026840c8067 0x1ea2070c2d50f51 0xb4c3d4410983ba 0x5960f587a882ab) (w 0x1ea20b3c61d0f51 0xa043d441af8512 0x6f631387a8836f 0x1ea20e5c2850f51)))))))) (q (q (q (q (q (q (q (w 0x96c12c41d18506 0x7ae12d81ee83bb 0x1ea20f7c2cf0f51 0x18c3d44233849e) (w 0x92612d862880c7 0x1ea2126c2c50f51 0x92c3d4424f84f2 0x17e02f87a88497)) (q (w 0x1ea212bc8510f51 0x226c3d4425990e2 0x9864ac87a884bb 0x1ea2135c25b0549) (w 0x25ec3d4426d9256 0x9e64be87a884e7 0x1ea2140c9050f51 0x96c16f42839056))) (q (q (w 0x46612d8118850b 0x1ea213ec27d0f51 0x9fc3d4428992c6 0xa463b287a884ff) (w 0x1ea20a6c14d0f51 0x96c5a2421f843e 0x41608287a88533 0x1ea2151c25b10fd)) (q (w 0x96c09742a5885a 0xace2aa87a8825f 0x1ea215ec2c30f51 0xf6c3d441a18342) (w 0xb162dd87a88587 0x1ea202ec05d0f51 0x96c03f42c7858e 0x4ee09d87a880ff)))) (q (q (q (w 0x90a12dc3c511e1 0x19c3c8416382c6 0xecc0b9827480cf 0x5cc1ac827482e7) (w 0x37606e85bc82e7 0x62e432818b06c5 0xf62121c2e50f89 0x71213ac4dd0a2a)) (q (w 0x6ce2ec81b303fa 0xcaa0e2c4c90f9d 0x2a92164c2dd066a 0x137417d85750776) (w 0x2160cb8084859f 0xb042f48a9f0e3d 0x8b4041822b005e 0x174c0fe868b145e))) (q (q (w 0xde412683b08583 0x28619b80a115d6 0xb4e0d882e70609 0x10a215ac2b51659) (w 0xbb437983a10282 0x1d3c371803d056a 0xb4c36c86d30dae 0x132c00285d31532)) (q (w 0x1c74053816c807b 0x4ea053c43513de 0x11dc26f413b83de 0xad659e858a82db) (w 0xbf43a880e1036d 0x62c1d542d38466 0x1afc141418b8d76 0x9141e442d58d76))))) (q (q (q (q (w 0x230c0cf42d789ce 0x16fc2528435094e 0xb7e0d88866833f 0x103a175c5ab13f9) (w 0x164425783e901be 0x37e27280510be2 0x1fa2176c40b0ff5 0xf845144311917a)) (q (w 0xc6601089f68627 0x18c433386250cbd 0x1e7a044c0891622 0x254218dc7b91516) (w 0x4e400c80890d62 0xbfc17e88528033 0x4e643282828113 0x1e8409b832d0f89))) (q (q (w 0x11c3fd82411272 0x18442cb431d890a 0x624407431f8af6 0xcfe0df85cc865b) (w 0xc9c194821b0289 0x86e3078b16828b 0x1f321aac4cd0ca9 0x1afc161435980ce)) (q (w 0x146c463435d8186 0xd9619a877686c7 0xc8a1b6c47916b9 0x10442ba80530d9e) (w 0x1aec1f484e1042e 0xaa029c45d048a 0xc3e242178166 0x1aec16b42458fde)))) (q (q (q (w 0x251431783aa85af 0x15ca191c3310d76 0x1cb21cac4e10a7e 0x25c32943978d76) (w 0xb7435d832c812f 0xe8e2a287fa8733 0x108c020867b06c5 0x139c1e785eb117e)) (q (w 0x9043fd43638bca 0xe961e385988483 0xe9e213842b0b39 0x1fea1d5c5dd0455) (w 0x7841f543c1889e 0x52c26141e18b06 0x74624181d087b3 0x1f6c1dd83df01b5))) (q (q (w 0x172c009876b0286 0x6c341800e8027 0xf44a7879f00b6 0xf600287910fb6) (w 0xce400d868301d5 0x232414a83aa8037 0x2de415b81bb0282 0x1fdc01e801b0f3e)) (q (w 0x275c03b80790026 0x18fc322864b1712 0x1b141e984d70c56 0xc3c34e83870e5e) (w 0x1f6400287910a4a 0x4e3fd835311da 0x24e425f83d90ed1 0x4c3e280810037)))))) (q (q (q (q (q (w 0xd4c3ec804711da 0x143c88b810fca 0xe0a009c7b90fca 0x39201ec7e5000a) (w 0x1a741c3833903b6 0xd4c534801a80b7 0xa4c21b88908037 0x1dfc0ae86ef0dea)) (q (w 0x2e1415b81bb1532 0x16c3cf882f16f2 0x1fec044801b0f8a 0xd4c3ec804711da) (w 0x1ee40028791007a 0x1d0a009c0130fca 0x26d418488f10df2 0x23b40a583048037))) (q (q (w 0x107c020403d8fb2 0xbbc04a811e8083 0x26b4033405b8662 0x5345ac8353029a) (w 0x136400a808186a6 0x1f940a689ac802b 0x91c3fb4089800a 0xd8c3ed40958112)) (q (w 0x143f284db09b2 0x15043fd40db812a 0x47e04087d881d7 0x8e4484835f1529) (w 0x29ec25082970ce2 0x174406d80810626 0xd8c3ed8021023e 0x143f28095002a)))) (q (q (q (w 0x189454a41418112 0xc1c1ec866f073a 0x50407b80d70616 0x47c04088ed0ba2) (w 0x1f6c01a80890042 0x1f9404a801506c6 0xd1c3e24035800a 0x11dc26e89fd102a)) (q (w 0xe401a40d78a3a 0x35c3f783e10802 0x1f6c06d80810ba2 0x1f9404a801506c6) (w 0x32c3e24035800a 0x32e00287e5033e 0x32c07bcb630f3d 0x7843fd80d70fde))) (q (q (w 0x22406d8081006a 0x1f9404a801506c6 0x168a00ac3bb000a 0x161c0d6879f0bda) (w 0x2044d6830b16c6 0x22400287e5012a 0x3641024015802a 0x158c52a4035898e)) (q (w 0x1f92044c6770ac2 0x5a43f24047808e 0x32e26d87da812b 0x8da06bc2f9034d) (w 0x17ac3c140db866e 0x5060aa81a0823f 0x4020a1c3fd07f1 0xb741c841018d2e))))) (q (q (q (q (w 0x24604885108297 0x1222081c3710205 0x13ac09f415588d6 0x57621a8200827f) (w 0x3720b4c19705a5 0xb640a240dd8d2e 0x65e1288396828b 0x1d5a004c3fd0011)) (q (w 0xaec01d41a18d26 0x4ce09a81328077 0x66209ac6930625 0xd9c3ff41998d76) (w 0x76e34286b2834f 0x18f201ac6970069 0x1a4c04641e1898a 0x8062ee828c811b))) (q (q (w 0x48203fc07f0569 0x1a743fd41218bce 0x8de25987fa840b 0x1fea123c6cd0ff5) (w 0x18e43fd4251870e 0xa4e31f87fa851b 0x1fea14ac37d0ff5 0x152c3fd429786ee)) (q (w 0xaee1c687fa856b 0x1fea169c37f0ff5 0xe2c3fd43138702 0xd4e1c487fa868f) (w 0x1fea1afc6af0ff5 0x1b1c3fd43638a92 0xdf636187fa86ef 0x1fea1bfc6c50ff5)))) (q (q (q (w 0x1aa42a943818d82 0xe1e35484248707 0x15421c4c6a90a99 0x80c1e0438b8d52) (w 0xa4c1be42038c56 0x7c616581f0871b 0xc821c2c385112d 0x54c1c5439183e6)) (q (w 0xe2e128837c82a7 0x93e096824f069d 0xc220bcc48702f1 0x51c19243978d72) (w 0x41411d80e7158a 0x41610584e900a2 0x7720a3c48703d1 0x44c08c83511372))) (q (q (w 0x54c36541e98842 0x2bac1a2415382da 0x692105c3b1076a 0x8c20841a5897a) (w 0x5fc03b40238812 0x77408b423b8292 0xd5208bc42100ea 0x6fc47841dd859a)) (q (w 0xa5c1be42cd877e 0xf041238237064b 0x22f4189837c86ab 0xe761e08247046e) (w 0x7021d5c0c90a45 0xbcc21183ab08c6 0xed21d5c65b0caa 0x157a1e9c5230ad2))))))) (q (q (q (q (q (q (w 0xcf423281531002 0xed41d881570ad2 0x196c1e984470a16 0xeac10e8073054e) (w 0x4a41da415386aa 0x872094c14710ca 0x4a42328073034a 0x4a60a985030cb6)) (q (w 0x4a42b484630f75 0x145c21141298cb6 0x101c04c41538886 0x181c1d481250cb6) (w 0x54c3018b070382 0x15942b386bb05e2 0xe0c2b9833d09e2 0x70435f837508c6))) (q (q (w 0x54c2108255160e 0x62c092c6bb05e2 0x81414a837e8383 0x9041768422843b) (w 0x117435d884684ab 0xb4c03b42a78be2 0x60c1dc43758626 0x118c27885728707)) (q (w 0xb4c1ba80ab0d7e 0xb4e35d83770702 0xea63cf802d0f89 0x4a21d5c60302a5) (w 0xb741c143d38c16 0xe0a1ecc6bb0676 0x54a1c1c6bb0ca2 0x17cc3ed43db8c36)))) (q (q (q (w 0xf6c1f9c79f0fee 0x183c1c1865b013e 0x1aec28e87e50756 0xfcc04f438387b2) (w 0x183c28e87e507b2 0x12bc094847e87eb 0x92430282d30382 0xcc41ec851d0886)) (q (w 0x196c2b08383067a 0x4a61d586bb07ea 0x92645b84cf0f11 0x1a7c21183df0879) (w 0x12bc3c8879f0fb6 0x59c1da8375024a 0x15a423185650252 0x110c1fa865b088e))) (q (q (w 0xf6435d851d0756 0xf4a094c383067a 0x11fc2118503034a 0x10d412a8125095e) (w 0xe0c19881290c36 0x147435d83ab0886 0x7041ce412587b2 0x121c32d83db032e)) (q (w 0x147435d83ab08ba 0x54c1f981668253 0x4a409283fd095a 0x496307851d0fca) (w 0x1fda094c2ef125d 0x206414841539032 0xe2a0d2c60f0fee 0x2ac1c041c1840a))))) (q (q (q (q (w 0xefc51e42d38746 0x1fdc3f285d7099e 0x142c307851d0fb6 0x110c4c0433d87b6) (w 0xe2e22184228707 0x1e7a1cec8d10f89 0x183c24385f102a6 0xe2c0b38383067a)) (q (w 0xd8c1a383768757 0x1174120879f03e2 0x7943fb43d3867a 0x17643fb41e582ce) (w 0x8dc23f81f303ca 0x90432d82af0c0a 0xf4c0a9833d08ba 0xe2c1d581670c1e))) (q (q (w 0xd8c45e41678706 0x145c0b341e586ee 0x1ee20b3c517127e 0x206439f81250612) (w 0x1e7c0df85d90c1e 0x108c301833d054e 0xa4457887f70886 0x147404a41258a2e)) (q (w 0x145c57881250f9a 0x36c188412582ce 0xb4c3f7433d866e 0x1f6c26783bf11ea) (w 0x494285824102f2 0x23ba1c1c51d0fca 0x1aec0bc87db099e 0x142c1c180950f9a)))) (q (q (q (w 0x14743f2858f024a 0xe0c26481368707 0x8e21d80228707 0xea404a839b0f99) (w 0x163c3158609051a 0x22f40a788ca8717 0x1aec0c186590ae6 0x117415b8230829f)) (q (w 0xabc4674231837e 0xe2c0a786590f8a 0x1e7c0df84850b96 0x8c43e6814f8d76) (w 0x1e7c22e85790b96 0xe8c2b942318be2 0xd6404a817d0482 0xfbc0a782b78f9a))) (q (q (w 0x11742c785f10462 0x52c0a74231890a 0x8c401183ef056e 0x11741c1858f024a) (w 0x1f12011c485026e 0x23f43f7414f8646 0x142c01184b509c2 0x8c628e87e48047)) (q (w 0xcfc11840238046 0x8c1c1879f0fb6 0x8c606480948047 0x3740d387c3057d) (w 0x21c2ef87c505ca 0x1a141d0839f055e 0x37c3f780510102 0x543c885d70fb6)))))) (q (q (q (q (q (w 0x17643cf85cb0726 0xbdc14d40df8f72 0xa6e1ad83610f8a 0x17642e5879f01be) (w 0x37e3dc80150f22 0x177a15bc66f04f5 0xce410981510096 0xb64040839f055e)) (q (w 0x5460408b288097 0xec0f08537057d 0x72408284168077 0xec3ed8235035a) (w 0x2c40258579157e 0x1a141d0839f010e 0x5443cf833901ca 0x37c40a87c5090a))) (q (q (w 0x1ee400a87910102 0x2c413c84168077 0x12e24282350392 0x12c0f086b10341) (w 0xce401d829b0af2 0x1f140a8879f01ca 0x543c880df102a 0x8c43fb87b90102)) (q (w 0x18c411c403b812a 0x12e2bc89070342 0xd9416d817f075d 0x1fbc19a837105ee) (w 0xec3e6830f0096 0x1fdc2bc827b0446 0x198c3e2404b84de 0x12c183808785ca)))) (q (q (q (w 0xf8a025c03b0f9a 0x1f142bc85b30006 0x1f6c3ca87a70422 0x24743e240b183e6) (w 0x5bc1d7835b06f6 0x17c411e81f30162 0x7bc0d687db0042 0x17c43240218392)) (q (w 0xbfc08886368163 0x18c4328289001e 0x8435f406380be 0xdc4107873d075e) (w 0x1b7c01383350206 0xc1c17282e90f8a 0x7240e681b903de 0xec025830b0f9a))) (q (q (w 0x219c3e2404b8fee 0x2da082c02701bf 0x1dec3e240b790ba 0x2bea0a8c35b06e2) (w 0x77e17b820f03be 0xdf20f0c0c30695 0x262108c3c1048e 0x172021c04308aa)) (q (w 0x2a3a02ec165037a 0x10c3ed805d018e 0x444089800f0846 0xa54130814d1196) (w 0xfaa021c05f01c2 0x1f6a070c45905a6 0x1fbc0b683e71232 0xc5c0fe87c10e6e))))) (q (q (q (q (w 0x1b6a0b6c0d9019e 0x364116820113d2 0x35601c80d101aa 0xb320dec2f51311) (w 0x236c0de42018bba 0xdd410842318cfa 0x13045384239846e 0x9e635d831484df)) (q (w 0x782073c0e70709 0xd1c41941e186a6 0xa2615d832684f7 0xa6e10282510651) (w 0xec41d9824d0d7d 0xa54102805a849b 0x196c231823880b7 0x1a2c4b642bb8782))) (q (q (w 0x18dc0878076857f 0xdf40558504859b 0x5fc1da42ff86ee 0x78413d828100ee) (w 0x60c19942f185e2 0xb41e04315821e 0x60c1da43178c56 0x992199c6bb0653)) (q (w 0x1b6c11781a7834e 0xddc1b1831084cb 0xc4c45e433f848e 0xd860bd83b30772) (w 0xd964de891311b9 0x93a1c1c29706fd 0xd7c15d424f821e 0x60c14b81a88577)))) (q (q (q (w 0xb7425682ba870b 0x33c0f981348577 0xbdc128829b064e 0xd8c09f4135840a) (w 0x94619b87e8827f 0xa6e12381470471 0x1da193c3530719 0xb1a1a3c2ab068e)) (q (w 0x4ac0928423051a 0x15cc2ba836301d6 0x4ae275824108ba 0xb1e0e185d90f31) (w 0x1f94163831d0fb5 0x1f3404081c3017a 0xb1e3cf8b9b0fee 0x1da0a6c14d001d))) (q (q (w 0x3243dc41e183c2 0x540028498863b 0xe2e3e683538f22 0x13ac1e442c7858e) (w 0x1d603a813e871b 0xa2209fc3c10589 0x84c31d420f841e 0xb4c1a3837e8513)) (q (w 0x7c2169c3a30156 0x7c622e83c100ea 0x782107c205041d 0xbb414841e184f6) (w 0x12ec101808d058a 0x4ae0be812a811b 0x4ac3ed85d70119 0x1fbc05d87b90102))))))))) (q (q (q (q (q (q (q (q (w 0x1f9400287910fca 0x61c2c4408d8482 0x9041d184e305a6 0xb1c3e6808d0257) (w 0x1f9400287910fee 0x9040f8408d8f9a 0x1ee41518aa8830f 0xa220f8c0bb0f8a)) (q (w 0xfc42e6820307d6 0x1d41f785b884f7 0x9ec3ed805101da 0x1fbc3dc81c90482) (w 0x17042f1427b8672 0xfac03482130cea 0x1a619c83f1077e 0x2bc56281d3001d))) (q (q (w 0x1f6c2758051017e 0xbbc107817500d2 0x7c4102833904f6 0x1fdc3e682c70fde) (w 0x1e4404687e50256 0x1a63e687e5000a 0xc72046c791017a 0x1a43e6808d002a)) (q (w 0x23604f895280d3 0xa0a057c29705e1 0xa5c03440bf852e 0x74e28d86d082eb) (w 0xa5c1da831703c9 0x1a40c4879f06be 0xa543e241e58f22 0x93419b87c483e3)))) (q (q (q (w 0x7c6034835f03e2 0x1e1c14a809f0651 0x794034835f03e2 0xd8c326857083e3) (w 0xedc0118311067e 0x1f140c48295066e 0x1fdc0f281f10f22 0xca20f2c06906be)) (q (w 0x7c614a83630502 0x364401835b0651 0xe8c14087ef098e 0x1f141af852506c6) (w 0xa5c18b8376841f 0xd7c3e2820f0427 0x83e0f2879f00d2 0x874034835f03e2))) (q (q (w 0x7c6034835f041e 0x166403e8af30f95 0x7f4336846f102e 0xd4251849f03ea) (w 0x28d40df80d90202 0xd62ec8689098e 0x18430783bb14c5 0x54c43584230fb6)) (q (w 0x844146820300ee 0x6fc1af81c1064e 0xa5410280eb06c6 0x1fbc01180350f8a) (w 0x7943cf85250746 0x18603487f703e2 0x1e7c1af82130f89 0x1a41af8061043a))))) (q (q (q (q (w 0xb741af832880c3 0x186030817500d2 0x1f32034c1ef0651 0x17c4a741018026) (w 0x5d605d835882a7 0x2f43e680610026 0xe406a80fc8383 0x22d422040d58bb2)) (q (w 0x2ac1be40fd8072 0x7961e18a3c8157 0x7c61e281cd10d5 0x7063e681c106a5) (w 0x1e7a0b1c8a902c5 0x22ec1828267073a 0xdfa0fac2430392 0xa5c19383b50476))) (q (q (w 0x52414f4203848e 0xc941bf83b30762 0x94c1354149852e 0x5fc1a582ff059a) (w 0x80c1da86790efa 0x232a107c247052e 0xb7445e81f5021e 0xb7410741f5841e)) (q (w 0x1fdc0fa87b88427 0xdd20fac1c100c2 0x17841d8821d82fe 0xee211dc33b05ba) (w 0x1e7a10ec3b1043a 0x7d40e082470476 0x8ac157820e8477 0x1f140fe81bf0b96)))) (q (q (q (w 0x7d411d824700b6 0x16e0e080610fee 0x1f6a0fac6a10f3d 0x84418988bd0536) (w 0xc9211dc3c1046e 0x8dc0e082470782 0xb7414d405b80b6 0x9361e0879f0fb6)) (q (w 0xd22129c2970381 0x284143426b83de 0xdd213dc26b0f3e 0x1fba141c35b0e8a) (w 0x1dc06c82930156 0x55c0b7817f01f2 0xc240e682830586 0x1ee43e282e50f22))) (q (q (w 0x93410d813e8157 0x7bc10e83350156 0x2ae3f284cb0f3e 0xf1407cc77f0e19) (w 0x70c4b2830b0612 0xe4c13d80ab0bb2 0x1fdc12387e50f72 0x18602d81c100c2)) (q (w 0x5ec04f82530769 0x70412381c100b6 0x3c125827e8157 0x1dc06380b5024e) (w 0xa0c161817f02de 0xcd43e282e514c2 0x15e42e58791043a 0x80a093c7b903de)))))) (q (q (q (q (q (w 0x49c11b879f03de 0x1843cf80ab0fee 0xfa030c1c100b6 0x163448d403f80d6) (w 0x182035c91301f6 0xb02030c1c1048e 0xc3c11183a907ae 0x8dc123814881f7)) (q (w 0xe4c187834501f6 0x1ee43c881c30446 0x7840bf804281f7 0x3ec3e2830905c6) (w 0x70405580610386 0x10e3fb87b900b6 0x7040218247015d 0x91c05f404380b6))) (q (q (w 0x19e4192405b82f6 0x91c04f821c80c3 0x2be08e834e8157 0x1e7a05fc24706c1) (w 0x43c45e40fb8676 0xca208ec3b5069a 0x4fe1b88127855e 0x706021803b0f99)) (q (w 0x1e7a0f0ca150fed 0x7843e24203804e 0x7d2101c1c10406 0x184400d41f58d76) (w 0x72426588bb0c26 0x2acc44a421b8b96 0x77e19a837103be 0x7040f087c50f3e)))) (q (q (q (w 0x7cc06d41e18406 0xebc15788bd0456 0x36e19b817b06e2 0x176448881c10f8a) (w 0xf1a101c7f70392 0x63c1158a0503ee 0x184c2ec81c9046a 0x22aa0c7cacd134a)) (q (w 0x20bc4c98a950236 0xe4045806d0562 0x1364019818f04e2 0x15e451a821b0f22) (w 0x21ac4d286130bb2 0x80c3fb81c90086 0xb7c00b845280db 0x6a08dc68505ca))) (q (q (w 0x28141d2401b839e 0x184c133866f05ce 0x8d456689f30612 0x136400d81c90bb2) (w 0x176451a82030f22 0x1f200dc7f70392 0xdac37989f10f8e 0x3f4158815b040e)) (q (w 0xdc400d82710882 0x46c3e282d905ee 0x1e4426c8acd0066 0x1fdc2ec803b0392) (w 0x70403680430d0a 0xc54465401b8406 0x1aec184824306e2 0x6c3e681c90067))))) (q (q (q (q (w 0x10c3fb803b03c2 0x143c30981e48037 0x6e00d87b880db 0x16203ec62d0c01) (w 0x268400d405982c2 0x33c5b9893081fb 0x1c0c08680a282b7 0x96c051c6dd1026)) (q (w 0x1b42a787f7063e 0x1b63fb84d90086 0x1f144f7819d0735 0x13642e589b500da) (w 0x6c4ef818d0fee 0x6fc07d830c80db 0x277c179806d035a 0x1fdc07e801b0382))) (q (q (w 0x116c1c887c480db 0xf9434787ef0432 0x28d43ac88130e6e 0xf141e18487136a) (w 0x176410088f10fb6 0x75425e879f037e 0x1fdc00d89df031a 0x1b407e84d90d0a)) (q (w 0x6c08580430382 0x3ee05d88a080db 0x10c01d83d90f99 0x53a086c06d0036) (w 0xec3e6801b013a 0x4343cf80fd0086 0xd40a7416180da 0x121c0cc87ef0a4a)))) (q (q (q (w 0x8c00d845d032e 0x1e7c021803b0f9a 0x3f43fb806d021a 0x8043ed416182c2) (w 0x1e7c07e84d302c2 0x6920b0c7f7021a 0x18ac3f786590a7e 0x14943fb802d006a)) (q (w 0x35c09480f2806b 0x5c4500800d042a 0xd43e2833106f2 0x15ac0bb86bf117a) (w 0x1aec22e84e70902 0x4343cf87f70046 0x5843f280fd01ea 0x1b4021803b0f9a))) (q (q (w 0x6843f7400d8036 0xabc32a82fb0c56 0x21ac590860f0776 0x343ed848b1176) (w 0x3f401186bb0af2 0x1fdc086879f037e 0xec3e681610fca 0x5aa006c06d0086)) (q (w 0x55c16787ef0266 0xe40df803b01aa 0x10c59082b90562 0x1f6c0a787f70bb2) (w 0x1f9400682d70196 0x434011879f02c2 0x1f3400d86bb01fa 0x10c3fb806d0076))))))) (q (q (q (q (q (q (w 0x10c04a87cc801b 0x17c411381048037 0xd043fb87db00a2 0x8e02180950036) (w 0x1c942bd845f000d 0x6e41ab80a3003a 0x153c43381cf136a 0x1a140118791060e)) (q (w 0x10c530800d012a 0x1e17287f70996 0x5ec1d780b1035d 0x6b400687cd0682) (w 0x1fda00ec7f70302 0xd5c4564023962e 0x7436c87250f22 0x28dc0dc80230c1e))) (q (q (w 0x298400383bf0302 0x1e8c26587f705ca 0x1e0068043012a 0x763e680270f89) (w 0x3402186a50449 0x842368b34806b 0x3e418486730372 0x15e42e5804b006a)) (q (w 0xb240e789b503e2 0x1f343c887c5066a 0x132c34287f7003a 0x1c0068043012a) (w 0x12a429281da8043 0xfb41b786a30c5a 0x73c01a84670fde 0x134442a832b1592)))) (q (q (q (w 0xcd43c88023115a 0x7427987cd0f8a 0x175c1df8155146e 0x1e8c003802107e2) (w 0x10c3fb8095001a 0xc32003c79f0996 0xcec12c801f037a 0x1f6c3dc85f10212)) (q (w 0x95a00ec00d0f9a 0x6dc0d1805f00aa 0x183c4ef80c5035e 0x1f343dc80230212) (w 0x1e8c00e83f11736 0x254003879f001a 0x2da003c7e50086 0x224052401d8676))) (q (q (w 0x60c0e9856f0aea 0x13741f686bb0a3a 0x1ac4251401f88ee 0x3641f081a11212) (w 0xb942bc801f0fde 0x10c34287db0196 0x1fdc3dc87910f8a 0x8613a8422803f)) (q (w 0x1aec28d84570d79 0x8414881c48047 0x3426e802304ea 0xd741564021895a) (w 0xafc1ad81f305aa 0x7c01087ef1212 0x1ccc3e282e5071e 0x1ee435d809f0f22))))) (q (q (q (q (w 0x1aec135800d003a 0x10c01d87cd0f3e 0xd14222401d801a 0x3404f81830602) (w 0xcca00ec01d0446 0x3404f801d06e2 0x344132401d863a 0x69c502803911ba)) (q (w 0x17640218685001a 0x2f400e401f8fee 0x134c477401d8382 0x8e00682288043) (w 0x734235846d0605 0xefc564848d0372 0x10cc0a587db0bae 0xe544a0403b8c1e))) (q (q (w 0x138422e85f10aea 0x28ec01087ef0fb6 0x1f6c02f80708043 0x8401d8b170272) (w 0x1e7c196879109a6 0x1fdc3dc809f0d76 0x1f340c1800d0046 0x86021801d012a)) (q (w 0x18c140810f0259 0x4dc3dc8331075e 0x8e0c1837104c2 0x287c18480f90615) (w 0x70c2ec800d09a6 0x8cc4ef403b8fee 0x261c337804b84fe 0x4e43e2835b00f2)))) (q (q (q (w 0x8c03187b90652 0x287c01d809f0d76 0x7404a879109a6 0x842ec80430d0a) (w 0x8e0c1800d0fee 0x17342ba8add026d 0x253c0c287db020e 0x18c09c81c308c6)) (q (w 0x27c35d818b1736 0x3401087f70046 0x743f281c10306 0x861278280803b) (w 0x1fdc00e8911000d 0x1e445cd84850f8a 0x2a042bb845e8047 0x7cc0fc86db08b6))) (q (q (w 0xc84512804a80db 0x6cc3ed848700da 0x73c4da8991003e 0x27c00187ef00c6) (w 0x153c2ec8a1f001a 0x1fdc265803b0f72 0x25400e80070d0a 0x1f140118043090a)) (q (w 0x1f6c4588b9a803f 0xebc49e805f129e 0x1214003817b066e 0x27c00f87f7003a) (w 0xa8413f4023801a 0xebc0bf81450af2 0x88c1b880630206 0x7424280070bb2)))))) (q (q (q (q (q (w 0xcc4006809f0fee 0x1e4401d87b905de 0x121400380950046 0x6c00f8043003a) (w 0x3ec3d9401b890a 0x1e003801c803f 0x1efc0038911003d 0x1e4405e801b0fee)) (q (w 0x340bd8272800f 0x72a003c791000e 0x219403b80c3015e 0x7e0b7817f0502) (w 0x26b2011c01b0fc9 0x340f7806304da 0x20a01dc0230f3e 0x2b3408d8b0f02da))) (q (q (w 0x298401d85d90386 0x1f1406487b905ca 0x1fdc34284d90046 0x8e003801d0086) (w 0x2872025c2b714c1 0x72a000c001005e 0x7c01089ad0466 0xd6c148801f80c6)) (q (w 0x142c34284f50f8e 0x74006801b0fca 0x407f40218086 0x76c52085310aae) (w 0x1a9437f85970bee 0x144c319875b0af6 0x171c56684d90036 0x10c00e81c30bb2)))) (q (q (q (w 0x1c18780210fee 0x1f9406487b90076 0x1f6a000c0230036 0x1ad4365828f04e2) (w 0x14942968a2f0fde 0x1a142f38121108a 0x10c03d801b0fca 0x743fb85d909b2)) (q (w 0xd441140218eb2 0x7a011c7f70cd6 0x183c2fb86b506b6 0x17d42bd85210b2e) (w 0x1a141c980230042 0x1ee402181c30002 0x3400d87e50192 0x1fdc01d85d9000e))) (q (q (w 0xe41de8404803f 0x14943f786cb0fb6 0x10c1d3855904de 0x6c3f2801d09b2) (w 0x262a010c7f70bb2 0x14a40c985471622 0x8400f84190d4e 0x70c000807b0d0a)) (q (w 0x3243dc84d90086 0x1764003801b0fca 0x7e00e87f70076 0x1bec37a804b0db1) (w 0x16c452081fb03ee 0x8c2f3841b0c5a 0x2b3400e800d0086 0x863fb89a50af2))))) (q (q (q (q (w 0x14a430c87550241 0x10c401084190d4e 0x1ec00f89a510d6 0xec2ec81c30002) (w 0x13643f280c90f72 0x3402187f70d0a 0x1c1c9801b003a 0x1e2c780018382)) (q (w 0x2d3c1f582b50e51 0xe0403982e1028e 0x91c11c847f08b2 0x10d41fe82370782) (w 0xff449a400d8002 0x87c000401b8002 0x3615d800c803b 0x200fc5ef0001))) (q (q (w 0x17b40004021879e 0xbe59e80008047 0x201ac5850001 0x169c000403b8b0e) (w 0x12e2d280008087 0x2036c5a10001 0xf5400040718b3e 0x1ee1e8800080e7)) (q (w 0x2044c5eb0001 0x75c000409583ce 0x2be2d18000814b 0x2058c61b0001) (w 0x23e400040b79186 0x31606980008187 0x2068c8fb0001 0x216c00040d390ee)))) (q (q (q (w 0x35e578800081ab 0x2079c5b70001 0xa9400040e381c6 0x3ee21f800081f3) (w 0x207ec4b10001 0x56400040ff8566 0x4160a080008207 0x2083c1230001)) (q (w 0x162c00041098a72 0x2160428000821b 0x2087c3fd0001 0x164c000411b8a12) (w 0x48e28f80008243 0x2094c4350001 0xd0c00041338516 0x260048000826f))) (q (q (w 0x209cc1430001 0x1fc00041418e52 0x50e2be800080ff 0x20a2c4b70001) (w 0xc400041478a02 0x53e13e80008063 0x20aac15d0001 0x28440004037806e)) (q (w 0x4ee09d800082b3 0x20aec1950001 0x29c000416182ca 0x3060608000814f) (w 0x20b2c19f0001 0x14c000416982d2 0x106020800080a7 0xd9208fc11f0001)))))))) (q (q (q (q (q (q (w 0x1740004007800e 0x5ae118800080bb 0x4b2000c6410001 0x12bc276412d8226) (w 0x11e409480030fde 0x124435e400380e6 0x44c0968637011e 0xc0c186bb12ea)) (q (w 0x6c3e284850a42 0x4a405780730282 0x24a43e24003821e 0x1f32001c31d0006) (w 0xc740018791002a 0x1f3200dc0bd0007 0xfc43c880150476 0x35c15a83ea811f))) (q (q (w 0x55404b838108b2 0x4a412383c1021e 0x1f34001808f046e 0x343c8831d002a) (w 0x1e4418e80150f9a 0x2421140038006 0x43c020836d0013 0xb640948663001b)) (q (w 0x1f3418e83010006 0x842001c31d002a 0x1e4200ac2d9052a 0x10400440038006) (w 0x32004c129021e 0xb6418e830102ca 0x187a006c1290036 0x51c3ba401b94a6)))) (q (q (q (w 0xfaa020c4791036 0x30405b85c30036 0x6e09484590006 0x43c00d80410011) (w 0x8dc00181290782 0xe006831d0602 0x48a004c15d0265 0x4a424383e907ba)) (q (w 0x43c07e400d895e 0x6a020c00d0037 0x6ba00dc0030252 0x25e062808f804a) (w 0x1a04099809512e9 0x104257812908fa 0x106001841d0252 0x2de0f4811306e5))) (q (q (w 0x1f14060c7ab0f3d 0xbc0208244818b 0x25d401481448083 0xc240d68003016e) (w 0x1043dc80c5010e 0x6e20e801a8053 0x3a4026810700ed 0xfa408d84ef0552)) (q (w 0x4a427284870b36 0x4dc10680f28083 0x10400d404d895a 0xbc014824508fa) (w 0xd0416e804c8037 0x1f143dc81190182 0x3200dc0290036 0x24a404b40098012))))) (q (q (q (q (w 0x1ee4001810f013e 0xa4412280090f8a 0x6b409940098036 0x1f143dc80c510ce) (w 0x7cc41240098012 0xf2c1ad8865123a 0xeec021400d8682 0x6c06b80088053)) (q (w 0x38c10b80708013 0x24094810f021a 0x35c23e829c8037 0x6c020c4af0252) (w 0x402004c2450012 0xc1ac401b8006 0x2dd203bc009009b 0x914087804101c6))) (q (q (w 0x26004801b00ee 0x6c40038367130d 0x153c00b88671322 0x1e26582e50d0a) (w 0x3a004c00906a9 0x30c06a82f501a6 0x2400d40418676 0x1dc001817480ef)) (q (w 0x1de0a580098012 0x13843f781510f21 0x1aec092845d0d7a 0x1ee41cc84ad0352) (w 0x1de004818300ee 0x1f34040c081008d 0x2de00180878f72 0x61c02640c180ee)))) (q (q (q (w 0x13600480c100ee 0x1ad403c80931225 0x6a41ad88650b8a 0x219c48a81c7036a) (w 0x1f1412480778306 0xc643dc87e50f22 0x24026801d0006 0xc04380090732)) (q (w 0xf0412080e0803b 0x7403cc2370252 0x7600484ad009a 0x117404f802f0cb9) (w 0x8cc0a7404d8d76 0x2e409680ad001e 0xd140c540c180c6 0x484005805281a7))) (q (q (w 0x14e35d808c8017 0x77432e849d0415 0x43c35d809f005e 0x1ee4062801d0012) (w 0xc043801d803a 0x2360878078810f 0x9041c6816702f1 0x1f3400287910782)) (q (w 0x5f404680030fca 0x1f943e680050f22 0xc0048087003a 0x2e243800a803b) (w 0x952043c02f012d 0x1e422e81030272 0x1e61e0810f0482 0x1f34002807f008d)))))) (q (q (q (q (q (w 0x1f940f184ad0082 0x1fba002c01d0006 0xc3f2800b10ae 0x43c09480af0776) (w 0x43c001812901f6 0xc002817502b2 0x2403c801d0012 0x2600d889d000b)) (q (w 0x108a005c0030fc9 0x7614882610212 0x166c08d812f0735 0xc24335819b0fde) (w 0x1ee43cf801d0376 0xb6409483710016 0x2e00d8277090e 0x7603d81610085))) (q (q (w 0x2e00280090015 0xabc1488063035d 0x110411781ad0376 0x2374067832f03e6) (w 0x1f6c3cf85dd0072 0xdc433187b90f22 0x2c00282d905ee 0x472004c0090036)) (q (w 0xdc417b81830d76 0x19c3e68009000a 0x1400a80098006 0x2403c80030202) (w 0x1f940ad88828013 0xcdc07a82d90006 0x1413c8009000a 0x2600280150012)))) (q (q (q (w 0x644499400b816e 0x240808078802b 0xd62004c00b0006 0x240028003014e) (w 0x332001c0090176 0x232c166811100ba 0x26b2002c2f704ba 0x1eac04240098286)) (q (w 0xafc0188519135a 0x1f143cf82e503fa 0x841f887910f72 0x16a2004c0030012) (w 0x2e00188cb0152 0x409880d10845 0x227406389ad016a 0x1f94064800906e2))) (q (q (w 0x12408a800e8003 0xaf4110823f009e 0x7c0f7815d04da 0x1c05540098006) (w 0x18c00483450f3e 0x43c887b90f8a 0x98400284228013 0x24002c371113a)) (q (w 0xd42004c001090a 0xb3416d804f050a 0x7c01d809b05fa 0x2c6a00dc1130842) (w 0x12411f8221050a 0x6c08b800f10be 0x44c08c8421003e 0x254007401b8006))))) (q (q (q (q (w 0x6e08c801b014a 0x28c374803f1241 0x86287899f1026 0x8424783bb015d) (w 0x219c4da81b5038e 0x108a010c5f5006a 0x1ee43e28021023e 0x88c26583f10f22)) (q (w 0x1ee200dc01b003e 0x6e00d81ad01be 0x1e443e2809d0f3d 0x2400080030036) (w 0x204c008800e8037 0x232c2fa81310222 0x8644e83710846 0xe6c032819d03d5))) (q (q (w 0x8406b811f14c6 0x27344da850b0776 0xb9c174890f072e 0x1e7c0dd83090ce2) (w 0x6c44e81df0f72 0x2600480010996 0x224071801d001d 0xec4ee401b805e)) (q (w 0x2cc00d401d8166 0x8600f80408037 0x7e00f816b0185 0xc619880d513bd) (w 0x7c3cf809d0f8a 0x6e00187910036 0xa5c00fc3ad0239 0x2201ac20f048e)))) (q (q (w 0x58a000c0010036 0xd0402883cb05ba 0x22f2004c0030112 0x22741c483af01ce) (w 0x2fc0bd8b2306e2 0x54c49e401b866e 0xcdc0bd809f075e 0x29b4123403f8002)) (q (w 0x22432b8655088e 0x1bc315802f013e 0x25445728093027a 0x1f141d485d303fa) (w 0x4ec01f87b90f3e 0x2d7c26580f50726 0xd201fc0030002 0x10605f824700c2))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,110513871847521),(1,102),(2,7822288782598327173164),(3,38386973823950984403296281),(4,7416460412426223091865),(5,74356833982062435901964440),(6,70124818742057252243824693),(9,116560312934465),(10,58156280691382996546322218572942319686),(11,30240126869509),(12,1416257950665934526023531455061164491360509976),(13,106115154255969),(14,1859765),(15,9445602264933394170033),(16,905329640188846249),(17,1908905),(18,116561655931021),(19,106115154387097),(20,129757942677573),(21,108312969625746),(22,60480052191273),(23,1941548),(24,12953510069),(25,106109314965540),(26,7121276476247941849133),(27,1153051260469248096),(29,1859747),(30,1787962040972099629),(31,905329640053940268),(32,8781519457934925111341),(33,129757942939812),(35,116556755902524),(37,129757540286628),(38,1044945627421343788),(41,477899867930533810982479462444),(44,3578997139462407987212),(45,106113140768812),(47,9731940396),(52,9445602264932319756332),(53,2587126029899132569121839824201979019992891396),(54,129757943185572),(56,129757943185604),(57,14295801989),(58,9445638276685834993760),(59,262726069780533652672040463991932115591193),(61,13490495621),(62,38387896264766051968630826),(64,116556755902517),(65,468396903785332753),(67,8560244123285209776172),(68,1908937),(69,4021719004379605180441),(71,71334445677578613339488300),(72,900820541056557159),(74,11342749829),(78,3800412115392084123673),(79,12953460780),(80,1153027619761102892),(82,11342749859),(85,106115221143596),(88,1941739),(96,990898031632261164),(98,100066832850989),(101,13422501913),(105,7121262966551390388320),(107,1941722),(109,7121267455303314907172),(110,391848905400533023),(114,100616656592982),(117,122610244370528),(118,905332388095271008),(119,3800452665933491224649),(120,160630891546948053393114602613965475487760),(123,92363339243565),(124,86870814924844),(127,13154721836),(130,140751448383532),(133,1482836),(138,106114550227088),(142,1153027620231069856),(146,15906611296),(147,1153027620230398001),(149,118207768674400),(154,455617247462315248014429184073),(159,1153027619760635953),(160,1044959372995371172),(164,1153056757490581630),(165,1062960025931423840),(166,9798975532),(172,1482917),(174,11342749740),(175,2324564498155655331856),(180,129755325423660),(185,140750441873561),(193,12953329760),(196,106113677860960),(197,12953518176),(212,869299193029853280),(213,2576158204948905229210320479182870),(215,1062946280089681964),(219,1062946280492531756),(232,584362711161498060632718368812),(236,954846689859543064),(239,106115154387096),(246,436900846807425041),(247,106114751733804),(250,106113140523048),(255,31132127499067310207008772),(258,16577388670),(260,3800358068347996520473),(263,869291493562261549),(265,869287645271564333),(288,17248010336),(289,12214247475),(291,17248559230),(296,7121298996998213673056),(309,1153027618821578796),(329,16040452222),(330,106115691372670),(331,12953575550),(332,105557210341421),(337,98960409075757),(339,1071967225186164832),(357,11879653534),(360,609123930057148801982461698073),(367,30240126869539),(373,990910679572824196),(397,6641584528450663063560),(401,106115154485344),(404,1153027620231053408),(414,7121298996997542584416),(431,141300197212256),(433,122606217838688),(443,1153052361390276734),(449,1153056759436812414),(450,106114214510688),(451,1076488965479981159),(453,1573016),(465,122609975935072),(468,100066833317991),(486,38387232132428803246161937),(491,3800358072196287201305),(503,14362927207),(521,7969898771131109802080),(558,14027399264),(561,14026940512),(577,100067035111527),(585,990910679573217413),(622,119311441764448),(629,119310501748832),(648,109962437927015),(654,14832803936),(671,122610245099616),(673,122610244640864),(693,9445732885817342951520),(695,9445732885817342558304),(696,9445732885816805687392),(740,32040113307019470459617296),(847,360328107062009881),(861,17248559200),(873,213857293451268),(874,1004417622379003936),(921,106115154387040),(925,55617339782617703767531593),(951,12953493673),(966,117661167190105),(974,860244157368016937),(1004,32988905971717),(1014,5354813653491273922465216791248900),(1044,463904850171019305),(1058,3911115109377417396240),(1075,3691421732),(1118,12953460894),(1142,4026966035),(1156,391847256133091353),(1161,16624427273292065200537604),(1180,32989040255012),(1181,270246217769132073),(1182,106115691372688),(1192,463904850171043881),(1197,414377898519330841),(1212,109961364119641),(1224,436897545118228497),(1238,1745058),(1242,53332421574741),(1252,797228950245154852),(1274,1765480877145907216),(1301,382846103252623385),(1346,4353854988144777797702),(1369,12953436321),(1384,38387453524891685003911241),(1394,463901001746030614),(1425,118210453495961),(1455,1253460),(1462,118780872923781789647544352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x26000817b0011 0x57c3168b6d13e9 0xae441480410d62 0x24ec315822b0562) (w 0xea42e981bb03fa 0x1f1417280090f3e 0xfc3dc84cb01ea 0x26001800116be)) (q (w 0x1e7c2e981bb01b5 0xfc3dc8009004e 0x1c2004c0030002 0x19f417e806d0056) (w 0xa4c32182e1022a 0xae020820f006a 0x600080bb0011 0x6a2004c0890099))) (q (q (w 0x15c407583870556 0xa9c09280d70162 0xc22e86bb0296 0x6ec01940358306) (w 0x1ee401a879f0012 0x843cf40098002 0x150c06b40218062 0x196c09288bd0ae2)) (q (w 0x1f14016862b0ca6 0x60c22e86bb0112 0x2419180210006 0x15411f40018002) (w 0x1cc0db805f0906 0xbc07f815d035e 0x2600182dd0002 0x1640ff836700d5)))) (q (q (q (w 0x71c0da826904c6 0xc4338307035a 0x2416e87db0043 0x44bc82430046) (w 0x2f43dc87910f8a 0x5740118086805b 0x1f92019c00103de 0x7b4104402d805a)) (q (w 0x2b940fe89130d62 0xb7c00b863112a2 0x1f143c883a90f3e 0x44bc87b90fb6) (w 0x5e5af802d0006 0x9e00b802703bd 0xb64d6802f02d1 0x6ec116837105a1))) (q (q (w 0xbe43c8879f0072 0x428887db135a 0xc00b86a3004e 0x18b422480f0806b) (w 0x2b441e6869f0c62 0x1fbc0dd83e10a5a 0x1f6c01a87910f3e 0x1a34000851112f2)) (q (w 0x1ee40168003004e 0x5e3f280170036 0x1f143c880070f3d 0x82003c4850066) (w 0x1e44121802305ba 0x1c06287db0f8a 0x5c26580010f72 0x5c2428004800f))))) (q (q (q (q (w 0x1f44224005800e 0x97c335866f0a1e 0xc244ad82b10116 0x28ac4c8831b0616) (w 0x26d43cf80390376 0x1f6c2e8879103be 0x132c00087b9000a 0x160018007002e)) (q (w 0xbc11e802503a1 0x8c16e815d01fe 0x1e00180010682 0x5ec00c850b0181) (w 0x1f1407a868d0726 0x1c288879f0006 0x1ee426584850002 0x2c8c3f740078006))) (q (q (w 0x1c19b87db0e76 0xc00b80050002 0x36011800c800f 0x6404183690b91) (w 0x18b40dd81fd12a2 0x341d4879f0c62 0x132c1c987c502f6 0x1ee43ed85d101ea)) (q (w 0x6c001868d0002 0x160028017000e 0x8c003c0090065 0x2600280ab068a) (w 0xa4c32c86d506ed 0x27c1da81571566 0x44bc8247005e 0x260028009052a)))) (q (q (q (w 0x84c3cf81bb07ad 0x1f6c00287910f8a 0xc3dc80010012 0xbdc00f8148801b) (w 0x91c1028295041e 0x26002800d0012 0x83c0b986470055 0x1402d82470082)) (q (w 0x24f400340058012 0x118c011826b00d2 0x502003c6bb020a 0xbac29f803b014a) (w 0x11dc28e84930ade 0x1c3cf400989ba 0x1dc3e24007800a 0x1a1c3c887e50e66))) (q (q (w 0x32c0ec400d8006 0x2400087db001a 0x1e7c0c186bb0046 0x1fbc00380050f72) (w 0x2422003c00503ea 0x17441f082e50356 0x1e443ed87c501b2 0x1e3434387330f72)) (q (w 0xc0028001092a 0x140fa80070f3e 0x26407c8056800f 0xdec49e846300be) (w 0x27c0c1832900a6 0x2600082230d76 0x62c18d813f0689 0xe411185d30d76)))))) (q (q (q (q (q (w 0x243c880010fb6 0x260038003000a 0x284194879d0f89 0x3635d809f0006) (w 0x2544115835b024d 0xc2e981bb03fa 0x9444e4833c802f 0x174c00b87c506e2)) (q (w 0x3400186bb0376 0x1400380090f72 0x260028385000f 0x36004800501a5) (w 0x5e1af83a30705 0x5c10282950015 0x1c004800d040a 0x19e41c14009800a))) (q (q (w 0xca445e811d06c6 0x1c14b818906be 0x2a12002c0050012 0x23c0254007802a) (w 0x4064802f013e 0x6002801d02b2 0x1e7a004c0bb0009 0x42a005c0050ede)) (q (w 0xc0028791013a 0x243e280010016 0xe2c000c0050062 0x2600087cc800b) (w 0x1fb2005c0f50009 0x12005c00b0fb2 0x563f2800d817a 0x104a00bc0b90009)))) (q (q (q (w 0x1402284eb00f6 0x15ac1d183ee8033 0x90422e84eb01da 0x3a00dc0050006) (w 0x4ac00240198032 0x13d406b8042803b 0xf8400580070776 0x1b4c371801d0fde)) (q (w 0x6d401e88ed0ec2 0xb9400880951272 0x1f1400785d1099e 0xa6434380190fb6) (w 0x5401182230102 0x1e000800d0006 0x6c1658125006d 0x3e002824100ea))) (q (q (w 0x13d400580d70051 0x1d84369853b0dc6 0x11a41f080dd01de 0x71c3f7803d11da) (w 0x17442678939003a 0x3c3e287db05ca 0x8c003818d014a 0xc04082990446)) (q (w 0x6000800d002a 0x312003c0170299 0x4c00387b90002 0x1f6a000c00d0012) (w 0x3c25d8091026a 0xc00a80e50672 0x1ee402380f7000a 0x4c00080070546))))) (q (w 0x12000c00d0012 0x12000c001015a 0x10176 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h56 h58 h60 h62 h64 h74 h93 h94 h120 h122 h125 h126 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u78 := (R (R (R Z3978 u14 14) u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z935,(R Z1842 u164 164),(R Z2722 u181 181)⟩,⟨(R u7 Z339 7),(R Z1124 u94 94),(R u121 Z2109 121),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R u74 Z576 74),Z1288,(R u101 Z2304 101),Z3427⟩,⟨(R u78 Z799 78),Z1589,(R u57 Z2503 57),Z3940⟩⟩,⟨⟨(R u65 Z64 65),(R Z969 u67 67),(R u101 Z1901 101),(R u120 Z2791 120)⟩,⟨(R u1 Z402 1),(R u71 Z1167 71),(R Z2194 u171 171),(R u121 Z3040 121)⟩,⟨(R u78 (R u74 Z683 74) 78),(R (R Z1366 u28 28) u155 155),(R u78 Z2373 78),Z3550⟩,⟨(R u65 Z847 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z4000⟩⟩,⟨⟨Z179,Z1020,(R u101 Z1938 101),(R Z2858 u103 103)⟩,⟨(R u74 Z481 74),(R Z1206 u56 56),(R u60 Z2229 60),(R Z3258 u125 125)⟩,⟨(R u7 Z725 7),Z1437,Z2411,Z3663⟩,⟨Z878,Z1728,Z2643,Z4042⟩⟩,⟨⟨(R u78 Z288 78),Z1081,(R u120 Z2056 120),(R u57 Z2920 57)⟩,⟨(R Z515 u3 3),(R u120 Z1228 120),Z2254,Z3328⟩,⟨Z776,Z1560,Z2463,Z3753⟩,⟨Z903,Z1773,Z2676,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z944,Z1865,(R u101 Z2742 101)⟩,⟨(R u7 Z343 7),(R Z1128 u94 94),(R (R Z2138 u58 58) u170 170),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z597,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z2325 u125 125),Z3471⟩,⟨Z803,(R u93 Z1594 93),(R u121 Z2525 121),Z3948⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z991 u28 28) u148 148),(R u37 Z1907 37),(R Z2804 u126 126)⟩,⟨(R u65 Z424 65),(R u71 Z1174 71),Z2217,Z3211⟩,⟨(R u78 (R u74 Z691 74) 78),Z1390,Z2385,Z3604⟩,⟨(R u65 Z856 65),Z1637,Z2594,(R (R Z4015 u62 62) u126 126)⟩⟩,⟨⟨Z183,(R (R Z1049 u5 5) u29 29),Z2022,(R u120 Z2893 120)⟩,⟨(R u78 (R u74 Z485 74) 78),Z1213,Z2234,(R Z3263 u125 125)⟩,⟨(R u71 Z740 71),(R Z1446 u124 124),Z2418,Z3670⟩,⟨Z882,(R Z1735 u33 33),Z2647,Z4067⟩⟩,⟨⟨(R Z296 u69 69),Z1093,(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨Z526,(R u57 Z1245 57),Z2264,Z3359⟩,⟨(R Z780 u14 14),Z1572,Z2476,Z3810⟩,⟨Z908,Z1799,Z2683,Z4140⟩⟩⟩,⟨⟨⟨Z35,Z950,Z1869,Z2760⟩,⟨(R u71 Z366 71),(R u7 Z1139 7),(R u74 Z2158 74),(R u57 Z3012 57)⟩,⟨(R u93 (R u78 Z631 78) 93),Z1352,(R (R Z2353 u14 14) u62 62),Z3500⟩,⟨(R u1 Z821 1),Z1604,Z2551,(R (R Z3958 u62 62) u126 126)⟩⟩,⟨⟨Z157,(R (R Z996 u28 28) u148 148),(R u37 Z1911 37),Z2824⟩,⟨(R u74 Z470 74),Z1183,Z2221,Z3231⟩,⟨(R u7 Z707 7),Z1421,Z2392,Z3613⟩,⟨Z866,(R Z1654 u94 94),(R Z2616 u179 179),Z4022⟩⟩,⟨⟨Z187,(R u93 Z1058 93),(R (R Z2035 u39 39) u56 56),(R u120 Z2901 120)⟩,⟨Z496,Z1220,Z2238,(R u120 Z3310 120)⟩,⟨(R u71 Z748 71),(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z2432 u103 103),Z3696⟩,⟨Z889,Z1754,(R u60 Z2655 60),Z4105⟩⟩,⟨⟨(R u71 Z320 71),(R Z1099 u150 150),(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨(R Z540 u67 67),(R u121 (R u93 Z1268 93) 121),(R Z2273 u124 124),Z3382⟩,⟨(R u78 Z788 78),(R u93 Z1580 93),Z2485,Z3820⟩,⟨Z915,Z1818,(R u120 Z2692 120),Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z958,(R u37 Z1885 37),(R (R Z2777 u56 56) u62 62)⟩,⟨Z386,(R u7 Z1149 7),Z2185,(R u121 Z3036 121)⟩,⟨(R u93 Z644 93),(R (R Z1362 u28 28) u155 155),(R u78 Z2362 78),Z3519⟩,⟨(R Z833 u145 145),Z1614,(R (R Z2565 u58 58) u178 178),Z3987⟩⟩,⟨⟨Z161,Z1008,(R u101 Z1932 101),(R u120 Z2834 120)⟩,⟨(R u78 (R u74 Z477 74) 78),Z1194,Z2225,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z716 7),Z1428,(R Z2404 u39 39),Z3645⟩,⟨Z873,(R Z1658 u94 94),Z2626,(R (R Z4032 u62 62) u126 126)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R Z1072 u69 69),Z2052,(R u120 Z2909 120)⟩,⟨Z503,(R u120 Z1224 120),(R u60 Z2242 60),Z3321⟩,⟨Z764,(R (R (R Z1525 u14 14) u29 29) u62 62),(R (R Z2456 u64 64) u176 176),Z3743⟩,⟨Z897,(R Z1761 u97 97),(R u60 Z2662 60),Z4109⟩⟩,⟨⟨Z334,Z1105,(R u121 Z2096 121),(R u121 Z2938 121)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R u121 Z1276 121),(R u37 Z2281 37),Z3388⟩,⟨(R u78 Z795 78),Z1584,(R u57 Z2490 57),Z3825⟩,⟨Z922,Z1828,(R u37 Z2710 37),(R (R Z4160 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z938 u3 3),(R Z1843 u164 164),(R u101 Z2729 101)⟩,⟨(R u7 Z340 7),Z1125,(R Z2112 u97 97),Z2999⟩,⟨Z577,Z1293,(R u101 Z2307 101),Z3446⟩,⟨(R u78 Z800 78),(R u93 Z1590 93),(R u121 Z2516 121),Z3941⟩⟩,⟨⟨(R u65 Z65 65),Z970,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2792 120)⟩,⟨(R (R Z410 u10 10) u137 137),(R u71 Z1169 71),(R Z2195 u171 171),(R u121 Z3041 121)⟩,⟨(R u78 (R u74 Z685 74) 78),Z1384,(R Z2376 u126 126),Z3599⟩,⟨(R u65 Z849 65),(R (R Z1630 u64 64) u160 160),(R Z2591 u122 122),Z4002⟩⟩,⟨⟨Z180,Z1021,(R u101 Z1939 101),(R u120 Z2889 120)⟩,⟨(R u74 Z482 74),Z1209,Z2230,(R Z3259 u125 125)⟩,⟨(R Z728 u143 143),(R Z1443 u124 124),Z2412,Z3665⟩,⟨Z879,Z1729,Z2644,Z4043⟩⟩,⟨⟨(R u78 Z290 78),Z1087,(R u120 Z2057 120),(R u57 Z2921 57)⟩,⟨(R Z519 u3 3),Z1235,Z2256,Z3351⟩,⟨Z777,Z1562,Z2466,Z3754⟩,⟨Z904,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2677,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z945,Z1866,(R u101 Z2745 101)⟩,⟨(R u7 Z344 7),Z1129,(R (R (R Z2140 u10 10) u58 58) u170 170),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z599,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2329,Z3489⟩,⟨Z804,(R u93 Z1595 93),(R u121 Z2529 121),Z3951⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z992 u28 28) u148 148),(R u37 Z1908 37),Z2806⟩,⟨(R u65 Z431 65),(R u71 Z1175 71),Z2218,Z3225⟩,⟨(R u78 (R u74 Z696 74) 78),Z1391,Z2386,Z3608⟩,⟨Z859,Z1641,Z2606,Z4016⟩⟩,⟨⟨Z184,Z1050,Z2026,(R u120 Z2894 120)⟩,⟨(R u74 Z486 74),(R u120 Z1215 120),(R u60 Z2235 60),(R u120 Z3298 120)⟩,⟨(R u71 Z742 71),(R (R (R u93 Z1495 93) u94 94) u125 125),Z2420,Z3689⟩,⟨Z883,Z1749,(R u60 Z2649 60),Z4072⟩⟩,⟨⟨(R u7 Z304 7),Z1094,(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨Z529,(R u57 Z1250 57),Z2267,Z3372⟩,⟨(R Z782 u14 14),(R Z1574 u29 29),Z2482,Z3811⟩,⟨Z909,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u120 Z2685 120),Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z952,Z1870,Z2772⟩,⟨(R u71 Z367 71),(R u7 Z1143 7),(R Z2164 u122 122),(R u57 Z3013 57)⟩,⟨(R u93 (R u78 Z635 78) 93),Z1353,(R (R Z2354 u14 14) u62 62),Z3501⟩,⟨(R u1 Z823 1),Z1606,Z2557,Z3959⟩⟩,⟨⟨Z158,Z997,(R u37 Z1913 37),(R (R Z2829 u39 39) u56 56)⟩,⟨(R u78 (R u74 Z472 74) 78),Z1184,Z2222,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z710 7),Z1422,Z2394,Z3632⟩,⟨Z868,(R Z1655 u94 94),(R Z2618 u179 179),Z4025⟩⟩,⟨⟨(R Z188 u67 67),(R u93 Z1060 93),(R u120 Z2049 120),(R u120 Z2906 120)⟩,⟨Z497,(R u120 Z1221 120),(R u60 Z2239 60),Z3317⟩,⟨(R u71 Z749 71),Z1511,(R Z2434 u103 103),Z3701⟩,⟨Z891,Z1755,(R u60 Z2656 60),Z4106⟩⟩,⟨⟨(R u71 Z321 71),(R Z1100 u150 150),(R u57 Z2083 57),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z541 u67 67),(R u121 Z1270 121),(R Z2275 u124 124),Z3384⟩,⟨Z790,(R u93 Z1581 93),Z2486,Z3821⟩,⟨Z917,Z1819,(R Z2697 u124 124),Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z961,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2780 120)⟩,⟨Z387,(R u71 Z1161 71),Z2188,(R u121 Z3037 121)⟩,⟨(R u78 (R u74 Z679 74) 78),(R (R Z1363 u28 28) u155 155),Z2366,Z3524⟩,⟨(R u65 Z840 65),Z1620,(R (R Z2566 u58 58) u178 178),Z3990⟩⟩,⟨⟨(R Z162 u3 3),Z1017,(R u101 Z1933 101),(R u120 Z2837 120)⟩,⟨(R u78 (R u74 Z478 74) 78),Z1196,(R u60 Z2226 60),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u7 Z720 7),Z1431,(R Z2406 u39 39),Z3647⟩,⟨Z875,Z1712,Z2639,Z4033⟩⟩,⟨⟨(R u78 Z284 78),Z1076,(R u120 Z2053 120),(R u120 Z2910 120)⟩,⟨Z509,Z1225,(R u60 Z2243 60),Z3322⟩,⟨Z765,Z1553,(R (R Z2458 u64 64) u176 176),Z3745⟩,⟨Z899,(R Z1762 u97 97),Z2663,(R (R Z4112 u62 62) u126 126)⟩⟩,⟨⟨(R u7 Z335 7),Z1109,(R u121 Z2100 121),(R u121 Z2942 121)⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R u121 Z1277 121),(R u37 Z2284 37),Z3390⟩,⟨(R u78 Z796 78),Z1585,(R u57 Z2493 57),Z3854⟩,⟨Z924,Z1831,(R u37 Z2712 37),(R (R Z4167 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z940 u3 3),(R Z1844 u164 164),(R u101 Z2732 101)⟩,⟨(R u7 Z341 7),(R Z1126 u94 94),Z2117,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u74 Z588 74),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3449⟩,⟨Z801,(R u93 Z1591 93),(R u121 Z2519 121),Z3942⟩⟩,⟨⟨(R u65 Z68 65),Z973,Z1905,(R u120 Z2795 120)⟩,⟨(R u74 (R u65 Z415 65) 74),(R u71 Z1171 71),Z2209,(R u57 Z3116 57)⟩,⟨(R u78 Z687 78),Z1388,Z2382,Z3601⟩,⟨(R u65 Z851 65),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2592 u122 122),Z4005⟩⟩,⟨⟨Z181,Z1022,Z1957,(R u120 Z2890 120)⟩,⟨(R u78 (R u74 Z483 74) 78),Z1210,(R u60 Z2231 60),(R Z3260 u125 125)⟩,⟨(R u71 Z736 71),(R Z1444 u124 124),Z2414,Z3666⟩,⟨Z880,Z1732,Z2645,(R (R Z4048 u62 62) u126 126)⟩⟩,⟨⟨(R u78 Z291 78),Z1089,(R Z2059 u103 103),(R u57 Z2922 57)⟩,⟨Z522,(R u57 Z1239 57),Z2258,Z3352⟩,⟨Z778,Z1563,Z2472,Z3756⟩,⟨Z905,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u120 Z2679 120),(R (R Z4138 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z947,Z1867,(R Z2748 u125 125)⟩,⟨(R Z360 u136 136),(R u7 Z1135 7),(R (R (R Z2141 u10 10) u58 58) u170 170),(R u57 Z3010 57)⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R (R Z1336 u94 94) u122 122),Z2330,Z3491⟩,⟨Z811,Z1597,(R u121 Z2532 121),Z3952⟩⟩,⟨⟨Z141,(R (R Z994 u28 28) u148 148),(R u37 Z1909 37),Z2817⟩,⟨(R u78 (R u74 Z467 74) 78),Z1177,Z2219,Z3226⟩,⟨(R (R u78 Z702 78) u94 94),Z1392,Z2388,Z3609⟩,⟨Z864,Z1649,Z2613,Z4017⟩⟩,⟨⟨Z185,(R u93 Z1051 93),Z2029,(R u120 Z2895 120)⟩,⟨(R u74 Z490 74),(R u120 Z1217 120),Z2236,(R u120 Z3299 120)⟩,⟨(R u71 Z745 71),(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z2429 u103 103),Z3690⟩,⟨Z884,Z1750,Z2650,(R (R Z4077 u62 62) u126 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z1097 u150 150),(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨Z535,(R u57 Z1251 57),(R Z2270 u124 124),Z3373⟩,⟨(R u78 Z785 78),(R Z1577 u29 29),Z2483,Z3816⟩,⟨Z910,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u120 Z2686 120),Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z954,(R u37 Z1875 37),(R (R Z2774 u56 56) u62 62)⟩,⟨(R u71 Z368 71),(R u7 Z1146 7),Z2170,(R u57 Z3014 57)⟩,⟨(R u93 Z637 93),Z1355,Z2356,Z3503⟩,⟨(R u1 Z825 1),Z1608,(R (R Z2562 u58 58) u178 178),Z3980⟩⟩,⟨⟨Z159,Z999,(R u37 Z1914 37),(R (R Z2830 u39 39) u56 56)⟩,⟨(R u78 (R u74 Z473 74) 78),Z1187,Z2223,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z713 7),Z1425,Z2395,Z3635⟩,⟨Z869,(R Z1656 u94 94),(R Z2619 u179 179),Z4026⟩⟩,⟨⟨(R Z189 u67 67),(R u93 Z1064 93),Z2050,(R u120 Z2907 120)⟩,⟨Z499,Z1222,(R u60 Z2240 60),Z3318⟩,⟨Z754,(R (R (R Z1523 u14 14) u29 29) u62 62),Z2435,Z3704⟩,⟨Z892,Z1758,Z2657,Z4107⟩⟩,⟨⟨(R u71 Z330 71),(R Z1102 u150 150),(R Z2086 u33 33),(R u121 Z2936 121)⟩,⟨Z546,(R u121 Z1271 121),Z2276,Z3385⟩,⟨Z791,(R u93 Z1582 93),Z2487,Z3823⟩,⟨Z919,Z1822,Z2700,(R (R Z4151 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z964 u67 67),(R u101 Z1891 101),(R u120 Z2783 120)⟩,⟨(R u1 Z398 1),(R u71 Z1163 71),(R Z2191 u171 171),(R u121 Z3038 121)⟩,⟨(R u78 Z680 78),(R (R Z1364 u28 28) u155 155),(R u78 Z2368 78),Z3545⟩,⟨(R u65 Z843 65),(R (R Z1627 u28 28) u160 160),(R (R Z2567 u58 58) u178 178),Z3994⟩⟩,⟨⟨(R Z163 u3 3),Z1018,(R u101 Z1936 101),(R u120 Z2839 120)⟩,⟨(R u78 (R u74 Z479 74) 78),Z1199,Z2227,Z3244⟩,⟨(R u7 Z722 7),Z1432,(R Z2408 u39 39),Z3651⟩,⟨Z876,Z1724,Z2641,Z4038⟩⟩,⟨⟨Z285,Z1077,(R u120 Z2054 120),(R u120 Z2911 120)⟩,⟨Z512,(R u120 Z1226 120),Z2250,Z3324⟩,⟨Z768,Z1558,(R (R Z2460 u64 64) u176 176),Z3746⟩,⟨Z901,(R Z1763 u97 97),(R u60 Z2667 60),Z4113⟩⟩,⟨⟨(R u7 Z336 7),Z1121,(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨(R (R Z571 u28 28) u140 140),(R u121 (R u93 Z1279 93) 121),(R u37 Z2287 37),Z3424⟩,⟨(R u78 Z797 78),Z1586,(R u57 Z2497 57),Z3866⟩,⟨Z926,Z1837,(R u37 Z2714 37),Z926⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z943 u3 3),Z1864,(R u101 Z2736 101)⟩,⟨(R u7 Z342 7),(R Z1127 u94 94),Z2122,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z592,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3469⟩,⟨Z802,(R u93 Z1592 93),(R u121 Z2523 121),Z3943⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z982,(R u37 Z1906 37),Z2798⟩,⟨(R u74 (R u65 Z422 65) 74),(R u71 Z1172 71),Z2214,(R u57 Z3117 57)⟩,⟨(R u78 (R u74 Z689 74) 78),Z1389,Z2383,Z3602⟩,⟨(R u65 Z853 65),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2593 u122 122),Z4010⟩⟩,⟨⟨Z182,Z1023,Z2011,(R u120 Z2892 120)⟩,⟨(R u78 (R u74 Z484 74) 78),(R u120 Z1212 120),(R u60 Z2233 60),(R Z3261 u125 125)⟩,⟨(R u71 Z739 71),(R Z1445 u124 124),Z2415,Z3668⟩,⟨Z881,(R Z1734 u33 33),Z2646,Z4049⟩⟩,⟨⟨(R u78 Z293 78),Z1091,Z2064,(R u57 Z2923 57)⟩,⟨Z525,(R u57 Z1244 57),Z2260,Z3353⟩,⟨(R Z779 u14 14),Z1571,Z2474,Z3757⟩,⟨Z906,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u120 Z2680 120),Z4139⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z948,Z1868,Z2753⟩,⟨(R u71 Z364 71),(R u7 Z1137 7),(R (R (R Z2143 u10 10) u58 58) u170 170),(R u57 Z3011 57)⟩,⟨(R u93 (R u78 Z628 78) 93),Z1341,Z2340,Z3495⟩,⟨(R u1 Z814 1),Z1598,Z2541,Z3953⟩⟩,⟨⟨Z155,(R (R Z995 u28 28) u148 148),(R u37 Z1910 37),Z2821⟩,⟨(R u74 Z469 74),Z1182,Z2220,Z3227⟩,⟨Z705,Z1393,Z2389,Z3610⟩,⟨Z865,(R Z1653 u94 94),(R Z2615 u179 179),Z4019⟩⟩,⟨⟨Z186,(R u93 Z1054 93),(R (R Z2034 u39 39) u56 56),(R u120 Z2896 120)⟩,⟨Z493,Z1219,(R u60 Z2237 60),Z3300⟩,⟨(R u71 Z746 71),(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z2430 u103 103),Z3691⟩,⟨Z887,Z1752,Z2651,Z4078⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1098 u150 150),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨Z538,(R u121 Z1265 121),(R Z2272 u124 124),Z3375⟩,⟨(R u78 Z787 78),(R Z1579 u29 29),Z2484,Z3818⟩,⟨Z911,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2689,(R (R Z4145 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z956,(R u37 Z1876 37),(R Z2776 u56 56)⟩,⟨(R u71 Z370 71),(R u7 Z1148 7),Z2183,(R u57 Z3015 57)⟩,⟨(R u93 Z641 93),Z1358,(R u78 Z2359 78),Z3505⟩,⟨(R u1 Z828 1),Z1609,(R (R Z2563 u58 58) u178 178),Z3982⟩⟩,⟨⟨Z160,Z1000,(R u37 Z1915 37),(R u120 Z2833 120)⟩,⟨(R u74 Z476 74),Z1193,Z2224,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z714 7),Z1426,Z2401,Z3644⟩,⟨Z871,Z1657,(R Z2620 u179 179),Z4027⟩⟩,⟨⟨(R Z191 u67 67),(R u93 Z1067 93),(R u120 Z2051 120),(R u120 Z2908 120)⟩,⟨Z500,(R u120 Z1223 120),Z2241,Z3319⟩,⟨Z758,(R (R (R Z1524 u14 14) u29 29) u62 62),Z2439,Z3742⟩,⟨Z894,(R Z1760 u97 97),(R u60 Z2661 60),Z4108⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1103,(R u121 Z2093 121),(R u121 Z2937 121)⟩,⟨Z551,(R u121 (R u93 Z1274 93) 121),(R u37 Z2278 37),Z3386⟩,⟨Z794,(R u93 Z1583 93),Z2488,Z3824⟩,⟨Z921,Z1825,(R u37 Z2703 37),(R (R Z4156 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z966 u67 67),(R u101 Z1892 101),Z2786⟩,⟨(R u1 Z401 1),(R u71 Z1165 71),(R Z2193 u171 171),(R u121 Z3039 121)⟩,⟨(R u78 Z682 78),(R (R Z1365 u28 28) u155 155),(R u78 Z2370 78),Z3546⟩,⟨(R u65 Z845 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2588 u122 122),(R (R Z3997 u62 62) u126 126)⟩⟩,⟨⟨(R Z164 u3 3),Z1019,(R u101 Z1937 101),(R u120 Z2841 120)⟩,⟨(R u74 Z480 74),(R Z1205 u56 56),Z2228,Z3257⟩,⟨(R u7 Z723 7),Z1434,Z2409,Z3661⟩,⟨Z877,Z1726,Z2642,Z4041⟩⟩,⟨⟨(R u78 Z287 78),Z1078,Z2055,(R u57 Z2919 57)⟩,⟨(R Z514 u3 3),(R u120 Z1227 120),Z2251,Z3327⟩,⟨Z775,Z1559,(R (R Z2461 u64 64) u176 176),Z3752⟩,⟨Z902,Z1765,(R u120 Z2674 120),Z4132⟩⟩,⟨⟨(R u7 Z338 7),(R Z1123 u94 94),(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R u121 (R u93 Z1280 93) 121),(R u37 Z2290 37),Z3425⟩,⟨(R u78 Z798 78),Z1588,(R u57 Z2499 57),Z3868⟩,⟨Z932,(R Z1839 u164 164),(R u37 Z2716 37),Z932⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
