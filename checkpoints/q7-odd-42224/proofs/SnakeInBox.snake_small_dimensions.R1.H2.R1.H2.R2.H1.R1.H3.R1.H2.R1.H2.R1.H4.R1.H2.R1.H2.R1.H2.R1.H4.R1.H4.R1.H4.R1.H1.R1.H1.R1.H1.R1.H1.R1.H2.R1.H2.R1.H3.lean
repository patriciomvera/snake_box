import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2482595 : Store4 := (node (node (node (node (node (lf 1204357) (lf 105015642742935) (lf 59930430971941) (lf 117658213859356)) (node (lf 1515671) (lf 140200551866543) (lf 15906726115) (lf 138550948364346)) (node (lf 95119098552453) (lf 13758931085) (lf 1007667) (lf 95119098552453)) (node (lf 8707655931444491223180) (lf 14698569883) (lf 17114833137) (lf 8707655931444491223180))) (node (node (lf 110512261111941) (lf 12953526441) (lf 531485236149411938) (lf 125355600674856)) (node (lf 981886983952621714) (lf 12953460897) (lf 68726792233005) (lf 131954818023496)) (node (lf 127005875314855) (lf 1728595) (lf 2023543) (lf 127005875314855)) (node (lf 35737416605737) (lf 139103322218715) (lf 3350935) (lf 35737416605737))) (node (node (lf 14027071633) (lf 33539064504349) (lf 57731273498665) (lf 138550008840236)) (node (lf 158336117121052) (lf 1026937276964839556) (lf 139104127393965) (lf 125359358771296)) (node (lf 97318121824393) (lf 14832804051) (lf 2056315) (lf 97318121824393)) (node (lf 132503030833297) (lf 9298167940976408625308) (lf 3178833) (lf 132503030833297))) (node (node (lf 1745029) (lf 35738356244535) (lf 132506789404901) (lf 116560447045686)) (node (lf 15235063971) (lf 8560226109437932765320) (lf 508967238281003056) (lf 15235063971)) (node (lf 102816082649251) (lf 119311441764553) (lf 68726792364093) (lf 102816082649251)) (node (lf 12550824099) (lf 53332488618016) (lf 1736788) (lf 12550824099)))) (node (node (node (lf 1122437) (lf 9076653869361651925142) (lf 468429893160960036) (lf 131951865233436)) (node (lf 14563942551) (lf 9371810785588751483038) (lf 9224444023324234498218) (lf 117660629778496)) (node (lf 125905424130181) (lf 8707854109071898083468) (lf 549504032302579762) (lf 125905424130181)) (node (lf 11879702699) (lf 53332555817045) (lf 17114734785) (lf 11879702699))) (node (node (lf 900812294115631236) (lf 105015911211163) (lf 127008828350631) (lf 139649252048936)) (node (lf 121506572230797) (lf 55531042086981) (lf 139104127639781) (lf 123159530176596)) (node (lf 819750800968704162) (lf 14698586323) (lf 974903) (lf 819750800968704162)) (node (lf 1369155862660481064) (lf 123709890928845) (lf 3260721) (lf 1369155862660481064))) (node (node (lf 1728659) (lf 35738221977645) (lf 7047274569) (lf 105565196386356)) (node (lf 10805813393) (lf 15436792007) (lf 69826572574823) (lf 131956697071716)) (node (lf 128104447385737) (lf 1761367) (lf 8389615675) (lf 128104447385737)) (node (lf 8855301943827497287824) (lf 140202833862871) (lf 3211631) (lf 8855301943827497287824))) (node (node (lf 14295670917) (lf 106115691405495) (lf 132506789404841) (lf 126456051843126)) (node (lf 1351717) (lf 181426532859980) (lf 16175194289) (lf 1351717)) (node (lf 1417261) (lf 123709622493385) (lf 68726725247036) (lf 1417261)) (node (lf 4026966066) (lf 1859683) (lf 1884262) (lf 4026966066)))) (node (node (node (lf 11074117765) (lf 101717107974313) (lf 125909316706469) (lf 98967321215016)) (node (lf 1777801) (lf 35738289143856) (lf 68726792478821) (lf 131954281152576)) (node (lf 125906229436549) (lf 114912724066449) (lf 2023603) (lf 125906229436549)) (node (lf 11745452199) (lf 68725987057749) (lf 16980385985) (lf 11745452199))) (node (node (lf 95118293049477) (lf 1126004372998078618) (lf 8781695141208057757862) (lf 105564659515436)) (node (lf 14966595743) (lf 125907840344261) (lf 132507057823949) (lf 138552693194836)) (node (lf 1384489) (lf 981902380739747986) (lf 7986798679) (lf 1384489)) (node (lf 132503030849709) (lf 139103322218653) (lf 3178821) (lf 132503030849709))) (node (node (lf 1745043) (lf 68723839311917) (lf 62129454227497) (lf 125356405981236)) (node (lf 123708011454621) (lf 6979977289) (lf 140203773485287) (lf 138553901154406)) (node (lf 8560118009301034123400) (lf 7919616087) (lf 16980599003) (lf 8560118009301034123400)) (node (lf 3959873587) (lf 1008928926708973726) (lf 1277980) (lf 3959873587))) (node (node (lf 12282224791) (lf 106115691372719) (lf 128108474212521) (lf 105565599039546)) (node (lf 55528894341157) (lf 15705260236) (lf 16175145169) (lf 55528894341157)) (node (lf 59927477723173) (lf 1008925627905638600) (lf 572024230805094494) (lf 59927477723173)) (node (lf 101167217918116) (lf 15772459235) (lf 92369446043676) (lf 101167217918116)))) (node (node (node (lf 13221798021) (lf 12416639145) (lf 1062975421309026468) (lf 109962437656616)) (node (lf 102815008792731) (lf 12953575601) (lf 68727060930637) (lf 117661166649416)) (node (lf 8412526040113757855876) (lf 132505178546321) (lf 1859795) (lf 8412526040113757855876)) (node (lf 16040452263) (lf 68725718556749) (lf 139654889996480) (lf 16040452263))) (node (node (lf 1433745) (lf 35738222026797) (lf 1908841) (lf 123156845821996)) (node (lf 14966841503) (lf 125908377247941) (lf 132507057627309) (lf 126458199326806)) (node (lf 57177826205732) (lf 5704925252) (lf 17114783927) (lf 57177826205732)) (node (lf 97318390276241) (lf 9298167940976811344076) (lf 3244363) (lf 97318390276241))) (node (node (lf 1286277) (lf 68723570810909) (lf 7584161865) (lf 139650057355316)) (node (lf 8265006124671624773776) (lf 128107132035269) (lf 1144046262788341934) (lf 139654889193596)) (node (lf 102816082665643) (lf 9076798002144061571222) (lf 17114816699) (lf 102816082665643)) (node (lf 12148170899) (lf 53332690051105) (lf 1490998) (lf 12148170899))) (node (node (lf 118209782145171) (lf 140200686117023) (lf 1080992018976014504) (lf 123157785346106)) (node (lf 99517413499043) (lf 14832771277) (lf 974931) (lf 99517413499043)) (node (lf 130304007577765) (lf 14832853147) (lf 572022031244836926) (lf 130304007577765)) (node (lf 7919296562) (lf 15772442787) (lf 102265050841116) (lf 7919296562))))) (node (node (node (node (lf 1335429) (lf 135802505322663) (lf 59930162274341) (lf 123155772080156)) (node (lf 1777815) (lf 140200551866527) (lf 15906726059) (lf 139650460008506)) (node (lf 125905692598437) (lf 15906611405) (lf 811091) (lf 125905692598437)) (node (lf 1062946280693907596) (lf 16846119067) (lf 17114833121) (lf 1062946280693907596))) (node (node (lf 11342585993) (lf 1531963) (lf 64878166204514) (lf 126455112319016)) (node (lf 1286173) (lf 869299194036617376) (lf 110016382146554406048989228) (lf 138551887888456)) (node (lf 100617059360931) (lf 5839167571) (lf 1040503) (lf 100617059360931)) (node (lf 62125695672361) (lf 123709890977949) (lf 3277089) (lf 62125695672361))) (node (node (lf 7674638256168252833928) (lf 68723570860085) (lf 7584161895) (lf 139649520484396)) (node (lf 10805829789) (lf 127008023060679) (lf 9298240007368016167116) (lf 131956428636256)) (node (lf 128104984289447) (lf 14564368581) (lf 8523849851) (lf 128104984289447)) (node (lf 106114751733905) (lf 1826911) (lf 3211615) (lf 106114751733905))) (node (node (lf 1745077) (lf 69823350956091) (lf 128108608659657) (lf 117659958689846)) (node (lf 11476983971) (lf 8560262138234951729288) (lf 508967238012370992) (lf 11476983971)) (node (lf 129205167022243) (lf 14564384981) (lf 68727664902236) (lf 129205167022243)) (node (lf 12550824083) (lf 15101321437) (lf 1753174) (lf 12550824083)))) (node (node (node (lf 11074084997) (lf 9076626847213796245654) (lf 486445941139210276) (lf 138548935098396)) (node (lf 14563860617) (lf 9371810785588483047582) (lf 1941613) (lf 123158187999296)) (node (lf 99517413499013) (lf 1712209) (lf 2056439) (lf 99517413499013)) (node (lf 11879702695) (lf 68725987057755) (lf 17114603713) (lf 11879702695))) (node (node (lf 86321394720901) (lf 138001528610971) (lf 131407143297191) (lf 98967589650476)) (node (lf 14832345229) (lf 1459212463857270853) (lf 130307900350637) (lf 125358553464916)) (node (lf 1035923583082487970) (lf 14295916691) (lf 8523800679) (lf 1035923583082487970)) (node (lf 1369155863667154988) (lf 139103322218709) (lf 3326257) (lf 1369155863667154988))) (node (node (lf 14161240211) (lf 35738221977629) (lf 7047274537) (lf 109963242962996)) (node (lf 12953329821) (lf 1646665) (lf 1648379043718709350) (lf 138553766936676)) (node (lf 6789194545579406164104) (lf 64877494984786) (lf 8523833403) (lf 6789194545579406164104)) (node (lf 1466419) (lf 123710025162911) (lf 3285391) (lf 1466419))) (node (node (lf 954862087519223940) (lf 106115691405487) (lf 128108608430249) (lf 131953610063926)) (node (lf 29140078370853) (lf 1794253) (lf 16175177961) (lf 29140078370853)) (node (lf 26941055131685) (lf 15101272277) (lf 139105000063196) (lf 26941055131685)) (node (lf 3557179428) (lf 6913040483) (lf 1966192) (lf 3557179428)))) (node (node (node (lf 13221601413) (lf 12416639157) (lf 1062977070778040516) (lf 100066832859176)) (node (lf 1777849) (lf 35738289143840) (lf 68726792478765) (lf 138551351017536)) (node (lf 6641602578041397330052) (lf 132506252353741) (lf 2056419) (lf 6641602578041397330052)) (node (lf 12819226795) (lf 53332555767837) (lf 16175079617) (lf 12819226795))) (node (node (lf 112711552966797) (lf 1126004372998013082) (lf 9076843046387410583718) (lf 109962706092076)) (node (lf 12819095707) (lf 112713432342661) (lf 132507057823917) (lf 139652204838996)) (node (lf 57177826205732) (lf 1744981) (lf 7986798647) (lf 57177826205732)) (node (lf 106114751783081) (lf 139103053717709) (lf 3227973) (lf 106114751783081))) (node (node (lf 12147990675) (lf 68723839311901) (lf 7047258185) (lf 126455917625396)) (node (lf 12953329809) (lf 110514274869385) (lf 140203773452463) (lf 139653412798566)) (node (lf 8560118009301034107016) (lf 122610110881991) (lf 16980598971) (lf 8560118009301034107016)) (node (lf 12282405043) (lf 1144037465621479582) (lf 1376296) (lf 12282405043))) (node (node (lf 14429708439) (lf 106115691372703) (lf 132506789159081) (lf 109963645616186)) (node (lf 95119098552483) (lf 7315497029) (lf 16175145137) (lf 95119098552483)) (node (lf 97318390292645) (lf 14967087323) (lf 572024230805094462) (lf 97318390292645)) (node (lf 1499191) (lf 15369789603) (lf 94568469331996) (lf 1499191)))) (node (node (node (lf 92918464454789) (lf 106115288703145) (lf 1062977070777794724) (lf 116559507521576)) (node (lf 102814874558611) (lf 12953575585) (lf 68727060930605) (lf 123158724870216)) (node (lf 100616656707747) (lf 132506252353681) (lf 1859763) (lf 100616656707747)) (node (lf 16040583343) (lf 68725718556701) (lf 139654084690112) (lf 16040583343))) (node (node (lf 1433759) (lf 35738222026781) (lf 62129454243941) (lf 125355869110316)) (node (lf 8191210140627843104918) (lf 125907840311429) (lf 139104127590605) (lf 131955757547606)) (node (lf 97318121824421) (lf 6174711876) (lf 16577781975) (lf 97318121824421)) (node (lf 132503030833321) (lf 8265136760400524181660) (lf 3260747) (lf 132503030833321))) (node (node (lf 1482909) (lf 68723570745373) (lf 7584161833) (lf 102266795671606)) (node (lf 11208532131) (lf 128107668971721) (lf 1974385) (lf 11208532131)) (node (lf 102815948431523) (lf 9076770979996205891734) (lf 16846250171) (lf 102815948431523)) (node (lf 12550856883) (lf 53332622934096) (lf 1523770) (lf 12550856883))) (node (node (lf 118209782210711) (lf 105015911309487) (lf 1925227) (lf 125356808634426)) (node (lf 125905692565667) (lf 15906513101) (lf 974899) (lf 125905692565667)) (node (lf 130303739076749) (lf 14967070931) (lf 17114816735) (lf 130303739076749)) (node (lf 7919353911) (lf 1053968771944571042) (lf 105563585773596) (lf 7919353911))))) (node (node (node (node (lf 1335443) (lf 7010591510958326464662) (lf 486445941139456068) (lf 125354795368476)) (node (lf 10805764233) (lf 140200551833775) (lf 16846282987) (lf 109964048269376)) (node (lf 99517145063557) (lf 14832738445) (lf 811059) (lf 99517145063557)) (node (lf 1062944631225090188) (lf 9224371956933029675162) (lf 17114833089) (lf 1062944631225090188))) (node (node (lf 13490069641) (lf 4501284810151336230954) (lf 64878568865895) (lf 131952670539816)) (node (lf 10537361549) (lf 1613893) (lf 132507057873125) (lf 139651399532616)) (node (lf 127005875298467) (lf 6107603027) (lf 974951) (lf 127005875298467)) (node (lf 62126769446957) (lf 139103053766869) (lf 3326241) (lf 62126769446957))) (node (node (lf 1237139) (lf 68723570860077) (lf 62129454243913) (lf 100067638165556)) (node (lf 106113677910173) (lf 14362935495) (lf 9298240007368015970476) (lf 138553498501216)) (node (lf 97318121808009) (lf 14832804037) (lf 8389615723) (lf 97318121808009)) (node (lf 132504104607913) (lf 69825498701911) (lf 3318163) (lf 132504104607913))) (node (node (lf 12147990661) (lf 69823350956087) (lf 128108608659625) (lf 123157516910646)) (node (lf 15235080355) (lf 8560262142083443769480) (lf 508966138500743216) (lf 15235080355)) (node (lf 1053937981860438178) (lf 15101272279) (lf 68727664902204) (lf 1053937981860438178)) (node (lf 1482805) (lf 15101305041) (lf 1835104) (lf 1482805)))) (node (node (node (lf 13221568645) (lf 9076653869361651826838) (lf 130307766132963) (lf 139648446742556)) (node (lf 1515681) (lf 1581121) (lf 62129722712165) (lf 125357211287616)) (node (lf 125906229502117) (lf 62128917192777) (lf 2023651) (lf 125906229502117)) (node (lf 12819243183) (lf 68725718605909) (lf 16980517089) (lf 12819243183))) (node (node (lf 95117487743109) (lf 855786745484361882) (lf 9076870068535266394310) (lf 100067101294636)) (node (lf 990879889489084556) (lf 1459221259950293061) (lf 139104127639725) (lf 126458065109076)) (node (lf 1035927981531660455) (lf 14698602707) (lf 8523800663) (lf 1035927981531660455)) (node (lf 97318524526761) (lf 139103322218701) (lf 3277117) (lf 97318524526761))) (node (node (lf 1286291) (lf 68723839311925) (lf 7584161893) (lf 116560312827956)) (node (lf 15100813469) (lf 57179973951556) (lf 132507192090855) (lf 139653278580836)) (node (lf 8560118009301034123428) (lf 64877494984786) (lf 17114833147) (lf 8560118009301034123428)) (node (lf 3691421747) (lf 140202699612375) (lf 3252619) (lf 3691421747))) (node (node (lf 12282159251) (lf 106115691405471) (lf 132506789388489) (lf 138550679928886)) (node (lf 55528357437477) (lf 1925325) (lf 16175177937) (lf 55528357437477)) (node (lf 33538393350181) (lf 14564368585) (lf 2089087) (lf 33538393350181)) (node (lf 32988906012708) (lf 7181475939) (lf 2064508) (lf 32988906012708)))) (node (node (node (lf 1351813) (lf 106115288719529) (lf 1062977070778040484) (lf 102265856147496)) (node (lf 972878685320429704) (lf 35738154827808) (lf 68727060930661) (lf 139650862661696)) (node (lf 8412526040113757855906) (lf 132506252353737) (lf 2056403) (lf 8412526040113757855906)) (node (lf 16040452267) (lf 68725987057741) (lf 139654890127584) (lf 16040452267))) (node (node (lf 918828892453707908) (lf 1126002723126591642) (lf 9076870068535266164902) (lf 116559775957036)) (node (lf 14966579355) (lf 125908377215173) (lf 139104396091597) (lf 123159664394326)) (node (lf 6979657764) (lf 50583239802948) (lf 17114783975) (lf 6979657764)) (node (lf 132503030849705) (lf 139103053717661) (lf 3162443) (lf 132503030849705))) (node (node (lf 14295474323) (lf 33538661785629) (lf 7047258153) (lf 131953475846196)) (node (lf 15100813457) (lf 128107132035271) (lf 1144046262788374758) (lf 138554572243056)) (node (lf 1400875) (lf 9076798002144061571270) (lf 17114816747) (lf 1400875)) (node (lf 12550840499) (lf 1144036915530088606) (lf 1409068) (lf 12550840499))) (node (node (lf 14429905047) (lf 140200686117047) (lf 1080992019110461640) (lf 116560715481146)) (node (lf 99517145063587) (lf 7315628109) (lf 1007735) (lf 99517145063587)) (node (lf 95119232770189) (lf 14832853203) (lf 572024230804963390) (lf 95119232770189)) (node (lf 64875347238962) (lf 15772475619) (lf 98966515908636) (lf 64875347238962)))) (node (node (node (lf 11342520453) (lf 12953526453) (lf 1892455) (lf 117659019165736)) (node (lf 120409073885339) (lf 12953526449) (lf 68726792429645) (lf 125357748158536)) (node (lf 127004935774371) (lf 1080987069898653896) (lf 1728691) (lf 127004935774371)) (node (lf 8781505959783715651750) (lf 68725718491165) (lf 3187075) (lf 8781505959783715651750))) (node (node (lf 11678236816) (lf 68723839311931) (lf 7047274597) (lf 126455380754476)) (node (lf 1318945) (lf 125908377182341) (lf 139104127590573) (lf 138552827412566)) (node (lf 92919941079177) (lf 121510599237843) (lf 16577781943) (lf 92919941079177)) (node (lf 106114751766673) (lf 9298167940976811344028) (lf 3293515) (lf 106114751766673))) (node (node (lf 1745053) (lf 95507501207548606221221916) (lf 62129453998121) (lf 105565330604086)) (node (lf 11476967587) (lf 8560262142083443769540) (lf 62129856946225) (lf 11476967587)) (node (lf 129204227498147) (lf 9076798002144061472918) (lf 16846119099) (lf 129204227498147)) (node (lf 12282388643) (lf 53332622934048) (lf 1572928) (lf 12282388643))) (node (node (lf 1319063) (lf 105015911309471) (lf 7449976939) (lf 126456320278586)) (node (lf 125906229436579) (lf 14832738501) (lf 1007715) (lf 125906229436579)) (node (lf 792728653582860428) (lf 16846151899) (lf 17114718431) (lf 792728653582860428)) (node (lf 105015642841255) (lf 1876069) (lf 109961632350236) (lf 105015642841255))))) (node (node (node (node (lf 10872832132) (lf 9076653869361651925158) (lf 486445941139456036) (lf 126454307012636)) (node (lf 12416458903) (lf 140200551833759) (lf 16040943787) (lf 116561118134336)) (node (lf 125906229469349) (lf 15906480269) (lf 679987) (lf 125906229469349)) (node (lf 1062946280693858444) (lf 1810525) (lf 17114734817) (lf 1062946280693858444))) (node (node (lf 13490266249) (lf 4501284809600976371738) (lf 128108608413863) (lf 138549740404776)) (node (lf 14832345243) (lf 55531042054213) (lf 132507057873069) (lf 117661971955796)) (node (lf 127005875364007) (lf 14430150867) (lf 974935) (lf 127005875364007)) (node (lf 62126769446953) (lf 139103053766813) (lf 3211569) (lf 62126769446953))) (node (node (lf 1269907) (lf 68723570860061) (lf 62129454243881) (lf 102266661453876)) (node (lf 12953329823) (lf 15436677319) (lf 1957999) (lf 126459138850916)) (node (lf 128104984289445) (lf 990910679573217476) (lf 8389615707) (lf 128104984289445)) (node (lf 132503030800529) (lf 1576312652513886294) (lf 3309933) (lf 132503030800529))) (node (node (lf 14295474309) (lf 69823216705591) (lf 132506789404873) (lf 125356540198966)) (node (lf 8338730055520019054755) (lf 8560262142083443753096) (lf 16175194349) (lf 8338730055520019054755)) (node (lf 1053944579064422562) (lf 14564384969) (lf 68727664771132) (lf 1053944579064422562)) (node (lf 32988906012708) (lf 8302034753247350751392) (lf 1867876) (lf 32988906012708)))) (node (node (node (lf 1155205) (lf 9076653868811560468630) (lf 128108474425541) (lf 94569274638376)) (node (lf 1515657) (lf 35738356260913) (lf 68727060930667) (lf 126456722931776)) (node (lf 125905692565637) (lf 1513271052884082760) (lf 2023635) (lf 125905692565637)) (node (lf 16040468655) (lf 68725718605853) (lf 16980517057) (lf 16040468655))) (node (node (lf 95118293082253) (lf 1126004372998078634) (lf 9076870068535266394278) (lf 102266124582956)) (node (lf 12819112095) (lf 117111747322053) (lf 139104396091621) (lf 131955623329876)) (node (lf 1035927981531652258) (lf 14430134419) (lf 8523800631) (lf 1035927981531652258)) (node (lf 106114751783085) (lf 123709890863261) (lf 3350935) (lf 106114751783085))) (node (node (lf 1482899) (lf 35738221912093) (lf 62129454227529) (lf 117659824472116)) (node (lf 106113677893777) (lf 6979919940) (lf 140203907735783) (lf 131956831289446)) (node (lf 8560118005452542083208) (lf 7919558738) (lf 16980599019) (lf 8560118005452542083208)) (node (lf 3959857203) (lf 140202699579551) (lf 3219847) (lf 3959857203))) (node (node (lf 14429642899) (lf 140200686117051) (lf 132506789388457) (lf 139650191573046)) (node (lf 55528894308389) (lf 1925339) (lf 16175177905) (lf 55528894308389)) (node (lf 59927477755949) (lf 15101272265) (lf 69826438225983) (lf 59927477755949)) (node (lf 4026966052) (lf 15504023779) (lf 2080894) (lf 4026966052)))) (node (node (node (lf 1613957) (lf 12953526455) (lf 1044961022799544484) (lf 105564391079976)) (node (lf 1269787) (lf 12953575609) (lf 62129722662957) (lf 116561655005256)) (node (lf 8412526040113556504708) (lf 123709085524113) (lf 2056371) (lf 8412526040113556504708)) (node (lf 12819226791) (lf 68725987057693) (lf 139654890127552) (lf 12819226791))) (node (node (lf 1302673) (lf 35738222026805) (lf 9076870067985174806694) (lf 117659287601196)) (node (lf 12819095703) (lf 125907571875973) (lf 139104396091565) (lf 125358687682646)) (node (lf 6979715113) (lf 6174711890) (lf 17114783959) (lf 6979715113)) (node (lf 106114751766697) (lf 139103053652125) (lf 3195211) (lf 106114751766697))) (node (node (lf 14295670931) (lf 68723570810925) (lf 57731139051561) (lf 138550545711156)) (node (lf 15101075617) (lf 128106595147913) (lf 1144046262788374702) (lf 139654083887216)) (node (lf 96218878664867) (lf 8191327264458147414166) (lf 17114816731) (lf 96218878664867)) (node (lf 12148170915) (lf 1843297) (lf 1474612) (lf 12148170915))) (node (node (lf 100615985488019) (lf 140200686117039) (lf 1080992019110232232) (lf 117660227125306)) (node (lf 125905424130211) (lf 14027432133) (lf 974947) (lf 125905424130211)) (node (lf 130303739125901) (lf 16846135515) (lf 572024230268092478) (lf 130303739125901)) (node (lf 64875347238962) (lf 15504007331) (lf 100066027552796) (lf 64875347238962)))) (node (node (node (lf 13490004101) (lf 12416622761) (lf 531485236149411938) (lf 123156577386536)) (node (lf 981871590655615122) (lf 12953526433) (lf 68726792429613) (lf 126457259802696)) (node (lf 100617059377319) (lf 1080987069898653840) (lf 1126035161941164210) (lf 100617059377319)) (node (lf 1450033) (lf 123709890978005) (lf 3285391) (lf 1450033))) (node (node (lf 11879587985) (lf 33539064504365) (lf 57731273498697) (lf 131952938975276)) (node (lf 53330676293661) (lf 954875284611965060) (lf 130307497500845) (lf 139652339056726)) (node (lf 128104447402149) (lf 121510330785989) (lf 16577650871) (lf 128104447402149)) (node (lf 132504104607917) (lf 9298154428528259072156) (lf 3342667) (lf 132504104607917))) (node (node (lf 1482885) (lf 1564735) (lf 7047028777) (lf 109963377180726)) (node (lf 12013838499) (lf 7969930299079227113608) (lf 508967238281003088) (lf 12013838499)) (node (lf 129205167038635) (lf 9076798001593970114710) (lf 2072701) (lf 129205167038635)) (node (lf 12282388627) (lf 53332622835744) (lf 1638472) (lf 12282388627))) (node (node (lf 1237129) (lf 140200551866551) (lf 16040960235) (lf 131953878499386)) (node (lf 99517413531813) (lf 15906480325) (lf 1007699) (lf 99517413531813)) (node (lf 1062946280693907620) (lf 14967070875) (lf 9408965512754617893054) (lf 1062946280693907620)) (node (lf 100617327796375) (lf 59930162520101) (lf 116558702215196) (lf 100617327796375))))))
set_option maxRecDepth 524288 in
private def p2482595 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x223c3378859042e18a42af8333110e0e1c0e288350d0609a415148958046224e43f82a29123082410380710f01223e12b81cd10ca0a9415386cd0ad21c0c3e8848b0c5203a4237841a911b095c1c387ad0ace15a42a1849f0d9a11b438186290442009c0e287bf02a5222e19188809113047c10348878196035c1de4885802a01aa436c83d04ae0e1c43688570dad220e38c820a8da7148c3694881878a0d32436c38704ae21b243fc27304e200f243ec1cd03cd21ee07880eb0c411d2e0e1874a90f30a14143803c90ef01d404a486f8046010a435c4a507e2105241ec257070e2164435886f0b12185c237885b10ca03a4152883d083521d608487ea90e721642e94871906a1852437c86b070e162412b868d01e2216a436c49b0ad121ae1c3825710d315a4433c49b0bd521962b3886389fe0cd2430c323069d217e24f849b0d91217618684e490b71eb40f3485984ae1eb438143c18a5207e21dec3c105d60ef23e5c0210f95215e2a1856690ab0fbc42548538f5a07a2428c0f302b605f2427c15b01cd17362a185748b6717342d9484d804e0542425c535099e10b2424c53507ee147a3aac2150ea9211e1ad835d065a0f4a411c82303d121162a48843872e159a420c24d0d2916fe2df82e8907f03bc2288138907b122c2b4483b839e08dc0f44839839a07e241bc50f068d1d3e1058209032e1d3a41ac2430ec120ce02c8831809a001a417c02705c520b61c88336905713fc19b482981de1d6a413c2430de920960f588238a0e0cda136c26d013208b2410c1bd035e00f240fc1a5102920760d08294903715342f748198066061240bc121040d205605f829490270c8c19b4811820e086c0f8480f86021062406c4610829202e18683e0901301e410548078a5219ba2dcc5b905d1201628a850b100701d41ad444f854e113c205480187261ff23ffc4090a060ce23fec2a706751fee03a82088ff3097c10347f7854a0cea369c5250da51fd6289847108291fce03a821904111fc607481ea8fdf119420a47ed810a052a3f5c06d000d1fa608d820685730ae420c45bb84720a422cfc2e90b3e16ea3f3c033030d1f960c880e302cd1f8e15b84168fc313f420347df847e1f760e787028fb71f0c084800d829e105420b82ff001a0afa3a4c1090e911f6622e82d1861a0b423ebc075041514ce1f7853b0586118c21941f58a6607d23eac40709fa15923e9c441026504660ed82690461045608a800302311f4612b81e689070c0c24182f0808f011c1bc809e8f9f07540f847cd892a15923e5c109029d02c6058803f00791f2608780fb000d1f1e1f782b508c6105a3e2c2b905e11f0e08482bd082d0d5619683548f8301c401e47bf81d2079a3dec329068d06d60da803c8b6b12941f884128b3b16742da82e88f7701d4161835a8f7313241e285768f6f073c11b81e68f6b0fac20347b3859211ac16247b18a8615921bfc1cf048607b20cac47f09ae066c0ca822e816b02d41bf83d28af30c8c1a645778af213d42bb47af89f614042ba41f78a5e099c0fb47ad8a02159a3d5c79b007a1ea604c827d04611e6e0ac879a8f2b05643ca47a7832e05423d2c2b50825137e26484de8f47144c2b547a187e610523cfc15b04591e762db82e88f3709ec117417782ee02b23ccc53904111e5e04c80ba85070a04141803c8e33077438c41618ef205841188795813200f23c9c15b04691d5e2a985590db116862d085be84d709ac3ab4791878a15d23c7c1ad00791e3629f864e82c3013400381e102c208ba3c5c27f04111e262a7855105e109e612482370c5d09de13b827900791e1e0a880db02a51e1613482088f07046c1054781823e00f23bfc15b02fd1df6124824d0c811dee0dd810302a51de60f181e1000d1dde07b814e8eeb0fbc2094773821a1dc625e84148edf14942938623058618723b6c0f903e11dae25784148ed303fc0dd81528ecf04840a74765858614ec1ad47638a86127c2b247618a92159a215c42b0afd1d7e15a84168ebb046c0ee820a8eb707340f5475987d610f4204475784da00f23aac11f0e9b1d3413887538a2208323a8c18d0e9f02bc01e474d84e208123a5c1b300791d2607b8006822f054c0a880db022d1d1e07a81f08e8b075c0f842c185ca0b8c17b82c08e870fcc39c474186460ce239fc53706b11cf639e81b703761a4239ec631038a18fa39dc31505c91ce602880068e6f0dbc06b80948e6b194423686548e67087410f86168e6311c410f8107029d1cbe25487148e5b173c2db472b864e0d6a394c057000d1c9e1c98725817e0f72391c5530a3d1c8613281f68e3f07640eb80068e3b03f408880068e37015c034c069000d1c660ef80068e2f0ed42b5471589760bc2389c3af07460bc2388c48b0ac91c3e1a38051002e001a385c4170e161052386c39b0acd1c2e17f82be8e1314cc210850503f11c1e0e881f8818f031c069803c8e0b0e5c1ee470381d6079a380c02f00851bfe07881e68dfb13f421046fb87d6108237cc1cd03e91bde259810d08291bd60e781e88de7061c0c180dd02cd1bc6196835e8ddf07340f446ed874a0ecc17846eb8452060a374c0f5020b041400346e788d204840a846e5809e001a371c3a7076e0bc2370c2b5068d1b7e36f86c708861b2236fc44d087a1b3a36ec667089a19aa36dc1a50521) (ReplayFast.packedGroup 6 0x15f61ab835b0afa146421648b380a6001a458c359065a0bc22ddc1a10b7522be45785f3047217e2457c23b049e18ba268c53509a210b2456c6c108aa187a455c4d107ea12223c7c1b90f1d22a60ed815b01e6046c073850d0416081c038827b007a008c0dc814a914b09a410b88a7054606bc41080711149229e0db8221054522960ed82050412142c29e822f02b604aa2e4c15b0b920bc2451c1e309060bc244ec31700850e162ae838491330d5c1ac853b058d225e1f8851e9123009418c8042910f026413e822c90db076c13f883d8ab208ba00dc01b00851e760d781bd0b9f09ac01e8099045917160f08234886b17c40778604886310c428684348b5f129c17845ab8b5e16aa2d2c5af0b490ba62e282e88b7b173c3ce42e98b7a0ba241cc21911211eae0ed87aa8f3710f43da477b83b61e6a0fbc1d103ed1db6237877a8e63009c39840a783ae1db2023c0a7008d1bee26486fa906b20ac2b3482f803a1c62403c02310fd05d60ba87bf84b20e6c429417582ea17423cfc53b058610b2396c2c3105d1b4e44f85d889870f1c174872d0b8508ce00d814a82eb1774016855f02ea085c151825f04ea09a4138827310fe00bc056804d00b2028417582ef07060e0437980070e32122c119859309860fcc13686d308161a0c33f867d0a8616a6264857284db14f428f42338bba05d410b82a310fe00bc1388269005a02b4139804d01420bbc379848b04ea157c2ca84ed096616a4437840b04d905d62ee81750b161764403883882eb05d42f2422982ba05fa0bac233045205d42ac85b68f2b0e442b14175845200b42af81750b2908a62ee802d104e08a42ed46eb854e0b32205c54904861592136c6150cf619cc0778455054e102a119c391046508a6135802f045202b4026805901d21bac24587950f3e1efc2c9802f045220d4017822901d209b40f5866b0a0a1f2422d84070ccd20d6074875b0c251efe074875b0cc91e7e1c888248f2b21440034751807e1d42389c3f301cd1c0628284068b9701e4104442b8856083a0e0c3c30ae906c6203850503d505de0e081b1007905d60bb81748b6f013402c80070ef20de60ad822e82eb16dc3808379006600c40ba85ca86f30de40564701805e22ac0c145cb8ef208b4117809d10d905de25c84a705e202740bb822c8b93156c11745b7830e05fc018815b106116a601287008b470a9419a44cb82ba039a1bbc4bf09560bc21aec2e9099616dc2e785c8860b0dbc18a83e684db00bc11480e90eb508a6056822902f905862d485cb0b4500b641e802d0ba90316062803c805b00b40b0407b8a7e01ec104417386060c140c140ab84b2214a016c173005a1e54055418d80ea0d5a055c0ab06ba176a016c02d02e61c4c3cf817306ee0634389802d070e1efc0e0802f0d2209b40ed855b02be09fc11a8695013616842458495030a1f2434647bf805a0e1c01e827d04d91ece3d9842e86ef05cc389802d06ee1e7e3ca87370ce11e561c388348e6f076c241c55b02be08ba1bbc173005a0e8c1c383770916120c2d0869504fe21e4338802f039e090c3df817c8b43150c2b14377870e1cdc136c8350ce105ce01685dd02e609b40de81af007a21fc26d855f042e165429c80710412016438c4297824a001a0b9c5dd005a0e1c0b9826d037e0a5a136c02d0bba09b42af8333110e085c151426d915221fa0b9c55f066609a40ed837707720c0c17e83870b4206fc0db81af037a189401e87ab04da144c0b98419104a19be07786c88b43157c199826903b60ddc1dc8303070e16843f342778966106a016c83d005a1752054c259048617e2016c277005a0e1c337889f0cbe1e541c388990f3e1c4c2ad815f01521cdc0be848b094e12ac074866b089e199a3cfc1af037a00f413588ac8e6f1c4c0af855b0152060a337c277005a0e1c34288970bf61c4c41a867102be156c05485a1030a122c25384ab0ac61a4434684fd08b20a9c20245a181d2209213bc277107a17521dec2e90b42169213bc387106a176c2ee88a70abe0ccc0de81af077a09dc45743bf8202001a13bc8a904d500b641e85dd005a09da1aec1bd035e00f41358099045a057c389402d8baa00b42c58806805b05841c3879f005a06bc0de88af070e097c13588a4805b00b41c3858b107217dc39b866e82c30e1c44b85d0805b22742af8333110e0e8c01683e5077e05821abc3570a1e0d720b0c7130ab601640b043bf804a0efa39bc25910ad0a5e41a867e808b14ec161835c805b0e1c41a81e50abe0ccc016825f04d6228a016c887062e0094021802f005a0a5c39b804500d516c62ce85b084ef20f413b85d4915f00f4456c099045a22ae0ad88328f2b20d432d42778bba09dc2af83330f2a0e1c119427791520e1c13b48a9837a229e2af833301560ef2119c8350bb508b61198517045902ae1c380ab104a0cdc07484ff030e122c2b1427784be09ac13b88a5100f148c40348a5906a228e37c865a914303bc31d489f8a5220e244ec3870f3f20d441c865a8f2b0ef402680a700b2001c3bc879e83eb07340fa43798f2a060a1bbc37706f208c244dc5270a52198a380c3190e010efe0218305005e0efa44cc5f7112f0964411488f81de1ed2446c323066921b62ad82f0815300c40548779046920f641e886d0bba0e1c446825710ad223644683870d4a)) (q (ReplayFast.packedGroup 6 0x189c36587d30da10a2e0f0815b045e08d4059817b00061e4c0bb89cc833703ec25f82b882f7056c001879303c200cc01782f104d60a0c1fc85c50ab602cc3d5828b101e066c0bd848893a322d42b544478caa16a432944418ca2199c297868c887710ec22086c7088e1b22220c44108a21b3a21dc6210c4a10ec31149cf849a07ba3c9c09d0aba1de43c9483d84de20f24e6c5af0305140e15385029397027405648f98832105417e88f88b8b156c2e249c98aba027411849c78d9a099433349c5872a15a20c9c0b7040e039c0c982889387085c104410b81f2042a427c1e107ee03cc42745af897216ba4d4c15f094e13342444385813a0e12454c51908251eee29f87ba911f111c447457d8a6a15f23edc219115117260f085c88f971f2c3ed47bb86ce1eea422c2471089256e231895a9247151c4914229895608a2119c1b9046507fe28881fe804311c401048038a7e200a406c3ef101923361f788cc901314fc40448f18a7e26a237bc4af0ded16ce2d988f09157155445544d187ea13424bdc55b12f508a607d8228913b00bc44e492d86de24b24e0c0e3025526fe0d38132937b0e1c19a49bb8a1a1c2a4dcc15f0469111618682cc883f02e41bd83d2869f111420f834e936f048429e8934936b0a9c19c49b384d2076c1034233820208ca3e5c4710f9526c6376856a926b119449a49af84be23120ffc51d03fe0d7a4d6c87f00f600f24d5c1db023e09ec1034009800600244a6801702a6105c0c583ef025d26a6197807906bd10fe21f88b8816f082c05b8206934f005c15f49a5892e03c44ca414d829a002c0a849a38202054a3f4c1dd0fd12436486834e9343126c3d84021804204240a9499f8a8616a23a3c1d70e8d267624a87b0933709443b14999854606740624997892a26561f5843b080d01de0ef887f00ee00f24c9c4c907d610ec210407780ee08224c8c02702a5263e0ee8125041500a60148094931b002404a498b884e0b1a4c4c39b1025261e0ee8006930b08dc149498384b2092c34949818a86210a404c1df101125fe1268753834e0a42102c753040925f61c8882d105613fc2b0891292f71574178480f8326065c0734307860e203a3a2c0fd0e8925e631680eb0c2520ae415856292ef151424885648fa3127c07887010fa1140e19c8503080925d618683da841b08840e181b310fe00f4038820c92a301d429f83630e550e3e1c7895092e703c424f89718fa214042b247c18a7a1f024b7c4970c5d25b6125896b8726208a3b3c2190ecd25a6030800692cf0864038809492cb08643734963824214f410c820692c3082c28e873e92bf079c28284088def11843ba44b588c21bda067c3b7096a15aa062c0cf0189257627f834c92b70fbc29981290f3d2156230885491c70b0c471434b921a0d2a4acc545092615924abc62f093e19ea4aac505084515f6161857c8a5f099429786f892a70e2c4a8c5470acd0bd62b3856505ea0e2c2dc488f892a223a247c48f0a8a15924a7c32b000d25360048015029d252e186844509bd019e02a8067000d25263e4862e928f0d64105819701720a2237dc43b0a561bea085c10b000d251628c850d1005250e0ee853d024a083a1efc30d07bd1bf637e85a8928303ac09c493f80be001a423c35706b6211c28e80b900f503fe07f81f0927724ec209441f8a06107a49ec3f50a3d24ee00c82be88bb068c22e493980c21ce249bc72f083124d61f784328ed711bc3b54933849a08f432348b3847a22ca498c095019201aa0b2c19102c90de60f08378838f078c04d823082cb038c0b241b5838e06d2497c0ff0f9d1e160ed8784925b0c54173492b848207a23e0c21710fe081c10481270f8124a60e982130415238e29f80750e5522ce126825104a6191c31785f911c6042c07c88b2924f14b41e28570924b14b41a64129833204a2491c38d0acd248624d8564923f22cc2f9476580f20cbc3b2491d864622062968880894b12c425282f092370e6c42b49198722215a48bc69b05861ad248ac54912270e442b346f787de1bda488c3970bfd243e2a482470e19243628184229217068409b4909837e05d2483c53d07ee049421748e383e207640eb88e2920b08f412186488b8f099c2b9422784ce089a2c9c5930bc9128e074813485d3128c17485c6920717942c985ea9203067c270479984ea1e6247fc1f90bb1158624585610fee106247ec3ef08c6105247dc3f3083123e623682be91ef00cc18448f584c6069c11b82908b6712dc2d948f38a4e15e2478c63f095e18ea477c8e10c5523b607781ea91d7068c0d3863091d303bc0d848e7847602fc14947e78fce0bc2472c05311c7019400348e184c616ea46fc5850bdd237607481328b6712f436442ad8b660ab246dc5ef0b0217aa46cc8d90d2a160434848d98b0a163c36b48d7897a15aa46ac5c3078d234e25e85d48f471e8c20c48d184c6230a467c3f3000d1236264852b0ae10fb624683ed080d233615884630825228601d8037039117062a784a90ad5167607588a0861f0c3c2ce85c09197152c13188ba91930e4c19b48c7832e04aa462c54b1175230e2a585a891830a9c20448bf87de13942458413117b0a9416648bb8a5a1e422d4c52b0b5122e61f584228fff0a9c3ff445d88ba04e245bc54f0aa21c5245ac4c1095a0bc2227c497089d) (q (ReplayFast.packedGroup 6 0x312070c1f50b5e000c3c9815b02f62764070879d10a2060c0be848b097203a407c80e70cd6129c33340e793ce039c3ad865081cf20a432a89950ca503160ad817b0f3a05f406d81f503060bec4cc819d0b9e0314047804281c307d42d780030f26056c0bd89d901ce08ac0708751051603cc3c7818501320c0a145c0e70ba503860ad8851030605f425c80e10b3e1892115c0e703ea16bc2af80030f26056c0bd89d906f208b42ac80990f1e185c309862904ca08ac0c1817d09722782115c17713b5039e0ad81e102620ae4145812d04560de411685130ab20264073817701f22772145c2b903ea16bc001879302b605ec4ec81e1030605f425c80e901f21a44228865484570ae409881f500061e4c0ad817b13b2067c115818509721b24367805b0cde1f4a115c751033e0ae42d780030f26056c0bd89d901d203e4311828b045602b41c383b90d1a1f4c34743b98876093442942b980b60ae2096c18b02590ae62d780030f26056c0bd89d903c20ae43348479077203bc32284410cb209944cf444180061e4c0ad817b13b20ae40f085af0cd204c40d3855f0ab2274c11743b9888219443668559045e097c4bf42b980061e4c0ad817b13b216bc15c81830916277c0d389f508750ae6001879302b605ec4ec85af033e10ec15c868d111e1a3a15cc5af02f6000c3c9815b13b2067c21d84db03c211420fac5af00061e4c0ad817b13b20bc42e485c504be02640fa8185030603a407c819f0f3a05dc15c83b90c4616b44ef46238d9e1f4c36445ad92fe10ee4ea86508573056c001879305e2171404c817b03ea060c0bb818501f21e3c1fc85c90b5e2764312859f02e618420fac17b02b6000c3c982f10b8a02643c785af13b20ae421d81f50c42185c3ce825d02fa16b431141f582f6056c0fa80f902fa1e7415c85dc83eb05ec0ad80030f260ae44ec81f50cd303a40be879d0d1a03bc32441f588760ae400187930b5e056c0bd89d903ea19240b989de83eb10ec0018793091605ec0ad85c904be276412e826903e9129e4cb866883eb129c328866703ea1b1a253c9950bd110ee15c80030f260bc4253848b02f6056c2e280990f1e276436486910f3a09740be843b0d9e03a43da42b980061e4c0ad82f1051a129c2d7855f13e2000c3c982f1094e172415c825f03f619aa15cc0030f260bc40bd815b0b8a02643c782b90ba5167e31086230b3e16b607489968b3f097c0ad81e101ce203c096886d13b511e636380ef0ca50ae61dc828d00061e4c17884a7091605ec0ad85c501321e3c2e485af0abe276415c84a7051a056c1fc855f03c203e4073880f13e204b215cc9e305710ee600187930b920b5e12f82d582e6021c0fd805b0c8905ce043825d0b5e000c3c9815b02f6276416a82d701d203bc346824d02e6097c4e3855906f10b5e0f0815b00061e4c0bd89d90b5e097404382d505ae0ee4228c24d10fa19ac333824d092a23742b243b984ba177216bc25d0b5e01740bd815b00061e4c14589cd0ab605dc1788099097208b40c2875101d202b44e7802d0d0d0b564f485d282e705f40cf8290810f056c443808702ee21b412e85af0abe165a043c17303c2056c443808704f60656064803c810f14f40928943010e081a0b9c15b02f6060c29e812507ee16bc2af805d00061e4c0ca817307720bc42ad847f0f56241c21b82d505ae227216ac0030f26056c0bd89d913d227340ca817305e2060c23f8479120d0656001879302b607841fb812513d205ec4e681830a7a221c43689d9015a0fb413d822b007a0654483843708a2082c03a807f05aa0b12228c08f08f20b5616a804287db14f409289430102081a12ec0cb114a056c0bd805d0b5e27a43ce817d01f2032c146825d0c3605d4308425d93d607840ad817b00061e4c4ec805d0b5e1e740be80f9019603a40c1848b107a0a340b48223014627e4328864d0cb211444f287b1071a0e6412e85ad07da167a4fcc75b02ea19824f5c0030f26056c3ce817b02fa03e44e680e913d527de30d84550d550ee60b983b893eb09344bf825f06f215042b249ef8a5a193a46ec541045e097c4fa4303860602b20c7c18f09ad16be001879311ba27bc45a85af0da927be46e80030f26056c0bd89d9030a060c07c80f313ee189c36a8177110e27ba4fbc553051617aa46ec0030f26056c0bd89f913f6116c0cf88dd13ed27ee4fb80f30ba527de001879302b605ec4fb818493f3060c4fbc8b50bd927d64bf85dc93e712542d049f190da165a37cc5290df107ee29481fa93df195c36588290cd927b6126865c82f7000c3c9803302f617224f4c11d109d278607489e08f1f1e3c42849d384be278c308862713a6185a4f1c25f0bae03bc4f186ca8cdf1894337865493c725fc34642b984be278c13f82b913cf188431289950c450ae615c89e713be1a424f3c9e913ce27ae32a875b0cd527a6329875b0cd1279e4bf89950ca10ae615c862693c710ec4f089e713c61b243da86ce93c7278c329897f0d1d278e4cf89e293cf1b5436589950da127962b184fd0a86101c36649e38d2a25fc32c49e18c42189c31289970c45277e4ef868e93bb1b5c32a89dd0d21277e324888f0d190ae634986d5034e0ae24eec52f0cd5276e3128629133e188a4ecc0fb06ee06124ebc655034e18424eac7d30ca5274e12682908573) (ReplayFast.packedGroup 6 0x15f41c2800b0262265429485270a4613d42908311061222b436286c10f9a03bc3618409054e1a6c48b8467128a212a184c3330cf20c244898a0286231d5c38841c78afa0e140058529038e1e7433341c7838e2272184c131132a079427d82c3128a079c4e6866e838f26540e3824b0262181421a84550b0226fc30441c7846e09244ca830913c6071c07784570b0226fc35041c78abe18ec33d827f0b5e071c50c4309846e092403a89950f761d94022832d079e1e742a6855f0c7619ec13f877b0b5e00f400387f300560acc2608311076e0c222bec00b0afa2274500805d101d15f62be892a8b4703bc0f7457d8016092c4ca85a30afa277a2d1c24b034e15f441f86048afb01743ce86aa870b002c293879d0d6d002e00589e70afa1a2c4ca85290cba0e1434284f90b4620b434945a38a462362272c48b097a23ac272457d8016265429485230a4215f4332885d0b4622ae489866c8b470fbc09889950a5213e427d854d03ce03a44bc84bd11ae10641c385a290bb1d5c1258249046e21442fb862d0cb612f446b88ab0dc515f6005857d0bca217446ec9130bd921764ca854d0abe0fbc1fe84f909f619e40f3870301d21b3c40684190c7e0a9442ac9bd11ad1ed62c089c68afb002c4f389950a52148c29087570afa1c46482880f107a1ad613f85b68afb08dc124824b049a0ff44ca8603070a15f436786a98ad61604304863f139e19fa2bec24909f2069c22d857b90ba0e1c19b438580ea118c2be400b932a14a4293852100161a2432e857b0d0d002e1fe89950a52148c29086b5070a198435486290e221ac4294866107de265400586970fb2237423086ae8e231aa400586970fb21604357400b85861eec231853309a2049400546298eae092c124823714022754314438587de265429485230a420e14495457b864e01841f7807506b21c642bd851e870b0c9c3ab824d0496092411b851f070a01740ed8a088d6b265429485270a4a148c29086a713ba1ad442a87b50e221af235ac1a70a4e1ad4293805d141a18024eec757049a092c12486bd0c02277431b474d842e031c093874c91070864090894d110528ae10c8121040928a6090820c944f04841068150838f15640e34a25857a288e0878418944303bc22b4a1f80ea1e123b8c1030ee11e3e23283670586009c299857d05c60474037878e9157057c455491389ea244a50ec1b50dcd286e0908a15007a146c26987b29433016400343bd877a030250bc1250865285643c88388eef046c3bb40d980720362509c8970f89102627b840894231abc36484570d41283e012803c941b092c40a494d843204844a647cb88ca1f2a505c01d131a1d4400a814a88af13dc22b4a0389ee1ac436586a301de115e153845708111ece3d9843688631f3435d8469099e10c2482c1e51406241412686709407280c34949fd93fa282612582370bf1281e35e82430ced281635882430ce91d5e0f285130a2a15342ac87570d2624143384a03846e1a02500c687049a1ac24ffc687046e19d24fec671048217ea4fdc4a9083127e629285270d71237627a84fb03ce23742b2414d8242053438c49f584be0a4a4f8c46507de1f0c38c851e8cd327c436484530d410e1619383330cda196c2fb86690c5a15342b584c1095a0e1417849f188b2113434e45ab8b7e16ac0d449ed8f8a105a1c2c3cd070927ae197851e93cf149c2f149e58482182a46cc7d911b1278e22f84550d39002e161846307de0cb4197800705e20adc46682fb082e002c17049e18a4e162435d49df8b0218223dac2b507de118c37b87a50d761cbc19383a50f6927761da88d693a70fcc28f478b83b61e2a42ac2c50d72215435d4679834e18e622d81368c0715341258249046e180c31c89d30cf1276e2a6824b049208dc2f8860f13a618524ecc0ef0f6d275633085ff0c6a273c33a49d391ae273e13f83b7074e1fca4e6c46710951d5e126823710a21a043ab81db0a3d1c4627a846307de1c443d2485d8ad6235c245885d0c65271e22f845b0d4126a6124881c93330abc17849958a4617ba46ec0e911b926160758983834204ca4bfc4cf085d24ae27d81e890f721ec2ce860e91db146419f841891bb122c20a489d89f6223e0f380ef0bcd221e19387b490fb0ca4178486d87de12cc3d243b989f20e441dc485193da19b2420c495080d20f63be869304ae18c2407c9830c1609342fd47fb90821b623f9c73705e10df61be851e87eb0fd42ad89a88fa7090c3e6429f853e0a6e14d82088f6b0d84370479d89f623b23c9c013060e0afa3c7c2b7000d1b6e00b87188d9f16cc32084b30da919a63368661076a17da314c63511ae1aaa311c2631309173e0ed820a8b9302fc40545c58a7e076c3f945ad84921b6a2cfc1b702e9129e24a8794873b12641ce856888f3073c4954451842e032c1514441812607c221dc5530ad50d36190834c87730a9c19a4303820e1daa16bc39705ab096c42b42b980da082a145c0eb03dd098629f87fa84bb0984473422b854e21920fac2591301060e077813482fb086c3a3417b816e26ac01e4173872215a2073c1e102b60314073855905ae08ba073c05b018a05cc043825d0c8a192432c826505a9038613281fa818b056c0bd81f501c2221c06281770972060a062c15b01c221b40fa82ed0b5e157c26a859704d2)))) (q (q (ReplayFast.packedGroup 6 0xf7c325417b8432048429e824f047618ac0bd864688cf119c0d6c219024214f4125824913fa17cc0bdc1db0b9e213c0d6817a82030cf410c81010cb21b1432786eb878a167236ec91d0c991b1610c81210a7a01d41b183671012082c2bd864d0c96001c22b894d0ca210e423482a7088a19522cec95d0d81040619e810108cf17bc233859d0d87178c46585da8d830f14090853d117615c412f84c7040e146c3d9459d8a7a048410c81db0b9e081c045825f0522067c0a580e903ce140445d85e289a30864090853d004e11ac3b3815101d2067c0f3829103961fe2233c219024214f403a820b039607a2080c33d0432048429e8237049204043fd86830c86154c2e7884f0f5606b6036846682030cf42d98249020206b41b682c509a2166a0dcc219024214f40ed85cf016e022c50e859a835b0864090853d13fe0dc431a884f0b9e009c235806d077e1d9a080c219024214f41998371004e11ac2ce876702a204040d681b90e3202dc01e45b38432048403a88090b650cf62ee85e5067a0db42f086b586ce180e43085e28b3b092448e8636867b180c19e859d0cb21aa632b85f50c430e5c12988568b3b17bc2e881f50bd913ae4b6842b9232182a19ec603067a10ac32c864707d217d2215c6a10bde17841b18407017e188c2ed44078c02232c2fc43e984c6239a19ec6030a7a076c2eb85530d4217841b182c5067a15ac2cd848b09d6139c25b84af085a0fa4215887b0c4218642298406885717544f1859d13050cf61d283b3067a10aa350c96d0ba11a6e465864e8c07180c337c05d0bc119a6124828a8ccb15ac112c4b70b3505ae0b5861111de191a0b5c6650c2a183c0e7854b04c61edc112816b052119962ed82630b76175231fc62909f6174a314c2370bb5187e1e9835e8c070ccc1b88075012601342d9c0590afb001c2bdc53d131d0a5e29e82970b9d14863be865704a218aa13cc2790c8e08e431544fb93c6223c28281cf0ce619ec07788c089cb0fbc28f832d0e5e15ac2cd83b709c913de49989050cad13d648c85ec89cb1bdc25782bf00322032268c219024214f423484330a36082c05b808b143910c648c861a86bb0d742b8438581120e12215c35505e10ee629e812704f6083a1c2c0c90e9d064e108812103a60fdc07a819286ab153c49e430987ee285a166c00b13de1962005c00b0a4a17a2119c05100c21c640e3c783000d002e184800b132a1484166812113ce0f2403a821906ca2582005c5290bb2002c4ca82cd0242071c13a821500ea08120e3c2cd0242002c0e3852100ea08645158809041614740ee84570f7625a4272868b0d261a3434283b90d0d002e0e3800b132a149c27a85210d7a187410c8121046609d44d98207140e115c4f087cd0d6d08ce293800b0c3a04840e386bd132a13d42908689049a08cc13f867708560b1449a84310d6d08ce293800b0c3a08644ca8521070a28ac35d80711436008c50e41c78a52071c4ca82330b0a1972119c1c70a5219942948521132a226c005861306aa197c27d8581046619ac33386dd061a1344375866089a301742fb824b03d10d561b382c3004e11ac39684d105ca0bdc17883cd06a908ce2c0866b07de11943b8862d034a1e3c32f8459061a22fa0e3c9950b0a265427b852113ce01d40e38287059a086409088090416146c28e81dd0f76115c4b4857b09ca1a1c00386850d1a00741538879143a08cc3488631092e1012272c12104322654142827f050e097c2728007003a28742f5457b887225fc33444e58b5a139411b87b7052203a40cf8007003a052a272c62f007a119e119800688af146c09087cb0e310b3600585d2838f279c03a800b132a28ac2c086170c4a187c22b8621089a119c30c830d059a0a9c0e3861a88cf01d44a18a2b00161dbc1b389510eca011430d80070786016439385f088af002c4ca8075145613ec4ed81e88857009c235876701d21eda1c2c527001618740908219132a13dc2908a2b040e1fa403680710a36001c50d87cb04661adc31b844d092e03c4203400b80160c2629485d8801724ac00589950b12149c1848275042e0e142908075138614743dd89c70e9a102615183cf833e04da1c2c6bd140e096412b86010c6e032c4524311802e105a184c9950b0a002e00589e706ca17742f2800b06120c444f3836311ba1782188c31106122272188c3ef07fa26542a6855f0612279c00584f909f60d8c1b387b503ce1c0c07483110d9e106440682a50d5e215431f431189f6079c07485e50bbe0c3427288bd08310c264ca85290a4614843ab8309120a20f440786b510a10c264f3800b06ce0c241b185290622199c3308a210cbd0c464f3800b061208dc4ca852100ea0c44077867b01261e2a188c9e700160d9c1848363132a0c442c08a108623279c005836713c626fa184c9e700160d9c1b182370492092c29085230a5226543ab84f907fa21743da86290c060c240d3857a861316cc354400b932a14a429384fb0a42002c18486890cba0f2403a873f06ae147428a842b04fe07a42c18904861314842918529132a0c2400583110bb214844ca89e7079201d439f83570a3a14542c3842b04be1d4c2f5431186222142184c00b0b0626520e3c54d064e018402880070e322122005c1c700161e7434641c78a5215f40e383090cca21444554309838e) (ReplayFast.packedGroup 6 0x222c2f1443592da1782021c5dd0086084c21a81770c9a191c02e82630e2217d2112c24f0ad6089431544358426175c2e980430426107401d844b01020314223841d0896031421a85b30aa6107422580c503b61cfc124824b078a17542ff806100a2001c0ad8379046a097c13e80470aed10d62a981db0a7e12dc0f780eb086a02fc149825f109d16ce22584ff92aa07a221ac5530bfe10d42f98327097a225c4d844b78492092c2f985ff00c20144193800706b2056c05a8234818b017441980c5130a18d2223c80f0ba20e164c085ec8633173414980bf0c15010e2ee80810426107401d804302ee1844323854b04c623844658575088e18ac32783c30a7e0d641908515105a0cdc32b8387096e15aa0bbc83b0bb5038e31782790515023e280854109fe07ac19b80ef070e235c33d4043842610740ed80430c221d5c4b686270be2154c02c804d000e0314067860f10a2097c124857507b2208a021c0430426175a045c6570a422462021c213011a023c040841d007625b4445808b0c02071c29f855301c625b40e385530a7e112c199841d04be09f413d85b30ff61fcc01e860902ee0c64021800f00d601241ac83c307a61ebc1b981eb11ae10d2045c21311161d5c0ed8081083a0164026885d011620cc06280cf04be0e1242ec833018a215632085210515022e29f841d0116097c3608007018a1752428c50109fe07ac19b887b070e1d4a0e0c32109fe07041ac484f8aa6038e0ed80e2909710f445c47f38992109201dc03b0bdd1ed636b80d9934a190a057c0af01b20a223b8c23b046e17d239fc64f04961802041c54b0ae500ee2f2803b01051ad63b886d0807700ec10c86238e8e119a041c5dd0e7e020c311836d0bc1188e041803b0d6a1ed41e286230bc51ed635a83c500761ed42f146b5810600ec35a86230fe515de3d7857703d21324124824b0ad6182425b85f28fe70d442f1462386c619342ff80bf0496188c149867504be171235ac03b0f6a01741b8469b8d36191a041c6b501060d9c445842b8c9e1d5c35e41c78bea1d5c305419581860652041c6b5066600ec10c8083058e0dc429f80750eba071c1e1835f11e21474104800704be016421585f50cae1dc6129839310ad10ae407842a838f00ec19983710d6a212c03a8219038e1fcc13186810bf21dc4323484b80ea14fc10c85c50b9e097c08d85cd0cae20cc40784ea8fe71734393860a8d6b1ad43f9484991161ae23c0c78104091fce199837100ea14fc041803b0fe621240ed87fb04c6191c4b685f890930ccc041803b0fe608641b880750a7e082412f87fb858e1fec41e833706720e1c1c982a70bea181441d85f90aa61d4a41ec32109fe07041af47fb8c9625b42fe47f98ca625b430347f386660dc43e5c0750f6b08640e3c04d00b2261c29f81c6807717bc2f281b900751e4602d85fe8077178c01d80830f210f661ec829289db013c02f8063000e029c27647ab80b6018c2ff44ed89da18d23cec04f00be018c00385ff014e093c31a47918a7e084c0e98075125208240cb812b01b607c23c7c601000e093c05386368f0712cc0bb81868efb076c2e788c704111dc612689808edf076c1178207032306444e0408b8aa6076c045403b8bba00ec2f247658bfe07d4358403b8bae17bc33283630bc217bc01d85ed0eaf093448c403b807617723a9c56b095e166a01dc5e50bde00ec39fc0750cc9058e0dc8162807700ec2f2408b819e022a01dc03b0bdd038e071808a8dbb18744658614807700ec332c1b90bc518fe12784ed83422052274c6030bc1058e327860112da1a9a067c553046208bc04e816305e2033c2cd416b82d619321c2c64f0d8218da0b5c6690c69024636085d48077020c29f836306ce0b1c04980910a2e14740ee81db06be05ac3508385040a04ac01d83d3074e19921c2c3c304be02e42ba83d30a960e9c323867511ae18fa048c09301060d9c16383630a7e082c10481970256024435083850c22186c4b685f0870b154c00286dc812314fc049820b010608240cb812b01ca036c4e08367058e02440b5828901720d7c28a84e8812314fc1c2820b0412065c2a987a9046a00f404880a5008e15ac2cd84ef09da010a36ec53f01c6097c13e85b302b61b7411a44e98a3e0cb445a856b02fe1b8c2cd84e909111bae25e88fa81c7083c071822e8d431bac38882630c8e1a8433a4711817e239c14986f193fa191a375c5f50d4217fa36ec0b50de2027a2d9c5b30dba18ac12785f48dbb1b04362c24b0be505ae13c816a8d8309240d082908117083c11781910255020e041808a8d171a2c36082530bfe247430046c18d16215c48c89108d171af444586b08117022c109857b08cd17ee129891a88570a4c05f842b0bfd16ce1488293034202fc2f94467809e24fa19ec8f30ce906e61e28350820308f448a408b867a086404586950d1604042fd81b907bd115e1c9881287bf1bac34441b98432048429e807506c60d9c10586870d0a115c1c987fd0d190406045868b0d2a0cf410c85b30d120404338854b0d8104060dc833c8117179419e810108ce19642fa80bf0116191c2a5826307be1e4432743df817e0864090807506c60d9c404857b0c9a192c0038393129a11a4405865481170864090853d03b6173c05b8075011628743278655078a0f7c1b686dc87bf)) (q (ReplayFast.packedGroup 6 0xf721efc7cf009e1c721eec4730e750f661b2818c877f09444d043a784a61c321c2c015000d0d361a884490ade1092082c1050be10d2e3f48006867b14f440b410b8dd2042c307433183a607c218cc0fd0f410afe28383348027004c15f42e38ada0a3400142d384a2094c45981f105a600544978747123d0b76087878280f30cbc03c835885a717c430780e711c90b060e9821101fd0a5e07780eb05d105fe256815f02fd0a3e1d389ca85130edc112c4c10ad5082612685ec838f0a3c0994003800617ba0e0c0610e8506d626486fc82d70fc44fd416388ca105a022c04d008904a610f86228077087c01d40f9878a25d204fc22f013e08d2072c2f10ab60392059c019000d027e059809e81cb078c04d89b905e1038e07c877e81c3118c1f787728007000c2ee40cf83aa0434220400381c2000a061c05f014e001a001c0030bb102c6219842d01b604a2057c1d50e45021e13285d880d70994131865a804303cc1df40038bde000c10c862300410106264842109fa123201dc10703e100862f285dd004200ec02081b90d7a18040fa864e8083008401d805d037210ac353403b8006086429f807500d61d7449c86a9101e13ac3b240218006086401d8041004202bc1ef4021800600840dc868880431a3c10c803b0a7e021c03582c70a7e00ec010884b0d1901060588040816b11943a48766816300ec00180af0bc60f1401d800304321674057c1210a7a086403a880914561d745058006811f1aac328896d0c0901ae02680c2808306e4020853f0bc50106020808f0bd210f403585e2811f000c10c80af00ea01043ae89391096023a057c003016a010401d804d01860174057864f11161932057c2c90bc60f14465833d004e01341fe80590582011423988f30d5e1ab4048c9a50c6901ae1e2834a8083000c01d8091016a01ac16485e7004e0864238877705ca0b8c15b80070e3201b404a80410e9d01ae10c803b00ea1d740108605127219444b686aa804308640138075012a02c4057875100d6008402880e4816308640138075012a0824102851d0e32047c1ac80b1004101ae2388219004e01d404a81db0aa617143a78751008200840a982e700d61044024851e816b000c10c803b058e021c33240918006024405a85e68187086403a875d143102d610c8027009a11c43bb8a188123000c10c803b058e021c04886b70d8e1a741e284490695024601d80030b36086416380870d8611bc10c81db1356154c3d4803d036a008c064878702a621d404a408780ea211a022c0e7000d000e2f280030bb9010e1c083308007174c021803b008a084c027805b00be018c001808701221a2a043c6070d6a1ab2001c0030426021c048873f078a232c2bc8674812301d42be40878c0e0fa433e40038aa6084c0e980030a7a0a5c233807507ee1cfc28f83c50699000e30386ad00061c9c1e286b8808b010c022808709ee0b4c27a808b8cde1742043c1db05a6021c02e806100a2182c2f485f5000e093442b83ed04be0f6418c408785a6021c0e385fe810f016402680870c9a001c073808a810f17843ab88330b5e2152022c087008a05dc34d4087808a010c01d808700ba018402885e90122154c0ed85f5000e193c05f83ed078a0f7412f8387044a0a4a048c05d0372030c3004087808a010c0438162811f1fe43564087811e180c0b580871065023e42486ac808b010c01d83490a7e011402e806100a20c9c38c8007011e024438885d08123097c13183ed0cf9023e39183f70ca6030c303404580ea14fc021803b012217843508059009a1c6400385e91286097c04786470a9615d41e18359008a0c8428a84070c95023e2f086a11076038c047857507860d6402285150c520b72048c3490abe010c01d80910c9a030c2ff88330b5e05aa048c0750a7e010c01d80910ff202d414485f4816b0d2401d80c30ba102462a981db00ea14fc2af80430076016402680070b5e033c12f8385016a024432581c1080f0ce419b82a7070e1d4c32843858ca61b0431e42dd89ca13ea169c2d30c42195a169c24b07090a2605f872707260f0c1ac80450642192c19a880b054a0a9c32a86f70ca1030e05f896d04960a4c12f85e90bc2178c29e81db00ea083c395832708521c8a05ac2c3100a01d40ed87bb008a02d420f8230808717942ee82d30186010c01d806300ba018416e840707a6111c36e85b30511111e33b883b0c9d0f4e11d86f085bb14fc03a83270e32251c10442d38186010c20e803b0cca076c29f8075064e173c104877d06b2048c4e0827d016a0f4c2ae823481cb076c29f8075064e173c00380e50e45031615a846d05b9030e06280430186111c25b42899196191a061c0c30c360a2402d879d09da17fa144c1770c99030e01d80750a7e211c06181d300b6013c02f89290412001c091825f014e0a2405c835906420b4c46485f085a722bc14980bf0bf223842f940c3883a0b1c03a853f0d42016402680070e3205dc104820b0c8e18440cb80e501b6234422582890846030c1f580950e6a19441698416818b010c2bb861b018a193402d87ab0f3a13b2062c61b0896107421a80c50bfd1cfe300878f000e02fc053881d0c6d15de01d841d0086180c001c1db0a7e01d4423877d0b9e082416380050006048c06d827d007a283c0f88930896f1a9c4658674888f) (q (ReplayFast.packedGroup 6 0x58402285d303420f5c09c84fb0c96117c09b41398ade03ac0d085430a46021c42b838d0732256409c844b07d10116291823d056601140bd41c787320e342a18523010e00ac1fe85730c0a1ec20bdc52310ae0e1c2e68293078602f418240458bf60112060c2770ba9011613180c1056600ac291823d0b3a11b41b78543010e0ff442b838d07321ec42b7804500d605ec33b404584ca0dbc2a180870bc6071c31680450bed071e29183fd02f701d429f82e9091611ec23e857107860d6445882b11151030615981610182148c4ac854310ae0e641c683870bf608f404383d709f618440bd81a107d2112c09b417b8a4617d4066817b060903063d88857071a17ec0b082b307ae16fc2e985a5018226a20b0c5ed03f6071c09882b307ae021c2fd816083f717b40e382b307ae17ec42b838d07320a4c4ac83bc838f148c11e82b304c6099412f85230bb2176c0ed82190b8a188c19e85e30bbe0d342f441a9843e11cc307402b80561782082c21f009e1d1c02d85f9020a1f3a025c6530586193a015c02b009607ea08bc24b0cad00ae2ec802b038e0aca015c5e7080e012c15983d700560b8c08b81a90bd9045e4ec83130d0100ae203804b05660f5c17181e5066206a4305802b08221482015c6270522067c015843d08a61b4426886a28057189c10c80cd03ca148c11e83c704f609f401e831b004621bc017802b0c82045c23982a6878f189c2e285770d7906a6043824d0ec6058614882930352058406043318d820c4c30584110c810c4e12685a285c713ec2eb404b8bc20acc02581c7810e16342f5417b878615e2025c2b3051a05ec1c382e30d62150c025864d1402159a025c26505c61984131867503b61ac435582b302f60e1c12f82130096266c42b81c706610b8e159817b09f617b41c388570a42093420f42b38a460b8a0bdc5e7051a05ec2e1817b078e1784132825f0a4608f4189806b0cda1d8c31685fb0bee039c2db855b0aba0aca189c523047a18a42f682630bb611242fd825f03b60f742ea87370b4617c407389c905670bc418982b3106111262a183a7089118a63b185ec8c47076c1ee404b887a27dc02586ac8c1f009c3b443c78bce0a340bd83c70b870ee429085c30822203a2e1c52102d20ee432b825308910f1e13285d90bc2098c1e385da87d316f446a835c878f17b4291808707ae150c4bb8857084a0e342de85c307d20f1c1ae43e98a46097c45c81db07d10a9e4cd86a30cae0a9c078895e87d310f422a84530d3e258c30c417b82f60fa412984fb0f210fa627d86b082f709940bd866107d219b20bdc60f09f605ec31a456f869215ba307c4fb0ec61ac2303c1d304260982302c47d05d10d1e4cc83468b7f128424985be8b6712c420944b98aba147a189c313097223da2d7c47103821d7a2d6c3ef08c22034209830901650f761b78219004e171419e83dc8b3b11b400f82b7125915f603887968aef002c430456f8a46180a27dc40709cb016c2e84407880e150c2f64407874e17b20d6c0750d79012e108833c8087012c021419386221c2a0afc5230479021e2918086821727f42fa4087810e07ec2ec810b02ee042c0af84e50bad057e0858429010e064c148410b85c6136c11e8087021610a42b684fb0b5a101c0af81b50baa1f6c419828d035a181a0afc4db0886113422c815f0c7618cc2f9863d004e013405a440789b6101a27dc4290216175c10c813100b61f3c02787470209139602d817b115d042e27284db021613ec043829102ee064e0d281930582175a0c9c56d051a18bc31588d10c7a017c0c986e489cb136c08584fb010e139414844fb814622bc0bd83d289cb136c0d381a50c2a139441d89d689d714f427544f984ae25ca25ec53d097913de29c8a14891311ac24443d3851a0f4a27ac0fb0dd5110629f844089db13e441e44eb842a289a272c21306610106295804089bb14ac0da44d984b2246a0c9c53d0325130629e89f0897b1194441434f8a620d3a004c109001112de29e8a2889130d9c396416387de058a21fc531087d0f4e05183d286c30d8447144478aa608c2220c217143d0efe230886c83370fcc0cd40798a7e01e21dcc28d09ed0eb60ed83b8874314e43c543098a7a0c22136c3fd0d9d057e2af815f0b5e20ca0afc5530ef6076c1df8605075a0e8425e82f102be0fc411a809f0912012c13684d882f7084c061c04f0185042e22084070496093c22381310216110c0bd8652888f116c08586108883021c2148131080e092c127810b02f606d43294407847a021c21482190aa6088c148819f034a101c0f781e901d214042d485d50ef6111c2f4827d024200f4011814a880f04c42eb810b8426042c3e743bf8c0a235c2f94087810e098c12f8447085108f62f685eb047a09341df82650856176412f8263088d0f1e43083c685a7218432742078a7a081a11ec42b088217ec169823d077f150c2038572847b0a3411e84f700b617e2169c5fb077e0b4c224c5f5082218aa169c5430ae6101c098821f03aa0b4a203c4070ac91106215825f04c6099422084478c0617142ed433182160cc2220c3e90c8910ae2f584298cf2174a0e3c213066203a40e34425873212742b144218a7e1f5a20fc253126617d4208c0e71065101e26e829087db218435e43e98a860e9c02d85f68217013c08543dd8592) (ReplayFast.packedGroup 6 0xd1c236846307020ccc2a6800700ae07262cd837d03910e062a785510f8a144c354871508310df61be805d0a9e15443e285530a261e242fc84bb039e1fc420c437d8aa611e42ed437b8aa2153c28987150825072640d85510a9e1504178864d076616442c7865508ee132444389270c9d062e1bd837c82bb0e041c1851e807f0fcc07388a1014205741788307103200fc056415d899605740c58185005e0722050c383014100fe450803f02ae00f2180c39106010b961b383cb007a283c18b82e48d43118c1f787a4869b14ac1a646538a560d422cfc28d121115e6146859e85d715243e942c185d60b02296c2210af10d6e110835a868f0da41a341b98a5a06e2082c1310209179623986a080df0d9c037459581a6194a2b7c2170add0bd601c82f4880f088c20340038b1e000a1ebc3d70b2916661eb859886e30f5c1b843bb87ae0eea2cdc3d70b350c7e1eb831e863b0f5c18e43d187ae0f421f3c3e70bc9035606a85e487470e8c2f2439f873e179206bc0d70bc90d961b285e486df0dbc2f243e587ca179218dc31b0bc90c5e18b85e4862b0c542f243cb879617921e4c3c90bc90f8e1f185e487530ea42f243af875e17922c3c5870bc9033606685e487630ec42f2436b86d617921d5c3ab0bc916362c685e48b07160c2f2458b8b161792068c0d10bc916462c885e486d30da42f240038b02163400144a989521e92368c4bb0b6d10ce29d82c308651a860e286a086270c4c01e803f0159000e00580028d9f073c0f346c7878602ea2bcc0c7023e1fb43aa435b86b615e2362c06d07411b0e23989908573077c15c46c18a7a26ca35cc4710fc51ad606985b88d5b11ac01384ea8b5f16bc354c0f702121ce2350c22110991a7e1f7851e84cf099c2d4406f858601ba34ec4af0b850d1e37683468d3721fc41c468f818e0252345c3f70a7a077428f41ed839e07b233ec5530e2d19e6135823086b7201c1ad4171834625020b6c17102da1382337c2210ccb0a643a5865b80e208121eec4c900160f7219ec2190679053e10c8121029d07b612081ec8a6314c44304653838621ba31ec13502da04da04fc00502b6039c04f462d8e3201d410b898c85170954145461f8a7e200c03a83650c3d17a6264834e840f081c2f44115822a17a2224c4490bd1053e0a785e886b70d6c2f4462992ca17a22d6c5ad0bd10cf619e85e88c4726dc2f4416382c617a220ec41d0edd02d605a85e8816302c42f440e181c217a21b0c3610bd115ee2bd85e886ab0d542f444b7896e17a2307c41d13f105360a685e88c0b28ac2f445fb8e9a17a2260c4c10bd10c2618485e8891312242f445f7929a17a2275c4eb0bd112f625e85e8825b10740964191883a06421dfc3bf0bd10fd61fa85e88be727a42f445f18f7617a225ac4b50bd117363cf85e88b971dd42f445c792b617a22e1c80d0bd116fe37b85e88b731f042f445b7919a17a22d9c8fd0bd1169648385e88b3b1f1c2f445338a6617a2093c1270bd1109e21385e8823b04742f44125824a17a2161c2c30bd1134e26985e8899b13342f443f787ee17a2090c1210bd114d629a85e88a7714ec2f4446988d217a2232c4650bd111ae23585e88a7b14f42f4446388c617a2095c41d025504be20e812e886f10dc2f4442f885e17a2219c4330bd110b621685e889ab107426a457d883a1b7a267c4cf0bd10fee20e83fa87df0fbc2f442c9883a0b2223ac41d08e90b1e20e82c68af31b9c2f4446188c217a223bc41d08ed064e2a481928aef095c4d0456f804e01d427d8755018d102610b84088ab3154c452877b018d03c637f80f1092e1c022a3c26903b608ba293c391092a20aa044c0c701121d520d3c1a714191486013822102a513ee1b3887688a309a4228424588da1e920c9c245124104ce0d18132814f07c428d819280d3015c053806889a30e6c4f9447d86ee23ea23dc3770831117e12b80eb093625c20a7c02708d6053a224c3ef0fdd08ce10c853f00ea08ca20fc00b039e152c284435b88d2053419e406f865e01bc1ad4411872e0f1a014c98d0051101e20380a913c9101e32b82470be90fa600585270c9d045608a80db0f650f762a585c686a70d4c16243d984be1be21e3c49b04b615a21dec5450922158a1d6c39b1069081e0ed820685c30b8418584e2871b03c411f81e686630b8c00343138aa61544050430588aa03b424f87d48603159c2b4854912ad0bd606a80c700050b8e0ef85ca85831f142d942b38b72151c17a42a78c5e0b0430a427b846e19fa13bc5f1058217ca132c2650d8a18aa132c24f049217d211ec5270c05083e292884a83f7140447f41cd839a073c32d41c78ab217ba0d0c5390fd10596243816482f706842e9411784a6045a0b0c24d0bad004e1808012808b021c2f582b30b1a011209cc93b082901162f685fb027201140e38856808b099409c80450a4608f401582b310ae0e1c1c683990f6215bc0b0806b0c5a10442fb41618916148c2a1826304be021c1fe81610c5e19dc174836508fa15c41e18079031a1f2440682c682c3148c2a1808707fa076c2f180750a7e083c0b0898b02f60f620b0c1db00ea14fc107836509160ff40bd8079031a22640b082c7065a22a42f983f5024a001c15d82f082f70f0c302857082c3033403a83650afa06341f382c706360eb401e41398566))))) (q (q (q (ReplayFast.packedGroup 6 0x80c23a803f001e001c024851f081a103c3d1805106e207c430f400f802e003c00d831d05f60be43d142e1808200e404480d904320714198858910fe09cc011814b02a6046c101846f09e221bc0078739058e0dc4003804911e2187c17783fb0315010610c8041038a1b0a020c0390ade0b241b6802701b20b940cf81c30cde0a6427b88390236050c28680410d761afc35388330886132430082e107261fda020c0390082110c2be86af082e0a943a04041847e20cc02042e586da15bc013803901120a3410c82a30a42052c12f827504d211c408d83d7042a08fc3dc88c505c908fe3598833047d085635d82150d7d08fe22b860c842b1bec35b4041878a010435784570c1108362988038829309843cc83d706d61acc35886970d5e1a9c2a1834d0b51036610c882f01b2052c29681fd0545045636a86d90d4617a435e40d983ba076c0e985110a3600e4106814301b21b6c20b89390bae06dc0e285eb022a19ec31d86ab047e162c2c283010d9504564d286350b161614293864081b314441068143036e07140e9851b00721c6400b841701b214ac08a40d98dae196406c86cc822b074c2eb81c503b6072c14681150cfe1cf41c686c8822b179c4c980398432048425b80390296007401187190b7100e625b82190072008c0a4814d0b7100e601c8083809e1ba201cc357007213ac21c80b501d212dc1ad81210a7a08641bd833d0842097c13a838101e60fdc08a84c709ae11fc242808306820852166c6510d960dfc33d4215859a13ac21c80b5096e0d6c10a835106a60e0c32c868306fe1b621a0c53d06aa0d042b54083842a1ab41a882cd01060df41c1c5730fc2152c4b74381824208641bd853d041601b41c240838d9a020c33d437d8d4a1acc2278642835b210436c81ad0d62195c340854b0646073c284437b83ba077c1c2437384320a8a1abc4b7043221fc302807d05450d4e32886cb0cf618ec42f840a86a312dc1ad85ea868f0e6c304433987ee047421943318442071415143138b1e17aa183c3c50a520d4217bc1090d710b9e23284610c490b96338858f0cfd0aee257856a835704dc31e81aa842b085409086c0856307644f542ab84b2216a150c0030b3509ee238875e84f314fc43f88891359099e239831505cd098e27d807505ea1d3a05ac4bd00da02d2113c21d0e8a119a108c3c30e4a0f220f8c53f06e60cb403a835e82670f1432940ed81da04ca0f5c10d0b6507361f785b30f261062006c3ef020e1194398800c83930dbc03a853305860d5c09382e4831f01d410b80d7012a18b4012887f04c1062643589ec82df0ca41cf86e082170ad444385b50215059e0e9853d0a3d05562d882aa82170ea41cf82f0817720cc3b84057808a178202ac393104900fe02a85d7007e03a42a980570bb502de00588fe800b036c095400180020014089409788b21862049c87f1385015e0e781ea80ab015401f81070ba5015602a8439094600fa02ac03f01fa22dc2898413009e02ca01fc03f0bae015c40d854d0a9e154c28980550b1e1e2425d83070832105415282b10b22024c04b823f0ba9025e21c86730c5e19fc04b830d0992252c0b784e2812f10e423281710c29024e21c85410a16145c2898187030a06dc41081bd05420a7414c818f02aa1f9423b80b7086e0734162807300520d4c05d80970126089c33984450cfd024e32f84450cd501562a8854f05e2144c25d8419054a01542a981e90a0e073c19c8674811b142c28b869a80af00fc2a8854f0aa6144c02b808d05e2185c324867109760c1c0e7841905fa1f7c31881e90a9e154c4fe8187030a000c450818902ce0014189408d80ae015401f881b0aa2153c2a98513011a12bc20a85e1008a0f4c13c810b09e61f9a046c06b0c9a19d430d88f50d5d015e04680930a261dac40d85510a9e154c2a0850b05e21a4425d84190fea112415d868500ae16a412f85e90fd20cc434440938a261dac40d85510a9e154c2a0808d05e212ec224821900ad0236289876b00aa00fc40d85510a9e154c03582f10cea1abc25d88d1089101ae022808704f6195202bc0930ce100fe02b821d1036015c28987890976105420c82fd011a00fc17b830700aa15342a9854100d6185c338876b08920844049c69104ce1972046c7890976144c01f80551036154c28b86750c361dac40884490d5e2344343403f809e206c02a87890976144c20c841505ee0bf4183854d0aa6150402b821d007e01ac338821303ee1972035c523008a084c049805b011a01ac4578575030e0f0c279859b07cd00fe3c485130976106417e881b00aa105400b800700ae154c10e8131060e154428b86750d0e098c2dd8635030e067c279803f052208ec2ff40578a2e07c202ac5510a9e144c3e28937070200540e4805506fa184202ac0150e72153c2a887c5002a072402a837d0b1e1954074805709ea117431541c981fa1ca202ac5dd01d2154c0e481ef04f227f402a87c88393153c2a887c5002a206c2a9864711c218ac27a873880af153c2a887c506f6153c2a887c50aa6144c45b841901d200540e48673068e001c02b80550c9607b42fe43478aa622dc0e486730a26153c2a887c5083203f427a864b0c66073c11f81e88393153c2a887c50a26106400a83810666153428a846308da0d1c1c180fd03910e0e2a885150a9e) (ReplayFast.packedGroup 6 0x47c090806d0e9e00f40a4808581720b1c0c6406d8046035404a403b8bc60d9401c853f00ea08644c68a0b01aa07f43a740398bc614fc03a821904c2147401c83650e320d644c683cb01aa1e0201cc5e300ea181410780390bc601d41198219040a047c130851b0c0e00d401384fb032a1c6417b808e807300d42f180750c0a181c1198219040a09840e5853f05c600743ae82c703fe0f0c01c80070c9a016421a85fe8073286439381e90be900d600785dc803b04a400e853f00ea003c10c8649001600d433881db0b8a0e844d585cf04fa097c34a8121007a08cc01182f50d0e098c04a82c70d0a0d940a3869109da26d441683370d1a1a4c1c3803f057500d610c853f00ea1d740078223106627f200ec2190a7e01d43ae801d047608e405d813100b609da00ec075043204c400e803503a600ec031802b0bde0e841534035843214fc03a875d006a191c4198a08806b086429f80750eba17141d089ab04fa00f4011823300da00d4126803880db028c12582650cb2193401580870eda195201cc53f043201d42e2827d135600f401183a10eba003c01a800b05ea02541b287cb0542182a01ac8330be9007610c853f00ea1d740b4824f020a20cc132401b843217bc3628176802300744d1400f8432004409e800f028a021444a4011801e0864048801100ea14fc404875d07090046007801101ba01b41c28091043202343a58151015211cc00780f501ee03cc01a8089002203740368439066600e4074807d110a0a8c228825f04ea080400d8299123a1aea054c00f01ee00d40488219011a1d2c0a884390072149407488610d6e1ffc34c408981220864046874b02a2003c01c808901ee083410c8091011a1d2c007801101ba01b401a8333011203d4442845101ee03cc0a880e9007211cc2c880a9059a193c10186ba815300d41918091043202343a5815108e6003c06e806d066603d4442845101ee03cc21c80390a4a03a42c8858b059a0fac00d81ad0caa107c33f4089801e004400a87eb01b900460488219011a1d2c0a88439006a00e4044801103be01b41028799009a097c13480a901b60dbc2c881150286036206dc0a901220864044801100da0814134825f009a077c3cc804f006a0ccc01c82af01b21ee411f40a9812200d419980a88113024401a8333011202a62f283710b25022600780f501ee03cc0448091043202343a58151007211d41b782a304be09d4134820101b2006c46287b90cfd006e3da8658802302240488219011a1d2c0a88035066600e400780071126042400882db06e20c6c23a40118022006a048c11b006a024409d883304d2097c01c813f0152163c06d40a98072097c134813f028e037c05486d4828f14940a540a98152150c42b85a9068d037e134813f0b26037c054891881bf003c07480de827f09d42f7413b801e005408d88330dca09a413a825f00721964323854b0b5219542c9858f080e245432b40df8c1607b434040db8a4a036c0a5867e81b7152c2d485ea8123003c08f80c7043204ec1514035806a1784048800f002a1ce2048c00f0432036c3328786811b09cc32d40358072003c10c8439028e037c2b7847308e20b2400a809106da014401a82df061604fc046819d000e0174031800f01d200e407981a104be09a40da8201055e125c14c8642855f003c07486550cfe07b430442998a4a13241c142018d9a1b24461867a836b1e6c36684df0d9106860698372833b21fc18f800705f220dc3f4413f807215bc164836d05be0864028831710fe0f9441b834a81bb08640da408d843209d429c834a806b0864028836d08e211cc2b7800f027e051c15280b30e320b6415780dd01e6080401a8275034100d62b78039001e03a401a80d3018e023443f819d098e08bc3ac86cd0d6e19ec13cc54b124d00d610c805d006a16544494203934a18da100c03901ae259c1a2805d07ce00d42c583d50b2a0bbc43f803d09aa0672048c00f01be15bc2398471002a04fc35386af0d56024400780e9007208643cd8997092e1ac431a855901e619d4003858500da1acc4d782048123086401c800f01be11cc238801501ae052403686e9000e03cc35786ab0122193206fc00f027e08041018015001e04fc01c8219000e037c07b842108ea1a9c2c486b30266164a101c0390432077c0368809040a1e64353825f04d21acc33a81330a96164c2d486ae840301441008203000e00e400780f708ea08562c485ee8407080401c82c712a2178c0288203000e003c01c80f7041b164c23a4203826600e2100c015001d07c609985e2836b1d54347413d801e086409e802310fe08120a5c44303690526013836f01290506292890c801f003c0a4811f018e08640a5809500460504449414b8292047c063821900e208043a582a282930864337814b004621fc29682a280830f0c478400f811200e410c800f06ca162c2c9836f06d6164402082a304be21fc13480230296054c08d8439022a036441981430d2e1abc2f486b28287262430684dd0c11036635d86bf118619da020c00f0b220dac1b785930b160d9406c803904321d2c0e1866f053201c441c81430292143402083111375010601c820d0429003e06c82190082003c0e1866f04f2046c49c8370801f0b8401c8041058e022406c8219054621fc139827500460f5c0a581530236)) (q (ReplayFast.packedGroup 6 0x722006c21f0019039607d8122813f078404f40db87de0442011c107004503261b7818e81430fc4254408d842e0232037c53b00dd01ae2c685ea80cf006c3118349058901761d98224806f082412585d104920794033802f019200dc073828f00ba0bb40728a1880bb092c2e8806701920924017820903ca00dc1478553045100de064802f006e01ac37180ad009a01740508161023e00ac05b4067846e019c2ed406b8a9e074438b85e102c2163403580b78b0617ba033c20904961744124828d016e019c13b81d1050619f42f780db0055019e12585d10412154c1248067013a08a2033c24b0ba202dc104824901ce0a3422382830bde036c033802a85830bb4160433988c20fc4266842e85bf19a42e94039807217b20b0c0390bda175c0b082a7800617aa0b0c5e10bae0a5c0058160852f1b4c2eb416188520116430801a807300e400585d6807305842f080450bde0e44080856712a605cc43285010a8a0bcc0fc85d70bb623fc43081e704fe006c01c8429052d05760ae82a681e3113412480f085670f242f742ad8722219424782df055a0aca153c15b04690a6614c82a680f3062c1a18078865f095c3d8431f8d7a0c1c336431d83b612e218dc543124d0afe15f8720862f14f4161806f0be20cb425285ac86230f640ff430b84b2175a093c127085d03ce15b80f285930cac16443058fba19d2180c5870bdd06ce11081b3054502de0ea85d703b6072c05b422984520bc217dc65d0cc2021c335415582aa1012085c2b50152042a02dc05b1002174217cc57b000d0bde19982f580561772172c4f90bd9033606685d085c70e5c170c05d0ba10b7e24c89c4854300fc08f40858a7602120abc255011501b6311846507de13043e1806c81b70a8406d41238246055c38942dd888a1642068c0d10ba10b6e2ed80ef03d90b6614682210e661842166c2470ec101a610d8068859305a400341d783ae274a13ac11b0b8506de13a871a820706dc081429d889a140a042c08500de001a014c29d00510abe06b81ea8553097c48082a2854f09642e8429984ae032c126414983d6076c35a410b81f60522062c369062a11b415a80c50152042c2da82f1059212c42db41518036198a082c10502a106060c8800503010a262ec827d8bba003c2e940398bb200e42e9427b821a234c20c427980be1c7a0a2c1450ba9052e0a585d48207040c2ea40118022175200ec01d0ba9036e06d85d4844b08942ea406980d217520b4ca250ba9027e04f85d4800305a400042778906175213ac5f30ba909962ac85d484c70fd42ea424d8b3e175211fc4b50ba9038607085d484730efc2ea423393a217520cbc1970ba905960b48164835306a42ea402180421752114c2890ba905fe0bf85d484470b742ea40cf819e1752072c0e50ba9084627a85d481cf039c2ea420f86ee1752106c2290ba908161bc85d48337066c2ea40ff81fe1752101c7c90ba9080645185d483ff229c2ea41fd904217520f5c8a50ba905d60ba85d4805f00bc2ea415782ae17520d7c1af0ba9074e0b484c482f305e42ea41d1895a17520dfc4ab0ba900c601885d482b7056c2ea41b7836e1752089c169022506f637985d4830b06142ea418183021752019c0330ba906ee25f85d4830f061c2ea410f821e17520dac1bb0ba906b60de85d483430944182419d84d21072071c0e30ba9065e1fc84ca832b15e42ea416f86c605ba0acc1590ba905be193870e806b006c30d861d0c3201d41b08061006a1c643cc41438992050a0b6c1d10781030e06185d482a7227c2eb414b8296089c326414b856a02a423d414988fa17520a2c21d0185050e2258708827b253c0ef851e821b04342ea41118222118c3f1413b8552218c212412f86d21b8208fc8d70ba901b6193832b129e0b143a4806c823712cc2ea4115875615aa081c47102061482084c1eb0ba903ee07d85d4820b1e1c09740f78936138207ac65108a6192a079ca230ba9037e0df85d481bb0e2419a40db807e0ec446b409583a61464287832706560ca438e841508321f1415a82bd000e0b1423b8125012a1c4a06cc6ef02da1d6a06ac4c904f102ee32283070c9d02e638185d281530da40b74023843e009c0114095890e10da048c3f303c2147a047c03f0d3d022650784fa810b11ac19c406d87e609ea01dc3a50f7900d603a836312a214fc19382c700c20d6438c82610842098c0cb80b9141d008e2388152803b06ec361401b8bc601d429f802306ce006c1638121125208643ae8809000e17dc234801d006a00ec1b18421039607a432a864b0c9a01642fa80bf0726202a00dc5e300460d8c0368039009e01d429f808906be0f0c12f8035003a0214047801b0f5e07a2047c64d008a1962042c06d0bc6013c026802306c600d42b6801b0bc2023c2fa406d8bc601d429f82190eba001c2f1807500460d8c01d8035003a086402c806d017e17fc02f808480db00d42f1806d0071023e01d8393006a178c00e802306c6011403a853f01120d7c10885ee8113178c0118363065e14fc10c80750eba001c02f8059007600e412f8035003a0a4c05f85ff010b17d402285ef10760e842fc40238072008c2f180bd006a01b600e89f4804700e42f18075043202544c6802700461c64210811f0242021401e403b8072178c29f807504320d9401d87190842) (q (ReplayFast.packedGroup 6 0x54c00580850a8603fc2f384970f9a096c14e87aa82a7054c04284e504b6179c0058085133a03fa0a9c1930bce03fc26d8277010a054c3e886108327002c042854301fe179c170825b0f99054e04280ff09b609dc2f381930bce03fc0058523010a150c3e682570c96054c00b82d283271f44326417f810a03fc26d82770466179a0aac2f50015054e2f3800b0df603fa042c08501fe068c31c40858ba604a4042414f8b2219b2042c0850bae179c07f81a3107d02160a9800b01e20a2200bc489002e02120a0c5cd02ee10cc0cc828281ff05042f380ff0016139412d876281ff17ac14085eb029e055407f41679012001a0aac2d70015053e0a087ab001603fc2a185e7093e1e5207ac2f7001500662f3843d01ea02140aa8019091105062eb81410016179c12b8762828317ac07fc14f01df002c07885dc80bb14a438385da8017002c0a080ef0bce03fc1168167072e017c10a85eb092a01740bf80630cea071c11482050dc905fe123826a82cf1394077c0ff0282002c11685e702ce05fc2eb80ef03260e5c155419381de11541bf8193092a06c20c9c2150cfe08a40f0417f8bae002c10b86d282cf059c07f85e7045a002c2eb839704b209ac0b2416781fe050400585e702ce08542f5817f05d6032c170861b0cea08a40ff417f85c219320b3c5e701fe002c11682150a4e17aa0b2c2150bd50556235852080ab03bc02a40ff81fe17b20a7c58f0bd9050607f81550bd605040a7822c82ab0854005414f882217b20a0c00b0282179c07f822d042a17ac24b85ed00ba1eaa01ec0cb0326191c0e3822903660a8c0e1803d00b21de20a0c5d701fe0b942f341058c36003c33040ff91be002a032c3d102ca019202ec391105500e612b8172801717740aa800b045a00e411681550016179c46d805d02ce17b202ec49f0bd9014e3d381048073093c40f400b8072236c2ee803900a608b42f381b702aa002c010c21f04f203fa005c5d7006e02fc1498161001620ec40d825f089a176c10286ed02de054436981db02820cf2005c161103601742eb800b017e113401b829304be0a540cf81d10ad60e1c40580210bb61edc07486d30bbe22e40a7402185de05fc1008020836f17741168053113e06dc11ec0630bad06de094816082ab0b842ee822d09ca058201cc5ed0bba014c11685e7047a00e40aa843d05c209bc42285d7036e176a137c253072e059c3d6840103cd055601c826f02aa12742488131059e055427285d7006e002c0f780e907fe1b4c2ef8423029d0556199815502ce09820aac0370ad215941ca838b09fa15140aa426f826209bc248849d059e139415e42cf84a620544a985aa857b09bc2eb8037059e100c0f7426f85c2059e1cb81668073178401c826f0922127415384e5072202fc129830f07c10a9e1c887fc84df178401c84e504a605ca11ec5dd045a179c11e8261072e0a9a130c4e50bad08f624a8037047a1592115c78701650686405861880a7177402981c90855022610980c280a7174c044806300a502262ee85e70bae00dc2d1407b80ea263438c826100f609bc0444107805e2242080c7ad11fd014e2f3822d057a177417685d30bda17841c881a1020e0ef40808053017e094c1f0822b061f254c18741018202176a029c1c700a50bb621485dc857b08b4159c0390bb909de1af85e684671f442eb412b80e2023409581dd138508b613f80b7045a175c2f685dd006e179c11987cd047b14040f4422d80c602dc2f3822d0bba17b411e83490036178418082770bd508f62f083010bd608f42f6827784ee092a11ec23d00350a9e129826a8497139414b407b849601ea029c09d00a509de129839b04d712542b4420984120812119c3010bd508b6180842b0bb9081e0e3809c83c70824103418d856606320f0c0cb054607f404c822d02b60d420bbc48108fe173204ec1e1013903de22184c901ed00f633c80990079026e0e382770135052e32681c10152052c07d820f02d21ce20acc33f057a1c64509413d87e203ec0b4813d0405026e0ac822e806300bc018826b040a001c0f1809b0cf103c62f6835b0bae03c4153828d09b60bb2078c037005616341d5836b0bd6179c078836102ee154c1194361927200aa119c43b0466081424583290076097c15283610dde07a433385010b521a2a1b0c44d03d21414202435f889a17aa1adc06300550d5e1a289a686ab122c2d0435384a6015a140c58d0bd908d624587b08463096c3d8416784a615a209dc3ef02cd048e09d812305e102760ad809f013a08d2032c1c704120a02021c51f008608c2029c06500a6001a1a8c059069b01340034347868e0bc2051c0a3077502b605685d0868f0ebc2e8434387461742017c02f0ba100c601885d080b301642e8406580ca1742065c0cb0ba10d061da85d0809b01342e8405380a61742019c0330ba10c961db85d0813b02742e840a5814a174204cc0990ba1026e04d85d085db15b42cd428f8ada0f5a143c56d0b310a162b68596850715b426b42818afe17ba13fc58b0bdd09de14085ee84df0a142f7424b850e17ba124c3cd0bdd08de26985ee845309bc2f74225899e17ba104c27f0bdd07262c085ee831f14d42f7413b8aae17ba091c5550bdd047e29b85ee822314e42f7407983be01e201ac2170069041e1cc813a81bb0c9406e40e788c6) (ReplayFast.packedGroup 6 0x176a03ec217057609dc0bc82a300fa17ea04cc25708be126c04c401d802a044a000c055003a17b411e80eb03ca03c4172836b01d614f4141826d018a04ec162842d09ce0002078c23d05b603ac0f280f1026a03d409dc26d05060b04075853d00ea0c9c1ac80610e32062c0c482f102260494164413581d607941b180f5865e0b14245800081e30aec171835481d70a9c033401d80aa03ac09a80f10bd6007407a40f186d614f4078827500ea0c9c07d835907c605ba09ac0eb050d03d603382ec81d717b402a823d01d6086416882570a860794291805b001e14f415d82c501ea117c00086bb0f620f1424984a112a60d72000c2670002098207ac2830c3a0c6c2638577056a10b2075c0eb091608f40ac82e081d7015402d80f105760b141418169029208f438c805105d203d204ac0eb026901b601f806d02760cac04a822d0525065e01f82eb0336077409280fb032e21f434542eb85060af40b4853d129e001c0ef808e80f314f414182bb030601e416242198aee240a07ac53d0506001c072812501e901e603c821885d3070c074837e85af0c3422c82d685cf0b9c13d42d785120a0c16b42e7857a00fc1a2856a829b05342f542e58bd6117c2e942db84ae219c3d84097812e17aa16bc8bd03510b46245832e812f271c04b4235846a05520acc2590f61002e0ac800a859f233c005414b8296002a09dc13b001504f609e800a85830b0400540c5818a002a079c0f300150b2619c800a855b0c5c005401180220ab2033c067001509d613a800a80db01b4005410b8216002a0ebc1d7001509ee13d800a81cb0394005410f821e002a081c103001507060e0800a8407080c00540e181c2002a15ec8d300150436086800a82d305a400540cf819e002a07dc0fb001504be097800a85430a8400540db81b6002a048c0910015008e011800a811f023c00542bb8d42002a04ac095001500fe01f800a856f0aec00542b585ce002a073c0e7001507360e6800a8313062400541098212002a05ac0b500150036006800a8143028400542a78b5e002a122c24500150a76368800a85271a74005428988ca002a142c44900150a0e1f7800a8503172c00540a7814e002a13ec5b3001508fe11f800a84f3118c00542778b3a002a137c5c7001509b6230800a84d71c4c005416382c6002a133c5c3001509862d6800a841f083c005423991f6002a09cc139001508ce1ef800a8447088c00542318632002a116c71d001508ae385800a82d705ac00542118422002a113c8ed001508663e2800a841b09b4005420b91f2002a104c4a500150806106800a8337066c00541f192fa002a0f0c74500150026004800a83a30c0c00541c39292002a0dfc5bf001506ee2e0800a836f158400541b580220ba20d9c72f00150306060800a8363204400541ab837e002a0d4c417001503f607e800a833f11b40054199856e002a0cac1bb0015064e25d800a8307104c005417f882a002a0aac4190015054e20d800a8237046c005414d88de002a094c4af001503fe15a800a81eb065c141843681e3002c11c811b058a01442d640a98016076c0e380dd041202a428f40dd86520c72064c227001502b63ec86a28153083c16440998aca152430a4085893608c200ec00b0152083c350401988b20c3445e401187fa002e00880190016007431080f0802300442f085dd00aa021411e8099003207c400540998016148c00e80110bce0d244a88441058e0b6c1658034810b015411e81f30bce0074042814905b60a2202dc21700ea01442bd896880ab1b4c11e403385a2177a015c00f0c390076045801186660554008801d062617b200ec0f5003a02140a285d6803b002c00e8333005600cc13e86d28067179c02a8018803b098412581f300160ccc01582890bce11340c1401180320e442f3800b002211542d0849d0922150c2b384a7066600ac09a81ab0806169c06e85bc8023002c2a183330032179c2538010803300642f0800b003200ac2ee89030bce007403f84950066016c130406981920b4a019c45511d100c601881fd013202b2018c0330061007600e806900b6034403f80ff0ba5048601982f081ff02140ca85d680d3139402dc0190bc20074042814500b6175c2f3801d01ae021416d882903d6176202dc069003a016c48140ef921e176a034c01d00d2007436980ed801e1644313405b801613442f3401d80160bd400cc0190bce115403181830bad00662e98019003a016c00584db0abe0a1202dc0ef0033016c00c403192f600c203fc5910bd901a62c8865680b7003c369401d8ba6007402d80630016175c29785d8803b0dac04285eb036a08640348473004e0074028822b04cd01a610c80850bd606d403484690a7a18a4090814d00fe082a034c01b0bce10fc2ef405b9206177200cc08500d2175a008c5d302aa016c2f585e701da004415380ed010a037c1c8800b0a86192c02f804f09ca001c3ca85670916091c07186728023003c110808501be002c29185e7035211cc013864500221e1c18380070c9e01bc00c88b881db002c14c891880b717842f5800b005603b402d86270b1e185a02dc5eb0252179c07f858f00b6195a094c0850bd603fc2c786a30352195a07fc1290c9103b62e9889f001600ac2f580ed001e163c33640ed80061a4a042c0ff09b6179c13b80ed02fe)))) (q (q (ReplayFast.packedGroup 6 0x2e00085e10cae192403c815f014e0304066826d04c600c402c801900160d3200cc36f01ce0c5432783e706460f0c49240138012004c00c85ed017e195c000864d0736085432a890f0c8e0f1c0a44019802600240078019003a189c145814908f21a0200ec04b00330004326865707360b54000864d0292027a009c01304fe00240078013042a000400e80190bda00e612b8073072221a200ec013042a0004326865701b60066004813f0196085c29e82a3035e0152009c0090bae004c2f68219000201bc2f040138bda175c00c80130012003c00e839110e5007612b800903e60004082870301c2073c22086748027032c004800102920a3c12680130cea281407486ce8033002400e85ed04fe085403480390bd60064037c0cb00b201ba01cc00f000201cc01c4069842e032c03d83e904f2031410a813f0002193403b80db00d101ee1b3807a81b70e4432a849b105501de06582170a7a0a8c02ac1ad0b7201dc0ee8059000d00762f680cb0012036c00e80590b2601542f5857700df085c146853d02ea06bc0d685b900ee261a00ec0db0196002400e828f0722003c0008299049a2164218401d8012085c007800105060384156807500de007403980f305f1038600081b90d4d036e291800900021934034800901b6037626d828e81b7000432685eb055a247432740c58a7a0a0c11b8126813f243c323404b89b20152020c2790506193c02585cd0612131c00380410ae101960cc810f02a50026004809f016e002404f858d00021644032409f8bda000400480c5060217ac2f0824b07360f1c14b80c5049600042f0818f050603bc0e381d500be013c003815d013d03162f682970002150c12580c50bc20e6c06d825b0acd036e00085e107360d4c086890f0b4219c424581cd030a056c23340c580020a5c125814504b6246c2f040c184a2015a05fc7bf00a9004e000826d01be046c00940af8f7e1782056c45f0bd501ce30d845f0d5d00a61b280730051002e0008283001500c61a18346805b00b40188174814f0ee402b40a38bba01b601b805680b7126c19785d6802f0dd4051400d807e15ac000828305020bf409c400b81f608aa004c00d052e0024005824b031e005c02d85dd017e093c0bd8294802f00042f083930506074404185eb02c60a94446806d0cba198c05f80171016197a036c08302c60a94000828303a217ac2f08393007e0b5c19a832103ae023c05781d9000e036c342825d0ce5016e141827b01c201b4150400d8496003400080090bc2029c02d86270c7e1a4a053c00d0012177414b823f0855003614b82890106000410f800d009e047400380db014d026600080b08013002c46f800880b70e4c141825b02e62194245849b054a17ac13681828013002414b800b0bb2016c02a80c102ca02640568626818301542f6810d050607c202dc529042a17ac02a805b0132030407e826f07d9030613c828302fe06a415282ff03a61d040bb86bc813314a41c8849b03f6158a02dc2790506043408481a909160a942f6839110c61e52004c009052d00e60008059009a209c00382070ce9006624d80388017000402d803f0132178414b801901820bec0df8129054a15ac0058387111a198a060c523000202642f0830700b60a5c00c803f00ca06fc15b800b054a0e1c15f868880cb17842f580870bb9002e01f8001050606fc094826d056e0bf40058138803300042f0828305120744041806503520bec2f58307010e1a2400e80190d0902c60b085dc81430784003409980b60a5c29180550c06163c2f580090132007404b8032813300fc141853b056200242c785eb0016025c2ef82dd054a08b40aa40098512086c0d8817d03b20024003407d807e15ac141815500db0bf41ab405b8002016c2f0807900fa19b418f869302be09b4036823108cd01f600085e1123201f412885dc80fb01e400085e1047e057c2ee407980020aca036c53b050608240fb832d0d0215740ea851e80cb020c142405b81920a5a02ac0010bc100ee12b8918803b0a0c13c8140802703040098186801714ec1418279058602c413e4001800200fc02a80a1003a002c03c401d800202840d9806c80170154032800b003a01f446f8000801700ec0008055014214f401f8099070e0d0400581bf00b617ac06286490b92192a062c00100aa00fc050853d0132002c0df805b0bd60d041c3803b01d617740d380bf0341016e02a8001007e028429e809900160ecc032833300b6072c178816b01d2175c0ab81e680b7015402d82170002028429e80990682023c0d9805100c20c84113800701d204944d985d7110207b433b40998002015404c80a18a7a00fc194868b011e077c4b44099807e15ac0dd819305e101e60d981148077000407f836d04f20a74050803b05e10196000819700021b4c14182e70bad0006000805500ca01e411e80eb0bba0794215801d81d6063c141822504da16942168099058a007413b409986c604ea03cc0650002015403c807d8bd603ac1764079831e0a0c112826d0582046c13a85a5085a048c0b4813d00f2001a032c00104fe17b4000805500fa019411e821501d602642f54065827e016c10b818f0506076c06e81c703c61e140388065045d01f62f68055000208f409f807d042a05240758097018a090c12c861501961022062c1490dea) (ReplayFast.packedGroup 6 0xe0b080030c91004608d819f00c9003e002800b016100362f0800b80c6000429280090016112c2eb803709fd002e00080090bae00dc005800d0b1a003c2f5400d8002002400682e1022e175c007c44303d214944aa400d8bae174c2f6814d05c2002408b805100c20b3c0f485010aca07bc24580e902fd002e031800d0016174c0068001054e0042006c5eb001a000c2eb400d8bda018c00682e0801704c421480098bba00160648005002609fa002c01300fe000400580131206007c0008903000a267c12f800101ae112c20486d2800b240c2a18131000a192c00482af0c8e003c12380010bd200a2007c00102620024002864b0b52097c2f4878d002d002e009800b002a003c48140158026002c481805b01ae16444818015003203b43138311029d006600084c9000a00941a78618802b000430880190cad003e2c88001000a17a4351400b8026175c00a84db01ae002c30e815106220b6c2c886bc8017009c2bb800109921644313800f001619b2013c5910bda009c12c80298002150c246838f091e0e7426140278002164406b80270c4e07fc12f8146804f0b8406b8005051a009430d8175035a00a40fe4025800200660ff825f133d00562f585930027005400940178002032c10b80268027059400080130626037400b80250032175a012c001002e175c14b80250daa083409986bd08821a04015824112d500ae000844101be085c00780cb054621fc1388273005e06f40c082230402059a012c391051e0a6442b4019807617b200bc0170002004c18940178bc20a5c0008005058e254400b82e103ea04cc35e4017800204cc32740158002004e0028011888600ca002c0050b22032400288df00220a5c00781f30026175c00c80150096005c30d844108ae00aa00ac00504ca009400a847908ae19da012c005057a009403a853f053e146c079871880330004009852501960094274401580021a9c06a867480270014165833301fe0db42eb8013002a012c000800f0a4a00d406a8614802b000410b800f007e04640ce8547106e064404680468027001407f82111271004618980048017000422180d88013005400040058bda002c004821d000a004404280c28013002c00480d7000a00440098085020600640f585e10f7e027a00cc001015e005630881430c89004e0e080ff066600440048005010a052c0858259046a215c0878387129e04ba008c0091205002e13f80098bda0324009800505960024005801104b2096c123864f0c8e076c0f580bd018e1c141e2809a80230e5c42b801112d61782008c64d00220592005c1c10016096412d82470c8e07ac0ed80c701ca24e2005c0ff072e215c08888430ad21524245815501d20aac00580a90c8d002600080050026183c01683970202096412d80bb0012071c11482051271004e2f6800500320324002802d042e009429f807501a61d3c28d8719002a004c2f0402d8616000429283970f5a07e4322896b0cc1006603180610032085c012853f00ea1c6414d4019864e03fc1cb8019023e02ac49c8009038e024200cc3970a86215c2b1893904b6122c07d8238801b175c12c839710a5001606485ed001a006413f80050b2602b40008655003f068c07b401980020034002844b01a20a3417085e10bae0f3c0ba400584fe00142c980d1000217ac264849b08860b6c4cf82d90551001600085930bd60344146810305c2184430d8175005a06bc0d681fd0c2a09fc121854907ba1ec4309848b10fe02340388191000a061424680a50d8d0036064808b003217b41998391001a007c007861104ae10c410a8038804b085c29f807509f60d9c012862d012500361c8800d003f21642eb400d8722174c110800d0bd6126c2b485a104ae00f2006c0cb001a174a00cc01f003217b200fc0010206032c10b801f051e044409f8027854606bc09581fc803f085c06580df0546041c43f401980321b4c00440198002032c04581030722007c00c828d005a176432a8143040e0d4200fc24d0bad00661468611005a21c2006c001033e08840138331038a014a005c48b0936091432a40098c8a05b43234001801200c40068001001600642f0864902c201ac04380b6803302642ee806d016d003600480190016007c021800d0bae095402081cf017101061458614802f0954020400d802e010c29e8283057a0a841c3800d00920cdc19d8321054a023c0aa81df01d207b40e14049857a000433a81cf0482079c074807c801b0a841c388df057a00342c8858f042e14f432a864b061a03e4327807500fa0f6c2bd810f0786001c47884270571005e2c885d7002e095402181f3000201064b583050209007e005858f0012006400f80410bae025c04a85d280830024005801f054201241928203057a000414189a702a9007e2c78055003e17ac02580190ba5007e2c880010bc2010c06582170c8e237c2a58523123a193c020801f09f5010e01f853d00020a0c0ed844104d2010a02ac279057a0a0413e80fb009a02ca00bc29d0a7a000414182bd0b220a8407980170e32023a024c53d03be0124047404b88b605c2005c009001600c602f8213009e0282009c39b105606dc1d6400b80160024000801301620c042f585dd003210a2005c0130002002c051801d8cae0d4c324400b8012004c00080a30015006603380270169)) (q (ReplayFast.packedGroup 4 0x6540d5801d0bc61684124811f1161002e00185eb00160a8408d810d00be013c16780248017004c2f5811b004200b4001800d00320004340823b00160c0200cc5eb023600b4001810d0036119c00c82a504710036009802d002a094c2b480290a8a003400f82f30369004e2f5811b0042000c00080050066003c0e4808903ee004a019c003004217ac08d8001000a00b4018c0150599000608681d50f9e119c10980e302b6000413540218042000a017c05f02220d2a016c4e50005001e0b6801280070024001800708510036491800c8017002c02b402b810e0032014c3a70019009e005822a800304b400040258016082a00fc86500190076409800c80370e4c00640198676003200bc443000100561cd800c800b00143384013800a1972008c44b0001003e0028692800f0034000852510c2175c00d86d28007002c0028007000617aa003c00b0012058400385eb06020014005806d003a0132003c00b000a17ac0018009052e005c005800902c217ac003806d0601001e00585eb052e00240b0800f000e004400980148007000c2c64017802e0b7c2eb4017800200342928044801f003c2f5811b0602001400580fb00da029c00e815b013a15742ad8121030900560068001058e005429282d2802b0d940c64013800a002c036801d00b1) (q (ReplayFast.packedGroup 2 0xac00185d3009e087c01780030ba6087c119805d0bb100160048001000a004448540058ba617ac001804f0106053402f82cf004e05fc27780228003008400584290002000c044800700090006001800d057a0084000400d801600842148021005a000c086800f002a00c400287cf019e0004040848b041e) (ReplayFast.packedGroup 0 0x1000a00240d28017026e00040028009034a00b4127829104be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482595 : (runProg 6 (evenMask 217) (s2482595,get4 s2482595 0) p2482595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h28 h44 h58 h64 h74 h94 h122 h124 h128 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u10 := (R u74 Z440 74)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u12 := (R (R (R (R (R (R Z570 u4 4) u10 10) u11 11) u28 28) u44 44) u140 140)
  have u76 := (R (R u3 Z3895 3) u12 12)
  have good : Claims4 f s2482595 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1384,Z2554,Z3972⟩,⟨(R u76 (R u74 Z575 74) 76),Z1594,(R u101 Z2732 101),Z4063⟩,⟨Z902,(R u101 Z1938 101),(R u57 Z2925 57),Z902⟩,⟨Z1125,(R u101 Z2320 101),(R u128 Z3292 128),Z1125⟩⟩,⟨⟨Z183,(R u76 Z1437 76),(R (R Z2616 u19 19) u179 179),Z3993⟩,⟨(R Z651 u69 69),(R u128 Z1652 128),Z2773,Z4110⟩,⟨Z952,Z2064,Z2999,Z952⟩,⟨Z1193,Z2358,Z3328,Z1193⟩⟩,⟨⟨(R u71 Z369 71),Z1506,Z2651,Z4015⟩,⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R Z1763 u97 97),Z2799,Z4147⟩,⟨Z1002,(R u74 Z2150 74),Z3105,Z1002⟩,⟨Z1224,Z2381,Z3689,Z1224⟩⟩,⟨⟨(R u76 (R u74 Z481 74) 76),Z1554,Z2674,Z4041⟩,⟨(R u65 Z847 65),Z1867,(R (R Z2881 u64 64) u184 184),(R u65 Z847 65)⟩,⟨Z1060,Z2251,Z3178,Z1060⟩,⟨(R u121 Z1279 121),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u3 Z3921 3),(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1390,(R (R Z2565 u58 58) u178 178),Z3976⟩,⟨(R u76 Z579 76),Z1603,Z2748,Z4071⟩,⟨Z906,Z1957,(R (R (R u57 Z2929 57) u58 58) u185 185),Z906⟩,⟨(R u71 Z1158 71),Z2330,(R u128 Z3299 128),(R u71 Z1158 71)⟩⟩,⟨⟨(R Z190 u67 67),Z1487,Z2636,Z3998⟩,⟨Z687,Z1729,Z2784,Z4133⟩,⟨(R Z964 u67 67),(R u121 Z2096 121),(R u60 (R u57 Z3003 57) 60),(R Z964 u67 67)⟩,⟨(R (R Z1205 u8 8) u23 23),Z2366,Z3548,(R (R Z1205 u8 8) u23 23)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z1511,(R u60 Z2655 60),Z4019⟩,⟨(R u76 Z795 76),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2811,Z4154⟩,⟨Z1012,Z2170,(R u57 Z3112 57),Z1012⟩,⟨Z1233,Z2414,Z3820,Z1233⟩⟩,⟨⟨(R u74 Z486 74),Z1580,Z2680,Z4045⟩,⟨Z864,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u128 Z2894 128),Z864⟩,⟨Z1076,Z2260,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1076⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2488,(R u3 Z3929 3),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1422,Z2577,Z3981⟩,⟨(R u76 (R u74 Z587 74) 76),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2758,Z4075⟩,⟨Z910,Z2050,(R u121 Z2938 121),Z910⟩,⟨(R u71 Z1167 71),Z2341,(R u128 Z3306 128),(R u71 Z1167 71)⟩⟩,⟨⟨Z290,(R Z1496 u94 94),Z2643,Z4002⟩,⟨(R u71 Z740 71),Z1750,Z2791,Z4138⟩,⟨Z970,(R Z2112 u97 97),(R u57 Z3013 57),Z970⟩,⟨Z1212,Z2371,Z3632,Z1212⟩⟩,⟨⟨(R u76 (R u74 Z470 74) 76),Z1515,Z2660,Z4028⟩,⟨Z800,(R (R (R (R Z1843 u4 4) u35 35) u44 44) u164 164),Z2843,Z4160⟩,⟨Z1021,(R (R (R (R Z2195 u11 11) u35 35) u44 44) u171 171),(R u121 Z3137 121),Z1021⟩,⟨(R u57 Z1248 57),(R Z2430 u103 103),(R u3 Z3897 3),(R u57 Z1248 57)⟩⟩,⟨⟨(R u76 Z525 76),Z1584,Z2689,Z4050⟩,⟨Z882,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u128 Z2902 128),Z882⟩,⟨Z1094,(R Z2270 u124 124),(R (R Z3232 u64 64) u191 191),Z1094⟩,⟨(R (R Z1336 u94 94) u122 122),(R u121 Z2519 121),Z3960,(R (R Z1336 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u76 Z1428 76),(R Z2592 u122 122),Z3987⟩,⟨Z628,(R u128 Z1641 128),Z2767,Z4106⟩,⟨Z916,Z2056,(R u121 Z2942 121),Z916⟩,⟨(R u71 Z1174 71),Z2346,(R u128 (R Z3313 u124 124) 128),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1502,Z2647,Z4010⟩,⟨(R u71 Z751 71),Z1755,Z2795,Z4142⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z3038 121),(R (R (R Z996 u4 4) u28 28) u148 148)⟩,⟨Z1220,Z2376,Z3665,Z1220⟩⟩,⟨⟨(R u76 (R u74 Z477 74) 76),Z1519,(R u60 Z2664 60),Z4033⟩,⟨Z808,Z1856,(R Z2857 u103 103),Z4167⟩,⟨Z1051,Z2219,(R u121 Z3144 121),Z1051⟩,⟨(R u121 Z1271 121),Z2439,(R u3 Z3905 3),(R u121 Z1271 121)⟩⟩,⟨⟨Z535,Z1589,(R Z2699 u124 124),Z4058⟩,⟨Z895,(R u101 Z1933 101),(R u57 Z2921 57),Z895⟩,⟨Z1115,(R u101 Z2311 101),(R (R Z3236 u64 64) u191 191),Z1115⟩,⟨(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),(R u121 Z2532 121),Z3964,(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1385,Z2560,Z3973⟩,⟨(R u76 (R u74 Z576 74) 76),Z1595,(R u101 Z2736 101),Z4064⟩,⟨Z903,(R u101 Z1939 101),(R u57 Z2926 57),Z903⟩,⟨(R Z1126 u94 94),(R u101 Z2322 101),(R u128 Z3293 128),(R Z1126 u94 94)⟩⟩,⟨⟨(R u76 Z184 76),Z1447,(R (R (R Z2618 u19 19) u35 35) u179 179),Z3994⟩,⟨Z652,(R Z1653 u94 94),Z2776,Z4112⟩,⟨Z954,(R u57 Z2067 57),(R u60 (R u57 Z3000 57) 60),Z954⟩,⟨Z1195,Z2359,Z3472,Z1195⟩⟩,⟨⟨Z386,Z1507,(R u60 Z2652 60),Z4016⟩,⟨(R u76 Z785 76),Z1799,Z2800,Z4149⟩,⟨Z1003,(R u74 Z2158 74),(R u57 Z3106 57),Z1003⟩,⟨Z1225,Z2382,Z3752,Z1225⟩⟩,⟨⟨(R u76 (R u74 Z482 74) 76),Z1557,Z2676,Z4042⟩,⟨(R u65 Z849 65),Z1868,(R (R Z2884 u64 64) u184 184),(R u65 Z849 65)⟩,⟨Z1067,(R u76 Z2253 76),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1067⟩,⟨(R u121 Z1280 121),(R u128 Z2464 128),(R u3 Z3923 3),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1391,(R (R Z2567 u58 58) u178 178),Z3978⟩,⟨(R u76 Z581 76),Z1604,Z2753,Z4072⟩,⟨Z907,Z2011,(R u121 Z2935 121),Z907⟩,⟨(R u71 Z1161 71),Z2332,(R u128 Z3300 128),(R u71 Z1161 71)⟩⟩,⟨⟨Z284,Z1489,Z2639,Z3999⟩,⟨(R u74 Z696 74),(R (R Z1734 u2 2) u33 33),Z2786,Z4134⟩,⟨(R Z966 u67 67),(R u121 Z2100 121),(R u57 Z3010 57),(R Z966 u67 67)⟩,⟨(R (R Z1206 u8 8) u23 23),Z2367,Z3551,(R (R Z1206 u8 8) u23 23)⟩⟩,⟨⟨(R u65 Z431 65),Z1512,(R u60 Z2656 60),Z4022⟩,⟨(R u76 Z796 76),Z1818,(R (R Z2829 u23 23) u39 39),Z4156⟩,⟨Z1017,(R (R (R Z2191 u35 35) u44 44) u171 171),(R u57 Z3118 57),Z1017⟩,⟨Z1235,Z2415,Z3823,Z1235⟩⟩,⟨⟨(R u74 Z491 74),Z1581,Z2683,Z4046⟩,⟨Z875,(R u101 Z1891 101),(R u128 Z2896 128),Z875⟩,⟨Z1077,(R u76 Z2262 76),(R (R Z3209 u94 94) u122 122),Z1077⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u57 Z2490 57),(R u3 Z3931 3),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u76 Z1423 76),(R Z2588 u122 122),Z3982⟩,⟨(R u76 (R u74 Z588 74) 76),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2762,Z4077⟩,⟨Z911,Z2051,(R u121 Z2939 121),Z911⟩,⟨(R u71 Z1169 71),Z2342,(R u128 Z3310 128),(R u71 Z1169 71)⟩⟩,⟨⟨Z293,(R Z1497 u94 94),Z2644,Z4005⟩,⟨(R u71 Z745 71),Z1751,Z2792,Z4139⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),Z2117,(R u57 Z3014 57),(R (R (R Z992 u19 19) u28 28) u148 148)⟩,⟨Z1213,Z2372,Z3635,Z1213⟩⟩,⟨⟨(R u74 Z472 74),Z1516,(R u60 Z2661 60),Z4029⟩,⟨(R u76 Z801 76),Z1848,Z2850,Z4161⟩,⟨Z1022,Z2201,(R u121 Z3138 121),Z1022⟩,⟨(R u121 Z1265 121),(R Z2432 u103 103),(R u3 Z3899 3),(R u121 Z1265 121)⟩⟩,⟨⟨(R u76 Z526 76),Z1585,Z2692,Z4053⟩,⟨Z891,(R u37 Z1911 37),(R u128 Z2903 128),Z891⟩,⟨Z1103,(R u101 Z2304 101),(R (R Z3233 u64 64) u191 191),Z1103⟩,⟨Z1341,(R u121 Z2523 121),Z3961,Z1341⟩⟩⟩,⟨⟨⟨Z179,Z1431,(R Z2593 u122 122),Z3990⟩,⟨Z631,(R u128 Z1642 128),Z2768,Z4107⟩,⟨Z945,Z2057,(R u121 Z2943 121),Z945⟩,⟨(R u71 Z1175 71),Z2348,(R u128 (R Z3315 u124 124) 128),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1503,Z2648,Z4011⟩,⟨Z754,Z1757,Z2796,Z4143⟩,⟨Z997,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z3039 121),Z997⟩,⟨Z1221,Z2377,Z3666,Z1221⟩⟩,⟨⟨(R u76 (R u74 Z478 74) 76),Z1520,(R u60 Z2665 60),Z4034⟩,⟨(R u65 Z840 65),Z1861,Z2859,(R u65 Z840 65)⟩,⟨Z1054,Z2220,(R u121 Z3149 121),Z1054⟩,⟨(R u121 Z1274 121),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u3 Z3907 3),(R u121 Z1274 121)⟩⟩,⟨⟨Z538,Z1590,Z2700,Z4059⟩,⟨Z897,(R u101 Z1934 101),(R u57 Z2922 57),Z897⟩,⟨Z1121,(R u101 Z2313 101),(R u128 Z3240 128),Z1121⟩,⟨(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),(R Z2537 u97 97),Z3965,(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1388,(R (R Z2562 u58 58) u178 178),Z3974⟩,⟨(R u76 Z577 76),Z1597,(R u101 Z2740 101),Z4067⟩,⟨Z904,(R u101 Z1940 101),(R u57 Z2927 57),Z904⟩,⟨(R Z1127 u94 94),Z2325,(R u128 Z3294 128),(R Z1127 u94 94)⟩⟩,⟨⟨(R u76 Z185 76),(R Z1469 u157 157),(R (R (R Z2619 u19 19) u35 35) u179 179),Z3995⟩,⟨(R u74 Z683 74),Z1712,Z2780,Z4113⟩,⟨Z958,(R u57 Z2070 57),(R u60 (R u57 Z3001 57) 60),Z958⟩,⟨Z1197,Z2361,Z3475,Z1197⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1509,Z2653,Z4017⟩,⟨Z787,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2803,Z4151⟩,⟨Z1008,(R u74 Z2161 74),(R u57 Z3110 57),Z1008⟩,⟨Z1226,Z2388,Z3756,Z1226⟩⟩,⟨⟨(R u74 Z483 74),Z1560,Z2677,Z4043⟩,⟨(R u65 Z853 65),Z1869,(R (R Z2885 u64 64) u184 184),(R u65 Z853 65)⟩,⟨(R Z1072 u69 69),(R u76 Z2256 76),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z1072 u69 69)⟩,⟨Z1288,(R u128 Z2475 128),(R u3 Z3925 3),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1392,Z2568,Z3979⟩,⟨(R u76 (R u74 Z584 74) 76),Z1606,Z2754,Z4073⟩,⟨Z908,Z2028,(R u121 Z2936 121),Z908⟩,⟨(R u71 Z1163 71),Z2335,(R u128 Z3304 128),(R u71 Z1163 71)⟩⟩,⟨⟨Z285,(R Z1494 u94 94),Z2641,Z4000⟩,⟨(R Z702 u94 94),(R (R Z1735 u2 2) u33 33),Z2788,Z4135⟩,⟨(R Z968 u67 67),(R u121 Z2102 121),(R u57 Z3011 57),(R Z968 u67 67)⟩,⟨Z1209,Z2369,Z3602,Z1209⟩⟩,⟨⟨(R u76 (R u74 Z467 74) 76),Z1513,(R u60 Z2658 60),Z4025⟩,⟨(R u76 Z797 76),(R (R (R Z1839 u35 35) u44 44) u164 164),Z2833,Z4157⟩,⟨Z1018,(R (R (R Z2193 u11 11) u44 44) u171 171),(R u121 Z3132 121),Z1018⟩,⟨(R u57 Z1239 57),Z2420,Z3854,(R u57 Z1239 57)⟩⟩,⟨⟨(R u76 Z522 76),Z1582,Z2685,Z4048⟩,⟨Z877,(R u101 Z1892 101),(R u128 Z2899 128),Z877⟩,⟨Z1087,(R u76 Z2264 76),Z3211,Z1087⟩,⟨(R (R (R Z1313 u10 10) u58 58) u154 154),(R u57 Z2493 57),(R u3 Z3935 3),(R (R (R Z1313 u10 10) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z1425,(R Z2589 u122 122),Z3983⟩,⟨(R u76 Z597 76),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2764,Z4078⟩,⟨Z912,Z2054,(R u121 Z2940 121),Z912⟩,⟨(R u71 Z1171 71),Z2343,(R u128 (R Z3311 u124 124) 128),(R u71 Z1171 71)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1498 u94 94),Z2645,Z4008⟩,⟨(R u71 Z746 71),Z1752,Z2793,Z4140⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3036 121),(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148)⟩,⟨Z1215,Z2374,Z3661,Z1215⟩⟩,⟨⟨(R u74 Z473 74),Z1517,(R u60 Z2662 60),Z4030⟩,⟨(R u76 Z802 76),Z1850,(R Z2853 u103 103),Z4163⟩,⟨Z1023,Z2217,(R u121 Z3142 121),Z1023⟩,⟨(R u121 Z1268 121),(R Z2434 u103 103),(R u3 Z3901 3),(R u121 Z1268 121)⟩⟩,⟨⟨(R u76 Z529 76),Z1586,(R Z2694 u124 124),Z4056⟩,⟨Z892,(R u37 Z1913 37),(R u57 Z2919 57),Z892⟩,⟨Z1108,(R u101 Z2307 101),(R (R Z3234 u64 64) u191 191),Z1108⟩,⟨(R (R (R Z1363 u19 19) u28 28) u155 155),(R u121 Z2525 121),Z3962,(R (R (R Z1363 u19 19) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R u76 Z1432 76),Z2594,Z3991⟩,⟨Z635,(R u128 Z1650 128),Z2770,Z4108⟩,⟨Z947,(R Z2058 u103 103),(R u121 Z2944 121),Z947⟩,⟨Z1177,Z2349,Z3318,Z1177⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1504,(R u60 Z2649 60),Z4012⟩,⟨Z758,Z1758,Z2797,Z4145⟩,⟨Z999,Z2144,(R u121 Z3040 121),Z999⟩,⟨Z1222,Z2378,Z3668,Z1222⟩⟩,⟨⟨(R u76 (R u74 Z479 74) 76),Z1521,Z2666,Z4035⟩,⟨(R u65 Z843 65),Z1865,Z2863,(R u65 Z843 65)⟩,⟨Z1056,Z2221,(R u121 Z3150 121),Z1056⟩,⟨(R u121 Z1276 121),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u3 Z3909 3),(R u121 Z1276 121)⟩⟩,⟨⟨(R u76 (R u74 Z573 74) 76),Z1591,(R u37 Z2703 37),Z4060⟩,⟨Z899,(R u101 Z1936 101),(R u57 Z2923 57),Z899⟩,⟨(R Z1123 u94 94),(R u101 Z2316 101),(R u128 Z3245 128),(R Z1123 u94 94)⟩,⟨Z1378,Z2541,Z3968,Z1378⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1389,(R (R Z2563 u58 58) u178 178),Z3975⟩,⟨(R u76 Z578 76),Z1598,(R u101 Z2742 101),Z4070⟩,⟨Z905,(R u101 Z1941 101),(R u57 Z2928 57),Z905⟩,⟨(R Z1128 u94 94),Z2329,(R u128 Z3298 128),(R Z1128 u94 94)⟩⟩,⟨⟨(R u76 Z187 76),(R Z1473 u157 157),Z2630,Z3997⟩,⟨(R u74 Z685 74),Z1726,Z2783,Z4132⟩,⟨Z961,(R u121 Z2093 121),(R u60 (R u57 Z3002 57) 60),Z961⟩,⟨Z1200,Z2365,Z3546,Z1200⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1510,Z2654,Z4018⟩,⟨(R u76 Z790 76),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2806,Z4153⟩,⟨Z1009,(R Z2164 u122 122),(R u57 Z3111 57),Z1009⟩,⟨Z1227,(R (R Z2404 u15 15) u39 39),Z3816,Z1227⟩⟩,⟨⟨(R u74 Z484 74),Z1566,Z2679,Z4044⟩,⟨Z859,Z1870,(R u128 Z2887 128),Z859⟩,⟨(R Z1075 u69 69),(R u76 Z2258 76),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z1075 u69 69)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2483,(R u3 Z3927 3),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z1393,Z2570,Z3980⟩,⟨(R u76 (R u74 Z586 74) 76),Z1608,Z2755,Z4074⟩,⟨Z909,(R (R Z2034 u8 8) u39 39),(R u121 Z2937 121),Z909⟩,⟨(R u71 Z1165 71),Z2339,(R u128 Z3305 128),(R u71 Z1165 71)⟩⟩,⟨⟨Z287,(R Z1495 u94 94),Z2642,Z4001⟩,⟨(R u71 Z739 71),Z1749,Z2790,Z4136⟩,⟨(R Z969 u67 67),(R u121 Z2106 121),(R u57 Z3012 57),(R Z969 u67 67)⟩,⟨Z1210,Z2370,Z3613,Z1210⟩⟩,⟨⟨(R u76 (R u74 Z469 74) 76),Z1514,Z2659,Z4026⟩,⟨Z798,(R (R (R (R Z1842 u4 4) u35 35) u44 44) u164 164),Z2837,Z4158⟩,⟨Z1020,(R (R (R (R Z2194 u11 11) u35 35) u44 44) u171 171),(R u121 Z3136 121),Z1020⟩,⟨(R u57 Z1242 57),Z2427,Z3868,(R u57 Z1242 57)⟩⟩,⟨⟨(R u76 Z523 76),Z1583,Z2686,Z4049⟩,⟨Z879,(R u101 Z1901 101),(R u128 Z2900 128),Z879⟩,⟨Z1091,(R u76 Z2267 76),Z3231,Z1091⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u121 Z2516 121),(R u3 Z3937 3),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R u76 Z1426 76),(R Z2591 u122 122),Z3984⟩,⟨Z599,(R u128 Z1639 128),Z2766,Z4105⟩,⟨Z915,Z2055,(R u121 Z2941 121),Z915⟩,⟨(R u71 Z1172 71),Z2345,(R u128 (R Z3312 u124 124) 128),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1501,Z2646,Z4009⟩,⟨(R u71 Z748 71),Z1754,Z2794,Z4141⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z3037 121),(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148)⟩,⟨Z1219,Z2375,Z3663,Z1219⟩⟩,⟨⟨(R u74 Z476 74),Z1518,Z2663,Z4032⟩,⟨(R u76 Z803 76),Z1854,(R Z2856 u103 103),Z4164⟩,⟨Z1050,Z2218,(R u121 Z3143 121),Z1050⟩,⟨(R u121 Z1270 121),Z2435,(R u3 Z3903 3),(R u121 Z1270 121)⟩⟩,⟨⟨Z531,Z1588,(R Z2698 u124 124),Z4057⟩,⟨Z894,(R u101 Z1932 101),(R u57 Z2920 57),Z894⟩,⟨Z1112,(R u101 Z2310 101),(R (R Z3235 u64 64) u191 191),Z1112⟩,⟨(R (R (R Z1364 u11 11) u28 28) u155 155),(R u121 Z2529 121),Z3963,(R (R (R Z1364 u11 11) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R u76 Z1434 76),(R (R Z2615 u35 35) u179 179),Z3992⟩,⟨(R Z647 u69 69),(R u128 Z1651 128),Z2771,Z4109⟩,⟨Z948,(R Z2061 u103 103),(R (R u121 Z2945 121) u122 122),Z948⟩,⟨Z1182,Z2356,Z3324,Z1182⟩⟩,⟨⟨(R u71 Z368 71),Z1505,Z2650,Z4013⟩,⟨Z774,(R Z1760 u97 97),Z2798,Z4146⟩,⟨Z1000,Z2148,(R u121 Z3041 121),Z1000⟩,⟨Z1223,Z2380,Z3670,Z1223⟩⟩,⟨⟨(R u76 (R u74 Z480 74) 76),Z1553,(R u60 Z2667 60),Z4038⟩,⟨(R u65 Z845 65),Z1866,(R (R Z2880 u64 64) u184 184),(R u65 Z845 65)⟩,⟨Z1058,Z2222,Z3158,Z1058⟩,⟨(R u121 Z1277 121),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u3 Z3915 3),(R u121 Z1277 121)⟩⟩,⟨⟨(R u76 (R u74 Z574 74) 76),Z1592,(R u101 Z2729 101),Z4061⟩,⟨Z901,(R u101 Z1937 101),(R u57 Z2924 57),Z901⟩,⟨(R Z1124 u94 94),(R u101 Z2317 101),Z3263,(R Z1124 u94 94)⟩,⟨Z1381,Z2548,Z3971,Z1381⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482595 ok2482595)
