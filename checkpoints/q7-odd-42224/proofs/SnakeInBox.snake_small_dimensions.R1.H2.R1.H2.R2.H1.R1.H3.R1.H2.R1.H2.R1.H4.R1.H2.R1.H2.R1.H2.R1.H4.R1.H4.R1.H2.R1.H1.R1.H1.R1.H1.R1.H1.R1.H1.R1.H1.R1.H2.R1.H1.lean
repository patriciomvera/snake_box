import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1570341 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 3691405347) (lf 123709890978005) (lf 3375401)) (node (lf 117108525670547) (lf 35738356244511) (lf 1062977070778040516) (lf 3408225)) (node (lf 53328528777241) (lf 1630279) (lf 69826438291503) (lf 1523770)) (node (lf 10920940888539839889416) (lf 46734814781461) (lf 16846119099) (lf 10920940888539839889416))) (node (node (lf 1122313) (lf 11437512784544503578646) (lf 8265136760400524181660) (lf 3473719)) (node (lf 18143619768341) (lf 106115691405471) (lf 57731273269289) (lf 3506535)) (node (lf 123705863938201) (lf 119311039013063) (lf 130857454665904) (lf 116561655005256)) (node (lf 1053937981860438178) (lf 12617996333166321254422) (lf 14093884494345342271550) (lf 1053937981860438178))) (node (node (lf 95118293049477) (lf 12953526441) (lf 106389051217826615441096736) (lf 3408201)) (node (lf 120409073885339) (lf 1581121) (lf 15638012073) (lf 3219847)) (node (lf 15235080355) (lf 7315628109) (lf 1859795) (lf 15235080355)) (node (lf 11879702695) (lf 14564368585) (lf 3449251) (lf 11879702695))) (node (node (lf 14027202705) (lf 9224227824150619963546) (lf 7181475939) (lf 3473749)) (node (lf 4228112407) (lf 1613893) (lf 16980484331) (lf 1245208)) (node (lf 56627600613411) (lf 15101206733) (lf 8523849851) (lf 56627600613411)) (node (lf 106114751783085) (lf 1810525) (lf 3408153) (lf 106114751783085)))) (node (node (node (lf 10872832132) (lf 11289668611578869858322) (lf 121510733455517) (lf 3506473)) (node (lf 954846693886673028) (lf 69823350956087) (lf 1892455) (lf 3514795)) (node (lf 35736342700049) (lf 1884359) (lf 17114718443) (lf 1835104)) (node (lf 101716168319113) (lf 12544182333624451366932) (lf 208915598884956) (lf 101716168319113))) (node (node (lf 40133852274697) (lf 105015777091751) (lf 6510338079) (lf 3391803)) (node (lf 10330573015638421454856) (lf 140200686117047) (lf 128108608659625) (lf 3285391)) (node (lf 106113677861009) (lf 876635) (lf 974931) (lf 126458870415456)) (node (lf 103915728511141) (lf 1777753) (lf 140204511707358) (lf 103915728511141))) (node (node (lf 1187857) (lf 1531963) (lf 123710025212121) (lf 3539273)) (node (lf 10478164982626875818004) (lf 1441187619047604256) (lf 7181459499) (lf 3441021)) (node (lf 55528088969251) (lf 14832738501) (lf 1040503) (lf 55528088969251)) (node (lf 12819226795) (lf 15101272217) (lf 3383707) (lf 12819226795))) (node (node (lf 10403094675) (lf 139101174472891) (lf 15504023779) (lf 3408215)) (node (lf 12819112095) (lf 46734143692805) (lf 139104127639725) (lf 100066832859176)) (node (lf 56628540137507) (lf 15101206673) (lf 8523833451) (lf 56628540137507)) (node (lf 12953460911) (lf 51133398294557) (lf 3522841) (lf 12953460911)))) (node (node (node (lf 2483200005) (lf 12550824099) (lf 123709890928797) (lf 3309867)) (node (lf 30238650343447) (lf 34638576148511) (lf 108203214782563847118569510) (lf 3424613)) (node (lf 87046200935750735069642768) (lf 57729259986953) (lf 1144045712696983726) (lf 2080894)) (node (lf 32438747504683) (lf 121510599237829) (lf 139104999932092) (lf 32438747504683))) (node (node (lf 92918464454789) (lf 855785096552530070) (lf 140202833862875) (lf 3375425)) (node (lf 119309428072601) (lf 105015911309471) (lf 15638257833) (lf 3359091)) (node (lf 3422855203) (lf 15705260236) (lf 1007667) (lf 3422855203)) (node (lf 8707709974640019669132) (lf 6510288969) (lf 3195139) (lf 8707709974640019669132))) (node (node (lf 5436088337) (lf 11585104749883086422042) (lf 123709890961617) (lf 3293515)) (node (lf 8117414157133615939732) (lf 106115691389105) (lf 1941613) (lf 3359103)) (node (lf 95119098552483) (lf 15906480269) (lf 974903) (lf 95119098552483)) (node (lf 1450033) (lf 6376104027) (lf 3162383) (lf 1450033))) (node (node (lf 15944596496403) (lf 106115557073053) (lf 15772442787) (lf 3539287)) (node (lf 14966579351) (lf 125908377215173) (lf 16980484301) (lf 123156577386536)) (node (lf 127005875364007) (lf 6107603027) (lf 17114833147) (lf 127005875364007)) (node (lf 12953460909) (lf 53332555767837) (lf 3391773) (lf 12953460909)))) (node (node (node (lf 13221568645) (lf 34638307680279) (lf 139103053717709) (lf 3195187)) (node (lf 3691241495) (lf 69823216672799) (lf 1071984270166769830) (lf 3359079)) (node (lf 106113677910169) (lf 99135754527523827993837576) (lf 16040927409) (lf 123157516910646)) (node (lf 10994736874783114616866) (lf 990909030104334484) (lf 14093884496544902529118) (lf 10994736874783114616866))) (node (node (lf 9887797121270329483268) (lf 12953526455) (lf 139652943790238) (lf 3522881)) (node (lf 10404368998033204142098) (lf 140200551833775) (lf 15638241449) (lf 3539315)) (node (lf 87650737709102135901454371) (lf 7315529805) (lf 13651140118577370775602) (lf 87650737709102135901454371)) (node (lf 7449485359) (lf 53332287332377) (lf 3285391) (lf 7449485359))) (node (node (lf 11879456905) (lf 138001260044443) (lf 1013431976446263456) (lf 3342673)) (node (lf 4228128799) (lf 869299194305118368) (lf 68726792429645) (lf 3473791)) (node (lf 125905692565637) (lf 53331750363153) (lf 1769656) (lf 125905692565637)) (node (lf 35737416605713) (lf 16846135515) (lf 3293455) (lf 35737416605713))) (node (node (lf 46731190542357) (lf 864795044787617948) (lf 13134568226422340206660) (lf 3277151)) (node (lf 35736342749209) (lf 954875284611965060) (lf 130307497500845) (lf 102266124582956)) (node (lf 26940786663461) (lf 14698586323) (lf 17114816747) (lf 26940786663461)) (node (lf 11879653521) (lf 68725718556749) (lf 3178785) (lf 11879653521))))) (node (node (node (node (lf 1204357) (lf 3691405331) (lf 139103322218715) (lf 3408169)) (node (lf 86321931657349) (lf 69823350956091) (lf 1062977070778040484) (lf 3440993)) (node (lf 35736342732817) (lf 6912811079) (lf 1648378493627318318) (lf 1572928)) (node (lf 10920940892388331929608) (lf 51132995510293) (lf 2072701) (lf 10920940892388331929608))) (node (node (lf 22541666164741) (lf 11437512780695877238806) (lf 1826911) (lf 3506487)) (node (lf 10330320810210796666888) (lf 140200686117051) (lf 57731139051561) (lf 3539303)) (node (lf 106113677893777) (lf 8560262142083443769540) (lf 129757943038128) (lf 123158724870216)) (node (lf 1417261) (lf 12618104422856315781142) (lf 115457101795695841518534718) (lf 1417261))) (node (node (lf 112711552966797) (lf 12953526425) (lf 12986944728738600517664) (lf 3424585)) (node (lf 1286173) (lf 1441187619047604256) (lf 7449976939) (lf 3375485)) (node (lf 8338730055520019054755) (lf 14027432133) (lf 1728691) (lf 8338730055520019054755)) (node (lf 12819243183) (lf 14564368537) (lf 3482023) (lf 12819243183))) (node (node (lf 7674638256168252833928) (lf 9224218816401005428890) (lf 6778806307) (lf 3490133)) (node (lf 86441664369572614550798358) (lf 46734412161093) (lf 15906726061) (lf 1277980)) (node (lf 30239724216359) (lf 14027432081) (lf 8389615723) (lf 30239724216359)) (node (lf 11879702701) (lf 53332555817045) (lf 3424537) (lf 11879702701)))) (node (node (node (lf 1089541) (lf 12550856883) (lf 139103053766813) (lf 3522857)) (node (lf 1237015) (lf 69823350956079) (lf 108203214782563847118798918) (lf 3539297)) (node (lf 53328528744465) (lf 1646665) (lf 17114718439) (lf 1867876)) (node (lf 8560118009301034123428) (lf 12544200349672429617172) (lf 208915598770268) (lf 8560118009301034123428))) (node (node (lf 40134926016521) (lf 105015777091735) (lf 8523604059) (lf 3522875)) (node (lf 10330573015638421438472) (lf 140200686117039) (lf 1908967) (lf 3309935)) (node (lf 123705863905425) (lf 181426532859980) (lf 974899) (lf 138553901154406)) (node (lf 130303739076749) (lf 6510288981) (lf 140204511707326) (lf 130303739076749))) (node (node (lf 3288473613) (lf 11585104751532957909034) (lf 123710025212113) (lf 3195211)) (node (lf 10478164982626875768844) (lf 1441187619047604256) (lf 16040960235) (lf 3473789)) (node (lf 24741763391493) (lf 15906480325) (lf 8523800631) (lf 24741763391493)) (node (lf 12819226791) (lf 14564270233) (lf 3178761) (lf 12819226791))) (node (node (lf 10403111059) (lf 103916399599773) (lf 15772459235) (lf 3424599)) (node (lf 14966595743) (lf 55530236715013) (lf 16980484325) (lf 105564391079976)) (node (lf 10847144907794660253730) (lf 1008921229187940496) (lf 8523833435) (lf 10847144907794660253730)) (node (lf 97318390276241) (lf 68725718605853) (lf 3195163) (lf 97318390276241)))) (node (node (node (lf 4630683653) (lf 12550824083) (lf 139103322218701) (lf 3375405)) (node (lf 2080579607) (lf 69823216705591) (lf 1071984270166999238) (lf 3457381)) (node (lf 88521357631641) (lf 44535120437257) (lf 16040960233) (lf 102266795671606)) (node (lf 32438613270563) (lf 990910679573217476) (lf 1139548160517701820) (lf 32438613270563))) (node (node (lf 110512261177481) (lf 828762948696850582) (lf 140202833862815) (lf 3408193)) (node (lf 7969714099905612644488) (lf 140200551866551) (lf 1908965) (lf 3391859)) (node (lf 3422871587) (lf 1679437) (lf 811091) (lf 3422871587)) (node (lf 8707709976289488437388) (lf 6510288921) (lf 3227907) (lf 8707709976289488437388))) (node (node (lf 5436219409) (lf 105015911211163) (lf 1013431976714764496) (lf 3342667)) (node (lf 8117414157133615939724) (lf 106115557171377) (lf 68726792478821) (lf 3383707)) (node (lf 125905692565667) (lf 8707854109071898083468) (lf 15638143161) (lf 125905692565667)) (node (lf 35737416622125) (lf 6376087579) (lf 3211535) (lf 35737416622125))) (node (node (lf 46730922074131) (lf 139101174472877) (lf 1053968771944571042) (lf 3359067)) (node (lf 14966841503) (lf 125908377247941) (lf 16980484269) (lf 126455112319016)) (node (lf 819750800968704162) (lf 5704933395) (lf 16980599019) (lf 819750800968704162)) (node (lf 11879686289) (lf 68725987057741) (lf 3522845) (lf 11879686289)))) (node (node (node (lf 13221666949) (lf 34638307581975) (lf 121510330736797) (lf 3359031)) (node (lf 100066162573463) (lf 96114251522628260181950494) (lf 1908841) (lf 3408231)) (node (lf 123705863954585) (lf 99135754527527676485877768) (lf 130857723298000) (lf 126456051843126)) (node (lf 102816082665643) (lf 990910679573102740) (lf 14093884496544902529086) (lf 102816082665643))) (node (node (lf 95118293082253) (lf 101717107875993) (lf 1843297) (lf 3547567)) (node (lf 102815008792731) (lf 140200551833759) (lf 1908937) (lf 3252619)) (node (lf 11208532131) (lf 6241755205) (lf 2056419) (lf 11208532131)) (node (lf 7449468971) (lf 48933972287513) (lf 3293443) (lf 7449468971))) (node (node (lf 14026940553) (lf 7010609527555859234970) (lf 1013430876934635680) (lf 3375445)) (node (lf 6375612447) (lf 869299194305052832) (lf 68726792429613) (lf 3506559)) (node (lf 774711505958748292) (lf 1513254010118275088) (lf 15571026104) (lf 774711505958748292)) (node (lf 35737416572945) (lf 14832853147) (lf 3326223) (lf 35737416572945))) (node (node (lf 46730922074117) (lf 1564735) (lf 13134568226422340206628) (lf 3318163)) (node (lf 53330676293663) (lf 1026932878649892996) (lf 139104127393965) (lf 125355869110316)) (node (lf 22542605918217) (lf 14295916691) (lf 17114816731) (lf 22542605918217)) (node (lf 12953460881) (lf 68725718556701) (lf 3391779) (lf 12953460881))))) (node (node (node (node (lf 1335429) (lf 3959840803) (lf 123709890977949) (lf 3424553)) (node (lf 117108525703317) (lf 35738356211759) (lf 1044961022799544484) (lf 3473761)) (node (lf 53328528777233) (lf 1638599) (lf 1648386740300103726) (lf 1638472)) (node (lf 10920940892388331913224) (lf 12544200349672429731908) (lf 1711436586065690716) (lf 10920940892388331913224))) (node (node (lf 40134925950981) (lf 11437512784544503480342) (lf 6510338139) (lf 3522871)) (node (lf 10330573015638421454868) (lf 106115691372719) (lf 15638257893) (lf 3309933)) (node (lf 123705863938193) (lf 8560262138234951729288) (lf 1007735) (lf 125358553464916)) (node (lf 11068532859376786292772) (lf 12618104419557378146326) (lf 140204578824415) (lf 11068532859376786292772))) (node (node (lf 148437157003280) (lf 12416524441) (lf 12986944728738332016672) (lf 3457353)) (node (lf 15944730714125) (lf 175926223028272) (lf 7315742763) (lf 3391869)) (node (lf 1351717) (lf 14832771277) (lf 137454121795762) (lf 1351717)) (node (lf 16040468655) (lf 15101272265) (lf 3514795) (lf 16040468655))) (node (node (lf 1543675923) (lf 106115557187757) (lf 7181492323) (lf 3539285)) (node (lf 10805829787) (lf 55530505183301) (lf 139104127639781) (lf 123155772080156)) (node (lf 56628003282983) (lf 15101206729) (lf 8389615707) (lf 56628003282983)) (node (lf 106114751783081) (lf 68725987057755) (lf 3473689) (lf 106114751783081)))) (node (node (node (lf 1409359877) (lf 12282388643) (lf 123709890928845) (lf 3195179)) (node (lf 30238247673875) (lf 69823350956063) (lf 108203214782563847118798886) (lf 3375461)) (node (lf 53330676293657) (lf 44535120453701) (lf 17114718383) (lf 1884262)) (node (lf 8560081976655523119240) (lf 121510599237843) (lf 139105000063196) (lf 8560081976655523119240))) (node (node (lf 40134926082057) (lf 101717107859607) (lf 8523603999) (lf 3277119)) (node (lf 119309428007061) (lf 140200686117023) (lf 15638257865) (lf 3342703)) (node (lf 123708011454609) (lf 1794253) (lf 1007715) (lf 139653412798566)) (node (lf 6936768500368374268044) (lf 5973385289) (lf 140204511576254) (lf 6936768500368374268044))) (node (node (lf 5435957257) (lf 11585104751532957909018) (lf 123710025179345) (lf 3244363)) (node (lf 88521223397525) (lf 175926222913568) (lf 16040943787) (lf 3506557)) (node (lf 55528357437477) (lf 15906611405) (lf 974951) (lf 55528357437477)) (node (lf 16040452263) (lf 1008925627771322520) (lf 3326217) (lf 16040452263))) (node (node (lf 7748434236364146507923) (lf 139100906021037) (lf 15772475619) (lf 3473751)) (node (lf 10671579287) (lf 55531042021381) (lf 15906676941) (lf 109962437656616)) (node (lf 127005338443943) (lf 1728595) (lf 8523833403) (lf 127005338443943)) (node (lf 11879686313) (lf 53332555767885) (lf 3244315) (lf 11879686313)))) (node (node (node (lf 10000343173) (lf 837769598262853778) (lf 123709890863261) (lf 3391789)) (node (lf 3691192343) (lf 69823216705583) (lf 1071984270166999206) (lf 3506533)) (node (lf 106113677910173) (lf 48933166948361) (lf 16040960209) (lf 109963377180726)) (node (lf 58827831877675) (lf 990910679573217428) (lf 139104060407996) (lf 58827831877675))) (node (node (lf 756688309946753156) (lf 855785096552431766) (lf 140202699612319) (lf 3440961)) (node (lf 7969822190145161560200) (lf 140200551866543) (lf 15638241449) (lf 3424627)) (node (lf 6644097059) (lf 5436448837) (lf 811059) (lf 6644097059)) (node (lf 3288719399) (lf 5973286937) (lf 3252619) (lf 3288719399))) (node (node (lf 10805715085) (lf 138001528610971) (lf 1013431976714764448) (lf 3178833)) (node (lf 8117414155484147122316) (lf 106115288670369) (lf 59930565189677) (lf 3408255)) (node (lf 95119098552453) (lf 1712209) (lf 1900760) (lf 95119098552453)) (node (lf 35737416622121) (lf 104576584825608357357961242) (lf 3244303) (lf 35737416622121))) (node (node (lf 46731190509587) (lf 139101174472861) (lf 1876069) (lf 3277149)) (node (lf 1318945) (lf 117111747289221) (lf 15906480301) (lf 138549740404776)) (node (lf 1035923583082487970) (lf 745555) (lf 16980599003) (lf 1035923583082487970)) (node (lf 106114751733905) (lf 53332555702301) (lf 3490079) (lf 106114751733905)))) (node (node (node (lf 13221798021) (lf 11437260579116744491030) (lf 139103053717661) (lf 3408183)) (node (lf 100066162565266) (lf 106115691405495) (lf 57731273498697) (lf 3424615)) (node (lf 123708011454623) (lf 99135754527527676485861384) (lf 130857723297968) (lf 138550679928886)) (node (lf 102815948431523) (lf 6375923735) (lf 14093884496544902398014) (lf 102815948431523))) (node (node (lf 112710479126669) (lf 12416639145) (lf 53332690051153) (lf 3227973)) (node (lf 120407194837147) (lf 7084410014100092207262) (lf 1908905) (lf 3449251)) (node (lf 15235063971) (lf 7315497029) (lf 2056403) (lf 15235063971)) (node (lf 7449468967) (lf 53332287234073) (lf 3326211) (lf 7449468967))) (node (node (lf 11879587985) (lf 9224227824150620029098) (lf 1859683) (lf 3391829)) (node (lf 4228112411) (lf 869299194036617376) (lf 59930162339885) (lf 3539327)) (node (lf 1368103) (lf 1513262256791060496) (lf 15571026104) (lf 1368103)) (node (lf 11215841098488869093392) (lf 14967070931) (lf 3227925) (lf 11215841098488869093392))) (node (node (lf 10182981046450943836164) (lf 35738356244535) (lf 13134550210374361710628) (lf 3342687)) (node (lf 18143888220177) (lf 1026937276696404100) (lf 1957999) (lf 138550008840236)) (node (lf 10920688686960707141640) (lf 119860996235410) (lf 17114816699) (lf 10920688686960707141640)) (node (lf 1466419) (lf 68725718491165) (lf 3522851) (lf 1466419))))) (node (node (node (node (lf 1335443) (lf 3959840787) (lf 139103053766869) (lf 3457321)) (node (lf 117108525670533) (lf 35738356211743) (lf 1062977070777794724) (lf 3490145)) (node (lf 53330676293661) (lf 15436677319) (lf 16040943847) (lf 1736788)) (node (lf 101716168335525) (lf 12544200349672429731860) (lf 208915598884972) (lf 101716168335525))) (node (node (lf 22541666230281) (lf 101717107957927) (lf 8523620447) (lf 3359035)) (node (lf 10330573011789929414664) (lf 106115691372703) (lf 15638257893) (lf 3211631)) (node (lf 123708011454621) (lf 8560262142083443769480) (lf 974947) (lf 126458065109076)) (node (lf 11068532857727317475340) (lf 12618104422856315682838) (lf 140203773386943) (lf 11068532857727317475340))) (node (node (lf 11678236816) (lf 864792845495894168) (lf 12986944727638820388896) (lf 3490121)) (node (lf 51129237069845) (lf 175926223028256) (lf 7449960491) (lf 3416479)) (node (lf 24741763391523) (lf 15906513101) (lf 8523800679) (lf 24741763391523)) (node (lf 11745452199) (lf 123709622395033) (lf 3547567) (lf 11745452199))) (node (node (lf 1812111379) (lf 106115557187741) (lf 6913024035) (lf 3359063)) (node (lf 10805829783) (lf 55531042054213) (lf 130307900350637) (lf 1376296)) (node (lf 56628540153895) (lf 14027399313) (lf 8389615675) (lf 56628540153895)) (node (lf 11879702697) (lf 68725718605909) (lf 3490073) (lf 11879702697)))) (node (node (node (lf 4630618117) (lf 12282388627) (lf 139103322218709) (lf 3244331)) (node (lf 1677910035) (lf 34638576148527) (lf 108203214755541699262988326) (lf 3391845)) (node (lf 53330676293649) (lf 44535120453641) (lf 140203773452463) (lf 2064508)) (node (lf 8560118009301034123400) (lf 119311307530437) (lf 139105000063164) (lf 8560118009301034123400))) (node (node (lf 9740205152083120300036) (lf 855785096552530086) (lf 12913288357932669026334) (lf 3350935)) (node (lf 101715631349897) (lf 105015911309487) (lf 15638257865) (lf 3482023)) (node (lf 2617548835) (lf 1925325) (lf 1007699) (lf 2617548835)) (node (lf 8707709976289488486540) (lf 5973385241) (lf 140203706269886) (lf 8707709976289488486540))) (node (node (lf 3288604689) (lf 11585104751532957843482) (lf 123710025179297) (lf 3260747)) (node (lf 6936696433977169445004) (lf 106115691421881) (lf 9224444023324234498218) (lf 3539325)) (node (lf 55528088969221) (lf 14832738445) (lf 7986798647) (lf 55528088969221)) (node (lf 16040583343) (lf 1794139) (lf 3195149) (lf 16040583343))) (node (node (lf 1220629) (lf 139100906021021) (lf 15504007331) (lf 3490135)) (node (lf 12819095707) (lf 11953940565911115702276) (lf 15906676909) (lf 116559507521576)) (node (lf 127005875298467) (lf 696403) (lf 8255135803) (lf 127005875298467)) (node (lf 106114751766673) (lf 68725987057749) (lf 3277083) (lf 106114751766673)))) (node (node (node (lf 11074084997) (lf 1499191) (lf 139103322218653) (lf 3309873)) (node (lf 3691175955) (lf 69823216672815) (lf 1044962122311188646) (lf 3539301)) (node (lf 123705863954589) (lf 99135754527527676485877828) (lf 16040927441) (lf 116560447045686)) (node (lf 58827831861283) (lf 972894631594852500) (lf 2089087) (lf 58827831861283))) (node (node (lf 900812294652502148) (lf 855784546461073558) (lf 123160269373598) (lf 3506497)) (node (lf 50031738724379) (lf 140200551866527) (lf 15638241481) (lf 3473779)) (node (lf 6644129827) (lf 6241787981) (lf 679987) (lf 6644129827)) (node (lf 4228259887) (lf 53332287332425) (lf 3260675) (lf 4228259887))) (node (node (lf 10805715081) (lf 102816351084699) (lf 1013431976714698912) (lf 3211601)) (node (lf 8117414157133615890572) (lf 869299194305118384) (lf 68726792478765) (lf 3441023)) (node (lf 125905424130181) (lf 53331750395977) (lf 1900728) (lf 125905424130181)) (node (lf 35737416605737) (lf 14967087323) (lf 3260687) (lf 35737416605737))) (node (node (lf 15944596496389) (lf 139100905906333) (lf 59930162274341) (lf 3211615)) (node (lf 35736342749213) (lf 125907840311429) (lf 139104127590605) (lf 1409068)) (node (lf 1384489) (lf 679955) (lf 16980598971) (lf 1384489)) (node (lf 12953460905) (lf 68725987057693) (lf 3522847) (lf 12953460905)))) (node (node (node (lf 7231862348606289805445) (lf 11437512784544503578662) (lf 139103053652125) (lf 3424567)) (node (lf 1253401) (lf 106115691405487) (lf 57731273498665) (lf 3457383)) (node (lf 88521223381137) (lf 119310502125765) (lf 130857723101360) (lf 139650191573046)) (node (lf 129205167038635) (lf 12618104422856315781190) (lf 14093884496544365527102) (lf 129205167038635))) (node (node (lf 112711552868493) (lf 12416639129) (lf 12986944728738600517712) (lf 3375433)) (node (lf 102814874558611) (lf 9371810785588483047582) (lf 15638012073) (lf 3187075)) (node (lf 11476983971) (lf 5167947789) (lf 2056371) (lf 11476983971)) (node (lf 7449600047) (lf 15101272277) (lf 3350935) (lf 7449600047))) (node (node (lf 14027071633) (lf 9224227824150620029082) (lf 6913040483) (lf 3424597)) (node (lf 6375596059) (lf 869298094524989600) (lf 13429788191944845393964) (lf 92369177608216)) (node (lf 30239321546787) (lf 14027432137) (lf 2056315) (lf 30239321546787)) (node (lf 97318524526761) (lf 9224371956933029675162) (lf 3375385) (lf 97318524526761))) (node (node (lf 86321931657363) (lf 35738356244527) (lf 13134568226422339960868) (lf 3375457)) (node (lf 35736342732825) (lf 1026937276964839556) (lf 69826438324327) (lf 1490998)) (node (lf 10920940892388331929636) (lf 1744981) (lf 16846250171) (lf 10920940892388331929636)) (node (lf 3959873587) (lf 105180088500219139439820828) (lf 3227943) (lf 3959873587))))))
set_option maxRecDepth 524288 in
private def p1570341 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x175634485d48c8f1a2433746458d12191a30cc6af0d3d17f6357864487ab1b4c1ea45398d6e14e22fdc6b90a7117de35a85388beb1acc29c43d58ce60f52195c6510655082630c8208827317f409c45d98bf604e2071c5f701c517562fa80e2808b176402245d18ba201122ddc5d5008900062dd80008b6f16dc00045bd8b7a0002426c3b110a5068642681a0855f082c15740998aa202623b3c3af0ecd20262068808909b07c442647c783fe1f1a430c2a905b9123622f848c8ecf0dbc04a83a28baf175c02245b18b620002315c2e70631189e31d862a81d31b4c313405d80ba03a2353c6d30ecd078e0f981e3008d192e0ce825c8bdb15fc12e45b3817200042d985ec8a070cac281864b0d821a9a42fc53f0b590f661ec83d70b592176407858890b7082c135857f033e097242cc345069a147a425c57f099616aa0d0c2670342212a42bc42d08561e1242ac381070906862be82a304ce07a43e780bb04b6097c10881a10b5517e62fc804490a710fc186839e8bf3174435f85f890a31cd406747d18ac216222ebc6a90bad098628587d11061096e130853f04b50f6e1ec83db04bd213e27a851e909b0994425c2a305b52126256850b0a410e06299838108f9211e27e8520908b0c0441f48438a42148c1a684cb066121061a4834506450a9615382a5008d20fe170832285730ae415d8046907b1624297838490770dbc1d244cd88d220c20d0c4cd0341055e0ab8482907305440ce81ac906f0dd4212839e906b15842ce463d8d7618f2419c08b074920c62858492905f0c5c1cf882d8c5a18fa335c4430b831704335482b89e2163238fc5510e3d20a634c8600904f12f42ae48258ace0fdc2c446538ca60caa411c4ef090d20860ae82368fc302a43f082cc903f117c24f87dd0ff611ea40ec41d0729206e1ac831a8f93205c3e4858890331194233873a902f0fbc1c3481584fa07fc16187518ea21e4a409c4bb078a1572408c15d04651fe617387f8901f1f241c34793812a154411046cb8606123a349c1ef03c2011a30dc6cb0d25179e3c985e68bc71af42f145e988a603ac21c45c78b8e17a22e9c5d30089172604a85510442186c2e48631058d1d561218754901b09143aa480b85c20c62404c53d08b60d0c1c94807895e1552402c0430361181e1e585588b87170c303480386b6011432a86bf0ba120063a581848c0b1af430247ff894a120a3a5c74b0c091ff63a586428c9b1934195476d8c0e1abc2f2465d8eda19723fdc68f0c051fe622f84788fef0ee408680a48feb0fc43f747f388fa14cc1c447ef876e1fba3f8c5710e211e3e173878e8fdf0b9c1c547ed878a12dc2aa47eb877600b405547e9847e0f242ac467582960612327c6750b730cac2dc864e8fcf010c0d947e58d12179a39fc53b08d61cfc2c647e3814a0b0c3f0c74b0bc51f7e2a78167043d1f7624f816702fd1f6e0b384a103011f662d0858f06921ec2333c4b30aad0e6620383988c5b1b4c333429b808a0a6c2eb86a90c59141e02e804687330de41cc446d8a0e11b424947d785120b123eac74f0d85079e0f380468fa711ac24047d18a7616aa3cec5710f391f3e0fd81e9008d1f361b380468f5f15842c345a18b2a164427084f10f5d167e1b783a28a4b1684292859e8f9714ac298859c8f931b2432fc6bd0cbd1f1e2a5829304411f162988588855f0abc02380bb0562097a157c19b055d1f0e12185588f8302fc03647bf8c960caa157c2af04b91ef615a82b7008d0a860ce8262853f0a7c15047bb884e16723dcc1df008d1ede13785908f6b0acc11847b3897615523d8c5730f5f15d419843c786ca0f1c22d42ad85560ab402347ad853a08c23d5c469090117c636385f08f5313ac24147a789a20f842c647a583da13cc29147a3857608c23d0c34b069216323cfc3c50aa91e7628585aa8f3715c42c647998ac2136c2c346cb8d5e1b2a3cbc2a90b550a8615080468f2b1a4c35786608f271a2436640e9838603a402345f38b8e17ca347c6c70d1d1e46279858e8b831704341478f86de0e222f5c6c10bd5185636386148c1b1b04306478d86ca0c9a036c37b00d91a4635e86908f1715c42d44789894e15523c3c7770cfd1e16022832b0ba61b04325438f8a820e3c2424783896615523c0c41d0b211dfe25385568efb110c31b86878d121a1a3bdc3c30ab51dbe22186c58d8a1b1c34046d18ede1b4234ec6bd0d3918962e386248ef30fc408384428593041c16447778da61b423bac6d70c3f1af430f47738dae1dc635e866a8edf1b4c318476d8d8e1782358c5390b121ac436986c28ed70fec2c447698486155a3b3c6b10a71172e022802f0ba21afc2e545db807606ca2dfc0450b7e176a3b2c3f708851d8e120874c8ec312cc27784828cc7043416345c58b8a198a3afc75b058d1d7608682c70b121d6e31987598d8e1b123abc23f0eab0f0c2ac475386d2115a34cc6d30d311d46318874f8da6186a3a6c4bd0aad1d2e35e86348e93000402285b10d82174a2dac0010b6716d42d947478d5e1a4a31cc5c70c711d16203841906611d0e1b783868e831b1c32e473f88061cf620983308e77000419585b30d76193239cc40f0b191cde1b481f90a411cd61358253035d1cce0928117008d1cc60b3848d0a6a087a397c40b083e0cc204cc09908520a1c1d185370441) (q (ReplayFast.packedGroup 6 0x984418849908de072c0b9493d8a6e0e9249dc59d0f0e110a49cc4d302921cea49bc59b0eea089249ac54f012a0c0c41d4933814e24c6039807b0b611b061df86c0925f1d64301487f88f221fc18b49258aca20dc4928588831705140c5492d8aca1622495c69b0e820e12494c2c5059a2314142810f0f09249e0ed810f05991576259855c924b1d6433445c18b8210fa42fc429084a1e123d1c23d0e9903c61e087b281d70aa43e785190f2e16bc29f80f10f45039e07380eb10bd1a4e0918115054a1a4a491c23d0972155a490c23d1205247e145828d0f091f261b783ef0f911dbe3b785888d8b1b142c4476582021d9248ec4b109312346468831c870f0e1c340491b8d0e21341c245c18b820e7a2adc4ab0ab5242e41a8773074d1e7e25d879e90bf217c11848ef91de0e9a349c69305ad187e311861f0c8e1b5c4854905920a1202408c1fd102124661b7839e922f0c5c24586990c7d24561cf89138a66122a488c4070729243e04a83b30f2614dc1d145118ea2198a1a1c4b309020d0c0e2c5230a360714288490d8766198c318862d0eee242e1d1852f10d1242618083a6920f125c09d88de920b007417c4901893a117c48049038962155a403c4230b511be61e088068d8f1b1c37c43878e820e1a480c6690cda1a3c2fe861908fa0c640bd848e91ff122c350869d0c8e1b5c1cf852f0a5107d609181f505bd23f61b78387073e1d0433448fb878a201a47cc3bf0aa91e563ca838491ef03fc1c3865d8cba029239ec5950aea15cc39e48f58792155243ac3a310ea0292479c5710a8923c608080a4909f0c0c42747d989d6163c3ec853b090123be32386a08edb06143b680a88d0b17f434248d588d2125a400c80105991ea625a87a8918b0a1c407c0fb058d1eb603c83fb101e23120e6c1cb039a16aa325c2110c95173e10980bf04bd07e63c988d50c5d079e0fc81e6860f155425584bb060d037611c85588193082c3d640398192032c06e80390b9e174a476c6190c4119be00d82fa869319bc1a486ae91d7008c03b80aa919b135446648e986ea0ddc39d48e78126023c3a448e58402080c2d8484f8a9e128442785350a661f7c46a839e909f153c0b3848f0d461a8431286470fbe14dc1cf436383e60d8c427454185e212142a0839691c70ee4335862e905b20b418d48db89420c0c2a6831906360b841aa84810a36117427e848a912b07c413882da8a531524213859887030edc1f785890d921a4432f86c305ce128c3f788db06e20e1426c84d30a6e14a41b983810ca622540a785bc91c3136c43d48df892e124c0e6817291bb0e2432e80a691b70b9c25184790a660e1246cc365078a116a46bc07901fe1faa1b8c37107ce233c2c448d58c8e188a469c6e304e21bda468c5fd0cc11d0e1d7874290e30a4c0ff88710eea1e4a40bc6430d911d761dc881685230fbc3ae428f85220a3c2dd48cf8d92197c1c248cd88c221ea465c35508b5232610383730be9231e0de81b902fd23162b3876a918706e428148c188c211e245fc533091d22f628485790b5122ee32684630b69094610282509173075414582c48fe71a3c3a082ed029e1fca352c1ff0fbd0cae19586a4916f0dc41c248b583b60424166464f805a0c621ffc64f07fd228623188a08ceb008c33a48b3821216ea458c88d015104be0c2812f030522be2638198911b22340c148ad80e60e22455c4eb0b1922a61b0845681fb009c07e80aa914f13ac38546fb89d61bea452c4fb09d20cc2451c299052e174a450c14908f5208613d8820913f041c163489985061b4a1f4c337066a0e2a1eac63b070e0cec1c440b786e202dc1f4889907a9227607c8281058d226e0ea827f058922661b883d1070d225e10288958292118c1c086a691271b6430c848a912310ec1e6488f8976222a153c23905be0b641538692911b05740458236911708e42ab48898776214a443c08f0b692216145828d0b75220e23e86950c8a0c0c18c417982f20b32440c31908fa21fe347864089cb13dc272833090fb15b4141886890f7053423d46e5821a03fc37248798c6621de3a088728fef0dbc1dc87f7074621d631685de90e70ee403c83f1070d21c62b688688fff11a43ff486f8b3221b63b9839e90d70b9c23e48698a921eea433c54f02ce127c431486582ce218e22f848e90a7128c17387f2903f190c36b44af895e1252315c373070d1846251862a8003000430881988f7f1c343b3c4ab0aad1b4e0eb82c48d8f16442ca85730aea13ec19846c1848e156235fc4230b591af60a6881e8d770ba41c546b98c46191c1d246b782be051c0c046b5894e11a4242848306960be2359c4ab0aa903b60a68184813b152c10f406b81da01ac04e46af8a7a0e52354c3690a45176e13585da8bdb06742f683308d3f11ac2a246898426084400442b181760ac412d467b8062018a0f0c26503c207bc33d406d842601b233dc29f008e02ec12d46738422098a337c53d072d19462718330855f09ac157462f8aa21d9a2dec62f0b79173631785cc865719ec19540458cf60112000c67b000116de35485b68bff1aec2ff45dd8d761772104c6c1041118ee36087be8b631b042d845cf8d82173a2e8c6bf0ba104e631d813881c718ec071460b8c76182a2fbc6bd0bed190e35e86428beb1b1c2fa45d98d8e1762314c6c70c51) (ReplayFast.packedGroup 6 0x1e8629585568f0308fc2ac475b884616ba38dc5470a961c6a38fc5490e3d1d1e162882102f91cb64b088c28dfb101c19844f7882613da179c2f306611bee20c84f789ee1e6a043c41b010d1a4e10587b4895b142c256851a8ce7143402342a78d260a9a337c5130f2d0bd62a482f48ca30384054463b827605ca24ac50b0929187e1f0839a88d70e44240846b066117b61bc83308a57098428582290931121e2a8854d0e350bd62a6872c810f021c17a839a85ef056417b848687b70f6c19840b384de02ca273c39300360e52267c393072a1e84337447b8e8e11e20c7c05b00c2063a238c7fb08f90ac637d84ef0df90a76221833708890956213861e845709a42c7422586060e7a10ec3370f0907d61b78427070d0796173836f084e0c0c480839e835f075c4ab419d82ce07820a8c155132502760ff809c828718ec0e981d90ba504f620b859081df18e416240c184ce07d414f81e4816b0f14182406b858a1d6c3cc405d80ba087427a813c80bb09ac0ce805d01de087415881ae80bb0874135819d01de0894060805d00d6054405a81b10176050a035c06b0dcd03060ce80c0844b0874135819d01de096c05d81af83c60302035c19d04d606bc035825b0176078a0d7c21d04d6067407780c189ea06ba035c21d04d60674077806b09ea06c2035c05d03a209ec10e826b000a03040ce80ef00d60514238855f0afa095406984150e121c3437f870b0e22151c3ee86010eee1eea10ec26b000a03040ce80ef066219cc05d899d000a030432841e1844a14ac10e413d81de067413581b1027609ac0ce80ef027a06ba0e7c69108f504f60ce81e102a204f413584ab03c6125c15885570aaa266c123415384720a720a1c34d01a503be00280c104d6010c0a185ec816b20e40f587b8816715dc3c0406b82a6073c0d8405981de01740e1804700b202cc05a822b00d511c6108819d04d6097413180ef0286001406084708357067400280c104d606ac2f6825b008602ec238c1e3132906ae0a181ab00ba11c407781e288e3067400280c104d6034c33982bf88360cc20e7c4e7133d06ae0a1819d000a030413589948287067400280c104d60844021803b06620a7c3de84710ce615fc07782af057e050c0e781ab099d242e21389508dbf1bc437686f50dd21bcc36f842706060254485499f89f20cc24cec1e3035d266e1e583048d1315c4150c58f069a1642015c02b10350276149809c818309ac06085810d120a823f9c07b0fe518ae039862a933314841a3851c932f15f44b24995921a06ba044c2430111264e02081b28d57042c01380a8855b011435541fb85be0b640fd82ac932314ec2d6498f8ac221a2339c57f0ce526360cd81ac93171604060825e8247163c09189898816261e2708330930b15844b087af0b1213644c1c3e50f0917e61fd836f075a2172287c499092614ec23787970a1e05ca088c5f90221260613d827d0b5a15f4380469d88be152c0b3849f091e1a8c34e86250dae25fe3e587de81db128c07649718c8a0c5a486c4f50ca123de1e48245104d21363f884070b19200e03c88f686871524486433589da0d0a0dfc3ef0ac2162436187770a520eac316836f0a92109c364865f070a1b34343884d10d206fc2cf80e1088610fc028833510052436213890c92db0ed44b8444f8a92113a487c49d12d91a4e13886928e631544487456f8a9e1cc205bc56f016d23562a688d48b330ed42cc47c987561f222f6c2110bd924d61d6893481cf0aec07340578976015a1b8c56506e11fe624e87f892b713ac4ad46fb89e61bea421c0270046210a4bec7930c4a17ea47bc3fb11ed25ee305817e92f3067c13148f1812a0ecc47847d58ace09f43ea494b82ce252a489c45f093a11ea46ac62d0d32244c1d2429d853a082c11744a9895223524bbc0870011234646883848b2b09d420f859483cb0b5c16c81e502291fd603c87f490c71274431486b893a117c435497586b21112365c49d08be1b2a4b9c2e505d61cea2ccc45f093a0b9c49a897308f9113e21388690a5e0e7a226c5610b31018e227844d00c525ce3238694900f0e9c27e880692e3153c181809511de122a4b7c0f3086d25b61f7896d0ff120f63a08759107901b605f806c92db186c2c548bf917e0e924b5c547051614042cd4387820e0fc41c3496980f20fec42e49678daa1d642c24965855614342d54387870e110a4b1c10d039123fe218857b0b591f560ff87df0faa162217fc01905fd21be1fd87428a0f041c2b083f70edd072e18185490762109c47f852d0a6621ba072c0e50a0d072601683bd0155050e0e481cb028525862b184d30b0d257e1c4853308f122ee23088ba925b0fac496495d8a62161a287c50f055616aa4adc4a50f55048e20f84f10b2504560918115008d1f3642489590f99133625284cc92b3142c2d480f30b550f7e45f839e817b02f41ef44d78ac6135c2c34957821a0b324aac3bf1299254e27f878492a320d44a7c6d10cc5253625e85548e930c0c1d3416382c6057c3a4494b894225262a78095076a0c0c4a483a50a6e14cc11188ed091d25262a786710cda189430c82230a6a123a4a3c4ab127d251608683b907de110a421c8e50ba5015e1e2836506460c9c00c803500ae016446c845907ae210a4a1c10d10d202a42e386dc9283091c2ab493f8a16))) (q (q (ReplayFast.packedGroup 6 0x1cfc240452d86c20be226fc69908be218c40886a681070fe442b407f80fe020a25fc79909b60534463440987f6233c3b543e9897e1e321efc36f075a08921dbc4eb0e7e1ea21cbc3e70b110dee22f849f10f5003e007870886b7048c371433b8f461b9a007c5970582003c19d41b5836a06e449b43418ac2148429184fd09a2259c2cd433f8ee61f2a011c07b00450cee02c833b0e1e0fbc2b086c486771b84387842712890cae0da804484ef16442bb86c683eb128c3f7404d83ae03b2007c04d0e1207d4373832b001e0a24081c7a30dfd003e08186e307e201e408683b9058e18cc31a86370be21d042f186870196003c1c5410384de00be0868103058d003e007802e83eb0134384832b077209dc371807903e90ce603c85e10bc617c43a0863501960e2c16682c7117222d4007833f03ae00e213bc26f04ee1c0414186d3020718c43bb81028657013438481230dc601e41dc81f482471684091404d80b21b82017c3b90716111c055804d07d20c4c1ad802f0b9a1962157c5770f6d098e15781f30bb5008e01180aa84770cec1a0847e80b301643884143918a050c49442139326166a0efc45f047506c61bc891080b301640d5c2450e990666481870c823f077c4c6405980b21c22043c6db0db2191c30c8086820b1f143ef405980b21c0a043c3b109420c0c1ef40598dce0edc02c811f0dfe0a2438783390dc501661db811f0dfe0a2438780590c621ddc4c74059820a0edc08f832b0dfe0a24387856101861b4c02c870111360b1440781db03fe0a2408184270ba61b742b585eb0c1a1894313815f0f8e092c1268097033101662b086f7131e1b543ac81ab04d6021402c8395072e0f8420d8409057e16142bf819f09a2084c0048041003a06c202cc1ab04d602142a1853d06f20dec1948009010e0104198819f04c6016439a81ad09a2007430f8584865306ac13585430a7a0de41bd800904ba021c0cf8330833302e41948198876f1b9c1958105023e0edc380871309be11bc37144df8e0220741bc81030dba18e444c86f7114a164a1dbc6ff084e0a2439783b70c6225d424643b7913e1b8a19cc10707ee1ad2186c33906190cae38186e7020a137c195842705120edc44f863112ea14b21dbc3f10512041c35985550e1a12ec4ba87050cfe0edc22144df8dc61c1c21384df06560a2408286170e1e0fbc41a86d50db61d0432386870e1a12ac1d5836f0ad210fc1c2885506aa211230bc289091225d4184865b0cfe1c3c1f783ab06de15a421f838509760d5441f456b8ada02743ba859c8ad30eac3fd452d8d661c9a292c2770dee16843c844df884e0cac14481050e5e1c040ff856d0b3a1b7431287df091b1acc386447b860a04ea227c47b0b21084e10980bf12f20cc2195c11f0dfd07760b3848c808b011430b81dc85db053c176430d8656137a082c3c302090b2e0b386ca820b041438441bf818e0e120b1c4b30fb1041638186e7037e047c4cd83cb07521b8c4ce82cb020e14943908427109e1c9c09d87250946227c31886330c6e1d3c31687770d1e1a1c04c8869089e1f2c082844502c614b4186814f08f9149644f86370d0e109c3bc42cb820e1c5c38a83f1084e0dbc221893b0cfe1a2c34085690ad618b43bb86390e82215429282cb070a0c0c17188c28d6b1d7c3e841bf87861c241e581bf0752047c38e86eb0dd21bbc14487670dda1ad437986f48e3b047c0df871d0e051fee14487050d6a1c3a09dc4a702751c7637f83cb0512109c1d48705109e1efa0dfc7090752047c1e5899b0aa61c0c0df86e68de71bb4379830310aa1dc436b887d10d21c042af826f024511ee4c4858e837f1c1c4ca847b05121c4c0df871d0e5f09bc2bb81238246164223dc13b0e0a122423d86b50e162084387827784ee1bda23dc6b50e16128c23d870e8d6b109c1f787fb131d11ee23d85a18ae61cbc2d0447b85ce0dbc21385910b1e0f8426887fb070a21a4330852d08f504ee23488df092e001409d86b4932b26544cec2890dfd265637f84270e1a213c3824163843e088404b8162932713f44bfc15d0931208625182e703ae053416286310c661ddc34787ef119a11f41f683e30a5a2082176c2ed08f925d63a7877712fd1c4e14482830e25141e37185070e1d2076042881c91c312fc470491b90521242477c6cb07620c0c477426d84da1bda2c9c0850b2523861b38326823f08fc08f8558820721f438040f7917203dc1638103059920e622f849f11c1164e20e82770d5e164a09fc20b027d14e60f580468477186429c411f907208ec3a641138226047a3cac45f05ce1e5423e48398e1220e41d487110e1a1b9c11f83cb07861c14383842706de0c0c1cf866712331c1c385810f85ce240207dc561084e1f443b789250d9a03ec08786870f0a0d5c21f47bb8aee1eea0e3c2c5058e076c088413f838e08dc09f825c838f08dc12e81c702e9020e0418008820b04144ba410383b6221207bc0f7020616ea407c28d101d215621389188fdf0b9c347874110aa1fba463c61b08fd20e611f87669043166c28188b90e96231a3fdc36f0daa1b6c3a0864712351b4600e815a88df227c368887c857f102415f416f88de05ba094c5490e2104660948119008d047e08f80468f7709b42c747b98ae216aa030c51b00c214720b7c16f092d1ed6255879f060a) (ReplayFast.packedGroup 6 0x18a43a0824d0f1e019c03d85b282d70eec07f80790cba1e3a0b1c70511f61c32098c00f00d601d409881598f3e1c12098c00f00021e8c1dd86ff012a24d433886690c4a1d043e3878f0e0201e4098414783fe25f2088c26d022102de12286e080d71c2c035870e81070dbc3c780b70cb501ae0a3800f0002056438686ff051201d42b084bd02ee1e7c2aa8705060a0ea404a82e7042618bc215842d00d6020a0adc74f0eee07842cd815d09fa2472041c2890ac2020c31886330e9e1ddc3ac883d03c2166c4b083f90379020e14485610fae0b1c0da808282b324843864147828e1bfc00780750f3e01a438241478f46000205bc3030c5a20cc26f4075801e000447b86e080370eb43c740018dce003c00087ed001e00041e2837f00ea0712000c00f0036165c1bf814700021c1400d870b001e056c38082830ada160c0b185250dee1b8c05b815882c70a0c2b682e7094600b41dd800f0876075c0a680ed0c02180c30486050e821a3c3228635111211fc18e82c3112e24c426e81090cae0d7205bc2e7094600b41dd82c1018601e446b82790bbe17842f281a301d21d0434785fd071202dc0df831d0a6e0c34262824a82b70b9c25183bb0aee0484371807911ae17843a0868f07161e9c4af414782c612cc275873f060a120c240801d05f20cbc1b083350a4611ec0d4816f02b5000600786e107921e0c00d800f07921acc386800f028e1c14000870a82b313cc39e8790800312840b3828905ce117c09986f709e61eec380856d03fe027430e86210c521a3c464861904961fe423e82ed03ba06ec26281490001051e3f486fe8267117c0eb814d08e21f72088c6f7049215dc3dd8277054213a408841318dc6048620b82ae8223100c198401b80361c3a077c32f0669020e084804480eb0c1c1b283c50976204c1918327015e0bfc42088d88037006c373406b812a0a242b0806b0f3206d40ec86c30b761d3c2ff879303c208040b540698512158449a86710cd21dc431c87590dae0b1416387af0fa220d42cd896b009e130c041401b801e1e7c03a81110956027c160894109560c140b787050ac2003c1bf8555003611a4249849709fa01a42cd86dd0daa18e43ac86d3058a1ebc37b81d109a21d8429187ab02b214b2034c4ab0aae08b4113815d01de1b8c141870102421bdc135806882430dbc01685610346075c09082e10262023c09986cf0f5e134436887fe8267075c31c860b116a1d1c442814b028e16d2098c3bb06e2075c145802d11ba1f8429a807300f6071c2da814702fa180c3ac883d09ae0fe448f412188d21eac24284d1028a161c497817c80370dbc18282170e0a03bc371802d077612ac2448561001e0dfc38584a305ce12fc1b886f7003604c4380812101d21ddc41a859b085a13f424c849302ba117410e8207040a04cc0a787f30c060602099c5b50b66183c12781bb115d04c625182e7097e1bdc1dd837106de03bc371802d0ac209241148093011e04cc31c8131116a0b1c45c821d0142118442e83f90f0904ce32486dd06320e7441a41318c72182c45a88b90ba608240988133030108a6135800f11ba01bc11486330c6a20f42f183e1015203d405f422984d60b1416381d101ea02fc1f08451068108762b085f50d6217dc31986d507f21b24162872d0b35006e13d82830e02082c135885b13160cc427a8361082a010c291835303c60bf405d811700360342109c6710ee2189436b821303c106f60de8502822301d404f800f022207161e2830700ad044603a8111043a1c14259800f0e1a0c0c01684a10aaa0ea42b080ef0dc60ce431c81c50da60b1437b81d109de148c28e835509fa0c6c40f859a838b12cc2aa83a90b2e09ec141828b051a1c0410582290dee13bc135885b038a262c1b083308453182c0eb867504510ce632486a30d9e236c17bc4d10f5d08a631c85c70c1622d409785d311ce24ca10ec70d0e0a05c64a586fe822301d438281110e19048601686310c7e1b0c45a889d11720c743e889610439044638582e7005a0eec24f845f0ac20dfc1b7830312320c6441d863f0c92190434c87770d4e18e43f986cb12d604cc45a88e681df0eec0b840d381fe01e429e876a80eb003c1bf811100ea0bdc3f6847a80eb0444259800f06721c3437083c90aba08fc37f807501de1c1203ac1670dc21584007843b09420eb44278423085601d4371812108aa0f84069858880eb0c0c3b584090bf21b0c17482e300ea1a6440c848e8223003c08884ab11ea1b82077c00f06ca1b8421d80ef0dc6034c09087d107c22362077c56107f61dac1a086cf03a203ba088c339001e08a438686ff0e16127c2a182c5058e04440e880f50e0a236425d836507c20d02088c49f0a86003c21d82e70ac20c0c16282c71172102434e81db01b7036c0884339851208a437f42f78dc20f2411f855a8453003c3f486e0838f03e4459417181fe0fec19c88d681a71b0c36787770c72071c41a406980ba082c0b882290e66262c42d8331082a010c27c82f7017e034c0348008817f017406b80d1008202fc00440a3805a060a013c109116a009c31a85e30c0a223405141c791720b1c06d81c68a870a24318874f0d3225d40ce839d10c914f62f380a48a6b042401487e08827104c2c641bf88f2257c29a8533037e0932204c36f075a102225ac4b509d6)) (q (ReplayFast.packedGroup 6 0x17a440440ab805a165c09480010ada1c1c1df840f076a02ac07a80ff08aa108c2ce86dd0c722264081c5250dc502ae2b682c7081e0efc31886350eee178c2ce80ab084601bc22981b10d5e0d844c3873881f71c140df80fb0e5e1b942bb81030542163c2c884e10df9040e088826c81f715dc09040af89e2261a043c04f00260a0c380828901f6165c09480af0aee1bfc105878311561064203838d010e0cc207dc289020603ea09ec6f102430efc2078739099e13c427085ec81f703ec2bb86f704da1e4208bc26f027903ee38280fb021a0446373870b094600b403e40fb8dce1c2c38484a3005a01f409080ff0dc502be0008706810f15fc34f407d829a03ea032c2e509b20c6440b8586804f174432a835c80271c3c013804f022e004c491802b0e12165c38f85610dfe0a2404a8427015e21a2017c4ed0901004e08b8027009e00bc3c480130dcd00ae1da83b30e45004e2b08709021a0ecc032842710d21c1438686dd0db600b418184a1010e171c32281a9063200ac0b281610392004c473406585160a34384810d0b2e0bd4382870d005a01f2017c117037e009c02780650e020a0c017870880cb0c1403280810752027c4ce81110369020625384690926241c46f8483090a0e3c1088080822301944ce85610222109c43486dd0db6189432387310dfd0446391871912961ca2040c4cb0a8a1604179407d884e0c0c250808100b2072c1ab835912a5019618285970222129c234816f092613f403287090252242a032c20b07520dfc2b081790e12043437187050dce00b421385290dba1b6c2e3868712c602a4222806f00ca022c1ac88850bba01f400587c1001105e63848561084e14a43c387648223165c17a811112161c22088c3a90b2e0bd4384810d0e0a1b9c386802d0942109c18181cb0102016427f8357022103de04a874f0c5a03da08bc1bf004e0efc3c1404380860e52088c359123d009e013870e81f7075c4004027804e1c2a07bc93d0f2502be12a87730e61020641b83e50cd5016622286850635010e27380810011009e0218027037e0164027809d8dfe1c241448095068501661df894d0dcd010e19d80278e0a027402781bf004e00b42b080430dfe01643844043815e1c32013c09d037e03dc02783b50a920c14251802d0dc61c3407d8145029a053c0a486f7095611b405782bf0e120434213895104f60a0c1458701041609ac4c5833109ea010c40287e704c609640e880d50fc201bc01388e681f70ed42a484a3005a15840578709021a109c40089510ede07540ed828d07e60f944c2891f0d92134c23081ce81ef013c06183b50e1a02bc38484270a0d02be1df86b2813b1c1402781bf013a151c05783b50e12109c07d8950815f00b42a3849f08be15841bf843b077e0ed418181110dc6104405785870b1211dc26c831901ee18fa057c303093e1b24057864301ea232c18d411186060ed40a4814f01fe02bc2c38961125a11dc26c864d11d224042da808f074902be36186cf0d3218e40bc8130813b0274382802d0ac2127c2a383b506061c2408684270396061c40089510ede13fc1f981db123d02761df8705005a10ec24f845f06fe165c1da8303013a1b8c20880af022203dc31f86c3063625841aa83ff08b6114c1e78117087103de2a3862d0d3203dc24584ff07fd044617284d9066e21fa07bc3d106ea0e7a057c303076a127c22f85470ac207143e882e105ca1b0c36783930c5a1ddc31c836d12d622d41cf842b015d027618183b5005a127c22f80ff100207540ed809d07d60ff405785df0c0223ac054818102c2239a057c5470d321ddc24584ff10ae247c41a409d81fe0ed40168561038a1f4417586c30d9e1a6431c85c7026203dc0548161110d016614480950351013e370804f0b2e0b040e38782809f1b840df870b101a165c16081bd00b2013c38781c7091a0b042cb81bd00b21d5c37386ff081e071c0b3806902221c0404e86210c32055c382881309760f1c1b280af064d04462bb81110e72075c26886bc809f23dc1608597038e123437387e90dfe0a242a5849f0a860b140ed88b9087603c4382815706061a6c34e8759085610b402787d112c20ff43c241bf837e1c1a0e3c3c90252016207dc28b09420c0c0e581c709fe0fcc07d41c78606072c0c384ff123e00ac3fe8926838b127c22f847d0c3616220dfc001037b165c09440db89b211e2027c2c7058a013c06d40fb876203ea0ddc49d0f29056e2a7815a82b30eac0ac40fb8a9203ea0dac71b0dbd06a61d98942831315444be418787ca249205fc26b017d021e2a6808682fb15344774163850611ba0adc49f03b905662a4885482af154416541478a9a0f7a019c03311c104c62a686ca816b11d415840758aee08aa034c0b5060d019e4728220801f03fc03c80a48003003c000806700d201d41db870d091a1dfc05a8187095101d603a800f0002019c3d180690e1e1c3437f8561012a1dfc3c48289016a12a40ad81870d860bdc3ff40698912000403384b908ea003c2cb837f061201a445383b7096a1cfc0ab80ef05f20f14409818907d101a60078159001e000438788f70dc21e8c03486fe80cf019c385406b89e61eea033c00f00d60004098816311ee1e8c37086ff07760a2404a836f02d61b8c09087010ada07fc3e3814703f21874231842b085a) (ReplayFast.packedGroup 6 0x44433c40278f3e1c14250802d077610ec0078001058e0b1445a80f903aa16fc33e8303004e18fc320862d0eb2051c07d842e804f0c6418d82e3004d00ce0198035058201a44a384bd0a16034c130891d0e6e14ec0b687bd12b20af2019c2c1013e00cc01a8037878a15542ac84c1048d00ce01980358dfe00dc3844033801e000437f843b0dc61c14386894b00721b9c38084bd0afa00cc15a87bd0e6600d42d38736818712ec2ab40a181ea0dbc2a68303028e0e9418d842301420d543a183e108ad00e62a8803880c71f7c47688668073159c1d7836f012a07fc11081f9031218743148741049600e4126403d92ba1e4a01ac035080a1d4a01cc3d301be132409b842f0cee24c41ea4037801e043414882c70a621d4201ac5a90a120cc420a88a880330004388400f80021c4400c80010fe20ebc1b7827b0b5a108c01a8709021a018c37180790f3a003c386808b0a9a21d2007c0630032027c1bf800f0dfe00d401e86e70e12043413d80010fe216b43dc82c10f3a142401b820d041e082c0048701001609fc01c84f309e209e419883d70b2100e613d87090dc60fc403c83af06de0dfc2c7879b04f20f6421081a3066600e433288728073171c2f980fd0071018e00c809f06fe003c37f8035007a1b9c13d80010fe216b421183af00c61ee43f885250f3a142402b870d06621534205859f0b1a19a426888a70d1e0dea031c019013e0dfc00786ff006a00f400087f101161b9c13d85ad0f7214943ce850d0a12048c0eb870d006e09bc0fe820d041e1c04004827f0016015c198840b086a163402388a70092117c24f814d11ce05840c9817f0bb2180a02bc4f1083e1e6a01ec23d0aae156426083cc806b006400786ff04f600043f885ad084600d201bc5ad007a08da01ac8ff0f720ebc1bf879d0f3e1e8c284870d0e0a1b9c1988147005a00da007c01904f609f4380800f0e1202542a880010fe216b421187f700f21b8c13782af081600d2007c09500021fc41d785ad084618bc33885c7001e045c371403d839a05d400381410a8a0f741be401980321c3a01ac6890b1e212c198401980021c4401a857d0af215ec2af80190e121c04198810d07720fbc13f828106661dbc2c486c30d9e1b2436680e90c72197c343862b088e0b34029836f0f9210942eb85d310be1eb449885ef02f100d61d7801904f61c2408683ef006a159c0da403582421c0410580190e120ebc1b7827b0b5a16ac211850b128a00d4386867f0d16153431686390b3e022c118823d0dce04fc0d78086806f0c0c2a6866d123217f430c81b0806723fc04f85ad0b5604f4211850b0a120ebc38683090662153401b86e300f20fec47e83030e0a015c1e28032806f0ebc09e80c3082a049401b4019824209ec00c857d0e0209fc14088ff0af20cc4199855f0a7610ec3cf80690f460d8438286e7077600b41b789690dc605bc21185a5007a018c084802701a6058c38640d3895620c2031c02d077614fc29d82cd0c6218d431685e30c0a051c458870d093620c201ec1d103ae147c27a86f6803309ec1d785ad084616ac47f85090a160cc4386801901ea03fc3718415006f236438281470cd219b434785fd006e134427687f90e1500de2d5850b0e1a0c0c09e88ff0a120cc4371803d082a0da40df83530dce0b84250864e803309ec09085ab0a161c342a6830911fe1424198813d06d201242d68423042e000404f80190ace1c0401b808b01c21a4c14d823d036e015c1668705026a18c201bc3af0846034c2cf86e30ce2049420a803d0c72171c22d82cd015207440108062803316ac285870d11fe1424198813d06d20ebc1b785ad0846027c4b486e3024a105401e88d908b61c140a386710cd218e43ac82cd0b0e07442688063037e0d4c00c80368243048413e86fe8243048437f87010afa09ec2d684230e1204341f788e2836b1afc3b741299262239409485f482431c042be81210ac6159413d85ab11fe142437f81b504f60a1414381bd0f0906d619983308243048414286fe8243048414386fe82431c042be82c1013e09ec00081c5036a091c09e80490cce048438541c584f61c042be8001036a161c26881bf8b5a10cc09e81e7097a1aa20dac27b0b5a108c0da829b037b012409e41b58d8618b4317416f86c210540b741b189da12cc46d41a9893e20e40a6897b0d2d05e605c819704a105be2d784570a1a1cca0b1c4a1060620b40a3413d8b5a16ac2198672826b18b40a341298a4e04d411140d381a614bc401412181f625843c283f909b2162a088c75901f616242c5883d0ac60cf42dc40fb8aca0e5a077c8bb08f9016e02d88bb08fa24e423c40ab920a120a02dc3e7116d013e03f80be806b01e41c34017812a0ecc213804e802b0f0425b82f1064a0c8c02d8035002e00542a04001800203c40df409d8c6218cc3a787590f8a1e4a043c6e304d61bda027c2550f260cfc39840018002013c04387a30139021e0df89550001004e25885548003004c04383050b2e04a40008707015612cc359895b08da0e441798575115502ae27584b30f0602ac2c6874507221f4a055c53b0ae615d40778330810f021c009804f01f61c0438285970252000405586ef02221bc44a7887c822310ec1df840f027a15cc2ba8121066102ae0558111021a1c22088c70902c60444081412186c2)))) (q (q (ReplayFast.packedGroup 6 0x26604c85a30a6621b204ec7550e0d026e255850b0a1d018e18180628133224c2d1407784e61e42022c45f02ce0112038c45f05ce128c23887da80db12840988829030100ae259802a8063128c3f9868f0e8207d442980730061015e03d86ba80ab0dbc01988770bc1012e25080a2808b17ec3128222808712cc4114041815600ca01cc3ef0a961584213836f002e0254471862f05320a5c08586710cd2174c31287410eba01ec0944037884e0e9a019c07911e1007e13e86a4803b0364328400d855a1412001c00f0006003400e86ef0ae2165c279879b0e72213420c83310a1222f44b787b8803b000c00680cd0b2e12f427981ed0f4a1e6c426851d068a1424198400d801a1b9a00cc6710d462452009c20b00ba09ac42d804308360f6a006c7a3019a00cc00e806f019a000c007809f0afa1bfc38780190dc6003413d80d30e120fdc00f400d8dfe0b04009800d0e11007e04e889e801b0fdc1d980ff0aa225341e08705060a12f42d6826108461c342218303001a19fa00cc57d00ba09ac00c82b70f7a026c0f5803b003e06b40aa806d0011007e135819f04a60afc00f401d819a1c3c00e803304f6000c0d1800f056a0adc37f80470092015404a810d07661f8c05285df0e9e18b404c832b03c10076066801d00671c044aa86ff0e1209f40ff8510803b033400181a3058215f437f80190dc603fc0098709076623c41fb85df0bc2178c3a7862d0be218d404c80cb113e0b3402582850089004e37f809f11f20efc01b8013093612e4382870d003a1c2a00cc05d04d6173c01980390032002405f81550082047c06a825701ca06b201cc05d04d6173c15f8009033e0554020825b035a047c05d85388067017413585cf12ed007622f801c805f18f417740038dce1e8c001402185e600ba001c0030dcd003604a862d00660e9c21189808007003400186e30dee1bfc06680a1097a15541e08305075200e407f85970ae2154404a87050e16015c2ef86130c6219fc34688f1015201bc03b8071004200a405982c303a2074c05a870d0a1611b424c851d133214842d4815d09a20cc41aa842303c20f3c1cc84410c460b841fa80c70c8e17541d387850622230205ac07100ee02542a8845f093a0c0c4a4815d02d206342de85b5028a1ab42dd8429074e25b4338850501c6135426380c5034d02ce13d8285050e26043ce85d308461c342d8816902f9015e3828095060a1d3c316805701be0784285897e80af154413d89810f3a108c3a4870c807312e4015c5550df6165c275803d109a11aa006c70f0dee028400686fe803b16ac05e85ac80071b9c3d186ff0056033405987010ae21074059803d03fe09f42c682c10dce02d4384810d012a0ecc3c988150c4607443f280a5015212f4078805709c201bc010833107320de417d80390006001400e8215031a23cc0e68473057a1e7205ac571013e0efc01b8013099e1c14243870d06da02543c983b506061ae201ec571115500ae37f86f7016a1c3c006c10d001a0b1c31886330e9e1d64066802b0e16136c01e402b821a0b1c318843b01e20c1401584cd01bf1c1438683030065003606683b3012a154413e87010afa0a1c142827b021a03c44c085ab0846142c00684d70aa21c143868303030e0e9c338862d0c7219fc14e8142801b0ecc08686c30d9e1b3431686390b8e1a1c1d38957014a02a422281d9001a0c3c2e540d392aa1c1a066c00f0e0d02f621184fd12d902d600782c1013e028437786c10de1028600780558e0e25543844039886a02f200cc0190dcd00c61f683e3070603ba00fc0d500aa034200cc05d0b9e09744c5825f0012066c0cf83310176010402381eb02a20d1c1a5867b019a00c40aa801e801f003c00c402792961c12011c12f03060594473400f804e1c2405084bb004e02d401c80230f46000407f800f0dce1c3c1b787f101a621e416140d383a2075c37b84f30b1a14742918509068a0d9c19882b907b1028601380b5013e0dfc01187a3079a1e0c05040b5804e008c03c80ff001e1c2416386350bc623c437f40698efa0b1a013c3af004e1ed403440ab8bc21d0401a4069804e008c3d1879f00d2028638280790dce235c2f0874100361c2a034c79f004e0dfc259806909d613dc050406989661e8c01186e70e0a03fc00788d7005a177c2f085e50bc61a643a085fd0c6a0b0c0eb80350e5602d446d403580f221ba013c001004e1fc4011837f0f3e00d403484eb0966028639f80aa80d31bfc04a870502d61c2a013c0230e1e009c37f403589e2104a013c36f012a200a011c0a100d21c241dc810d0dc6000401387f100ae040c091826f0e02008c20583310a1222f42d582bb086d008e3d186e7001e075c16186350bc6008c319868f0c2a18c431680010fe21e6c26888a7029a0dec0d2870d032606443ce850b006a0ae42d4830106de012421188e70741028601386e300d21c24091826f0e021bfc0ff810d001e1722034c0270dc6105c3cd805709c20cc4218878b0a1a145439984568067154407b40278e1e00cc0138039801e1c240868291058e157c2b386370e021a1c15986bf1289009e0198069006a1e8c37380270e1900d625587a0804f0dbc3cf8705005a0eec21d80010942009c181854d0c6218cc31a862d0e821d642f18643028e0e9407d80a10632024c3f5842f0706) (q (ReplayFast.packedGroup 6 0x1b9c016800d0e0e003c38180770dee053401886410c220c0404d886b0d2a17143fa80a1816a1b8a042c76300fb04bc381400d8e1e15c4006870300fa021420c882a80fb05dc08885710b2e21344a586ff0cde222a006c1770222117c01684a3077a1c3c2b88597021a01f4042884d09a213cc37b894b0a9a0c0c0eb804d029a180430186090c0a1db403686990c2a191431a809302ca122c0d280290586003414d408581420cc203ec0010e2210643cd84fb00fa1bda031c141009f1e04027405d8a9e04d2027c05d0dfe1c2c09b848d010a1c442aa894d0ab21b9c1218703018e013c38081ff04fa018a027c1670e1e035c37b845f093a15f42d585ad09fa144c28b850d0a121464211815b0d461a6c350860b0d1e191c34380f30c960344082811b0dc6044c027410587c20f64198834f036605140c0847d06260c5421f40d1884603440b681990662051c0b4870681e715f42d584fd02b6059c38780d7010e0414079811b8d361d64351863907ee227c49388c50b1625844968285023504162d584fd02b61a84323869b0eb21a8c31c85ad08461c3c1ec83310666051c3838169113e249c4628961125a0702063c711129a1b9c2aa81370e16123424e87b90fe213f4289850902b6163c3cd86a307b21894198801f08321c04383826d05ce04ca02ec70b00ba1c3c2aa86ff026e09ec24d855904861c0c04f80b70dce12340b3806303fe1c0403586f703ae05340bf40858002021202ec05d010b1f0c381405d84f61bfc385813700021c44246894d0aaa1b9c0b3805d01ae1bdc06380cf02f20212067c19b00fe05bc2d3816d066213d409640c7819e031a06bc1d70351033e28b816b02ea16a445e857b0661031e03f80cf02de0f5c2d381e3018d033e13d81a3025602163de870103fe018a03fc4e303290176000871104f606e426884db0dee02141f087d50e021ef40f98105113e0b1c371808701ea017401d873500fe033a042c1b909b61bdc000871104f602143ea8701056a1ef406b86e3113e041631886330e9e1d6408240d780ba09ac089803b00fe035a042c49d07de0fdc38386e3010a0e6c17083b102ae0c0c42786a1087a25c20dcc45f093a0004388827b121e1c1c0dc83e107ee1b8c042839b05c20ec4181884f087a21fa0dcc49d04f61f542c587010d861b3c36487bd0e9e1a6431c869100921f7c0ad88c5058a244c45082030372174c0a785b083970ae411741378f661c1207ec09506de00e402087110dc6259409e87010ace07fc022813705a203f20cec1670a9e088c0ce8201052e0a6445188431265005637080150c5e1c1a070c02d0776128c173830b060a0dbc04a80e111ba057403d807303c218743a0868f070a0fe402d4005800a035a050c509014222f207bc0f701be14743e7812881e703440cc40a18b5603cc05040db8a660dcc06d805a836f049c16f401d836e00b40ed801d053504463df80cd01f203ea072c1770616252c072813f0221072611c886101d6155a0bdc10f028e108c2d484fd122e122c21e892a812f05ec30840078aa218b434c8007106e123c04b8818804b128418181670aa20dbc1c2865b0cc218b434c80070bfa20dc2478097062e0c64233846506ae009439d41c7880e15d41bc84ce837f0aa43cb81bf0b5d046e26c878481a304ac08d8046817702ec068415f86ee025c1d140bb81761f3a071c15d04362424071408d8a6e08641d1406791ca019c10f808d02be16c20a1c1430b1907162d581790571065628488bd02de04b2025c74b009500360ca800c82ff05fc0e1c829026104b60f1851e823b0474096804683830a143c240bf84e202fa0dfc57b0141064e09381930341031613280c505ae04b414f41bd82760c120dac16510bd067e0b581690335017e0cf805f0335020e2a68082808b153c02240898a9a0222010c32d004100662a6801880530ef401441b18a9a089201bc549006d06b621d8420834f10ec1b541a388b21c220d0c4570e11067e22a87088337114c384419988b61c22095c12b0e1104b609687088237046c384411d823a1c220c9c4050e1106462018708831b1004384417986d21c220bac44b0e1105be219870882db10c4384416b86c21c220b4c40d0e11058e20a870882ab105c384415188921c220a1c40f0e1105061e48708827f0efc3844127824e1c2209ec1a1132e045209dc3c50e1103e607c830482070d5c1f9844681f7040c07d411f838218ea06cc6030d1e20e2069c0d301b2047a09bc0df0b5504d61b781df02ad04be0bb8002825316ac2d4851d00c203cc3de81c305720af204cc2410331004e1948012811315b414a8501013100a6014881a800f18b434c88be800b00140038088802f152c00b412581b2034c24241218a1a0aac2d7409b81361c3208fc4950e190206040870c822f11b4386411188f61c32085c13b0e190426256870c820714ac38640ff895e1c3207ec7cd0e1903ee49f870c81f31be438640f792b21c32077c4cd0e1903a6424870c81cb1e2438640e389321c32070c4970e19037e285870c81b311a438640d589120c22069c4a50e190336255870c8197090441340c790b20cc2062c2df05b207bc14f40bf84720a9a05ec57704d2164205ac275016a1ec422740b589e21652059c2430c0d02ae259888a814b12cc3b440a384861dea050c43b086d) (ReplayFast.packedGroup 6 0xef42cb80150e020acc00985ad0dc6108c3b280690d1618e42e3801d12ad005608685670ede162421186cf0b5a18e413d86628023000c09b87830e16128c02786e1005a001401f83bd091a001c381810d001a007c01886f7001e1c1c1f283f70dc6004c380801100320052009c2b30025007e1818040802b00543c2401983aa0594025889a802b04341de802d09a6258436786c90b8e1a44054805f1225004608683bd005a227431a85e3012602a2006c00f0e0e157c2be85790af61c041988333069201bc4b185e10bc61d6431a858912c2226c44e89271305001e0018137091a1e0c027804c800b000c3c1804f0dc215644a6802b0dcd000e00186670e16001438180070e0a0044387801f0ae21d3437089650dce003408e803d03921bfa008c003000a1c0c3df86670e16001c382849d08be004400a86e100321c1c2ab874d027e1b9c4a5854d06061bfc07582dd05ae039c0df84fd0a1a122c08a869b0dc61a3c3ac88390dee099441287008033001438180190ec61b9a00cc37f002a001c44887050006001438187bf06061534333870b05ce1b841d4894b12021bfc0a381c90846048408e40158006199c00387050f7e1c2c1d483c302821c1c1f782e706de153418181bb070a1d3432d86610dce1a642fe809710c500460018667000e1c1400287030f7e1c2c15482a30dfe1c042b381ff002a1b8404e805d00210056002870305521bfc003870500061efc3a6894b0dcd001e00180c2800b000c3df8003000e1c1400280118e9a1b9a003c3c10c0e0052002c0030cce1c2c24f83a906060014370800f0e0e04fc0068019021a00b4181849f08be0154013894b0dfe00b4181849f08be153429f855f0afa15e42bd87010662061c03280070d32122c43184fd02ba0d8c0e540078c621b0c44d889d12c21e12002c0030cce1c2c00f83c3028202cc383855f0701000e1d48553000a1c0c00186e1016e007c1e583c3133602c4056823f02821b9c382870701f61bfc1f7836f0942153c0b38303004a1f5417082e705c60ba4380870b000e15f430086310cfe004418984470b82041c21186e3130216b436982b70f7a1bdc04381e3007613bc428401182ce12843ed8183028a075c02186f68007001438185530752027c042800f0006091c383802b027e0f04088810d0e0a1284181802d00da00bc27e8019002202a446a85de803300a4324863911690046381810d00060214007870702221284181802d00da00bc28484fd004e15340118011084600642918355063618fc32186990d06122c248810308ca06d200cc70303a2078c15d85ad132215ec19888010042053c3854011805a0c0c250810d003201642e3860b06aa258c291801103a20612017c51b00c20d5415c875b00b1008e016854d06061284086800f008a119c0b0848b0d461a8430586450d0e060401183190206052401740458a9a239c0228165123501b6013802d0606128408684f509de138c198870b0af6117c020805580aa017c036888102c2059417588e680bf00b42508149029e239c0228165038501562a680a90bbe18b440388d4808b023c2da8022808301241ac82b90d7e0162011c0930b7607540114027805a0c0c250810d0dee06bc0eb86350fc220043028643029600a401140158e0e003c370400584721bfc12186e10ec61b9c00283c1004e0442002c2430dc208e437f80950aa21d8c373803d000a1c2c015855307521c1c44883ef06de0104371813d0e02159c0ff804501aa059c111861d0c4618a43a085f50fca191c3a1862b08ce1aac00a807b0b6e16d421284290bde0a3c05c824c808b03bc06f80d3063e0c84290811f0249001612186e1005608e437f817700aa1c141e0870706de025407e80410a76157c2be85790af61b8c380833103fe0d7c02280df021203a407f834d06a207a416982d5000a05ca02ac24302ee0c2c02a811111210156121804d8dc208e40b8403f8dc200fc09f8553027606f404287070e0a03ec373800f008f252c38182390dfd00fe370803f0dce000c0658702807f1234370803f001e1c0c11c86ff026e252c370403f826e00b425187070aaa123422f83b512960c0c2a686ff01ba1c0c01886f7007e15e42bd833102d6067c27a816f0b4a04b201fc04d00aa017c198816902d6067c067816f0b5613f4286848b008e1a8401f864510160d4a02fc16d031a017c15c85ac80ab14240e2807e809b144c2d4816d121900c606c804c80571c3c2b8802b08ea00c402a8707027e03c40a181c7015d0156387802b006215c4007870300ee08e437b86ff029a00f409b848d005a01c201ec177027606f4382894b013500c6387800d0e0a04dc1e08707001e1c0c11c86ff00aa0282015c5710e16229c259878300561f6401e8707001e1c0c16782d304ea16b41ec852302a20d140d6401f803e06ac373401f8e1e15c4018870301661c2c45384b30f06199c01587d901ee04a40a083cb047e1c1c27e87050dfe1534250830302ce124435186a10c721894323801f028e1c04211826d04de26040eb82c90dc502ce0bb8475009e018c1d483cb0786266c38287070166033407d87be81670dbc17384a308be0c0c2a6817a80631c3c2b880b30eaa259403b82430e0a1c1c08c86f70cce1efc0fd83ad06de1c2c0318275029a1b8c1f881ba801b1c3c2b883bd010a))) (q (q (ReplayFast.packedGroup 5 0x3400f86e1003a12f4373894b0dfe006c385866d0c3204c40ae81530e0215b411c8009005a0ef43b886d70ce2171c05480f505ba09ec434401f803a12f437380030e22151c00d870b001a018c02783c307520794383401d80361c2c22f800d093a000c388854700021c0c00e86e100c6013c05183a90e0e109c18182e706de0564417866d021e0d5430c86e7091607dc423401d80061c44000870311161bfc006801b0e16127400e894b0dce090406581f7027e2524383815d0316166200ec0030e220004381888b0dfe006c385845f001a12741858427129602544b686e702fa13f412081f702ba14844cc818f034d006e001871100021c0c3b180030e220004381801b014a1b8200dc0030e22000438180ab013e1b9c3c1801b0dfe0034185894b060a224404088710e01006e3c180030e22000438180ab0dfe00340a0813f0dc21c1c07280950dce026449a800b8ce2006c31287c70e010026045815d02c205941198235041e083415280090092002c4734007800e1c0200cc00d005a0eec0018711001e00542f080a9091a01440ce4007801a0eec1bf80030e22152c10b830b00021c0c1b783050032006c1d189350846026408586e70e1600b417388dd00f21b8c003870f02aa02f2003c0030e220004381837f001a0c2c1828099042e042c373802d06de0eec38582e711ba01e4371812700e601ec251854b000e198406685fd022e0c741aa81a10326058c198401b80061c440008703003200341dd854b042e19c433485c70e82006c38780350dc6049c00e86e7005a0394053870b00f601cc2518006803b0904060401b80061c440008703001a01d405e819102aa1394371870b00f2006a00cc0030e2200043818427007218bc387867104d2171c019835a801b006438781370e0a0f04383836f0276000c3888427001a1b840008703003a1bfc31786690e8221cc050401d80061c440008705111e1c0a00cc1370e0a0f04383800d0dc204ec001871100021c0c01c888f0dfd003e25183bb05ce1d0434787f3001d005601684a307760b9c468831d0c821d0434787f301b5004e01684a307760b9c1f083f907f61b8c093819906aa0c7432087410d1e1fcc06d88ad00b5004601684a307760b9c31f8011063a0f841fd83550dc6049c0cc401189460eec173865b0d1a015c007c0db0709003638283cb026d001e173836f070a0f841fc805b0d1a1a54316864507460c7421183550341001607686f68007000c3c1804f0dc20014065807c800b000c2ac80030f06013c002870b007e04dc37086e7005a12340038703048e00c437b800d001e0fcc008400f8e06003c3838217021a) (ReplayFast.packedGroup 4 0x1c0c00280cd11161bfc3df82430dc2123404a813f084e003404c86e7005a152c1d486f7001202a42ef874f0c5a1ddc3e387310e02023403582230e1e038c27e844c80131bdc002848d027e000c38880010e061efc12186e1019a222c37f80f502021b8c44a827b002d001600680030e220004381801d097a1b9c00f86e1000a0024383813f01ba05c2004c01d097a1b9c00d870b001e0534004400f801a006c38582e7003e1b841dd801d097a1b9c016845f093a220a004c0030e22000438186f703e2007c370800d0776001400e84bd0dce006c385814f001201e400780c50e02252c2b680830dfd003e00f86e1001a007425e86e700061c4400080468013000c38880010e061bdc0f8801b0e160014006801d097a1b9c00f86e1005a12742a386e311a6049c05f8123036e0b6c37f870f0aa609ec0b3801100261d3c34c8015001e00642b780670c060244280818300a6174a002c01f0dc200341de801d097a1b9c016801b0e16117c24e80030e22151c0008703084e252c18186ff047200140d88837006e14dc1bb808b0126002406481310e021a8c35080890c8a00a418c85bf0ba60bac17286530b62065c0a48138800b007c00680030e22000438186e1003a12f4373802d00361c2c338860b004207440f880048043000c38880010e06)) (q (ReplayFast.packedGroup 3 0xdbc46e807b00e601e4371800b0c5e10ac003856d03fe0a4c0078189029a117446980e102461c3a003c00500061c4400087030f7e090c00486e1019a222c37f8095000d003e1b780950ada07fc14987c70312187445d87410d1e08ec1c2400b80061c440008703000a033444586ff0f7e090c37080950016002600680030e220004381800501321b9c3df82430dc200b4066888b0dfe152c24683a900361c2c383813f01f2045c21380950012003c05380a900de03d408086e3057e005c438827b0e02099c05d82da801f053425185df0bc21794316868f0b86057c1d186b70a660dd4466897308f9002600187110002) (ReplayFast.packedGroup 1 0x6801b0e16002417380030e220004381800501321b9c3df82430dc200b425180cd11161bfc24683a9012a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1570341 : (runProg 6 (evenMask 217) (s1570341,get4 s1570341 0) p1570341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h28 h30 h43 h56 h58 h64 h90 h107 h122 h123 h124 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u120 := (R (R (R Z4030 u26 26) u56 56) u90 90)
  have good : Claims4 f s1570341 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u57 Z1250 57),Z2356,Z3508⟩,⟨Z473,Z1556,(R Z2588 u122 122),Z3759⟩,⟨Z771,Z1765,Z2824,(R (R Z4018 u26 26) u90 90)⟩,⟨(R Z994 u28 28),Z2126,(R u121 Z3150 121),(R Z994 u28 28)⟩⟩,⟨⟨Z141,(R Z1364 u28 28),Z2377,Z3577⟩,⟨Z547,Z1582,Z2657,Z3791⟩,⟨Z797,Z1849,(R (R u120 Z2910 120) u128 128),Z4105⟩,⟨(R Z1072 u69 69),(R u43 Z2192 43),(R Z3236 u64 64),(R Z1072 u69 69)⟩⟩,⟨⟨Z290,(R u124 Z1438 124),Z2457,Z3653⟩,⟨Z635,Z1606,(R u124 Z2693 124),Z3868⟩,⟨(R u65 Z853 65),(R u37 Z1913 37),(R u121 Z2942 121),(R u65 Z853 65)⟩,⟨(R u71 Z1161 71),(R u124 Z2263 124),Z3333,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z370 71),Z1497,(R u57 Z2493 57),Z3712⟩,⟨(R u7 Z722 7),Z1712,(R u120 Z2781 120),(R (R Z3942 u26 26) u90 90)⟩,⟨Z921,(R u120 Z2051 120),(R u57 Z3106 57),Z921⟩,⟨Z1210,Z2329,Z3433,Z1210⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1256 u26 26),Z2362,Z3514⟩,⟨(R Z490 u90 90),Z1560,Z2594,Z3763⟩,⟨Z775,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R u120 Z2834 120),(R (R Z4027 u26 26) u90 90)⟩,⟨Z1010,(R Z2141 u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64),Z1010⟩⟩,⟨⟨Z159,Z1372,(R u43 Z2389 43),Z3591⟩,⟨(R Z571 u28 28),Z1586,Z2677,Z3823⟩,⟨Z801,(R u37 Z1885 37),(R u57 Z2921 57),Z4148⟩,⟨Z1113,Z2223,(R (R Z3258 u123 123) u128 128),Z1113⟩⟩,⟨⟨Z334,Z1447,Z2462,Z3660⟩,⟨(R Z675 u30 30),(R (R Z1630 u30 30) u64 64),(R u37 Z2719 37),Z3876⟩,⟨Z868,(R u101 Z1936 101),(R u57 (R u43 Z3011 43) 57),Z868⟩,⟨(R u71 Z1169 71),(R u124 Z2268 124),Z3341,(R u71 Z1169 71)⟩⟩,⟨⟨(R u65 Z418 65),Z1530,(R u121 Z2516 121),Z3718⟩,⟨(R u71 Z739 71),Z1727,Z2788,Z3982⟩,⟨Z932,(R u120 Z2057 120),(R u57 Z3116 57),Z932⟩,⟨(R u120 Z1217 120),Z2336,Z3439,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1279 121),Z2368,Z3524⟩,⟨Z499,Z1565,Z2619,Z3778⟩,⟨Z780,Z1828,(R Z2858 u103 103),(R (R Z4033 u26 26) u90 90)⟩,⟨Z1025,Z2154,(R (R Z3207 u122 122) u128 128),Z1025⟩⟩,⟨⟨Z179,(R Z1390 u123 123),Z2411,Z3614⟩,⟨Z591,Z1591,(R u124 Z2682 124),Z3833⟩,⟨(R u1 Z819 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2925 57),(R u1 Z819 1)⟩,⟨Z1127,(R u43 Z2228 43),Z3319,Z1127⟩⟩,⟨⟨(R u7 Z343 7),(R Z1472 u30 30),Z2472,Z3668⟩,⟨Z701,Z1637,Z2753,Z3880⟩,⟨Z891,(R u101 Z1941 101),(R u57 (R u43 Z3015 43) 57),Z891⟩,⟨Z1182,(R u37 Z2278 37),Z3382,Z1182⟩⟩,⟨⟨Z441,Z1540,(R u121 Z2532 121),Z3724⟩,⟨(R u71 Z749 71),Z1752,(R u120 Z2793 120),Z3992⟩,⟨Z961,(R u57 Z2070 57),(R u121 Z3132 121),Z961⟩,⟨(R u120 Z1223 120),Z2342,Z3452,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1353,Z2372,Z3555⟩,⟨(R u43 Z512 43),Z1572,(R Z2645 u123 123),Z3784⟩,⟨Z790,Z1842,(R u120 Z2892 120),Z4043⟩,⟨(R Z1046 u5 5),(R Z2168 u122 122),(R Z3232 u64 64),(R Z1046 u5 5)⟩⟩,⟨⟨(R Z270 u5 5),(R u124 Z1427 124),(R (R Z2434 u103 103) u107 107),Z3619⟩,⟨(R Z621 u5 5),Z1597,(R u124 Z2688 124),Z3841⟩,⟨Z833,(R u37 Z1908 37),(R (R u57 Z2929 57) u58 58),Z833⟩,⟨(R u7 Z1139 7),Z2236,Z3324,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z366 71),Z1493,(R Z2486 u128 128),Z3696⟩,⟨(R u7 Z713 7),(R Z1655 u128 128),Z2770,Z3884⟩,⟨Z909,Z2029,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z909⟩,⟨Z1196,(R u101 Z2310 101),Z3388,Z1196⟩⟩,⟨⟨Z453,(R Z1547 u90 90),(R Z2562 u58 58),Z3754⟩,⟨Z764,(R Z1760 u97 97),Z2798,Z4001⟩,⟨Z971,(R u121 Z2096 121),(R u121 Z3142 121),Z971⟩,⟨(R u120 Z1227 120),Z2346,Z3469,(R u120 Z1227 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z1251 57),Z2358,Z3509⟩,⟨Z477,Z1557,(R Z2589 u122 122),Z3760⟩,⟨Z772,(R u43 Z1773 43),(R (R Z2829 u39 39) u56 56),(R (R Z4019 u26 26) u90 90)⟩,⟨(R Z995 u28 28),Z2135,Z3158,(R Z995 u28 28)⟩⟩,⟨⟨Z155,(R Z1365 u28 28),Z2382,Z3578⟩,⟨(R Z567 u28 28),Z1583,Z2663,Z3792⟩,⟨Z798,Z1865,(R (R u120 Z2911 120) u128 128),Z4107⟩,⟨Z1076,(R u43 Z2193 43),Z3237,Z1076⟩⟩,⟨⟨Z293,(R u124 Z1439 124),(R Z2458 u64 64),Z3654⟩,⟨Z652,(R (R Z1627 u28 28) u30 30),(R u37 Z2703 37),Z3873⟩,⟨Z859,(R u101 Z1932 101),(R u121 Z2944 121),Z859⟩,⟨(R u71 Z1163 71),(R u124 Z2265 124),Z3335,(R u71 Z1163 71)⟩⟩,⟨⟨Z386,Z1498,(R u57 Z2497 57),Z3713⟩,⟨Z728,Z1723,(R u120 Z2783 120),(R (R Z3962 u26 26) u90 90)⟩,⟨Z922,(R u120 Z2053 120),(R u57 Z3110 57),Z922⟩,⟨(R u120 Z1212 120),Z2330,Z3434,(R u120 Z1212 120)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1274 121),Z2365,Z3515⟩,⟨Z493,Z1562,Z2615,Z3764⟩,⟨Z776,Z1818,(R u120 Z2837 120),(R (R Z4028 u26 26) u90 90)⟩,⟨Z1018,(R Z2143 u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64),Z1018⟩⟩,⟨⟨Z160,Z1373,(R u43 Z2394 43),Z3596⟩,⟨(R Z572 u28 28),Z1588,(R u124 (R u120 Z2678 120) 124),Z3824⟩,⟨Z802,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2922 57),Z4160⟩,⟨Z1121,(R u43 Z2224 43),(R (R Z3259 u123 123) u128 128),Z1121⟩⟩,⟨⟨(R u7 Z337 7),(R Z1469 u30 30),Z2463,Z3663⟩,⟨(R Z678 u30 30),(R (R Z1631 u28 28) u64 64),(R u101 Z2729 101),Z3877⟩,⟨Z876,(R u101 Z1937 101),(R u57 Z3012 57),Z876⟩,⟨(R u71 Z1172 71),(R u124 Z2269 124),Z3351,(R u71 Z1172 71)⟩⟩,⟨⟨(R u65 Z424 65),Z1534,(R u121 Z2519 121),Z3719⟩,⟨(R u71 Z740 71),Z1728,(R u120 Z2790 120),Z3984⟩,⟨(R Z940 u3 3),(R Z2059 u103 103),(R u57 Z3117 57),(R Z940 u3 3)⟩,⟨Z1220,Z2339,Z3443,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1280 121),Z2369,Z3527⟩,⟨(R u43 Z500 43),Z1566,(R Z2641 u123 123),Z3780⟩,⟨Z785,Z1831,(R u120 Z2886 120),Z4034⟩,⟨Z1028,(R Z2164 u122 122),(R Z3209 u122 122),Z1028⟩⟩,⟨⟨Z186,(R Z1391 u123 123),Z2418,Z3615⟩,⟨Z594,Z1592,(R u124 (R u120 Z2684 120) 124),Z3835⟩,⟨(R u1 Z825 1),Z1905,(R u57 Z2926 57),(R u1 Z825 1)⟩,⟨Z1128,(R u43 Z2230 43),Z3321,Z1128⟩⟩,⟨⟨(R u7 Z344 7),Z1487,(R Z2482 u128 128),Z3670⟩,⟨Z702,Z1643,Z2758,Z3881⟩,⟨Z897,Z1957,(R u124 Z3098 124),Z897⟩,⟨Z1184,(R u37 Z2291 37),Z3384,Z1184⟩⟩,⟨⟨Z444,Z1541,(R Z2537 u97 97),Z3733⟩,⟨(R u71 Z751 71),Z1755,(R u120 Z2794 120),Z3994⟩,⟨(R Z964 u67 67),(R u57 Z2074 57),(R u121 Z3136 121),(R Z964 u67 67)⟩,⟨(R u120 Z1224 120),Z2343,Z3458,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1358,Z2373,Z3572⟩,⟨(R (R Z544 u67 67) u107 107),Z1579,Z2647,Z3786⟩,⟨Z791,Z1843,(R (R u120 Z2906 120) u128 128),Z4045⟩,⟨Z1051,(R Z2169 u122 122),(R Z3233 u64 64),Z1051⟩⟩,⟨⟨Z287,Z1428,Z2435,Z3620⟩,⟨Z628,Z1598,(R u124 (R u120 Z2690 120) 124),Z3854⟩,⟨(R u65 Z840 65),(R u37 Z1910 37),(R u121 Z2939 121),(R u65 Z840 65)⟩,⟨(R u7 Z1145 7),Z2238,Z3325,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z367 71),Z1494,(R Z2487 u128 128),Z3707⟩,⟨(R u7 Z714 7),(R Z1656 u128 128),Z2771,Z3885⟩,⟨(R Z911 u90 90),(R (R Z2034 u39 39) u56 56),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z911 u90 90)⟩,⟨Z1199,(R u101 Z2311 101),Z3390,Z1199⟩⟩,⟨⟨Z455,Z1553,(R Z2563 u58 58),Z3756⟩,⟨Z768,(R Z1761 u97 97),Z2799,Z4011⟩,⟨Z973,(R u121 Z2100 121),(R u121 Z3143 121),Z973⟩,⟨(R u120 Z1228 120),Z2348,Z3479,(R u120 Z1228 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z1253 57),Z2359,Z3510⟩,⟨Z479,Z1558,(R Z2591 u122 122),Z3761⟩,⟨Z773,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R (R Z2830 u39 39) u56 56),(R (R Z4022 u26 26) u90 90)⟩,⟨(R Z996 u28 28),(R Z2138 u58 58),(R (R Z3179 u58 58) u64 64),(R Z996 u28 28)⟩⟩,⟨⟨Z157,(R Z1366 u28 28),(R u43 Z2383 43),Z3579⟩,⟨(R Z569 u28 28),Z1584,(R u120 Z2674 120),Z3816⟩,⟨Z799,Z1868,(R u57 Z2919 57),Z4134⟩,⟨(R Z1098 u30 30),(R u43 Z2194 43),Z3251,(R Z1098 u30 30)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u124 Z1440 124),(R Z2460 u64 64),Z3656⟩,⟨Z657,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u37 Z2710 37),Z3874⟩,⟨Z864,(R u101 Z1933 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z864⟩,⟨(R u71 Z1165 71),(R u124 Z2266 124),Z3337,(R u71 Z1165 71)⟩⟩,⟨⟨(R u1 Z389 1),Z1528,(R u57 Z2499 57),Z3715⟩,⟨(R u71 Z733 71),Z1724,Z2784,Z3973⟩,⟨Z924,(R u120 Z2054 120),(R u57 Z3111 57),Z924⟩,⟨Z1213,Z2332,Z3436,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1276 121),Z2366,Z3519⟩,⟨Z496,Z1563,Z2616,Z3775⟩,⟨Z777,Z1819,(R u120 Z2841 120),(R (R Z4029 u26 26) u90 90)⟩,⟨Z1019,Z2144,(R (R Z3205 u122 122) u128 128),Z1019⟩⟩,⟨⟨Z161,Z1375,(R u43 Z2401 43),Z3610⟩,⟨Z588,Z1589,(R u120 Z2679 120),Z3825⟩,⟨Z804,(R u101 Z1891 101),(R u57 Z2923 57),Z4161⟩,⟨Z1123,(R u43 Z2225 43),(R (R Z3260 u123 123) u128 128),Z1123⟩⟩,⟨⟨(R u7 Z341 7),(R Z1470 u30 30),Z2466,Z3665⟩,⟨Z679,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u101 Z2742 101),Z3878⟩,⟨Z877,(R u101 Z1939 101),(R u57 (R u43 Z3013 43) 57),Z877⟩,⟨(R u71 Z1174 71),(R Z2271 u107 107),Z3359,(R u71 Z1174 71)⟩⟩,⟨⟨Z436,Z1535,(R u121 Z2525 121),Z3721⟩,⟨(R u71 Z742 71),Z1732,(R u120 Z2791 120),Z3987⟩,⟨Z950,Z2064,(R u57 Z3118 57),Z950⟩,⟨(R u120 Z1221 120),Z2340,Z3445,(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1282 u90 90),Z2370,Z3528⟩,⟨(R u43 Z503 43),Z1568,(R Z2642 u123 123),Z3782⟩,⟨Z787,Z1833,(R u120 Z2888 120),Z4038⟩,⟨Z1032,(R Z2166 u122 122),(R (R Z3210 u122 122) u128 128),Z1032⟩⟩,⟨⟨(R Z188 u67 67),(R Z1392 u123 123),Z2424,Z3616⟩,⟨Z598,Z1594,(R u120 Z2686 120),Z3837⟩,⟨(R u1 Z827 1),(R u37 Z1906 37),(R u57 Z2927 57),(R u1 Z827 1)⟩,⟨(R u7 Z1135 7),(R u43 Z2232 43),Z3322,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z362 71),Z1489,(R Z2484 u128 128),Z3689⟩,⟨Z703,Z1649,Z2760,Z3882⟩,⟨Z902,Z2011,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z902⟩,⟨Z1187,Z2299,Z3385,Z1187⟩⟩,⟨⟨Z447,Z1542,Z2541,Z3746⟩,⟨Z758,Z1756,(R u120 Z2795 120),Z3997⟩,⟨(R Z966 u67 67),(R u57 (R u43 Z2076 43) 57),(R u121 Z3137 121),(R Z966 u67 67)⟩,⟨Z1225,Z2344,Z3465,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1362 u28 28),Z2374,Z3574⟩,⟨(R (R Z545 u67 67) u107 107),Z1580,Z2650,Z3787⟩,⟨Z794,Z1844,(R (R u120 Z2907 120) u128 128),Z4048⟩,⟨Z1054,(R u43 Z2188 43),(R Z3234 u64 64),Z1054⟩⟩,⟨⟨Z288,(R u124 Z1429 124),Z2437,Z3635⟩,⟨Z629,Z1600,(R u124 (R u120 Z2691 120) 124),Z3861⟩,⟨(R u65 Z847 65),(R u37 Z1911 37),(R u121 Z2940 121),(R u65 Z847 65)⟩,⟨(R u7 Z1148 7),Z2241,Z3327,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1495,Z2488,Z3708⟩,⟨(R u7 Z719 7),(R Z1657 u128 128),Z2772,Z3886⟩,⟨Z917,(R (R Z2035 u39 39) u56 56),(R (R u124 (R Z3103 u123 123) 124) u128 128),Z917⟩,⟨(R Z1205 u56 56),(R u101 Z2313 101),Z3415,(R Z1205 u56 56)⟩⟩,⟨⟨(R Z465 u26 26),Z1554,(R Z2565 u58 58),Z3757⟩,⟨Z769,(R Z1762 u97 97),Z2806,Z4015⟩,⟨(R Z991 u28 28),(R (R Z2112 u97 97) u107 107),(R u121 Z3144 121),(R Z991 u28 28)⟩,⟨Z1235,Z2349,Z3486,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z1254 57),Z2361,Z3512⟩,⟨Z484,Z1559,(R Z2593 u122 122),Z3762⟩,⟨Z774,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u120 Z2833 120),(R (R Z4025 u26 26) u90 90)⟩,⟨Z998,(R Z2140 u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64),Z998⟩⟩,⟨⟨Z158,Z1369,(R u43 Z2388 43),Z3589⟩,⟨(R Z570 u28 28),Z1585,(R u124 Z2675 124),Z3820⟩,⟨Z800,Z1869,(R u57 Z2920 57),Z4135⟩,⟨(R Z1101 u30 30),(R u43 Z2195 43),Z3257,(R Z1101 u30 30)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1441 u90 90),(R Z2461 u64 64),Z3658⟩,⟨Z659,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u37 Z2716 37),Z3875⟩,⟨Z865,(R u101 Z1934 101),(R u57 Z3010 57),Z865⟩,⟨(R u71 Z1167 71),Z2267,Z3339,(R u71 Z1167 71)⟩⟩,⟨⟨(R u1 Z392 1),Z1529,(R u57 Z2503 57),Z3716⟩,⟨(R u71 Z736 71),Z1726,Z2786,(R (R Z3981 u26 26) u90 90)⟩,⟨Z926,(R u120 Z2056 120),(R u57 Z3112 57),Z926⟩,⟨(R u120 Z1215 120),Z2335,Z3437,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 Z1277 121),Z2367,Z3521⟩,⟨(R u43 Z497 43),Z1564,Z2618,Z3776⟩,⟨Z778,Z1825,Z2850,(R (R Z4032 u26 26) u90 90)⟩,⟨Z1021,Z2145,(R (R Z3206 u122 122) u128 128),Z1021⟩⟩,⟨⟨(R Z164 u3 3),(R Z1389 u123 123),(R Z2406 u39 39),Z3613⟩,⟨Z589,Z1590,(R u124 Z2681 124),Z3830⟩,⟨(R u1 Z814 1),(R u101 Z1892 101),(R u57 Z2924 57),(R u1 Z814 1)⟩,⟨Z1126,(R u43 Z2227 43),(R (R Z3262 u123 123) u128 128),Z1126⟩⟩,⟨⟨(R u7 Z342 7),(R Z1471 u30 30),Z2468,Z3666⟩,⟨Z699,Z1633,Z2748,Z3879⟩,⟨Z880,(R u101 Z1940 101),(R u57 Z3014 57),Z880⟩,⟨(R u71 Z1175 71),Z2276,Z3373,(R u71 Z1175 71)⟩⟩,⟨⟨Z440,Z1536,(R u121 Z2529 121),Z3722⟩,⟨(R u71 Z745 71),(R Z1737 u33 33),(R u120 Z2792 120),Z3990⟩,⟨Z958,(R u57 (R u43 Z2067 43) 57),(R u57 Z3124 57),Z958⟩,⟨Z1222,Z2341,Z3446,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1341,Z2371,Z3550⟩,⟨(R u43 Z509 43),Z1571,(R Z2644 u123 123),Z3783⟩,⟨Z788,Z1839,(R u120 Z2891 120),Z4041⟩,⟨Z1041,(R Z2167 u122 122),Z3211,Z1041⟩⟩,⟨⟨(R Z191 u67 67),(R Z1393 u123 123),(R (R Z2430 u103 103) u107 107),Z3618⟩,⟨Z609,Z1595,(R u124 Z2687 124),Z3839⟩,⟨(R u1 Z830 1),(R u37 Z1907 37),(R u57 Z2928 57),(R u1 Z830 1)⟩,⟨(R u7 Z1137 7),Z2234,Z3323,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z365 71),Z1490,(R Z2485 u128 128),Z3690⟩,⟨Z704,(R Z1654 u128 128),Z2762,Z3883⟩,⟨Z906,Z2022,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z906⟩,⟨Z1193,(R u101 Z2304 101),Z3386,Z1193⟩⟩,⟨⟨Z451,Z1546,Z2560,Z3752⟩,⟨Z761,Z1757,Z2796,(R (R Z3999 u26 26) u90 90)⟩,⟨Z970,(R u57 (R u43 Z2080 43) 57),(R u121 Z3138 121),Z970⟩,⟨(R u120 Z1226 120),Z2345,Z3467,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨Z87,(R Z1363 u28 28),Z2375,Z3575⟩,⟨Z546,Z1581,Z2651,Z3789⟩,⟨Z795,Z1846,(R (R u120 Z2909 120) u128 128),Z4049⟩,⟨Z1058,(R u43 Z2191 43),(R Z3235 u64 64),Z1058⟩⟩,⟨⟨Z289,(R u124 Z1430 124),(R Z2456 u64 64),Z3652⟩,⟨Z631,Z1604,(R u120 Z2692 120),Z3866⟩,⟨(R u65 Z849 65),(R u37 Z1912 37),(R u121 Z2941 121),(R u65 Z849 65)⟩,⟨(R u7 Z1149 7),(R u124 Z2261 124),Z3328,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z369 71),Z1496,(R u57 Z2490 57),Z3710⟩,⟨(R u7 Z720 7),(R Z1658 u128 128),(R Z2777 u56 56),Z3940⟩,⟨Z919,(R u120 Z2049 120),Z3105,Z919⟩,⟨Z1209,Z2325,Z3432,Z1209⟩⟩,⟨⟨Z467,Z1555,(R Z2567 u58 58),Z3758⟩,⟨Z770,(R Z1763 u97 97),Z2817,(R (R Z4017 u26 26) u90 90)⟩,⟨(R Z992 u28 28),Z2117,(R u121 Z3149 121),(R Z992 u28 28)⟩,⟨(R u57 Z1248 57),Z2351,Z3501,(R u57 Z1248 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1570341 ok1570341)
