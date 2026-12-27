import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2296123 : Store4 := (node (node (node (node (node (lf 286725) (lf 94905178115550791936065562) (lf 7315431461) (lf 3457383)) (node (lf 47832447000599) (lf 13691846853) (lf 8389501005) (lf 10469212184)) (node (lf 2886000675) (lf 48933972369477) (lf 16712007896) (lf 126456051843126)) (node (lf 7449468967) (lf 68725987057755) (lf 3522845) (lf 138554572243056))) (node (node (lf 40134925950981) (lf 8389107741) (lf 7584161895) (lf 3539315)) (node (lf 32437539397651) (lf 99135754527527676485861384) (lf 69826438324327) (lf 17046683672)) (node (lf 368677) (lf 122610110881943) (lf 1711436586065690684) (lf 15435874371)) (node (lf 11215841098488869093392) (lf 123709890928797) (lf 3359035) (lf 11215841098488869093392))) (node (node (lf 927837191354318982) (lf 69823216705567) (lf 62129453998121) (lf 3539325)) (node (lf 2080595991) (lf 15906480325) (lf 111225344864161882050265136) (lf 100066832859176)) (node (lf 8486322024707295297670) (lf 66526963769429) (lf 14093884496544365527102) (lf 14362992726)) (node (lf 16174686353) (lf 123710025195679) (lf 3342675) (lf 16174686353))) (node (node (lf 15944596496403) (lf 12685025441) (lf 13355992209000642732074) (lf 13422362631)) (node (lf 18144022470681) (lf 62127843385361) (lf 1007667) (lf 109962706092076)) (node (lf 129205167038635) (lf 136903762026697) (lf 3514795) (lf 123159664394326)) (node (lf 104465886920854) (lf 123710025212113) (lf 3375457) (lf 104465886920854)))) (node (node (node (lf 4630814725) (lf 104466222637210) (lf 195720049623076) (lf 3441003)) (node (lf 117658348609670) (lf 98530627489893313900199942) (lf 139104127639725) (lf 12482723864)) (node (lf 11476983971) (lf 12544200349672429731860) (lf 16712007896) (lf 139650191573046)) (node (lf 16040468655) (lf 53332555767885) (lf 3211559) (lf 139654889193596))) (node (node (lf 110512261177481) (lf 16980091067) (lf 66528037642343) (lf 3424633)) (node (lf 120409073885339) (lf 1695949) (lf 140203907735783) (lf 102265050841116)) (node (lf 11544076450) (lf 122060220711062) (lf 139104127525053) (lf 13422420040)) (node (lf 11879702697) (lf 139103053717661) (lf 3227975) (lf 11879702697))) (node (node (lf 5436219409) (lf 17114325179) (lf 136904835915977) (lf 3441023)) (node (lf 6375596055) (lf 647239) (lf 132507192107217) (lf 11274936360)) (node (lf 128104984289447) (lf 66526426865689) (lf 17114710206) (lf 16107823216)) (node (lf 417811) (lf 140202699579551) (lf 3473749) (lf 417811))) (node (node (lf 46731190509587) (lf 104466222547104) (lf 1958123) (lf 14227767303)) (node (lf 53328528777233) (lf 132506252353741) (lf 8121147495) (lf 123156845821996)) (node (lf 59926403915789) (lf 1117015867454570696) (lf 3244301) (lf 138552827412566)) (node (lf 104465886920854) (lf 123709890961569) (lf 3490145) (lf 104465886920854)))) (node (node (node (lf 319495) (lf 4094124077) (lf 13208400242012188368966) (lf 3441009)) (node (lf 2214797335) (lf 963883583378350214) (lf 1080994218401956012) (lf 1695768)) (node (lf 3020202019) (lf 120960776315076) (lf 8389615675) (lf 117660227125306)) (node (lf 12819226791) (lf 53332555702301) (lf 3522861) (lf 12819226791))) (node (node (lf 9887797121270329483268) (lf 12684992669) (lf 57731273269289) (lf 3187075)) (node (lf 1286173) (lf 1925327) (lf 140203773452463) (lf 117658213859356)) (node (lf 56628540137507) (lf 66526426882133) (lf 139104060407996) (lf 123158724870216)) (node (lf 97318390276241) (lf 53332690034775) (lf 3424585) (lf 97318390276241))) (node (node (lf 14026940553) (lf 17114325167) (lf 136905372803241) (lf 196615)) (node (lf 12819112095) (lf 1695943) (lf 1085498367919587504) (lf 123156577386536)) (node (lf 1044931881915957384) (lf 66526426767385) (lf 3195139) (lf 17046683727)) (node (lf 499749) (lf 1843297) (lf 3408215) (lf 499749))) (node (node (lf 46731190542357) (lf 581699) (lf 68727060930667) (lf 15436144742)) (node (lf 15100813471) (lf 132506252353681) (lf 8523800663) (lf 138550008840236)) (node (lf 6936768500368374268044) (lf 8255168603) (lf 3260687) (lf 136354475212896)) (node (lf 3691323417) (lf 1013431976714698912) (lf 3391845) (lf 3691323417)))) (node (node (node (lf 1368199) (lf 68723570860077) (lf 15638257831) (lf 3539313)) (node (lf 2214797321) (lf 44535120453701) (lf 69826572574827) (lf 15435874328)) (node (lf 3020234789) (lf 103367511432038939215151174) (lf 8255266875) (lf 136351925076026)) (node (lf 62125695688749) (lf 139103322218715) (lf 3424565) (lf 62125695688749))) (node (node (lf 1302673) (lf 1135011022429847708) (lf 8121032777) (lf 3416479)) (node (lf 121506840682651) (lf 5436448837) (lf 1974385) (lf 136349911810076)) (node (lf 100617059377319) (lf 53332287348761) (lf 69826438225983) (lf 138551887888456)) (node (lf 132503030833297) (lf 69825498701855) (lf 3244363) (lf 132503030833297))) (node (node (lf 7674638256168252833928) (lf 140200551833775) (lf 1080992019110232232) (lf 11274616839)) (node (lf 12819095703) (lf 62127843418185) (lf 1007735) (lf 138549740404776)) (node (lf 58827831877675) (lf 136904298930391) (lf 3350935) (lf 131955623329876)) (node (lf 4228309031) (lf 12986944728738600517664) (lf 3539287) (lf 4228309031))) (node (node (lf 5704491029) (lf 5704851525) (lf 8389533805) (lf 16912449543)) (node (lf 1008894837821505680) (lf 6107619411) (lf 7986667575) (lf 13893025846)) (node (lf 3288719399) (lf 14967070875) (lf 3326231) (lf 136354877866086)) (node (lf 991257) (lf 1892515) (lf 3539301) (lf 991257))))) (node (node (node (node (lf 9518817198302440767492) (lf 94905178124557991190806554) (lf 195720318353476) (lf 3506535)) (node (lf 84023517546408279781031942) (lf 14228750533) (lf 8389500973) (lf 11274616856)) (node (lf 10699336765825203077155) (lf 51132995624981) (lf 2040040) (lf 131953610063926)) (node (lf 7449600047) (lf 53332555816989) (lf 3277089) (lf 139654083887216))) (node (node (lf 40133852274697) (lf 68723570745373) (lf 8121032807) (lf 3252619)) (node (lf 50031738724379) (lf 8560262142083443769540) (lf 69826438291503) (lf 92369446043676)) (node (lf 3020201989) (lf 122060287959238) (lf 1711436586065559612) (lf 16107044931)) (node (lf 97318524526761) (lf 139103322218701) (lf 3350935) (lf 97318524526761))) (node (node (lf 1187857) (lf 12819325111) (lf 136905372803303) (lf 3359103)) (node (lf 4228112411) (lf 15906611405) (lf 13577312605488242360368) (lf 102265856147496)) (node (lf 1384489) (lf 53332287332377) (lf 14093884494345342271550) (lf 15034081376)) (node (lf 450611) (lf 140202833862871) (lf 3375445) (lf 450611))) (node (node (lf 1677893651) (lf 104466222547104) (lf 16040960235) (lf 13422878792)) (node (lf 53328528793629) (lf 62128917192721) (lf 679987) (lf 13892943916)) (node (lf 102816082649251) (lf 136904298930377) (lf 3522821) (lf 126458199326806)) (node (lf 12752183462) (lf 123710025212065) (lf 3408225) (lf 12752183462)))) (node (node (node (lf 78582687194285503361908741) (lf 103366643761306) (lf 195720318058532) (lf 3285391)) (node (lf 18143619768341) (lf 98531217785703672605851654) (lf 139104396091597) (lf 548888)) (node (lf 1400995) (lf 12544182333624451366932) (lf 16712007896) (lf 109963645616186)) (node (lf 11745452199) (lf 68725987057749) (lf 3522857) (lf 11745452199))) (node (node (lf 109960827576454) (lf 103916399599773) (lf 62129454243913) (lf 3449251)) (node (lf 120409073901723) (lf 1794253) (lf 132507192058031) (lf 109961632350236)) (node (lf 1368103) (lf 1777753) (lf 16980476124) (lf 13893173320)) (node (lf 132503030849705) (lf 139103053652125) (lf 3342663) (lf 132503030849705))) (node (node (lf 10805715085) (lf 12819292335) (lf 136904835915945) (lf 3473791)) (node (lf 6375858207) (lf 778319) (lf 132507192074417) (lf 13892911144)) (node (lf 792726454291169416) (lf 66526963769417) (lf 17114579134) (lf 16643981391)) (node (lf 3959840803) (lf 8265145767599913156766) (lf 3490133) (lf 3959840803))) (node (node (lf 5704425491) (lf 12752126112) (lf 16040943787) (lf 14228185172)) (node (lf 53328528744465) (lf 132506252353737) (lf 8121147479) (lf 126455380754476)) (node (lf 90673421238059478307602444) (lf 1117015867454554312) (lf 3162383) (lf 139652339056726)) (node (lf 450601) (lf 123709622460577) (lf 3514795) (lf 450601)))) (node (node (node (lf 581639) (lf 4094124061) (lf 13208400242012188368934) (lf 3457393)) (node (lf 1677910025) (lf 1035941177416278150) (lf 1135037413930401964) (lf 14227767320)) (node (lf 3020202019) (lf 120960776315028) (lf 8523833451) (lf 123157785346106)) (node (lf 16040452263) (lf 68725987057693) (lf 3178801) (lf 16040452263))) (node (node (lf 112711552966797) (lf 16980091053) (lf 8121098345) (lf 3219847)) (node (lf 85837127663781805736280084) (lf 1925339) (lf 8855513644349823500462) (lf 123155772080156)) (node (lf 56628540203047) (lf 48934106603545) (lf 139104060407996) (lf 126457259802696)) (node (lf 132503030833321) (lf 69825498701915) (lf 3457353) (lf 132503030833321))) (node (node (lf 11879587985) (lf 17114325151) (lf 132506789159081) (lf 1105944)) (node (lf 14966595743) (lf 1827023) (lf 1085498367919390896) (lf 126455112319016)) (node (lf 1044931881915941000) (lf 123709622509781) (lf 3227907) (lf 17047347326)) (node (lf 303125) (lf 53332690051105) (lf 3424599) (lf 303125))) (node (node (lf 1677893637) (lf 680003) (lf 62129722712109) (lf 16107044871)) (node (lf 10805813393) (lf 5839167571) (lf 8523800631) (lf 139649520484396)) (node (lf 8707709976289488486564) (lf 104576584825608357357961242) (lf 3293455) (lf 138553498501216)) (node (lf 8120623129) (lf 1013431976446263456) (lf 3424613) (lf 8120623129)))) (node (node (node (lf 1630343) (lf 68723570860061) (lf 131407277777063) (lf 3359091)) (node (lf 84628054144109948558278664) (lf 99135754527527676485877828) (lf 69826572574823) (lf 16107044888)) (node (lf 335909) (lf 103367511432038939215151126) (lf 8255135803) (lf 138550948364346)) (node (lf 26941055115281) (lf 139103053766869) (lf 3473717) (lf 26941055115281))) (node (node (lf 1433745) (lf 1564735) (lf 8121032745) (lf 3441021)) (node (lf 121506840682637) (lf 5167947789) (lf 62129856946257) (lf 138548935098396)) (node (lf 127005875314855) (lf 66526426882121) (lf 14093884496544902529118) (lf 139651399532616)) (node (lf 11879653521) (lf 105784551419033653416149022) (lf 3342667) (lf 11879653521))) (node (node (lf 1543675923) (lf 9371806279240076607646) (lf 1117020816129196200) (lf 11543830572)) (node (lf 14966579351) (lf 62128917192781) (lf 974931) (lf 139649252048936)) (node (lf 58827831894059) (lf 136903762043081) (lf 3416479) (lf 136353669906516)) (node (lf 3691307031) (lf 12986944728738332016672) (lf 3359067) (lf 3691307031))) (node (node (lf 1237015) (lf 4899512325) (lf 7584194637) (lf 16912539772)) (node (lf 1335331) (lf 5839151123) (lf 2039929) (lf 116560447045686)) (node (lf 4228259887) (lf 122060556427418) (lf 3473689) (lf 138553901154406)) (node (lf 1531963) (lf 1925283) (lf 3359079) (lf 1531963))))) (node (node (node (node (lf 1335431) (lf 855787295844155546) (lf 195720318353444) (lf 3539303)) (node (lf 118209782210711) (lf 1630279) (lf 7315497005) (lf 11543085080)) (node (lf 11208532131) (lf 46734814781461) (lf 2040024) (lf 136351656640566)) (node (lf 11879702699) (lf 68725718605909) (lf 3359011) (lf 138555109113976))) (node (node (lf 40134926082057) (lf 12685107373) (lf 7047274569) (lf 3375481)) (node (lf 10404368998033204142098) (lf 7969930299079227113608) (lf 132507192090855) (lf 94568469331996)) (node (lf 303109) (lf 999917878962077846) (lf 14020088513050138345532) (lf 16643981379)) (node (lf 11879702701) (lf 139103322218653) (lf 3547567) (lf 11879702701))) (node (node (lf 3288473613) (lf 12819325103) (lf 132506789404873) (lf 3383707)) (node (lf 6375596059) (lf 14832738445) (lf 13577312604388730732592) (lf 11274838056)) (node (lf 22542605918217) (lf 66526426865737) (lf 115457101795695841518534718) (lf 15436734566)) (node (lf 483379) (lf 140202833862815) (lf 3391829) (lf 483379))) (node (node (lf 46730922074131) (lf 12752224432) (lf 1941739) (lf 1105999)) (node (lf 53328528793625) (lf 101553901283135817486237712) (lf 1666398940255895602) (lf 116559775957036)) (node (lf 1417261) (lf 1008925627905638600) (lf 3547567) (lf 131955757547606)) (node (lf 12752183446) (lf 123710025179297) (lf 3440993) (lf 12752183446)))) (node (node (node (lf 73735) (lf 104466155389082) (lf 1603340847951675428) (lf 3375473)) (node (lf 13745439023113) (lf 98531217821735768159698950) (lf 139104396091565) (lf 13422362648)) (node (lf 1351717) (lf 12544200348022960848916) (lf 8523849851) (lf 13893058618)) (node (lf 12819226795) (lf 53332555767837) (lf 3309867) (lf 12819226795))) (node (node (lf 24740957921293) (lf 139100906021037) (lf 62129454243881) (lf 3473785)) (node (lf 102265185861787) (lf 1925325) (lf 140203907735727) (lf 13892812828)) (node (lf 56627600613411) (lf 53332287348821) (lf 16980476092) (lf 116561655005256)) (node (lf 16174686383) (lf 8265136760400524181660) (lf 3375433) (lf 16174686383))) (node (node (lf 10805715081) (lf 12819292319) (lf 128108608430249) (lf 3506559)) (node (lf 10805829787) (lf 909391) (lf 132507057660081) (lf 116559507521576)) (node (lf 1044931881915957412) (lf 53332287234073) (lf 140203706269886) (lf 16644694136)) (node (lf 3959840787) (lf 9371954918371161129118) (lf 3539285) (lf 3959840787))) (node (node (lf 15944596496389) (lf 12617908384) (lf 1941613) (lf 14362402902)) (node (lf 10625473221738958618640) (lf 123709085524113) (lf 8121147447) (lf 131952938975276)) (node (lf 130303739125925) (lf 6376104027) (lf 3211535) (lf 126458870415456)) (node (lf 450585) (lf 1013431976714764496) (lf 3539297) (lf 450585)))) (node (node (node (lf 1122439) (lf 8389107771) (lf 13208400238713586106406) (lf 3482023)) (node (lf 2214797333) (lf 1035945575865442438) (lf 1957999) (lf 14362001432)) (node (lf 303139) (lf 120960574849172) (lf 8523833435) (lf 126456320278586)) (node (lf 16040583343) (lf 68725718556749) (lf 3375413) (lf 16040583343))) (node (node (lf 112161730035853) (lf 16980091037) (lf 7584161865) (lf 3375485)) (node (lf 85837127663780156267462668) (lf 128657491869900) (lf 9372026984762365821102) (lf 126454307012636)) (node (lf 88858040197222780681601030) (lf 53332287348809) (lf 139104060407996) (lf 131954818023496)) (node (lf 11879686289) (lf 69825498701911) (lf 3490121) (lf 11879686289))) (node (node (lf 14027071633) (lf 105015911309487) (lf 136904835670185) (lf 10469212167)) (node (lf 10671579287) (lf 1958095) (lf 1085498367650955440) (lf 131952670539816)) (node (lf 32438747504683) (lf 136903762043093) (lf 3252619) (lf 123159530176596)) (node (lf 1387141673934684180) (lf 53332690018385) (lf 3473751) (lf 1387141673934684180))) (node (node (lf 5704458261) (lf 1613893) (lf 8389501035) (lf 16643981319)) (node (lf 15100813469) (lf 6107603027) (lf 7986798679) (lf 102266795671606)) (node (lf 8707709976289488486540) (lf 14967087323) (lf 3326223) (lf 139653010145376)) (node (lf 335897) (lf 1013430876934635680) (lf 3457381) (lf 335897)))) (node (node (node (lf 1122313) (lf 4094009373) (lf 1071984270166769830) (lf 3391859)) (node (lf 1269787) (lf 99135754527523827993837576) (lf 62129856897071) (lf 16643981336)) (node (lf 2751766533) (lf 103367511405016791359471638) (lf 2072701) (lf 139650460008506)) (node (lf 62125695672361) (lf 139103053766813) (lf 3506485) (lf 62125695672361))) (node (node (lf 1433759) (lf 69823216705591) (lf 7047028777) (lf 3473789)) (node (lf 4228128799) (lf 14832771277) (lf 13577312605488510992464) (lf 139648446742556)) (node (lf 127005875298467) (lf 48934106505241) (lf 14093884496544902529086) (lf 14227767375)) (node (lf 16174686377) (lf 123710025195735) (lf 3178833) (lf 16174686377))) (node (node (lf 82814444134824463330082835) (lf 12819341489) (lf 1925227) (lf 12214919222)) (node (lf 14966841503) (lf 62128917192777) (lf 974899) (lf 100067101294636)) (node (lf 10994736874783114616866) (lf 123709622493385) (lf 3449251) (lf 138552693194836)) (node (lf 30239992635415) (lf 12986944727638820388896) (lf 3318163) (lf 30239992635415))) (node (node (lf 47830433718291) (lf 5704884293) (lf 7584194605) (lf 17046683655)) (node (lf 2617548835) (lf 102157552558725185994768402) (lf 8121147481) (lf 117659958689846)) (node (lf 7449485359) (lf 1810525) (lf 3522841) (lf 139653412798566)) (node (lf 94905178124558541550665770) (lf 15705358498) (lf 3408231) (lf 94905178124558541550665770))))) (node (node (node (node (lf 1327238) (lf 104466222637226) (lf 1603340847951675428) (lf 3391851)) (node (lf 100066162565254) (lf 56630687899719) (lf 139104396091627) (lf 12214255640)) (node (lf 1351843) (lf 12544200349672429731908) (lf 16712007896) (lf 138550679928886)) (node (lf 12819243183) (lf 51133398294557) (lf 3522851) (lf 139654620758136))) (node (node (lf 79790579942186610048679940) (lf 12685107357) (lf 7047274537) (lf 3408249)) (node (lf 102815008792731) (lf 12175328519692063703106) (lf 140203907735787) (lf 100066027552796)) (node (lf 95119098552483) (lf 118761685827734) (lf 1711436585126035516) (lf 16912449603)) (node (lf 132503030849709) (lf 139103053717709) (lf 3211591) (lf 132503030849709))) (node (node (lf 5436088337) (lf 12819325087) (lf 132506789404841) (lf 3408255)) (node (lf 4228112407) (lf 663631) (lf 132507192107241) (lf 109962437656616)) (node (lf 89464347790445215167578120) (lf 48933972287513) (lf 17114710238) (lf 16107044943)) (node (lf 417827) (lf 140202699612375) (lf 3424597) (lf 417827))) (node (node (lf 1946329107) (lf 12752224416) (lf 15906726059) (lf 1695879)) (node (lf 53328528777241) (lf 101553901350691461298487312) (lf 8523817079) (lf 117659287601196)) (node (lf 59926672416805) (lf 1117012018962530504) (lf 3227913) (lf 136353804124246)) (node (lf 12282282134) (lf 123709890961617) (lf 3473761) (lf 12282282134)))) (node (node (node (lf 188423) (lf 1548349) (lf 1892455) (lf 3408241)) (node (lf 1677910037) (lf 127008023060679) (lf 139104127393965) (lf 647192)) (node (lf 2751766563) (lf 12544200349672429617172) (lf 8389615723) (lf 116560715481146)) (node (lf 16040452267) (lf 68725987057741) (lf 3326251) (lf 16040452267))) (node (node (lf 24740957888517) (lf 139100906021021) (lf 66527500755017) (lf 3506553)) (node (lf 119857371906203) (lf 1794255) (lf 140203773485231) (lf 116558702215196)) (node (lf 56628540153895) (lf 48934106603593) (lf 16980345020) (lf 117661166649416)) (node (lf 11879686313) (lf 1826911) (lf 3408201) (lf 11879686313))) (node (node (lf 11879456905) (lf 17114325175) (lf 136905372803273) (lf 3539327)) (node (lf 10805829783) (lf 1712335) (lf 1085498367919587536) (lf 117659019165736)) (node (lf 1044928033423917192) (lf 66526963769369) (lf 140203706269886) (lf 16913129596)) (node (lf 417813) (lf 9371950412022486253726) (lf 3359063) (lf 417813))) (node (node (lf 1946361877) (lf 565315) (lf 7584194667) (lf 15033491552)) (node (lf 10805829789) (lf 132505178546321) (lf 8523800679) (lf 136350985551916)) (node (lf 130304812884133) (lf 6241869907) (lf 3244303) (lf 131956428636256)) (node (lf 991287) (lf 1013431976714764448) (lf 3375461) (lf 991287)))) (node (node (node (lf 1237127) (lf 33539064438813) (lf 15638257863) (lf 3506545)) (node (lf 1677893641) (lf 1646665) (lf 62129856929895) (lf 15033171992)) (node (lf 3020234789) (lf 1761367) (lf 8523833403) (lf 131953878499386)) (node (lf 1450033) (lf 68725718556701) (lf 3391797) (lf 1450033))) (node (node (lf 9961593105864873607174) (lf 139100905906333) (lf 7584161833) (lf 3391869)) (node (lf 85837127663781805736230924) (lf 1679437) (lf 9372022478413690945710) (lf 131951865233436)) (node (lf 100616656707747) (lf 66526963769431) (lf 2089087) (lf 136352864600136)) (node (lf 16174686381) (lf 53332690001951) (lf 3195211) (lf 16174686381))) (node (node (lf 14027202705) (lf 140200551866551) (lf 1117024664621465800) (lf 10470088732)) (node (lf 14966579355) (lf 53331750395977) (lf 1085497268139327664) (lf 136350717116456)) (node (lf 32438613270563) (lf 123709622509769) (lf 3326211) (lf 126458065109076)) (node (lf 1499191) (lf 12986944728738600517712) (lf 3490135) (lf 1499191))) (node (node (lf 1946329093) (lf 5167980613) (lf 7315742765) (lf 16644104312)) (node (lf 15100813457) (lf 5704933395) (lf 7986798647) (lf 109963377180726)) (node (lf 8707709976289488437388) (lf 14832853147) (lf 3522835) (lf 131956831289446)) (node (lf 991273) (lf 1925351) (lf 3506533) (lf 991273)))) (node (node (node (lf 40133852209157) (lf 8389107757) (lf 1908841) (lf 3506547)) (node (lf 32437673631771) (lf 99135754527527676485877768) (lf 69826572574767) (lf 16912449560)) (node (lf 3020201989) (lf 103367511432038939215052822) (lf 1711436586065690716) (lf 13422362691)) (node (lf 62125695672337) (lf 139103322218709) (lf 3522869) (lf 62125695672337))) (node (node (lf 1695903) (lf 69823216705583) (lf 66528037642313) (lf 3506557)) (node (lf 6375612447) (lf 14832738501) (lf 13577312605488510992432) (lf 94569274638376)) (node (lf 8486285992611741450374) (lf 53332287332425) (lf 14093884496544902398014) (lf 14228774996)) (node (lf 132503030800529) (lf 140202833862875) (lf 3227987) (lf 132503030800529))) (node (node (lf 1220629) (lf 12819341473) (lf 7449960491) (lf 12483354682)) (node (lf 1318945) (lf 53331750363153) (lf 1007699) (lf 102266124582956)) (node (lf 102815948431523) (lf 136904298930389) (lf 3482023) (lf 139652204838996)) (node (lf 105015642742935) (lf 123710025212121) (lf 3342687) (lf 105015642742935))) (node (node (lf 47830836387863) (lf 5704818693) (lf 68727060930605) (lf 17046757502)) (node (lf 2885984291) (lf 1744981) (lf 1693419988264484952) (lf 123157516910646)) (node (lf 7449468971) (lf 53332555817045) (lf 3244315) (lf 136355548954736)) (node (lf 94905178124558541550665754) (lf 7046996005) (lf 3424615) (lf 94905178124558541550665754))))))
set_option maxRecDepth 524288 in
private def p2296123 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x73e00b87be81ff0594484857111de07e40e78341066213f446486810d120e5c03c890b038a229447986350c8219142d285a10c86167c45b88750a2207f40ff88b30a7a117c07f817f013e028c165815d0776177c2c741cf921a0e5c03c890f121623bc2e2862911821434291863b0c56171c18784ff0c8216942cf81cf07fe0752314c4d909b622322e2c6290c4e18ac31c863b0b8a225c29148c191821c72487c1ef0dea230645286410c761694315859f0b8e230445b490d83f21a02485c24f04d515c61128263048623222a8c571006d000e2a88002921308c4136490784f20a720dcc6450b41069e0dc81a700810c0e18187b58c8a1ed2482c7c50c49240e0fc8684908718a4286884292030cc41a4869491ff02140f248fd86ea152a47dc1f908661a6a446c88d0a4517ee32285fb082123e600b801903c123de3c9851e91eb046c34148f383f21a82478c4e9085213fa477c221042a1aa2460c30f07fe2302476c249040d23ae18283068bbf168c2ef429987ae0a6418c48e98936104a305c50d0a4515c6305857091cf0d041a4869691cb1c4c38e83b50e21238e07a826c82c305841034305860a1022470c2f30611237e1a2868c839f138c0e7830891bb0b54168841c8c6f19c4003455b8ab618da46dc02911aa078a46cc4d509ae0b0c23182b4857f0dd419142bd857e0af415148d7824222da46ac24d04960102469c1ef03ee1b02468c1f903ee1a0a467c0790d0123360dd87fa83bf077c0a548cb83de1be2464c1f91189231e16a82cf09a923160f78686918718a4313862b0c7218ec2e2852309be0c1a460c63b0c56171c31b86390c4e13fc0e984db061122fe0dd8040917b0bcc18e48439086148a45dc1bf117300a40a848b7838a08540ea48b585f20ec418c48b38a1a14fa275c4eb086613fa458c07b0639159e3118566915f122c29547f38fe618da456c1af04c922ae3d286348b770e4c29142a78b760a9a454c2df053d229e09c81e2914b085440748a3803a04340a548a189c2149444fc5f508092276179832f04f20c2c44dc7fd080522661c58308912f137c18448958256079a449c2790805224616e82a0911f1494446c83b0611222e1ac85049113114423c8782910f1484442c7c90989220e09b87d0840b029c1024881850e10522c9c1b5034a01020d0c1a10b2600da43fc52110fb17d4201487b81ce0f72404c51f0beb20242fa4871869a21c22bec4790a4115962b2857c8adb15b401b4879850e104243bc79f03a921d611d826a8a03112428048738276078a2f8c4ff0be21012438c2dd07b921be1be830e8b7316e415347ab8fca218a30dc2f309ea0c2c3d585c30c8a186a436c279086a1032435c07910d30e34431486788fa1012431c33f10c5219613c87ee90c709e418748618476078a42fc2330a61217603a830a90b708cc379485988a6135a42bc13703c5157e2af85f50809215620f8402862b0e6c18a45cf8c8a173a429c24304112146069805380a60102427c4a7099f121c26741ab8356010232bc657109b0fe40034817849e205a425c1c1035a0102424c48709160ad20c4c05303120102423c49b076a1502422c50d0a41210e315863a90830bcc18d4543825604ec3bc84ef082515062a184d90a8120fe28b81fc907b1374270853e907718ec41cc62b0b8d20ce0d78832906f126c25e483588aa140a2dbc5b7054d20ce093814a848f057c1054245848a091a418c3b50a7d20be2278500905b11541b1850690570ea4414c2350a5d209e3e28634904b094412980409047054408281528faf1f5c2fd48218486079240fc25703c920761fd82b48f6f1edc0ea481b846614ba40cc2bf050514d6246853485830b0415f852a902f12a42a4481581a6152a2adc55b0c4e13fa409c50d09061482408c7a70829203e2888522901b1e9c204480b849e0792404c6150c79201e1b08506900b108c2044803849e1522400c137000d1ffe3cf8408848f091c02047fd8bea18542e44791835204e40a845818aca16022f8c7910be11fee0d480408ff3183c3fbc6390be11fd620685f10ab6183c26247f38ab6178c1ee47f184420e4c05b47ef85e60c2a3f6c48d0a591fae119852c8fd308841cb85248fcf19dc00347e587ba1f2e3e585c48fc706bc0de86ec8fc3196c00347df86c2142e22a850a8be718ac2f947dd837a13523edc7c50bc1035e06b80ae8fb30d5428247d78c8a18323eac49d092e1f4e01b82a70ada18cc2db47d183c6079c06c80888bd317ac2f447cf87b21f3631b87cb8c72178a3e4c7a90c1d1f1e3e2860c8bff18ac2ff47c58c8a190a3e1c5ff0c5619223e0c62b0c511efe06a80868f7b0c6c32485d38c56174a3ddc46d0a591ee62b2859e8f6f15842ce47b58c3613922bac5ab0ab300dc2ac85748f670e4c1ec47b1821205023d7c0f101ee01023d6c24f0a951eae17984e48b97157431d45618ac2172a3d4c6390c6d1e9e2f787a58c8a17ea3d1c4510a05155600180370aa218cc2b64553800615542a947a1880a1e7e2cd879d8c2a17d23cdc39b074e0ad23ccc6390b891e5e00182a70aa6188c2dc4599873e14aa2aec55d0b311e5628885208aaf000c2ac85568f2718dc3c8c6390c4d165e31c85968b2715ac31885928f1f111c09d81508f1b1c2c3878279060d04ce099849d08251e2e19b834f0d29) (ReplayFast.packedGroup 6 0x239424d83db0bc217b42f387c50f72168429d8837098613840b381d492fb21d438884f50d1208cc36f8503083e25f436184550e16048423e8287080a17bc3d28411092a07b440186f492fb07d434445d184a212ca0a2c5d10baa1fdc2c7859f08120a740a2841492f7104430185ff0b6a192418c897989be249243ac6890fb21c3c4b4887503da1bd24bbc5f3112525d61be852e927f0d3416e87ab80e21eaa43ac50308aa1c2c13c841f12ce1c4c03a893f046a08cc35486df071a048443a8862927f01d428184550e16259c389834d08a21c5c16e870d0cbe1fec35487ab81ce0e343d547fb92e624fc46a80ef0ff609924b9c0f312e306ec13649678a06222c388895f0e1e14141b186890e16259c046871512df112c4b449678d12259c36f847d12db1c5c4b5c45112d307d436149678e1a206c11983a307322584296408d884a02324b2c40312c71ff4183408d865e0a1c27a82f304f2227420185ef0bee173c2d9831d053a0234344496189120ad24afc35f0a092576296852f09121e6a4adc52d090e14bc3cdc70d0f3511a62da8602858311a42a4428185820a023f7c2ab05011f963d284148cff1c4c195835511ca0f620c9c355064506460c881930a9106ae0df81aa8aab107c03885550fca1e040fa86d908aa112c39c877b12b612ee13c834709ea0a1c44e87ef0b8617243d2858f082212ec14d41478cfe051a4adc88b0ed11f96228895a8aab155428245758aea0a222aac77312ba0e34073807112b61e041a184550e720b743f2855492bb1e8c4adc1f50db115564a288630aa92566140831092af0be417d87968183055c060495583ca0c842a547c78a761f1c25e44af895e15224a9c8450f9212fa4a8c23b121d253e309848312771e7431e8520924b13c41da853a860b14843e484bc823b0cfc1c585230c7617cc41c863504f210f4431894f12760c1c240847509c6136c17b8305054e249408e85568c27120c309494f84f210f4201493b85ea0e1449d8522929b11fc0ce888692971ba411886b292931db444587628fdf0ccc3f7493d86860e2c49e851e928f163c2e44945866623824a1c09f01c202ca3eac4c5097e0b8c16d87d481170e2c17984f1076a226418d808b07b125061c582dd0a3e0a842d8863a927f2354133487f88f209e443f493d8c7620e4187493b8c7620e418342e585ca1ed2100c4a70a8d030e13f811d0811029610081fd018602921a8c2f5060d080e1a8872c8183031c0608202927304342024937892e104249ac24f04cd019623d846f08020a9c2ab82f700ca0c2a499c73f056924c608d8404925f043c202492d81d20f72082c10503c524ae0e682f70b090e2616382cd09850e1e16d838907ad0dce001858886db0bd4051838706da0dca494c27304de0c2a1b6c2f506da0c2205ec0bd017e14fa493c2730f69236628b83b911b1249608783050f69248e28b823f093e14f2490c907081209f42d2491f8d960ad248ec64b0b3e104248dc47b0b7124660928408922f09e43ffc7ff03a924563dc891382420752488c2331181243e09581e29213126c277853a920f11bc202437f85ea0dfc18448d9848214fa463c3f90fcd23061368267049a164a433c8670db91efe3df83269177109c202488d8fee16ba43ac5c90f3a1022428c5f9081120c627a860508211fd60f181e701b202223e8c7f9097d1efe04283cd06451ec628b86448cff04ac3e8467b8a2e190a337c19d08fa0b743fa466786fe0e24153466585be0b5c315428584ea0a1414d464589e220c2321c4ef093614f231cc1f10d3d18ce21e863184f2102229ac2330a6918ae1d983b90fa5066e21b8404805b066c016816a8c530bdc184462388fa21b2310c77b07f2176a2bdc58f0af5187e34c83f90bad187621e89068c2b110c28145558ed20d6c39c415582aa1552309c119080918260ce84c48c0f0b242ba828c8c0306bc131420d84ae08322f5c1c70392154a102c225034a06d410245df88f21b52102c245040a01021bbc3770415177633780068bb719ec00345d78ca6001a2e3c65d000d171633680068b8319fc00345bf8cc6001a2dbc665000d12d600c84b4852b0b4414a429185a20a42149c2d10525168e3338006851b0b24146428b85920a2a144c2c905110a36138828c851709c4145428984e20a222bcc5a30af100de2ee803685cb188c17245a98c4616a22d2c6330b6d000e31980028ad718c42b541038b4a040a02ec5a500b9002e2d2800a8b1716942c545918b4a16422d8c62b0b61161631c85848aef18e42bb45b58bd6175a2d9c5eb0b69168630a86128b3f1854300458f8c2a16ca1b9c64506e515be322856e89cb187c27245878c4213922c2c61d09c9118630484608aef181c23043738bb60dca172c5bf05c915ce2e082e48207161c081456f8b0a040a02ec57700b900de2b980368ad715ac01b45638ade00da005c56300150a6619a82988ae3231c46c413389ee04ca27ec45311750bf62118404826b004409a42e584e60bf2013c2c705c900360068026851b004c146428b80260a2a144c01305110b9e16382e68107003c041418985aa062225bc2d310a100ae00a802a8113005c0444087802e021a25ac18b0f6104fe00c813e89670b542594141803205021e6c2d307990ffe16a84b4879f0b4c1e743cb85a60f2a1ddc2d5096d)) (q (ReplayFast.packedGroup 6 0x17dc2f9867f0b9e1e942b0863b05b20b8418e831908220c1c23880c9093a1b7a4d6c0170032079a3f9c0e707261fca106c9ad0419096609c825903c5274623c893b1389200600c8800939f07944d688528113033c04448db8376235200ac01511b5272e01488d481ab090c11381e503c604e44e581bb008203544294899825626c23e4c479071612fc3e4851e90770e2c0e881d30a4e20ec44c49cd847a1ec24a9c47912a525e61c986808f7b0bcc27a83b512f2126c09587bc934311e44e285f70be6158431d89a08e2f11e438b89c49397089c49a826292f3126c27889b112f217fc03d864903ca08ec42348db91b605424e4c1ed0df51bfe0f686fe802b005400c8150938f090c13249c588f2270e2108404919f083c11a88cf03a926fe23c850d137d23a627788e88bbb1bfc09b85dc938307b437e49bf8a3e26ce27789b2937b07b437c48158082209440a826a937707b438149b988c60eea4dbc0f904d5204e3d48812936b0e2c18349b3893618d43d289b092f30ed424d89b10c0617fc2da864912f20c6a4d8c421082526be0148152935b035404448b38c7a168431a87c50842126c41b83d50a75209e41388b293570e5c4a249a980f201bc34947cd87261f322ddc50d0b75269e39d886b0ebd25ee35682b4819b0a1c2788335076a25ea029c0cd00a521263a68848934b085c0ff49a385aa0b4c2a349a1912e147a032c40100ca0bd41854997804a265c38c499f87060ecc1ec499d85ba0f5a4cdc47d024210124ccc24f10e5265e0fc8688913f227c409499587060ecc1eb43b187620a624c4c4a7100525ae0be8179082525a608a8552929b0eac2458532926b03cc07780409263121c296488d849e099c1328885031117461ba88fd0ba2151a012c0250dea07b434447f38fe6149a283c3550a0d221e20f85028fb706ec0d4882504ce12dc2a547cf88f2211238bc5f510891c461aa87df0a0e112c14980868e1714fc3ed83d8810f0d54043410f88ea043c3cb46df870a1f4a361c5cf117919fe201888d0535197e13c838b10fa149a287c59f0b91136612781e99006106c0f1419186c220ba046c479126100963e7808d0e1e009438d870d0cbe14141af86890e2606440f486df118208c4354839301ce19fc127826b035e25a20f4c191011a1c3c282835f0e260d8438587d90e221a24281841f06561f3c012871b03d21c74127826b032e132c38b82dd08fe1314443860d0c2e136426f85cf0bd2152c1d7898701220c6a265c4cb1005064649a86df03d21c74127819083d30234387850506be1c4c1b0870b0fb21c44281841f0f9e009438d850d03d21c5c3d1894f0d8507a6012871b0a1a107c16e850f129a1b0a0c8c65f110a06441328189100506464428935011a1c3c012870d0cbe08e407980410fb2064404481e8926b023438787d9126a097c442808903c924d606f808d0e1e14141af87130f9e009438d870d0cbe1e3435483930cfe093c1328593110b033c0f2467f86be19fa3e7c0250e361c3432f820f11de087c36f88c10f1b03cc07788d513111c564428526811b1c5438b85050656009438d870d0cbe11e4046870b06b60d8c38886890e261f3c1c588390c76149c28f820f11de087c28686df126a1c72046c0250e361c5438b84790a0a0cac13c808d06b21a2438980750f1a137c49e408d8e2a1c5c012871b08f21c4434481f50d86162c046478d84f210d414b847905fe0e2c44d878c8e2b1a244b5850286430c840f2408d811a1c52287c41f004a1c6c22588ab0e2911c6238850f0a41264e24f84990fa51f3e179807511311f363e785228cff009438d871d0a1a19fc3e6852293230b7421588368f67039c3d9498f889610724a3c9470541250623c8279086a24f404b89408a170d6c28548ab88f221e44558844931b10ac143829e9317147c3e683d6930b1084277898491d31084474487989e2126c43c495985560dd44ac48f791ee13fa2c3c469063d0c362c387b50f72170c31a81d5061a10042924935926a093c07789898b2609924c3c2dd07b5021e193832301b6021a4c2c49b08211f2e3e583d88f7b078c0f3823b00f61ef42a049678a26259a4c1c29b08221e942d649818b52246e237891a92ff126c32185410a2618aa4bec2dd08f609dc41b87f90805259e28a87d292bb0ed4315860712b709dc14d490f8c8e193432587f70b66168420482a1098622ee086801d032e052a43ac5150a751eee3d2890f082517ee2fd85ee8f37046c45d4145884a05122c5c44b0a0514061cd852e82cf0d842804147858614ba012c9670e26197c281841f10ea1a240b3895b0e2e1eec4ae852d0dbe11b43cd871508961124361870b033a046401282dd03e21bd426286190b16051a3cdc5030f76256c207879b08b225b61b085048f3721d438884f502ce1eec296846d12b61c5c281841f12ce1c4c22a870b05ba0a1c4b6871d0a5e0e6c3cd846312df151c2a48253079525b624d883711cb1f5c20847bb90ea259c28187bb0d86115447247bb8a0621d438781670d121c4420f80750a5e0df44a285c90f3a1eec498495b82ce21d44b38503089e256c472c3650a09059e344850312da1a244b387130a0625bc38a816705ba1c2c22a896882cf1a244b38713046a1aa4073806f04661b7c10788750e220ce4281841f12fa1c4427a87130e3a) (ReplayFast.packedGroup 6 0x5e429d86670c560ee41e985790046020c150857b01350b86215849b05ba0d342e4858f0f3a1684261819704f20a84451840880cb183c30887990fee16c403282e083a303f4327849d03a2126c277801703c220844d8823b004a17fc324867a83a3103c14b829308560b740e8843505ba0d3414b83d10a6e13bc24d8401107626c42fe86030f4a1e643fb85b30bd2183441b80651002039c45d88f98eba1cfc3e486ae90030b741ee898706fa0ebc0c9875d10361b92032c43500ea09e449489830542102400982c9003e0454032466d85ba1d5c21581d08c9f200424e45c58b16171407e8297093a0f4429b867111761d5c3a2867105ba0d3436f87ab0ef61f2435a45c5893a239407e85c50939100616e834d09de126c06687410cda07443b487c90d6201bc31b80250a2e0714109883b0dce1ecc11d853d0c9e192c40987b90b4207542008836907711f442387f9106d18de121883a83a3126c2868479106e0c1430781d10fee27122e2c637019a19b444185c491cb04ec3fa429180360a4231bc671110618da3c8c03b00561e4245fc8d511fe0102456c24303c5095609c825503c520ee11489ce8cc7103c22c43ab846a0eac29840fd893a03f41b981f50cc61b4c22485028cc707d4282832b06c20d6c36687bd0d9d0dce0fa86c681fb12741e88537106a1cac33180fd0e72140c22585050e660cac3e486ab01ce0dcc39688bb0e5e0ed441d85e10bde0f641be884710361b82423c12108fa270a41dc50308961ccc24d84ef0f4a1f144d88951108d0dce39586630f921aac281844b0e66126c27785050656107c38f86610e520f4417f807506ca0c5c1c683730f66078c370812b024211f44d887a708091f2611a87fa8f6708cc456437389de08ec12180250a2e19ec323864b0f321fdc495859f061e0dfc4c2827f0512169c0018115124103f62c588350a6e0f4433187b30e5e22ec396807506861c7c330814303ae1ccc24d838b0a1a108423c89bf13421f240bc80fd024a20ec09a82f706e522ee283835508960a4c44cc19312b21efa3d9c50d0cc60c5c19c83b5052211e43d98925092a126c399813b131d1ece331872b0c8e19343d485e9108a1ecc10a86ab01aa009224ec7db110a20d424e8468910b07b40fc8704893b1274281471188f210140e88844893b0b741a687db137a107c225849d09de126c06689c103da197438889c90dbe09e43d5814910261a9c11a89730fe608ec12288678cf6009240ac67b1027192c487859f11311fce1328267035224d23edc1ed03ea1b0236fc34d0a1a2502066c42b09360332361c07110d10a3613c82dd086a16c441c85f305420a6c04b827105920a34201837f1301196e1c683dc8ca7204c3234521884a1052272c5cf06310b7e16f83da8793109444042ad8476086e42b85d683cf09dc13d879681b3079c06c81e2812b09e404c80950cb505261e4869e8193143429d408f8f46023c06481491375023e15685050656140c20f858b0972032441a814908f2086c1af888b1392270424e808f08d112760f68700811f224c27a84bb050e17bc04786c28437086c234c1ed0ded086e10d86fe88c316d42724159892e0564230421b88f214141958503083e086c234849d041e11e41138231004a1444290863b0be607b436e812110cd11a64de8505065611e410d8469093b07b4353446992e6194c41287db04c9086e24e820f0436088c0128249134611a4132465f85e60e5c038888e8cb7251c43143158b6a17da156c4b9019205241568249004a0f242c589a30cb6194c18a465b841e08d411981ed0e021a9c36e81c500de130623e812110ee270a190c07109750ab625c81490a0a032441a82ad0352099413584c1046a152c1f28320898303241e4c1ed0e0d0ab625c858b0ca614141958503083e268c2a58549075e125425982ad0566118c26087390ef61c1c040876906aa0f243ae80410aaa06ec35d893504d5020627b82870102161c20844c19346140c20f858b0a0a0c54295823504660f7c1d686ff0fb20f2c4e08039102a065c0f686f70e021b7416e84f5050e11f447284c08ca707b432e4149849e23e412782590a960b4c28181490a0a0964127854b05a60f941e288bf12150c8601d803d035226da0a4c3210376052402080db03c10c86127826b110a152c2c58505100612cc1598321079517461a6849d85ba1fca238c87d0a4911a60d7865b0fb50fa610f891285c310d44bb40c98192083c348865305c20c5434f42e18192083c3488653042a00943ed82d984920992064c8350d1a032434f858b0d32141419587a30d36140c20f86910ca60b6418a823505c21a041af888b0d2626a444e8694862b162c28287a30fb614b4297826d04ca0b0c1f480d1104a25cc18a85d105690c5616182b308c60eb42a387d907950b8634b82dd046a08cc11486810d0a009409081c5138617bc2fc87a50f72075402f89a90fb21a5427a82870cfe104413a8495062a25ba16cc46d08fa14b4119868481931e8c34d84790b161a64282832b0a06107c41a868d01921a5c16e865f0d261f6434a84f5050e0b6429084df0a220094124854b0a920ebc24a831908d2104216cc4790c6a18ec31e87a50b6217cc2d08415053e2714262812b1175032623c832b0d161944347835f11161a4c34a827911260bcc27a82870bde))) (q (q (ReplayFast.packedGroup 6 0x29e236866b0b161d140af83fb04761414281832b083e1154395803f0e8203341c087430bfa257c3fb80a6807f00fc38683fb02be19ac2c5874509360b44169819311161cfc3a1827905ba2052053c31b0e7d00fe2d1808b0e9e19ac11483fb055e00fc05380af02150b5616a874d02be18943d2866b07f6162c3a2850308aa261439582870e82222c2ff45ed8cda0fea16ac2d502bd153e171892c85ab0b5411d86250f8a0fec2a7870d0cf617b22a7c2d50486232a16ac2d51195073e0e7832885ab0fec16a87530a9e1d1424d84290f761892148c06300e6155a07fc1af01fd022e04582908bff1a4400b8742811719ac0af808b0e86222c3a0882d0e5619dc1fd895f0e7e11e41c087a70635022e1fd86770cd60b44167850d093617fc3a080cd124a1cac32384550fee022c39f8361054609d423c84210805022e28683fb0cee126c2ff8741124a19342f485b50c8e1e6404586908bff0b44169832305a20b4c0c9873f0a1a19dc1fd835b0e5611e42ff46778cd6162c3a2402b8056052a337c287063118ae31586cb0276112c46e466d885217b22a7c66d03c50b5616982d50a9d19b609e85a28cd718ac365466785e6051418c466580f60c7a327c2290a590fee1fd862b83ea1a42303c28710220c6a2ffc38b10120c6a2f6c74507f2168a1fdc6cb07f61d222bdc33b09fd0fee16782d50fba1144148c74d045f07e4348420b86461d020afc9a30ea502e607a83a507e1029e25c80a7045e0a4415482b10a5a14bc248815f035e082c05c826c85230014115410b8216082a053c227014d02a623e8290814f1d3c01986f107f21dec3938679000a042c1fd82070416211c210823b0152029c2f782b50f4a1f1415b88ed0486091446687890e0e010c471849b0c86150409987730a261002148c84708421f42115c22712e609143f942058a0e201c14841078af6270a019c22b02be00cc083800502be08122f1c0750d3905d60ba817108da24e22f0c77f08f21e12123c50d0c89041e08381708067091c01945cb891e2582019c0331039171621b843d0e69103623c840c828f051c2964247845602a4123457b89361f422bcc279004d15d634388850d0e150e3d187da8a67108c27f450f890e14c225dc26d04ce070441244418fb61a1a14cc511116e172c292428b873a14ba0c1c32d0f79031e27788b2804f0464220400f8716143429186350f8a249419685cf05e613c41da83190c7620e4183863f0bd20a6432281831082031c166800f07b20f5c02385630b520a2c15c856b0b7a126c013438987121f521d8c2f90761022e196808a8883110433741e784de079a040c33d01010b2e1658664893b08c43c64417859a264a1b6c51b06d91006165862a86431084190408d885a0232139c27312ad0f4e21584ba871f00144414381884221e2060c1cb01810c6e21288928617004c303406583ea019214ac74d0569006e00d82948527006c14942e1804a1c6209fc2f505ee155c1704109821204fa170c5ab054e0a2449b429b86ea0f3a146c2f3050e0cbc13c8415050b143c18541d18f4a14820d4c4890a59058616e842b053503f62fa852481cb09ec48c40c98ea60ad204cc4250809024642b87e6802f005c0fa8065093a07e4048829705ba10d446384b90ef2115c41d86ef035e03ac04c4095918e1de2048c1f90e6e024404a87790936108407e85ef108e1bbc3bc84ef01ca04dc2a185ff0c9214ec06485410a2e1e1411d8719046605841fe40fd8f4a1f142a188610a8102563a686770129024639b874d0cee1d2c33a83b507721d9c07580e50dde02443bc8015802a06ec0d488be8123126c2108847107617bc2f982e30f4a18444c280910ae903ae09b87e681cb1d3433b87e710ae272c4194099829a049c3f340158276113400a4095827611340f188db0029024623e8199097d01960fc86d6802f127407e81f5002e0a5c25c8065081e116428140658d8a196436486d300ca02441be80950db20e6c1d383f7123d025621a82dd069a143423c851f131618ec31e863f077216c42d085e9097a0f7424c849f01d62572048c06505ba0d3404a809107ae0ed43ec86ce812b10d416e834d07a214dc2f085ed0bc617942f387c50f721fdc3d485b10b42025404c87110db102663678637004a07143d8823b013213140cb8265041e08d411986a30d7e01bc489409988da11f442f86be8123019436984350d8a196436482dd069a0f4429b828d0b62174c04a86cf03a213c41da864b07b61684072809901d6024414280e705420c6c36c86a304ee0be411a89930a6611b425e42858a1a11e41c7838113261f1a04ac29706aa02541428310851b0b741a6829707a214dc32481d10a0e105c04a41d18d8a196436486cf09e20ed41ed80df01ca039c07586a303a21b6431b8235004a099c11d87b083a30e3c1c08993019102561aa87bf01071fbc1884065886a0b741a6829707a21b3436f87ab0db21a8c11a850506ca0c5c14685e512ea0d3404a83dc802f171432780fd052e12741e8853708560744200806506aa22ec00b801b064d01962158401081e0b741a6829700ca19ac336875d11f20a4c41d80e70dca20043d985e10476090c3e2886680cb0044066842b093613bc16e834d03ae01d4170892912fa09e4032886310260c2c4c188370986137c17b82c908de) (ReplayFast.packedGroup 6 0xd5444c478d8906227a019c0330d11181e31d85f30335004e0098011082913b62408402827f11e43c6406d85e604fa005c06d001510b60ce842c85630cfc15844db884a13b2239c4f50c0d0566239815885a30cb4168413f89b604fa186c0270619002e13d800a8f5710ac45541078842041a045c22101150a161978284814f10ac053459f89ea167a2c3c4f50b0d181e212860682b314640ac466d884220ea27cc4f90cd9049e0028126873b0b0c1ce428d89ea0a3214cc21505310f2627a83c88e830f443a04101820220fa3cfc2f310ca170c290c2870b9e22c4290478d84f210d42014763865e21922e0c5c10dc117ae1378402885b10b42f5402f89aa135c24383ba801700bc091801f001621423a9c45303561d4c09c814c8ea7114c0d589af00811d3621a874c8e9f09e423c843510fa2112290c7a5112a14823a6c27908f224ec20647498c862414478474584e21042146c42505191d0e24d842112a517ae08c847d020d0cc61798331061100ce01985d685cb17ac172418b929a14bc0c5852c8a2b14541d9853e8e830d3c47386928ab7156c358464b88461042054c49b0151167e325859f0862220232bc3b5066a2672314c6570d6901ae03586288d970e6c365466d825e0f2213fc27f0811199613c88048c2710bc14384ff0c4a173c332866c8b0f0f2419a82870b0d156e35a86b7019a1aaa291c6e70dc20334376415d884e184a07dc0fb02b9053e095814e8363156c29141a385f6016c18e4127824e052c0d181b100810a161798279050a0e0239fc45107021dba395c0030b1204d2336c7c50b9e1e9418c84df0a7e19b420a414f821a053a276c27912c6102226ec84309fd062e24385ec828b09e40a24109840e078c0c5810885bf145c0e287b485a30e3403c88e081d303a416f42b184f21fdc3cc88eb10c5022e28687cc804f009c15884e901161a62158c02709da0ac4168899909ba022c341471182421ba2319c6f104621aea27bc147056913760fb802685a3009c27382d0804f022c34e808b004e1c6427b809103d31be428240278116009c3ec86930a06112c224868311ea1a3431982790bf217dc3dc856103d21a7c3ec869309b61414445832b136a1a5a0f4c08b09b6137428288cf06561caa013c08b004e1cfc12781e90a05009e04587410fb214141ac835b0d2e1a4c34680270d3e0e2c38885c90f3a162c34188f50c65009e04587410a0a1f64349835b0d1a09e41ac86970656136c281858b08861a0c47a869b0c66009c2fb86850ac208cc3954741811608aa27bc68709ee1a6239fc68709f21a52116c22d0a590e76351839d0d7d1cae4ba83068e331a5427a86988e23136c13c833f060d1c362258455052508ae35084f10d29024635084ef0d31022e11581f9110a019404580910f0d080e1a4820281ab1d7410a870e8033035400c88ac8123093c04846e38f3e102a365c3a7056919ae3ce840a81930e9c1cd80c88c57084c35d44d98a5e051c1cd8294827b04f43fa422b8a0a022c26c81f5045618ac04786f90fb518ae04584d903ea08ac3ec85030a0a1b8c31587890db62224365422b8cd6023c115462b8c56023c31584d90a0a07d43ed822b0df3093c4aa462b81161364282877d09ea1dac3ec835b0e7618ac3d186cb0f0611b423e885b0a59127624e84ea8d97022c26d86ca8dc71b7c04786c706b608aa36fc73b08aa1b6a365c77d0ebe1ab618d87fd02151366281844b011607d43ed84d90db51a4640189ad111919de18d876c873b0e74244891e8abf166c236855e8cd719ac3be466d825608ec0f0466b89ea1daa326c1f50d9918ae04585ff83ea1b6a2f6c39d0569042e1a3810a8b97172c36384250da5172e21e84270e6508ae36984f50d9d00fe01f822a806700fc0194015807e00522e3c03f1199170601f85ca897700fc25d4053807e014a2d1c03f0f91035601f80d48b3300fc45f4593807e1fea24ec03f093913ce01f893489d700fc46041ab807e06aa1fdc03f12210ea601f8592856b00fc15a4343807e235219bc03f1049069e01f81a685ab00fc42542d3807e1eba122c03f0489010601f804085a30fe42e042cf8de6087c3c4422f807e1af401985c08117022c117428185020c42045c08b09e613bc38081f50b161b02157c46d1135022e27782af0a0a13c43b183590eda07d436984e70a06005c04542af8a0a07d427882af06b2239436742af8b1607d43688017055d015e1a183470e610146028805702a10ac61fc85c6855f185436a42a988961124363422f89de139c04a420b8f0a1dcc1ac876883cb0794382415f87520e6c1d3897a821709e442e408b8ef211443bb403f807e08bc3a6815f09de13cc3a2862b0df100fe01f874d07f619b401f874d01161cfc16a8691069213fa05cc34509fd022e04580b905a20b4c105803f0e9a0fec3a182d5066e13aa05cc32b007e1d3416a85ed09fd022e045874f059e0b4c1cf83ed06560d74395803f0e9a0fec21f82d509fd029e18d87f9097900fe0af808b0e9e19ac1fd82d105a6162c3a280a701721d040c9850b11161cfc281872b0e861a441a1841f05ba00fc11d87b310761b8a05cc08b0e9e19ac2c5874502be0fec16782d30d22140c22a872b019a1d0c05c86ad0642166439f40af8fee211a053c08b0e9e19ac1fd84b905620aa405387b30921)) (q (ReplayFast.packedGroup 6 0x112c28387f483e71dd4398807105261d3a057c47f03e61dc40d780ae83e71a5c0f985dc815f1a5c05786b308fe059403887a3011e1bfc3b78775027204ec4a584f30032098c389823b042a19ec32387a90e0102be34b86ff00e202bc3b888350f46023c2c5873105261dbc3ba82210e7e1d543a7c7af0f561d8239fc07104421d3a380c7cf00e11ba610f84230ad511fe37480af0e7e1dc43a9841f0ede266c038847f043e17cc31d88450e011d4e05785030ee11cfe3b8869703ea1e8c3684733827613f41a186988e3308543ca461b84f2186a388c7a103a9188e08c86228b7b05ec2de44d1888e06f424384a509a1027e0e5809e840f1a643d881e280e301c40578770830b08a4029c243040e214c00289c7030a014a33bc34304d502be0fc869680e31dcc05787550d2e19dc03887308cef01d413c83470f7e162c212871106fa0c3c2e4879d0cee102423681210fd61ba2388c42504f2204c01281c50a5e083c11987110ffd09be10981d4815f1dcc380870d0da2162c13786cb10361ba417f8697106a02bc398470d83ea1a5a137c96d0e6205ec37482ff0d2e0fdc057c1f50a061414368826f0f461cfc3b780af0bf91c063ba869703ea023c36840718d2e07d441a86d080af0a5c02b850d08f209e403886b30e9e13ec3df821505c2006437f4315850e13d445e8315063513960478782847f145c11f84a309c9008e01188a88dd70d5438685068da708842dd46b583ea1b52329c3b5101100160028652836b00140da449d800a12720d6c0050359070600281c08af700142bd45c7800a1d4a0d4c005035100fe002803e802b001400a45a3800a171a25dc0050975014e00280528b3300142d14593800a16622bac0050b2513ce00284f289d7001427541ab800a06aa1fdc00507f50ea600283a8868700141a14337800a0cda0d3c005034d0626002818885ab001416a44b7800a12da122c005048901060028040813f085c04f44e188f21d621ecc5750e0502f61dc80bd07b1001e002800689bf12b4128854c881f0e5c03c8221081e07542ce855d0ac218ec44b8524881f1384271888e870b0e2c21a827908f20e1426f880685df103c177418f881e063a0b0c40f02c100be207802e8ab7103c2ad4109881e04220d4c84d03511a6643981a88cef103c33b45cb881e172a338c40f0e31024620780908c2b18540d4465d902e06a2154c2a90351005600a81a882cf059c0d44657931e06a22c5c58b03510a3e14781a8895712ac0d4441b883606a2258c4b10351129625281a887f30fe40d4413b827606a2223c4470351112e22581a8889b11340d4445b881e116a224c4490351111622281a8896b103c25a44b3881e12ca0a0c40f0281107620e81a8895312a40d44419883206a21fec40f07f90fde1fb81a88037103c00d43bb881e0eea22bc40f08ad0a4e207829289871e3c0d44443888606a21c2c279067e0e2c4b24005870a00140f685d688b309242a54417849215221edc4870a55035e12480d6870b26b432e42d3804e0e120d4c69907b61db433881f903da07d43bc87010da620d44af87a3011e1ccc3ab87770efa01d413c84170ef6140c4a487630b921e740d483fb05a61eca20bc43504f20d1c33884790a1a01c443f86b5041e164a1edc69908b220120d4c6eb08fa21520cdc5f7033505ee11981a881d30e2c40740e385ba265432b83b507220f6c07480e3082e05ec26145b98fa216e20dac26d04ce06d412244598d321f243bb801703ea11643be4813845214ba408c243040d062e11a818a835b089c0e080f309e609140d641c184ce070413647f3890e193a0e0c1c104891f263e486d303ea1a623e4c69903f21fca177c2ef0076114c26a89b90f9120160fc877885cb009c17247f38f461de23f6c7f30c451e4e1ad8504835b06b413242d384960b4a329c26d04ce09342e345878482161a22cc08f0da50b7e20d845883ff1e4c293415d804e0b7a0aac393100903f607e815c813f145c0ff883f013e02840aa462b83d61bea2a2c653048d03f624180fc89db0bec17c827303ce13b2272c91d0a89101e11987ec84f7048410e87ff03aa09dc13d859504e6139215dc8ef0c5505ae242816b0576101a038c3970a3e18fc0388561061d1e6e01384270bf61e6a404c0e70115201e43e851e900b11fc111852690030bbc26a47fb876a0c7a019c68500661a02062c24103fe031429f417f847e07f40bf853c8ff30aac15984928fe71ff43b145418f4a1f1447489510c8505ee29d854102f6259a3f7c39303611c8609b81268b5b10ec4a74031857600c20e8c1d10b59136623c85d084e324c426c426f8eaa0d543b0416184e209bc38f81610e411f9e24187e1824202623eac12113a1020624a80808fa304944b4470d8e1a0c9a3e6c07113551f2617788588f7f07d436847bd824221b237ac1c3038a1bd23ddc44f0a0511ae12b81e2831f11ac0c784b28a37146c2c2478d898e14aa379c479086a1ab426f887e8af706ac22884d686f307d436740d78412152c1bc80d686a31bcc377808f0d7d072e0e58157107d043e1a88409021e100a1c2c4390af50d461c283508b7b1b2c29745878a2e027c1dc883d1349102e13a840a8ad704843c642e78ad616f4173438f935a0e3a03dc07b0256161a3d8c12b11d10e3e1c78006827b1bac09e87e08f5f) (ReplayFast.packedGroup 6 0x1e1410a80990e6e109413c87ff021a053402c837d006d026612183430bc213f4014841f0efe052c086855680c710941f940598e6e107c22b827900a21bbc29a8785006e0e2c1cb822f04621ae2028c211008f04843ff4037842a144439b841f0cea1c9413c830d08e21ffc17a82f708ea120413140358dae036404a869d006e078c3c286750e4a08ec1a1824f0486010c3c382e1006a011c27e859904e21cdc35c820f04661bbc03781c5024210940ea800b0dfe1652023c24f0f0e005c3bf403584860b840e2824f06860b3c07b835f041e08d411986b90dde01bc023803509821dfa01ac2f107ce01641a98034808f00a439b85dd08da048443b87e0806f1b5c06c80950d3a19d403186ef03c608ec1268343049e092c12180430f0e0b8410a8099006e03dc38082310d7201441f7806f07ce0ebc1958353067a1d9c1e7873705660a1c02383bb00fa01fc04d814d083e08fc2b1841f0cea1c9422b87d109a6157c45b409b82de069c3d5877e80a30bb402840378dde00dc1c9849d0d7100de02180368133090c1278343008608ec1be803785c208540e287870a1a009c33a88a50c6a06e43e280c503fa05fc29e845f006e163407d8006808f01cc03782150a2207140138287063e17642ea85d30f7215942c7864903aa04340a6814b083e007411f829f053a026c02382b901c2242417340738672194a031c21f05fe009c34e86750e4a120c04c88ad05c2071428881050bde17e42f981b90f6a1ee431d88d70a4a01bc039806306de0b942b9857f0522055c0524105824205943f084050e6e107c0a685e1020a04a204cc21f062e02640f0823b049e15143c3409982ca1474235821f02420c5c24181650a3a009c3c387170efe08bc0f0824d0686090c12f84fd05e208e439b83a1084a0fbc04c87f9079d07860f0808904d511ae127846b04d6099407a823881b31b5c2d180eb01b117d609d844d0d32178612683430b4622e22abc2e109721e142f084050bea1c62081c3c90c0616d42fe87f70c0a1ee42128287024207143f080e503aa121423b81a3054e155c0ab810285db0bb4178845689830714260463184ee121433f426f838a09ba162c4250c6100d601a82c501b91cfe2cc86bc87970dd41e544c18422130239ec0790fd91cc61cf852e896b0fbc1f682eb06cd0aae19e82eb07cd037615582e907de03741e7441987ee0ffa167c0050e0203c42d18264845f06f43808264836b0d2c27f400d81ca00320b8c13b1159054e28e821504420b3c117871c809708940da81af030a1ecc122804b009a05c40a58153096a1062395c29703ea1b7a394c1f50d4103260bd80c88bf70d2c21c81b081930324297409989ae134c2238495050e17ec04c46df8dbe140a2eec35f0a5512be16a825d0bb90bbe1cc83a3126506fe0df82ee830f061c257457188a606f42b8471386760ed420d471188aa0b24284470d8b4609aa380c34301ee001237fc1b9013d05de05080a30d6505ce0bb817300960636068818c8da3150400a435786ae0faa0d3c1a709a519de07880f700810f8617883e10ced1276118849c8c9b07d434944f18d261e8c326418d831a0102264c4c90a8d0af622984f0854708940da826501ee0912147c2eb09550a0e175844506ae0a3c25582a307ce0af414144ab81ee03c42554553874a08021dbc3bf0569007e14382dd0b6616d44c6831d063e007c17d83b70aa6158a2dcc1eb0d0d098e13185b8813f098c04f40e384c6038a276c26309d91b26131891a821f098c08746b384c61e5a173c26305cd01b6131806c8343098c0d041e784c6079a34bc26312fd09ce1318272823b098c08e468f84c61f4a337c2631241169613185a4854f098c153455984c615622a8c2630aa115b6131856c806f098c01b456384c6158a2f1c5e30eb5184e07b83428b27164c1a188a68bbb0f0c2a642a3851e0d5c15145b786ea0c4219bc2f1066d15ae1ae85048a630e8c26a452186b21412279c3a30a6113c617584d686270d7c18944d587320ad2267c35f0a5d12ae02082d50956135213dc26304f5027e10b809e894b13d4290447f89ea1e7a20dc4ef0c2508fe27a823e833711e40cd417f8a2e05fa062c51701890fd6008872a87e7087c2b54023869a008a1f8c4f50cdd0f4627887fa857711f43de41fb83f60aea1b5c3d106d503e61e880f8875b0f441d6436987a20da21b2c3d106c90f361e883cc87970f441e5405787e6015a1f7c3f100ad0fb61f7805687d70fb402b43e787ea015a07bc0f700ad03c60788056877b0ef402b43998732015a1f2c3e500ad0d4e1a9805686af0d5c02b43e387ce015a1f0c3eb00ad0bc6178805685db0bb402b42eb85d6015a1efc3e300ad0f161f0805687870f1402b43c18782015a1dfc3bf00ad0e961e1805685d30ba402b43a38746015a1d0c3a100ad0e7e1d2805686c70f7c02b435f873e015a1acc35900ad0d761af805681eb03d402b433d86ba015a166c4a5099d098e13183f90b6d0b261b18056858f106c0f1426384c61d2c013868f03ea1b243d1808f106a1d1c3a88729002e015c4af873d068e0b3416482c7084a09e44c1426383f21a3a0f9c13b0fe902be19e898c80af015c38686d080e3228438840578d2e015c0fc877080af02bc34b8071106a1e8c04786ff0e621dbc3ba88ad0e26015c10a875503e6)))) (q (q (q (ReplayFast.packedGroup 6 0x4d408b403d8d1a011c350803d0a6a1a7446481bd01c2048408b82290d1208d4340820f0ca21a2c135823b0686010c04f82010276111c1fc81290299080601e853501c2048434e86650fc21a4c23685dc813f07142f785f903721ee404f807703a904d60de80f704be04d433b41e18272078209ac1390b26078208bc03d0a5d02d646482cf11a100f601e8285007a1a742988487037a0af405a403d826a14c4243835f0d260e7c34080470c9e101c34480e11352080408b86830af611440de803d005d045e08b826f0b361e74140c503089e0b14346420188860b3209ac3e3026a141434e413585d602d63468531090e11741af8693073e1a041be86510d1614b4327817b041e1a2407089a9016a14c426888d0808f011c09a8531109e0f1410041358a56122c24382b5077e04f42458487056a0efc2644047808e14ac2458487098e0ad41df8546808f0d7c29886930aa61a5409a868d065e011c34e8451088608043418671050e0ebc13c8666808f04d434684fb008e09c209ac531094e121c17584d3030e19dc25784ba808f1974217829709f6093c3d689891006125418b8047056a0f1c47e869506d214d4143828101c20c14349827902422032028c1c500a1011e245813507561a044d486930cba122c21781470c9e083c119868901c2071413c8046862f26243d683bf056a0e8c457431189d2187a186c1f90f0d05f6262817d09790c16274864a85eb13c43ac41f3847608f4132822505c101ee28184550e7211443c0869f03e61aec2aa875d0b1615ac06687890f5a0ebc127880b00f6078a176c7cb05a107ce2ba81f3016218cc281845108aa1e0439c8847050e17bc04787a5130a1e220f9c31703e50506411814085cf005434642e58f461a6c15cc385106a1a32159c2a301c107460e8861c855f037c135823b0c8909d61c5851e848320d43ed422d81b6202a0dbc1b701c108661d388ae83f7206c07041d7844a03820c9c37d07cd01b6236847d045a038202ac1d70fb5002623c85110a3a050c210821900aa07ec2be86350c7a1e943e285a10012126c277853d1246004c12080488013144428e805503f6274421084790afa18ec2f98403001217ac31a87a5014a19f401381c5022a1ed4036875f0ad619f423c84210afa18ec2f985eb080618d43d289d1001201b43af87df0e76174435040558286086407081af084211e42888231041a009c0e282150e320abc31a863b0c7a045409287a50f8a249c3da85f30b42004c201827500da01543af87df05261cec16e8305092e13b43b586eb03260d5406d85b7079901562108054855f144410a89d080ab264402a4219843214443ea40a5921a1ae405286bd011e1ae2125c46d08fa14b4064c23301c1029606486bb0496162c0e28517055e0294158c5210d61029601383810bfa1fdc2c2884705e60384357823301490abe00b8680849720d4355406d84f209f403640c9819210842c540c988f21c6431d85f301920384423858a819303240afc08f0d7903260b284790e3218f42d086350f8a06e410a81c5004e19540a180c51246012424d8628814b14bc0bd815e80ab13bc00988d90a2e126c491898502d2249402482890b521b22029c69102861a8402981bd000a0994125834300aa00bc22880a480a71a442cc86bd00a61e0c35082cf028610840fc80350dbe1f64285875f134e14b413c82ae80a71a44029873e814b07e401a40538d221a84167878300a61c740a1806f03f200d4282872b06ca032426080a4853f0894119871a8397173c17c87b506e20fc203fc28707e20c7c17c807f0d1d05de23b84850b4905a61d9887482470bdc17a86b28227085c28b89a5039605da05ac279068a0c3c2e685c90b021e74332831b0246044c242816902ee02d2148c82b05221934366429d83f21a4a148c599051f2724349428580ca234434e4271910a232434e4263806a1c1211cc39310f508461af828f0555030e061810e836b10e40da82b10c4d012625f80490979083607a826c83fb099c13280f105a9069e09d844d0bc1012602481a083031e94103413d89be19dc1f74135874e14aa095c12b082604ea07dc411082a060409a40e19206029206cc12f011a1e9c47440a58d0a038437780a50f461bb2052c0fb014a1b8441a86ee814b029406c86f10dde069c35f83850dca162c3ec84b9052e148c1a840d98d0a0364070c1f50d7d036637781fd0dba1a140a1858b0b320382052c0d9014a03ee0d386be81b31bbc09e86f10d0a03ec29682350d4a07d41a880d90d7d03ee23686ef01f60d64373835d0dca0bcc16486e10d5a1a1209ec0fb041a11e409e86bf0dde0d64373835d0dca0bcc16486e10d0a1ab42c5413d841a1bbc164835909721a140a181f10dba140c331813c841b1bb437781a70d7e114428186ee83fb07b434241a783ea1a12082c90b0996140a07dc5050ddd03ae1cd831081c31a941a880d980de1e8c28185050dda115406c801706b1036637086ed0dce148c142835d0dc902962c586ee8137083440f40998cee09aa02cc1bf068500d636b80eb006900de4d987ce806b036404a869d0dae00d43ad85e303c6093c12182e1006e01643bf878709821bbc1198017059d016612182e1038a0d0c27e85990e6e109413c86b900a2084c37787ff07f608cc246810d02e500de12182e1038a) (ReplayFast.packedGroup 6 0xc3c2e687b9024609ba050c7110e6a018403a80e90b1500fe03080750d6e028438889bb09f600fc170873500c2162c24e80e101d309e421280508143018403a84fb01420b844dd88350b321cd43c0838b042a03a431d883910c5028600c89ba80c30bd43ec8159071e1c0a02ec1cd0142018417d805d0bb20c720acc1ed0d35052e241840e824f06bc11282a30b760b643c14123907218ec2e18115024a009c28881c50fd21ed423a84810245047e3bf85c90f3a17343dc806f03da1c0c28186b5030a162c22a82e10e6a09bc18d810d024211b407087e304661ecc0b984ea81db0b2428240e38d860b4439a87930ec9023e0fa869a80870e341da82ec805307bc1a784fb0d0e0a1401486890486086a014c34f0f160d2c346804303de1a1c006869f0a2213ec142801500520384241812112760bf2014c5d710ae04dc2c9824d0052049a021c1ef069e010c34f806b80021a1a021c221042a07bc1a784fb0d0e1a2414280190d0100b64648001807a003434e80010c2a1a6c282850300d61a84224868d05ba010c47a841f06561a0c328868b0496023c34982910fb21a0434a863704560ed434485170f8e126424f809101c2067410b80e30c1a1864307861703721f142c887f70bd2161c016816b01d9024611985bc811f00f416e886d0af217dc07085e9093a0fec34080df0cb501ae12782c710050006035800d0d3a140c227868d008623d401e80010fb21a4c14085f70ac2062c43586808003003434e806b080e038401e80430a0a140c04780910d42113c346841f06561a0c328868b0d2a0d9431b8287076a20ac34486810a2e085c0e280cf05f2040c0968111000211dc250879a80030004139411185ae18c2000c00100ee09ea067c4610631023e3d688030df208b41e5878c80d7003434e85050a061a6c021866306b60d84349806b0d2a00f434881830d4101ae31b8233046a1a24070868113521302021c00d0d3a010c04786a08087003434e87a30d3600f428285030b16115424d868d05ba033434a83550d26092c053400d807a19443458311001a1a4c3a080cf0d3623440c2868900d604440bb84ff0c4a189c3e287f7023e1a8449188d90d3208ec1a18515008619bc2b6411f823e2342088c8d102221a8408fc24f04010446067869b007a00343a088f10c4a1f14468818502221a22035c8d1030a1a2401e80cf0d3600343498741029623c431287c500d60446156867a80d700f43a08693029623c431785e90c4e1e643e081850d12194434586a100a61eb41198235075e0384340838703a6047c0888159071a0dfc03586b2829700f40a58177887e09620a5c13b021a0c4427f862f0b66048407081af029a052c226801d0d1a09e444840cf91a20034349803d0e820c4427d8185037a16643448681071a05dc002869104ca037c350823b0686145c067804d0e161a341b584c3075e0ed40da82930d2a04340ef832482ef166434081850d120034349803d0e820c4411980e100f20484137859d0b2e1584313886b0d1a14cc399400d801a2342071c47d0c110036006834304350036006868d037600a4071813b089a0542071c2c1001a1a34067869b005206ec01c81850d121a8428b803d0622038c2a085ef0c1a05dc23e80e10e42175a0bbc49b08660bf425e810d07aa052c29d87c30255038e219831109fe1d24312823b0301033e0df8732801b061434482c10d4200f4188834b087213fc31286270c5e06e43e287f70b6617a4071869b037a166434080cf0086003409d84d1088e1b2c0a683f90a6a04a2006c03d11b2145c0a186510d1605dc11d85150a7e14f425184a10596158c347856704ee00341504177807a2364328868b0f66099413580e1041e037c4cf81c50fc205dc0bf856c819f06f414b834304d61a6407c82930e26033c06983290d29038e18882c10d4200f40c2868908720d2c27f86250f8a236431685a10c5e17a42d987a505fe1944345892301c60a9c23d846f033e03b616e855108021a3c2c18987132a03b2153c2dd028613140d0819f80860d0c10340e3807a0b74328868b08fa0a444c884bd098a1a0424c819f01c62654185855912b60a9a160c24f043509662fa868c8403152412c86990402129c42b83fc8403152416084b2822f0d0c13240b5885a06a2023c3bd06f60fb407880ac807b0804295846d022e1a7405a823301c2234446481850d121664340803d0d3610cc09082e7008e1e8413740478656011a173c1170d3a02d411980e1024200f434d8433040214ac23680270be1080608b869d040214a405a4201873e1a04298817b01c208741af89a90d260df408b869d0c9e1a240e282010d2a0cc448a85cc8403045c34e88d11192071401e869b04021a8428b8313085210fc17343139226232446880270b2a165c31380b90da21a32100c3a50f59069e2b58692822f045c0fd81170a0a0d741ac869505921a3401e869b0d2614bc11a81210d0226a43f641178a0a0d7434982c90d1a09e41ac869505e60cac01e869b06fa14c4183817b04961724070879d0c460c6c02fc58b0d05011e02f8313135100f602386a1022e00f409a868d04521a240e28517046a1a0430a850506560d641ae86950d2626a430d4135859220ba01ec03d0509027e1758445095500f602381bd0d3a232404f826b007a016602c81a6813f)) (q (ReplayFast.packedGroup 6 0x38439d80c30f120e143af400981c2030438487290db61a8402880090276112c3c882050832195a004c0f501361ca438486db0d4201440df80e10e760b7406080c30f12054c013842b0012141c3b58287015e007404b84d900e6006406b871d0c6a22dc0a787e481eb026c39486a100a206fc070873b05ba0d3406187890b5e16c43d485e5019f035c11c80728013038439d80c101861e2404d87290e121b6c3508051037e054c44485d10012033a070c0c10e5220d436d40d781861e2439487090db61a8402881bf02a6006438e85110af9033e38e801900e5030e35087090e5223cc01a86db0b16033c039806f0186032402940c38e121ca447980350db6162c01081bf0982030a067c7090e52166436d409b81361ca436d87090d4201440fc81bf006a1664290856b0b161b7c039876b06421d7a061c1850e39026e04d80c191e61e1a052c3a100e5026e35087890e5200840df86db02a615ac388875f0e761bcc2c5408b84420e5c03c8070811303d4039408783ae0822040c0e103f901ce039890d0d7101ce03986a303ea1a02039c58b00421adc05286a900e601ec0af87110d56008435b847d0ad61abc18d85ef0f4a0e04158407b82b20aca039c0210d6e0294354883500e61aec11481850b16092c03d80d70d7901ee14980210d6e1aac16e855b0936021c05386ae80e720d435580210d6e02943548479070a1abc03986a70b16090c03d86bd040e1f5c4c8407b80421f6420b818f013501ce41a86ab00421adc1c286af086a029435480730d7a11642c587d9082e0ebc34080810d6101ce3408021002e1ada031c4350d8d016e1f383ef077a0d9a028c30d004300842908063097200843ec82f50d16194402881510a1a033c3d18683023a085401281ad04421a02010c0cf00c61a54010833502a20ed402887a30d06143430a843100b61a1c1f981b703661a04369808b0c6a1f14157405b82a2018c34a80510042033c3d186830a1a147427d812f0b3e091c4e68025035a1a040d1805b044603f202dc1b70375008603181a700c61e8c341808904561a5402881510a1a033c30a8431050e0bcc197868b0ca209e401081450d0e22f423f84a5021e016c2e185ef072a030a031c1f500c6030427887d900f6054402887a30d4601cc36740638c2a033c028815100c606cc2a140c18c2a01440a8807b019e09e41c5850d00ea03a4431893d036e172441c846d0f3a18ec162860b021a083c136817304c901ee03d80c081d3120c13c8075024203a408584e30dc60fa2074c121090619ac2e4407b8a06110c228841f019e0d1c081805109f609e40fa80750d8a196409a81b700f60acc35180e905c104d603a82790242120c3ff84e30d59040e028820f042a07f401280e1848a03dc0e040cf8f761a343d18372818315ac278407b836e03fc106405180f6014409a80c10dee1e8c07040c180a204d403d873901121cec25c84fb0a0a1e8c2b583590d8e0bd4397863705e60b8406080cf0d56046c0ae859504dd033e07a8235073e0a2c0fe850f01ba0ad2060c4b900a215ac17a807b026a01d4346407b8a0a077430a805106b20304067876900f61b62067c0c1097201441ae82f506b20cac01e87a30d9e01d423f40c180a2052401e87a300ff07b4360405182a207740ef805109e206bc0c884f10fb21e8c36783b506721964362861509de13ec36385cb050e07b4360863705220b84351823f043203041cd891f08ba05ec0378121022209bc2ca859d0b9e16cc011807e81830ce414383b5047e145c32c86c509de060c10b806f0242071408880cf001609bc17d82f90b2a16743dc81030372173c2d9883107ea0f4401184a101821a3a0d7c1dd035d01460ee8051035f1e8c36c405183ba077c0d780750c2a04843dd85030f46107c3638279058a01442fb80250ac206b436186a283bf07743d1868283bb07d434f80010b71054604486a10f4617fa082c1eb0db1022608281dd02a20224343410582a207d408241dd82a207ac08241518f4601540f48440828305040a841058f46041404486c083a701e4074405580aa07460f58682820b07b434140899016022408241cd83f21e8c01a41bf81421b52034c2f700d20c220d1c9790d3d043e14382f304f20c1c2e185cf0f4a12943da88bd079207743434021887a09e409784f9050e11cc14685fd03a2051424081a30f321fdc010810e81c31a340f886c68123024407041bb83e603820dac29f01c1012e02580e083671274070417382e603820bdc17b01c106be20380e082eb05d407041a58f6603820cfc4eb01c1065630080e083170ea407041838a6a03820c0c85f01c105de0d280e082e31224070416582ca124a0b6c16d01c105be0b2849082d708dc0704159835e0382094c48f01c1049e0b28128824705bc070411f8366038207fc23101c102e61a2843904f2230c05c40e3832a12ca050c69b007e07e43bf406181fe038201fc69b00c213ec01f80a102461e0408f80e282470284030803f00ea048c3e688690eca142c39a4123807e028441c863b0da61392050c4fb01420b84030803f0e221cd41a3807504f2048c3c0839704420c3c2e488390f3a18ec0f681270e0603843f38170824701d427d811f10de204a050c061007e1c4439a834700ea1c8c33980a101c209e4074878104660b3c4dd40e9872e) (ReplayFast.packedGroup 6 0x3f43414055811a015436c875d023601e4082870701d614840bb8769036a09bc2ce85610ec603b439c40558042088402a81170d9a1b042ef839700f203ac29081770d9e075c17085110532020447a411783ea1a4c07ec0510117046c21b847901150236142856b050a06ec010808d01fa1b6436681bf00ea03a4363811705920b8428484c1055103f60fa808d804e06ec0288063043e1a4c34181cb0592142408b844905c2023426081c50a2217bc18180fc8397045c170868d0a220714241821f004e188c2f785f90be61ee431d88d7060614920e0c1030e0d06ee0dd81030fb506ee0e881b382061a1a098c1310d6500ae175802b0579015e219847900ad06be090873c80d301a40ed847282e705c448f4063807a1a7a00dc01b00c606fa07cc0f902e5065612181d7032a095433b41ad834606ae07588a70ced00ae01583ea834f02240d1c0eb04d6060e0c185a2822f022407f815104cd040e00e8116800b03ac0b58145000a014c08184b704c905b607f812e80970324025816d06ed067e24a816a8323067c3098176831f040c097418781e609b208bc19f01de03cc0c5811682ef099413381770ced03de07b8970819714b4297814702e2032a0c1c11d026905ce08680ab025d05ae075812e82cb03ac13541638406237a0abc02104e1053613c81d2805700840158270821b043c08680408273114c17587dc826f07bc38340dd8a1a23da02bc1ff09fd00ae0b181570286008401a837d000e06f4117820f01ba00ac11d805900ae0ebc096c4e703f21a7c413860a80b3111c09d814c80af055c11781630056097c1a182f100ae0cac0038059037a0374107837d0286008401a812d026e16fc2ed842f02bd04b60de8143004200d40a6841f02be02660fc869e805706f4135809901ee03c409c85c700550376075826b01320f7c06e812c82c7055c11781230586001c232816482bf139c26e415780420a120a2c0eb026904ce090807910d208743db40f9888a200204fc4950936027c097409b893618d431e87a50f8a168409989090136190a06dc32701b60512071c4790c0e09d2004c00901c604d200fc339003d02c605880f882a702c41d6407382d601ca077c0ef00e502ee05d807281e703cc0394151844e01ca0a7c23500e5052e29b825a828b14dc1e6413d8a6e0ffa004c547001104d62a58008825f1524004412d8a9a002208ec3c30011043e1298008821b094400441038962002207fc249001103ae127800881bb12b400440ab8952002204fc2570011021619d841a80fb13d40e54043865a010a02ec07d00b90206199865e80b3093c02c4069865e0c5202dc2411109006e21d801a807f008401f40518d3a008434d404f804e14440e28926808f0e94004401980de01d400c403982860a12017c34304ba0bc426b401b8b8a008421e8736800f001c0348399008e14ba003c04f005e00840038367003600e417880f700a1011e003805b007a008402383431109016e02780690732008416a8261078212d2023c007007a00841358677008e07840324047807a00844424007807a008444280690732016c17883bd06f6011c11480ab102201040b18006808f016c04f84cd00d20e6406e83e1008d016e02d8021005e01a41cc83bd06f6037401e8065088e0a4c44280810109016e010802f00d20e64027805b0cee0ef41bd803d09560a4c0328791039d00be034839905d600bc1de8356805f00f40108065110a0bac00d81bd08a61ccc02c81e1005d03760348399105102061148080809f01a42678229105601cc2ee846d0732060c010803d009e0b84090806f04de166c3ce80dd0e6e0cf420580ea81bb01bc090826f0b361e743f08021012902b6010828503ea040a04fc069073214aa042c329010a02b2034c02100d2107c07f8849013e06f408584d70e6e0ba414a842509a1027e01080ff109201a420f801b0dae109c21e873705d6084404f810d0506135c14a82d507460fbc06e803d01b607b40f240ff8352108c034c0ff021e01cc027806882270084032410f873e08d4287406981fe121c2ee80210eb601a408786d702161cdc1a3803c821f121c2ee80210eb601e400d800902361fcc170826f0b2a166c3ce815d06021022034c0ff090e01a432782e0821b0bac22282cc821706f415e406981fe121c109803d038a1774010875b00f219d4392845d0a5605ec1be812103aa245c2ca859d0b361cdc2b0879d05d609fc1b6840900d2251413e87670d660a0c0ab856f0ae204b436b40ff8042013c424829500420e8c279822905c207140c18121075601cc10782b70cea1c9400d8009007a01bc0ea85950b3606e43ce80ff0bba1d6c13f8113047a1c140fa80348207073444240ff88ee101207ac35f05dd013e0fc803c8037006c027848b076e03d409e83370a9503d6027848b00361352027c01b0a6214aa00dc4a70a8e121c2ee84a70aa600841e180f5109e134c0c381ab0082013c1ed836307ee006c22d8819054903d624383c50a55038636b80d7804206fa067c121029503363988072819717b403940c38e7203343b440c182b20324136409b81960122028c3e70536015a004c00903da1a8200ec0ff00e5006614880728013030c3c4809b0e521a8402881bf01c21cec1a682dd003200242ce855d0bd218ec067401981361ca43508051037e))) (q (q (ReplayFast.packedGroup 6 0x8c0df827111a206f41fc812700b1008e10f85ac803300140fb8005037e07bc1ec8019015a1a7a00cc1f90001002e01c8116801307d434e4005800a07d4028400581ae045a001c0050006002c01f800903ea01bc0fc822101ce0e4c00c847909b2149c320858103da02cc131809d003e03ac0168023010e0b82011c1f90726088423c85270c8207b4131806f01ce16043f880b30c6a009c02789430146221c011402d8cb220d43304023872611e4293863d0b4218d43d284d900460aa42814023871225ac02281a0803f016c37b4019815a06fa004c00b003a002413380ef03160992004c01d021e062c00c4005800a07dc0028003001600fc013811b0ca21a74028843708f200241c982210116066c29380710d2616d42f4863b00ce1f642f985050d2a241c206892f06c202343464009820616e2002c003001600fc002839300121a0c1108159004606fc00f8511132e03fc0eb8264803f088401383930bf61a3400f807c8047009c0148056803f108c01481b08013000c01f80050726002c11080090d261944341869d00a21f7c23c85270a0a140c346863d0c7e0cac20f82dd0b4217a42a783d702fa1c541ee80bf03410026001803f0d061a7415c8050800b002c00e801902b21a0a001c003000a002404c4003800a0024005803f0d3e07d43c2869f005a009c393867900aa1b6403781590b161f643ef850508421da439c832b050e0b740f6870701d6099410781b5038a01740018383072200c430285fd0c061ee43fb85b304de03944c68023022a1f4407480930d66007c28c849702b615da018c287033e1042001c1c5050e108403780e7004e014c09281150fa2000c2b4858901f618142fe86030b021fdc07485b3016e100c011803080a707542ce85e910e100260058090800b01ac002869f03f21d7434f87850aaa140a002c00909f6002c06488c9000200140324009801601ac02981a9007e050c00580c9050a0084296812902e200242974053835203240478053010100260048152811f1b5c010852d02e2033c004852e8103032404084b90a5a05c429784f700130dd4004408181ae0204028407d815606dc07c406b801601ac03e8639038101f60058077803a032a035c00b00d6015600e80550db101ae00e807300ab056400c402d8f0a00843c0400b801606a200cc26504da03cc086400b807e002c00c8099024200a407b4019801607e4016400b807e002c00c806b0072015442385f30c7607d40aa869e80d700e402a847d108e17cc31d81f50d3e1c6403b82e080ab00840474019801607ac0fa806a801700fc005868301c211f442385f30c76006436c81550e320b843ed80ff02a2042200cc00b01c21b5c010868300fa01540a78229003101f60b587da8017009c01f800b00fa045c06b8421108e17bc2f987a50c76055434f806f09820b840a488ad013e04aa03ec137022e035c23e88470bee17cc2d9863b00ee0b8438c84c10d3e1ce404b807505ba02bc3ae87d90ed101de07f815102da04d4133826501a60622005c03f026e04bc08e81bf022e1414195800b0002061400cc06f0982265a005c8470bee16cc0b08421004e17bc3d280130bf21ee42e7821d02420514050828f0fb201dc34386fd0032002c14381d5126e044445a81c703921aca03bc421004e211c2f787a5002617e43dc821d0242070c0ea81ed00ee019c34a828700fa0f2449b811102610516234868c825f053c029815700aa04bc087810d0b46061a09bc835022d04760108117806a09c207bc48301ed0286090838d0266138c0504105805203de21184e90be103a6237847b0d9209cc28d40cf825205ca039c0730a5a0e7429740a1867e136a046c3b103cd01a638280210e0500fe01f8007011a0284034814f019e0324114899701d219dc12f818f00de1302074c03f011a068c0678069029e01bc11489970192001c05084c10b162212067c03d007d01a607b810d00d1023601f808d02d6033c0f18285000e140c28282c905bd033e075808d807e1f6c01e406980d204ba040c1ed0e090156296814708c605ba023c64f028e05ba01fc055035a015402381370f0a00fc2b587110eba148439c87690292069c2c583210d3d011e02a8081008e06ac0c18164808f23240234081808e03ac27d888501d62314023406984ce09940788188808f01540a1804700d200d44428055008e1a74034c145026a03fc08682e101ee144410a80690a4200fc23c856b138227240678081003901a62908711007e11e42b586950d261a340348686808f015408e85a3008e06ac0b24047811a015408e85a3008e09ac1f285051109011e0468055008e2214067c56b0e2227240f680e90ded011e07f82e10a220434046804700aa03dc107801d110a27040f6803f0ad61bec23c8080811b015408e80cf011a120c023869d0d2a1a1c2b587110d261a34034c0690b15033e07581ab0e19023608280a108f204742d18047019e023434a870d07ca1a74284856b0e22107c34989a9113a1a32067c11d0b460acc1708047021a03dc34a801d019e1a7434586510ad61c44349814d0d19041625c8050819f1a742b587110d260cbc346405591a20152046c089003a09a202ac05500ca1a7402ac56b00aa019434e405580aa1b640fa806280ab0154046810503ea1b34067852106661b3a082c08d0d26) (ReplayFast.packedGroup 6 0x7b4004c00f001206a434f86871192000c2868651000a014406c84790842026c38c8032802704ec2258791040a10741fb813c8013001403b4001800e0bfc00480010035003e0028102800307dc00382ff0012004c0fa800f0002002434f400f85fe001c00485b90025002600481f50012003c08d84fb000e000c28680e300a1003e01c800985fe003c003c005000e002400a875d03f605ec07a40158012001c00280150eb6009c00182f5004219a428e84e1003a1b34388807b0e5a1c3c06a8435038a1c6431a863d03721f142d0817f018a012424d858a803b001c3268009802a0014004802500c607d403a80d7003a00ac388801f0322162c06485550e7214241e9820a803f018c0fa80d700ea07b400f85210b160f4c4e0402b83ea1b643ed80c90321009600280090006143401580d708f200743f486350c7617cc09f80250e221a340f6801f0a82014a012c0090056035c0028003003a11e428687e90c7617cc09f80ed0d8d007600e8089020600943ed86828057001400a81eb03ea03f40d94009802a045c00a8008804b05641364015800e0a7400a8005003a064401680150112001403088d2802b0054003829c802b07dc01683970006139c27d8007000a00540df82710322083c05c800b03f206443418061021603c409185c6802b0e5c001850d09ce13ec21984790a3e037413886350692058c4808541002a1a0a003c007028615ac1424007800e1a0c012800711a10096017807e800f0014003802b005e00940a4402b800e00b2012c0c9099d001e0038005000611e40158159005e009c13882b3004a1bd42c582150e32108424d80370e8618d431e801102f206e43e285a1018a0122017c56b006900ae00184fb000e11e4286800504e207e40ca86890e3218d42a081a8800f001c0df81130d05001e06b8117037e001408f8003007614342738007007e0cf40858139005611b424a83af0a76191c3d482211089001e00184e7037e035c00281f90d161a3421c81ef04e201ec1178689041e071401780070d2a0b4c14380850c4a189c0dc87a50f8a05743fb817f07920c1417d80e50a7204041fa4007800a00bc149822f041e000c003835306460ebc10d823b04be0d0c09682f1032500be117811f088e1a6402c8123005d00ee0df80d7000e02643c2400f8032234400d8019000a0e2c1a080030a1a139c03081f903de1a1c01d800f0bf6057c34a868d0846005201dc221042a03bc079868904aa0102018c2bf0047036c191401b80460066001801900d6038200cc11701ae000c0098047007a000a009c003000a004c07086d70db21b34341807301ce010c49f86cf0f261b1a009c1170b16045c06b801300ca1a7a009c003000a030406f80130d2607ec1be801910e2179c2d0824b1321006641a872c8027000c00281a50182034424d8013016200ec00d814b003201b416e80a68037005c0004019800a0304026803b034a03440ac80030282052c22a864f1026012c2e04013800a03040d2823b019210840018159006203cc170818d0cf6191c3fb8175017614ba005c1f90d1900160d4800500161ba40014005800a00b40054005800a002c23e8121020a06a2005c003001602d4002400b8016004c00180050032143400d856b0242087c4e88053008a013a029c58b0d8d011e00b8692807b005c1724019801600642b5801b8006002c002801b05ba19b402d401b8006004c00280170d19006600280130016014c00c801b0eba1b6439c82bb0b1617bc3d280668037002c009800500ba148400d803d1352011c2c586cd035e0de2023c1210006001423e84b9138613042f782e10f4a193c11480470702119c40886fc8033004c00c805f0e710066029800b0026000c002801900360b74336858b0d9a0aec3fe886a80371b1c39686f70b1601e40c284c105c100660058003000a014c009801b08fa01540a782dd0cda162c36686c1057617cc30884c5032e0062029c05300ad019e001800b000a0e04105850480af07b403140538386002c02b807d00a604cc0274053802619840294057800a000c005805505ba19b42c5865900ad017e002800305ba19b4310405b8b1601aa02ac0050026002c00d86c700aa162a02bc05300ce000c005800505ba19b402f40538016004c38f86c700de162a00dc4b90842162c00d40458242087c3a6401380e225b40388003000a016c03880ed00e2015c0388045000613bc002842109360a5c423866d015217bc2fb82e305b606643d287c50ac2004c4c2874502d2014c14482d1106a1b3203ec00309de0014210849b108e17bc3d280130e8a01ba038c003022e0464002847d033a041c04a406f8006001433680a9108e0b8c16d81990bde1e943e288e903b21a5a035c0170d05019e0028065802e000a022c04501da002a02ec14f0199016e21680578892140a022c003000a005c022404f8b161b32022c005008a0a5c02780550351013e21b8682808b0a5c027804500ab04840138003000a11f4336849b138602a417182db0bde065c0cc87a50f8a2614009874502d2014c14489250a2e0b840a8803080a7169c2d585a50ab2144c1dc8908809f001421080458b161a7201fc089014a0aaa018c26d04ca03cc122402d83f2018a011c4fb03f209c4006c00d01310066132826d01e60d0a002c003000a13ec00c850d0dd2)) (q (ReplayFast.packedGroup 3 0xdc23c86350c7a18fc0088179018e1f142d085e9017a012200ac0d7000e000c36c87df0526030c1aa80310106008a007c003001600d406b8005001e059c34186c7002a1b64064801b0a0205ec48f40158012001c11084d88027002c0008007002618ac00c40138006002c00380130d0e005c03440138352004c0f580050122005200dc00502520e9c0c0401581ae10840018007001200140f6869f0ca2143436984790135004e00581ed0d3900360028090801723240fc800d09f60a1400380290006139c004850d072608843f785fb084623ec399800a801f1f7c01080128013003c0048003000e005400b83d8802b) (q (ReplayFast.packedGroup 1 0x1408d800f0006002c00480510d3e088438b400f802607d4002c00b000a000c0138009000e00d406b800f0936108400680150a1a0e4c11086d30e86) (ReplayFast.packedGroup 0 0x10016000c003864d0031000e00681a90026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296123 : (runProg 6 (evenMask 217) (s2296123,get4 s2296123 0) p2296123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h50 h58 h64 h66 h73 h76 h90 h96 h113 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2296123 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1472,(R u50 Z2560 50),Z3789⟩,⟨Z503,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u50 Z2770 50),(R Z3939 u76 76)⟩,⟨(R u1 Z823 1),Z2119,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4045⟩,⟨(R u7 Z1148 7),Z2332,Z3458,Z4163⟩⟩,⟨⟨Z157,(R u26 Z1519 26),(R u50 Z2648 50),Z3841⟩,⟨Z605,Z1844,Z2817,(R Z3959 u76 76)⟩,⟨(R u50 (R u26 Z882 26) 50),Z2203,(R (R Z3180 u58 58) u64 64),Z4093⟩,⟨(R Z1203 u32 32),Z2368,Z3589,(R Z1203 u32 32)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1569,Z2666,Z3879⟩,⟨(R u7 Z716 7),(R u101 Z1937 101),Z2882,Z3982⟩,⟨Z969,Z2235,(R Z3235 u64 64),Z4117⟩,⟨(R u96 Z1228 96),Z2412,Z3706,(R u96 Z1228 96)⟩⟩,⟨⟨Z441,(R u96 Z1646 96),(R Z2722 u49 49),Z3915⟩,⟨Z759,Z2030,(R u57 Z2925 57),Z4005⟩,⟨Z1058,Z2263,Z3337,Z4140⟩,⟨(R (R Z1388 u89 89) u92 92),Z2463,Z3758,(R (R Z1388 u89 89) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1496 u89 89) u125 125),(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3805⟩,⟨(R (R Z541 u73 73) u76 76),Z1787,Z2788,(R Z3944 u76 76)⟩,⟨(R u65 Z849 65),(R Z2140 u58 58),(R (R (R Z3103 u92 92) u123 123) u128 128),Z4049⟩,⟨(R u71 Z1165 71),Z2340,Z3500,Z4167⟩⟩,⟨⟨Z186,(R u96 Z1530 96),Z2652,Z3860⟩,⟨Z635,(R u101 Z1889 101),Z2837,Z3964⟩,⟨(R (R (R Z915 u66 66) u90 90) u114 114),(R (R Z2222 u105 105) u123 123),Z3204,Z4103⟩,⟨(R u96 Z1213 96),Z2374,Z3645,(R u96 Z1213 96)⟩⟩,⟨⟨(R u7 Z344 7),(R u96 Z1583 96),Z2681,Z3883⟩,⟨(R u7 Z723 7),(R u37 (R u7 Z1971 7) 37),Z2888,Z3988⟩,⟨Z1003,Z2239,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4125⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2427,Z3712,(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨Z447,(R (R u96 Z1656 96) u128 128),(R u113 (R u101 Z2738 101) 113),Z3921⟩,⟨Z773,Z2051,(R u57 Z3001 57),Z4010⟩,⟨Z1095,(R Z2274 u76 76),Z3375,Z4145⟩,⟨(R (R Z1392 u92 92) u123 123),Z2474,Z3762,(R (R Z1392 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u26 Z1505 26),(R Z2615 u49 49),Z3828⟩,⟨(R u28 Z552 28),(R Z1813 u97 97),(R Z2802 u114 114),(R Z3950 u76 76)⟩,⟨(R u26 Z869 26),(R (R Z2164 u105 105) u122 122),(R u57 Z3112 57),Z4057⟩,⟨(R u71 Z1172 71),Z2344,Z3534,(R u71 Z1172 71)⟩⟩,⟨⟨(R Z270 u5 5),(R u96 Z1540 96),Z2657,Z3866⟩,⟨Z652,(R u101 Z1896 101),Z2850,Z3972⟩,⟨Z932,Z2226,(R (R Z3208 u125 125) u128 128),Z4107⟩,⟨Z1220,Z2383,Z3654,Z1220⟩⟩,⟨⟨(R u71 Z367 71),(R u96 Z1588 96),Z2691,(R Z3895 u76 76)⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z1997 71) 101),(R Z2907 u128 128),Z3992⟩,⟨(R Z1021 u92 92),Z2243,Z3319,Z4130⟩,⟨(R u28 (R u26 Z1299 26) 28),Z2435,Z3718,(R u28 (R u26 Z1299 26) 28)⟩⟩,⟨⟨Z453,(R u37 (R u1 Z1672 1) 37),Z2755,Z3930⟩,⟨(R u96 Z794 96),Z2057,(R u57 Z3011 57),Z4015⟩,⟨Z1123,(R u37 Z2290 37),Z3386,Z4150⟩,⟨(R u28 Z1402 28),(R Z2485 u128 128),Z3776,(R u28 Z1402 28)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1509,(R u113 Z2624 113),Z3832⟩,⟨(R u28 Z563 28),Z1819,Z2808,(R Z3955 u76 76)⟩,⟨(R u50 Z877 50),Z2191,(R u57 Z3123 57),Z4062⟩,⟨Z1186,Z2358,Z3566,Z1186⟩⟩,⟨⟨(R u71 Z320 71),(R Z1551 u90 90),(R u50 Z2661 50),Z3875⟩,⟨Z682,(R u37 Z1906 37),Z2859,Z3977⟩,⟨Z948,Z2230,Z3231,Z4112⟩,⟨Z1224,Z2392,Z3665,Z1224⟩⟩,⟨⟨Z386,Z1597,(R Z2696 u114 114),Z3899⟩,⟨(R u71 Z748 71),Z2023,(R u57 Z2919 57),Z3997⟩,⟨Z1032,Z2255,Z3328,Z4136⟩,⟨(R u28 Z1346 28),(R Z2458 u64 64),Z3724,(R u28 Z1346 28)⟩⟩,⟨⟨(R u26 Z459 26),(R u50 Z1726 50),(R u50 Z2764 50),Z3935⟩,⟨(R Z806 u76 76),(R u57 Z2076 57),(R u57 Z3015 57),Z4040⟩,⟨(R u7 Z1135 7),(R u101 Z2317 101),Z3430,Z4159⟩,⟨(R u28 (R u26 Z1410 26) 28),(R u121 (R u113 Z2529 113) 121),Z3783,(R u28 (R u26 Z1410 26) 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1473,(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3791⟩,⟨Z519,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u50 Z2771 50),(R Z3940 u76 76)⟩,⟨(R Z833 u49 49),Z2124,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4046⟩,⟨(R u7 Z1149 7),Z2333,Z3472,Z4164⟩⟩,⟨⟨Z159,Z1520,(R u50 Z2649 50),Z3854⟩,⟨Z609,Z1865,Z2824,Z3960⟩,⟨(R u50 Z883 50),(R (R Z2217 u105 105) u123 123),(R (R Z3181 u58 58) u64 64),Z4095⟩,⟨Z1209,Z2369,Z3613,Z1209⟩⟩,⟨⟨Z334,(R u96 Z1580 96),Z2678,Z3880⟩,⟨(R u7 Z719 7),(R u101 Z1939 101),(R Z2884 u64 64),Z3983⟩,⟨Z970,Z2236,(R Z3236 u64 64),Z4119⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2414,Z3707,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u26 Z443 26),(R u96 (R Z1653 u92 92) 96),(R u101 Z2729 101),Z3916⟩,⟨Z762,Z2031,(R u57 Z2928 57),Z4007⟩,⟨Z1060,Z2266,Z3338,Z4142⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z2465,Z3759,(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨Z61,(R (R Z1498 u89 89) u125 125),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3823⟩,⟨Z547,Z1788,Z2793,(R Z3946 u76 76)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z2141 u58 58),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4053⟩,⟨(R u71 Z1167 71),Z2341,Z3515,(R u71 Z1167 71)⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),Z1534,Z2653,Z3861⟩,⟨Z641,(R u101 Z1891 101),Z2839,Z3968⟩,⟨Z917,Z2223,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4104⟩,⟨Z1215,Z2375,Z3651,Z1215⟩⟩,⟨⟨(R u71 Z362 71),(R u96 Z1584 96),Z2682,Z3884⟩,⟨(R u7 Z725 7),(R u37 (R u7 Z1973 7) 37),Z2892,Z3989⟩,⟨(R Z1017 u92 92),Z2240,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4126⟩,⟨(R u57 Z1253 57),Z2430,Z3713,(R u57 Z1253 57)⟩⟩,⟨⟨(R u26 Z450 26),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R u101 Z2742 101),Z3922⟩,⟨Z776,Z2054,(R u57 Z3002 57),Z4012⟩,⟨Z1102,(R Z2275 u76 76),Z3382,Z4146⟩,⟨(R u28 (R u26 Z1396 26) 28),Z2479,Z3763,(R u28 (R u26 Z1396 26) 28)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u26 Z1506 26),(R Z2616 u49 49),Z3829⟩,⟨(R u28 Z554 28),(R Z1814 u97 97),(R Z2804 u114 114),(R Z3951 u76 76)⟩,⟨(R u50 Z871 50),(R (R Z2166 u105 105) u122 122),(R u57 Z3116 57),Z4058⟩,⟨(R u71 Z1174 71),Z2345,Z3545,(R u71 Z1174 71)⟩⟩,⟨⟨Z293,(R u96 Z1541 96),(R u50 Z2658 50),Z3868⟩,⟨Z675,(R u101 Z1901 101),Z2855,Z3973⟩,⟨Z935,Z2227,(R (R Z3209 u122 122) u125 125),Z4109⟩,⟨Z1221,Z2385,Z3656,Z1221⟩⟩,⟨⟨(R u71 Z368 71),(R u96 Z1589 96),Z2692,(R Z3896 u76 76)⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z1999 71) 101),(R Z2909 u128 128),Z3994⟩,⟨(R Z1022 u92 92),Z2250,Z3321,Z4131⟩,⟨(R u28 (R u26 Z1302 26) 28),Z2439,Z3719,(R u28 (R u26 Z1302 26) 28)⟩⟩,⟨⟨(R u26 Z454 26),(R u37 (R u1 Z1677 1) 37),Z2757,Z3931⟩,⟨(R u96 Z798 96),(R u57 Z2067 57),(R u57 Z3012 57),Z4016⟩,⟨Z1124,Z2299,Z3388,Z4151⟩,⟨(R u28 Z1404 28),(R Z2486 u128 128),Z3778,(R u28 Z1404 28)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1510,Z2627,Z3833⟩,⟨Z568,Z1839,Z2811,(R Z3956 u76 76)⟩,⟨(R u50 (R u26 Z879 26) 50),Z2193,(R u57 Z3124 57),Z4063⟩,⟨Z1194,Z2361,Z3568,Z1194⟩⟩,⟨⟨(R u71 Z321 71),Z1553,(R u50 Z2662 50),Z3876⟩,⟨Z693,(R u37 Z1912 37),Z2862,Z3978⟩,⟨Z952,Z2231,(R Z3232 u64 64),Z4113⟩,⟨(R u96 Z1225 96),Z2404,Z3670,(R u96 Z1225 96)⟩⟩,⟨⟨(R u1 Z389 1),Z1605,(R Z2697 u114 114),Z3902⟩,⟨(R u71 Z749 71),Z2025,(R u57 Z2921 57),Z3998⟩,⟨Z1038,Z2257,Z3331,Z4137⟩,⟨(R u28 Z1349 28),(R Z2460 u64 64),Z3733,(R u28 Z1349 28)⟩⟩,⟨⟨Z493,(R u50 Z1728 50),(R u50 Z2765 50),Z3936⟩,⟨Z811,(R u57 Z2080 57),Z3052,Z4041⟩,⟨(R u7 Z1137 7),(R (R Z2325 u105 105) u125 125),Z3436,Z4160⟩,⟨Z1447,(R u121 (R u113 Z2532 113) 121),Z3784,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1494 u89 89),(R (R u50 (R Z2563 u49 49) 50) u58 58),Z3792⟩,⟨Z538,Z1765,(R u50 Z2772 50),(R Z3941 u76 76)⟩,⟨(R u65 Z840 65),Z2126,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4047⟩,⟨(R u71 Z1158 71),Z2335,Z3477,Z4165⟩⟩,⟨⟨Z161,(R u96 Z1528 96),(R u50 Z2650 50),Z3858⟩,⟨(R Z621 u5 5),Z1866,Z2833,Z3961⟩,⟨(R u50 (R u26 Z884 26) 50),(R Z2218 u105 105),(R Z3183 u58 58),Z4097⟩,⟨(R u96 Z1210 96),Z2371,Z3620,(R u96 Z1210 96)⟩⟩,⟨⟨(R u7 Z337 7),(R u96 Z1581 96),Z2679,Z3881⟩,⟨(R u7 Z720 7),(R u101 Z1940 101),(R Z2885 u64 64),Z3985⟩,⟨Z973,Z2237,Z3237,Z4123⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2418,Z3708,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨Z444,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R u113 (R u101 Z2732 101) 113),Z3919⟩,⟨Z765,Z2034,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4008⟩,⟨Z1076,(R Z2271 u76 76),Z3339,Z4143⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z2468,Z3760,(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1499 u89 89) u125 125),(R (R u50 Z2567 50) u58 58),Z3826⟩,⟨Z548,Z1791,Z2794,(R Z3948 u76 76)⟩,⟨Z864,(R Z2142 u58 58),(R u57 Z3106 57),Z4055⟩,⟨(R u71 Z1169 71),Z2342,Z3524,(R u71 Z1169 71)⟩⟩,⟨⟨Z261,Z1535,Z2654,Z3862⟩,⟨(R (R Z646 u69 69) u73 73),(R u101 Z1892 101),Z2841,Z3970⟩,⟨Z921,Z2224,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4105⟩,⟨(R u96 Z1217 96),Z2377,Z3652,(R u96 Z1217 96)⟩⟩,⟨⟨(R u71 Z365 71),(R u96 Z1585 96),Z2683,Z3885⟩,⟨(R u71 Z733 71),(R u37 (R u7 Z1974 7) 37),Z2901,Z3990⟩,⟨(R Z1018 u92 92),Z2241,(R (R Z3262 u123 123) u128 128),Z4127⟩,⟨(R u57 Z1254 57),Z2432,Z3715,(R u57 Z1254 57)⟩⟩,⟨⟨Z451,(R (R u96 (R Z1658 u92 92) 96) u128 128),Z2753,Z3924⟩,⟨(R Z779 u32 32),Z2055,(R u57 Z3003 57),Z4013⟩,⟨Z1109,(R u37 Z2278 37),Z3384,Z4148⟩,⟨(R u28 (R u26 Z1397 26) 28),(R Z2482 u128 128),Z3764,(R u28 (R u26 Z1397 26) 28)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u26 Z1507 26),(R Z2618 u49 49),Z3830⟩,⟨(R u28 Z558 28),(R Z1817 u97 97),Z2806,(R Z3952 u76 76)⟩,⟨(R u50 (R u26 Z873 26) 50),(R (R Z2168 u105 105) u122 122),(R u57 Z3117 57),Z4060⟩,⟨(R u71 Z1175 71),Z2346,Z3563,(R u71 Z1175 71)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u96 Z1542 96),(R u50 Z2659 50),Z3873⟩,⟨Z677,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2856,Z3975⟩,⟨Z938,Z2228,(R (R Z3210 u122 122) u128 128),Z4110⟩,⟨(R u96 Z1222 96),Z2388,Z3658,(R u96 Z1222 96)⟩⟩,⟨⟨(R u71 Z369 71),Z1590,Z2693,Z3897⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z2000 71) 101),(R Z2910 u128 128),Z3995⟩,⟨Z1025,Z2252,Z3322,Z4133⟩,⟨(R (R u26 Z1313 26) u58 58),Z2440,Z3721,(R (R u26 Z1313 26) u58 58)⟩⟩,⟨⟨(R u26 Z456 26),Z1712,(R u50 Z2758 50),Z3933⟩,⟨(R u96 Z800 96),(R u57 Z2070 57),(R u57 Z3013 57),Z4034⟩,⟨Z1126,(R u101 Z2304 101),Z3390,Z4152⟩,⟨(R u28 (R u26 Z1408 26) 28),(R Z2487 u128 128),Z3780,(R u28 (R u26 Z1408 26) 28)⟩⟩⟩,⟨⟨⟨Z141,(R u26 Z1517 26),(R Z2645 u123 123),Z3835⟩,⟨Z599,Z1842,Z2813,(R Z3957 u76 76)⟩,⟨(R u50 Z880 50),Z2194,Z3158,Z4064⟩,⟨Z1195,Z2365,Z3569,Z1195⟩⟩,⟨⟨(R u71 Z330 71),Z1566,(R u50 Z2663 50),Z3877⟩,⟨(R u7 Z713 7),(R u101 Z1933 101),(R Z2880 u64 64),Z3979⟩,⟨Z958,Z2232,(R Z3233 u64 64),Z4114⟩,⟨(R u96 Z1226 96),Z2409,Z3689,(R u96 Z1226 96)⟩⟩,⟨⟨Z410,(R u96 Z1634 96),Z2700,Z3906⟩,⟨(R u71 Z751 71),Z2028,(R u57 Z2922 57),Z4000⟩,⟨(R Z1046 u5 5),Z2260,Z3333,Z4138⟩,⟨Z1355,(R Z2461 u64 64),Z3756,Z1355⟩⟩,⟨⟨Z497,(R u50 Z1729 50),(R u50 Z2766 50),Z3937⟩,⟨(R u1 Z814 1),Z2086,(R u28 Z3062 28),Z4042⟩,⟨(R u7 Z1139 7),Z2329,Z3439,Z4161⟩,⟨Z1469,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3786,Z1469⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R Z1495 u89 89) u125 125),(R u50 (R Z2564 u49 49) 50),Z3803⟩,⟨(R (R Z540 u73 73) u76 76),Z1773,Z2781,(R Z3943 u76 76)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z2138 u58 58),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4048⟩,⟨(R u71 Z1163 71),Z2336,Z3486,Z4166⟩⟩,⟨⟨Z162,(R u96 Z1529 96),(R u50 Z2651 50),Z3859⟩,⟨Z628,(R u37 (R Z1888 u5 5) 37),Z2834,Z3963⟩,⟨Z891,(R (R Z2220 u105 105) u123 123),(R (R Z3184 u58 58) u64 64),Z4099⟩,⟨Z1212,Z2372,Z3644,Z1212⟩⟩,⟨⟨(R u7 Z343 7),(R u96 Z1582 96),Z2680,Z3882⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1962 7) 37),Z2886,Z3987⟩,⟨Z993,Z2238,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4124⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2420,Z3710,(R u57 (R u26 Z1244 26) 57)⟩⟩,⟨⟨(R u26 Z446 26),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R u101 Z2736 101),Z3920⟩,⟨Z771,Z2035,(R u57 Z3000 57),Z4009⟩,⟨Z1089,(R Z2273 u76 76),Z3353,Z4144⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z2472,Z3761,(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1500,Z2594,Z3827⟩,⟨(R u28 Z549 28),Z1799,Z2799,(R Z3949 u76 76)⟩,⟨(R u50 Z868 50),(R Z2143 u58 58),(R u57 Z3110 57),Z4056⟩,⟨(R u71 Z1171 71),Z2343,Z3525,(R u71 Z1171 71)⟩⟩,⟨⟨Z264,Z1536,Z2655,Z3863⟩,⟨(R (R Z647 u69 69) u73 73),(R u101 Z1895 101),Z2847,Z3971⟩,⟨Z926,Z2225,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4106⟩,⟨(R u96 Z1219 96),Z2382,Z3653,(R u96 Z1219 96)⟩⟩,⟨⟨(R u71 Z366 71),(R u96 Z1586 96),Z2690,Z3886⟩,⟨(R u71 Z736 71),(R u101 (R u71 Z1988 71) 101),(R Z2906 u128 128),Z3991⟩,⟨(R Z1020 u92 92),Z2242,(R (R Z3263 u123 123) u125 125),Z4129⟩,⟨(R u28 (R u26 Z1291 26) 28),Z2434,Z3716,(R u28 (R u26 Z1291 26) 28)⟩⟩,⟨⟨(R u26 Z452 26),(R u37 (R u1 Z1666 1) 37),(R u50 Z2754 50),Z3926⟩,⟨(R u96 Z787 96),Z2056,(R u57 Z3010 57),Z4014⟩,⟨Z1120,(R u37 Z2281 37),Z3385,Z4149⟩,⟨(R u28 (R u26 Z1398 26) 28),(R Z2484 u128 128),Z3775,(R u28 (R u26 Z1398 26) 28)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1508,(R u113 Z2623 113),Z3831⟩,⟨(R u28 Z560 28),Z1818,Z2807,(R Z3953 u76 76)⟩,⟨(R u26 Z875 26),Z2170,(R u57 Z3118 57),Z4061⟩,⟨Z1182,Z2348,Z3564,Z1182⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1546,(R u50 Z2660 50),Z3874⟩,⟨Z678,Z1905,Z2858,Z3976⟩,⟨Z945,Z2229,Z3211,Z4111⟩,⟨(R u96 Z1223 96),Z2389,Z3663,(R u96 Z1223 96)⟩⟩,⟨⟨(R u71 Z370 71),Z1592,(R Z2694 u114 114),Z3898⟩,⟨(R u71 Z746 71),Z2022,(R Z2911 u128 128),Z3996⟩,⟨Z1028,Z2254,Z3327,Z4135⟩,⟨Z1341,(R Z2456 u64 64),Z3722,Z1341⟩⟩,⟨⟨(R u26 Z457 26),(R u50 Z1724 50),(R u50 Z2760 50),Z3934⟩,⟨(R u96 Z804 96),(R u57 Z2074 57),(R u57 Z3014 57),Z4038⟩,⟨Z1128,(R u101 Z2311 101),Z3410,Z4158⟩,⟨(R u28 (R u26 Z1409 26) 28),(R u121 (R u113 Z2525 113) 121),Z3782,(R u28 (R u26 Z1409 26) 28)⟩⟩⟩,⟨⟨⟨Z156,(R u26 Z1518 26),Z2647,Z3840⟩,⟨Z602,Z1843,Z2815,(R Z3958 u76 76)⟩,⟨(R u26 Z881 26),Z2195,(R (R Z3179 u58 58) u64 64),Z4079⟩,⟨Z1198,Z2367,Z3570,Z1198⟩⟩,⟨⟨(R u71 Z331 71),Z1568,Z2664,Z3878⟩,⟨(R u7 Z714 7),(R u101 Z1936 101),(R Z2881 u64 64),Z3980⟩,⟨Z966,Z2234,(R Z3234 u64 64),Z4115⟩,⟨Z1227,Z2411,Z3701,Z1227⟩⟩,⟨⟨Z440,(R u96 Z1635 96),(R u37 Z2716 37),Z3908⟩,⟨Z758,Z2029,(R u57 Z2924 57),Z4001⟩,⟨Z1054,Z2261,Z3335,Z4139⟩,⟨Z1384,Z2462,Z3757,Z1384⟩⟩,⟨⟨Z500,(R u50 Z1732 50),Z2768,Z3938⟩,⟨(R u1 Z817 1),Z2117,(R (R Z3073 u58 58) u64 64),Z4043⟩,⟨(R u7 Z1145 7),Z2330,Z3445,Z4162⟩,⟨Z1470,(R u50 Z2557 50),Z3787,Z1470⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296123 ok2296123)
