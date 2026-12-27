import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2462740 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 548871) (lf 155653) (lf 155653)) (lf 468400752277372964) (lf 663631) (lf 132507057873069)) (node (node (lf 112711552966797) (lf 11543085096) (lf 112711552966797) (lf 112711552966797)) (lf 12819226795) (lf 122609976631447) (lf 974947)) (node (node (lf 14295408773) (lf 1695811) (lf 14295408773) (lf 14295408773)) (lf 68723570745373) (lf 9371954918370892693662) (lf 1153061708849987774)) (node (node (lf 4362330141) (lf 139652339056726) (lf 4362330141) (lf 4362330141)) (lf 56630687899719) (lf 66527500755045) (lf 3277107))) (node (node (node (lf 872488965) (lf 15301927012) (lf 872488965) (lf 872488965)) (lf 129204361732267) (lf 101553901283135817486237712) (lf 9298240007368015970476)) (node (node (lf 1433735) (lf 17046683688) (lf 1433735) (lf 1433735)) (lf 35737416605713) (lf 6241869907) (lf 8121147495)) (node (node (lf 1269787) (lf 1597560) (lf 1269787) (lf 1269787)) (lf 12819325087) (lf 7181475939) (lf 3252619)) (node (node (lf 1335331) (lf 16107110512) (lf 1335331) (lf 1335331)) (lf 114912455614661) (lf 66528037642281) (lf 3227975))) (node (node (node (lf 7231862348606289805445) (lf 548888) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 59927477755949) (lf 14698586323) (lf 140203907735787)) (node (node (lf 14026940553) (lf 139649520484396) (lf 14026940553) (lf 14026940553)) (lf 3959840787) (lf 53332555767837) (lf 8523833435)) (node (node (lf 981871590655615122) (lf 14227767375) (lf 981871590655615122) (lf 981871590655615122)) (lf 811075) (lf 59930162274341) (lf 3326223)) (node (lf 1351717) (lf 876621) (lf 7181459499) (lf 3277149))) (node (node (node (lf 79791760533807327459983364) (lf 102265050841116) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1062946280693907596) (lf 119311307530389) (lf 508967238012370992)) (node (node (lf 945840594210685075) (lf 548928) (lf 945840594210685075) (lf 945840594210685075)) (lf 4501275802401721630746) (lf 53332690001951) (lf 2097405)) (node (node (lf 1302559) (lf 17046683727) (lf 1302559) (lf 1302559)) (lf 97926681115943859833552900) (lf 61029808365607) (lf 3195173)) (node (lf 1026915284114751620) (lf 5436448837) (lf 68727060930661) (lf 3342703)))) (node (node (node (node (lf 9518817198302440767492) (lf 13422362631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 468400752277356552) (lf 1712335) (lf 139104396091621)) (node (node (lf 385041) (lf 1597480) (lf 385041) (lf 385041)) (lf 16040583343) (lf 9076770979996205891734) (lf 1007699)) (node (node (lf 47830836387863) (lf 14228676692) (lf 47830836387863) (lf 47830836387863)) (lf 1564735) (lf 6510338129) (lf 141304359002337)) (node (node (lf 6510092319) (lf 15033368672) (lf 6510092319) (lf 6510092319)) (lf 127008023060679) (lf 62129454243913) (lf 3309885))) (node (node (node (lf 4630618117) (lf 16107233392) (lf 4630618117) (lf 4630618117)) (lf 102816082649251) (lf 123709085556881) (lf 69826572574827)) (node (node (lf 927837191354318982) (lf 13087637548) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446953) (lf 4501428942933745877018) (lf 7986798679)) (node (node (lf 10404224882845128286226) (lf 17047249022) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 17114325167) (lf 7181459491) (lf 3326211)) (node (node (lf 6644080675) (lf 17046683768) (lf 6644080675) (lf 6644080675)) (lf 119311039013061) (lf 128108608659657) (lf 3244363))) (node (node (node (lf 319495) (lf 1695768) (lf 319495) (lf 319495)) (lf 3984712917445207425036) (lf 14698569875) (lf 140203907735727)) (node (node (lf 1543675923) (lf 109963645616186) (lf 1543675923) (lf 1543675923)) (lf 1564839) (lf 51132995575837) (lf 2072701)) (node (node (lf 6241361947) (lf 15033172047) (lf 6241361947) (lf 6241361947)) (lf 1859779) (lf 486445941139210276) (lf 3277079)) (node (lf 24741763391493) (lf 876635) (lf 15906726059) (lf 3277151))) (node (node (node (lf 109960357789828) (lf 109961632350236) (lf 109960357789828) (lf 109960357789828)) (lf 3288719403) (lf 118761551708308) (lf 132507192074417)) (node (node (lf 46731190509587) (lf 1695808) (lf 46731190509587) (lf 46731190509587)) (lf 12752216234) (lf 105784551419033653416149022) (lf 69827243663423)) (node (node (lf 778271) (lf 125358553464916) (lf 778271) (lf 778271)) (lf 125908377215173) (lf 4353927054535982596134) (lf 3227943)) (node (lf 56628003282983) (lf 6241755205) (lf 68727060930605) (lf 196615)))) (node (node (node (node (lf 1597573) (lf 1695879) (lf 1597573) (lf 1597573)) (lf 58827831877675) (lf 1712209) (lf 139104396091565)) (node (node (lf 647199) (lf 14227767336) (lf 647199) (lf 647199)) (lf 35737416622125) (lf 123709622509769) (lf 679987)) (node (node (lf 10671546515) (lf 15033983072) (lf 10671546515) (lf 10671546515)) (lf 69823350956079) (lf 141302345490649) (lf 141304291885296)) (node (node (lf 4362313745) (lf 131956697071716) (lf 4362313745) (lf 4362313745)) (lf 1646665) (lf 57731273269289) (lf 3326271))) (node (node (node (lf 10000343173) (lf 16912539772) (lf 10000343173) (lf 10000343173)) (lf 1053937981860438178) (lf 132506252353681) (lf 69826572574767)) (node (node (lf 139273) (lf 116559775957036) (lf 139273) (lf 139273)) (lf 91882494649641645491191824) (lf 122060489244826) (lf 16577781975)) (node (node (lf 102815008792731) (lf 117661166649416) (lf 102815008792731) (lf 102815008792731)) (lf 4362592317) (lf 15369789603) (lf 3178765)) (node (lf 3615787041520735256611) (lf 8560262142083443769540) (lf 131957033582792) (lf 3178833))) (node (node (node (lf 1368199) (lf 15301640216) (lf 1368199) (lf 1368199)) (lf 95119232770189) (lf 51132995624981) (lf 9372026984762365821102)) (node (node (lf 3422740499) (lf 117660227125306) (lf 3422740499) (lf 3422740499)) (lf 2023575) (lf 105181121531399715726917660) (lf 68726792364093)) (node (node (lf 3394471141484863324172) (lf 15435874383) (lf 3394471141484863324172) (lf 3394471141484863324172)) (lf 55531042054213) (lf 130307497435301) (lf 3244315)) (node (lf 10773348923200854310916) (lf 1794253) (lf 1071986469458690218) (lf 3228003))) (node (node (node (lf 86321394720901) (lf 117658213859356) (lf 86321394720901) (lf 86321394720901)) (lf 4228243499) (lf 1761367) (lf 141303419314353)) (node (node (lf 10182728842672787832836) (lf 15301640256) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 35738222026797) (lf 140202833862875) (lf 572024230804963390)) (node (node (lf 6375858207) (lf 138552693194836) (lf 6375858207) (lf 6375858207)) (lf 125907840311429) (lf 9076870068535266394310) (lf 3195179)) (node (lf 15503515811) (lf 7315496973) (lf 59930162339885) (lf 327687)))) (node (node (node (node (lf 1597587) (lf 14362402902) (lf 1597587) (lf 1597587)) (lf 10994736874783114616866) (lf 53331750363153) (lf 130307497500845)) (node (node (lf 1302673) (lf 15435874344) (lf 1302673) (lf 1302673)) (lf 62126769446959) (lf 123159866687688) (lf 1859795)) (node (node (lf 1677910037) (lf 15436636262) (lf 1677910037) (lf 1677910037)) (lf 11732417495893935505438) (lf 140752589668560) (lf 3162371)) (node (node (lf 6510092313) (lf 131956831289446) (lf 6510092313) (lf 6510092313)) (lf 360328107062231048) (lf 66527500738633) (lf 3227973))) (node (node (node (lf 11074117765) (lf 327704) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 5704933395) (lf 110620845065368920025317422)) (node (node (lf 663569) (lf 126455380754476) (lf 663569) (lf 663569)) (lf 131953275027628) (lf 51133398294557) (lf 8389615723)) (node (node (lf 120409073885339) (lf 131954818023496) (lf 120409073885339) (lf 120409073885339)) (lf 1597507) (lf 8634112179769926238370) (lf 3211535)) (node (lf 11476983971) (lf 8560262142083443769480) (lf 7315742819) (lf 3342673))) (node (node (node (lf 40134925950981) (lf 16912449560) (lf 40134925950981) (lf 40134925950981)) (lf 130304007577765) (lf 50583239802900) (lf 62129856946225)) (node (node (lf 10403094675) (lf 131953878499386) (lf 10403094675) (lf 10403094675)) (lf 33539064487979) (lf 53332690034775) (lf 563017030879117372)) (node (node (lf 10537353364) (lf 983119) (lf 10537353364) (lf 10537353364)) (lf 46734412128261) (lf 1062975421309026468) (lf 3211553)) (node (lf 11611185285) (lf 1925315) (lf 62129722712109) (lf 3162479))) (node (node (node (lf 112711552868493) (lf 131951865233436) (lf 112711552868493) (lf 112711552868493)) (lf 7449600047) (lf 531472590289027094) (lf 9445818464107209818288)) (node (node (lf 14295408787) (lf 16912449600) (lf 14295408787) (lf 14295408787)) (lf 68723570860061) (lf 140202699612375) (lf 141304358756543)) (node (node (lf 14966579351) (lf 126458199326806) (lf 14966579351) (lf 14966579351)) (lf 8412634141899923931268) (lf 9076870068535266164902) (lf 3309873)) (node (lf 22542605918217) (lf 13758931085) (lf 110016824881924623630434348) (lf 12482723847))))) (node (node (node (node (node (lf 286725) (lf 1597447) (lf 286725) (lf 286725)) (lf 3837138962656239321096) (lf 647239) (lf 139104127639781)) (node (node (lf 918820095555379332) (lf 12482723880) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452267) (lf 122609976533143) (lf 974931)) (node (node (lf 954848892909928580) (lf 1597519) (lf 954848892909928580) (lf 954848892909928580)) (lf 11658630518499585654812) (lf 9371950412022486253726) (lf 1153061708313116862)) (node (node (lf 6509813789) (lf 125359358771296) (lf 6509813789) (lf 6509813789)) (lf 98530627489893313900199942) (lf 57731273498697) (lf 3309875))) (node (node (node (lf 2483101701) (lf 15435874311) (lf 2483101701) (lf 2483101701)) (lf 102815948431523) (lf 101553901350691461298487312) (lf 9298226494919463764140)) (node (node (lf 1433759) (lf 102266124582956) (lf 1433759) (lf 1433759)) (lf 62126769446957) (lf 8255152219) (lf 8121147479)) (node (node (lf 32437539397651) (lf 16912449603) (lf 32437539397651) (lf 32437539397651)) (lf 17114325179) (lf 6778806307) (lf 3260675)) (node (node (lf 2617548835) (lf 138554572243056) (lf 2617548835) (lf 2617548835)) (lf 119310502125765) (lf 62129453998121) (lf 3342663))) (node (node (node (lf 1105927) (lf 1597464) (lf 1105927) (lf 1105927)) (lf 59927477723173) (lf 14295916691) (lf 132507192090799)) (node (node (lf 14027202705) (lf 12482773050) (lf 14027202705) (lf 14027202705)) (lf 1378133375235407890) (lf 68725987057741) (lf 8523833403)) (node (node (lf 981886983952621714) (lf 14228774996) (lf 981886983952621714) (lf 981886983952621714)) (lf 1614019) (lf 486445941139456068) (lf 3227925)) (node (lf 24741763391523) (lf 745551) (lf 4501501009324950700074) (lf 3342685))) (node (node (node (lf 79791760605864921497911300) (lf 10469507100) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1062944631225090188) (lf 117112149942421) (lf 508966138500743216)) (node (node (lf 1220629) (lf 1597504) (lf 1220629) (lf 1220629)) (lf 4501284809600976371738) (lf 69825498701855) (lf 2072812)) (node (node (lf 253979) (lf 17047347326) (lf 253979) (lf 253979)) (lf 117111747322053) (lf 56631493189671) (lf 3227941)) (node (lf 1368103) (lf 6241787981) (lf 62129722662989) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 13422878792) (lf 1106053) (lf 1106053)) (lf 1400875) (lf 1695943) (lf 132507057823949)) (node (node (lf 647185) (lf 13422362664) (lf 647185) (lf 647185)) (lf 8781505959783715651750) (lf 9076798001593970114710) (lf 1007667)) (node (node (lf 10256524826167014998022) (lf 14362001475) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 35738356244527) (lf 6510321745) (lf 141304358904033)) (node (node (lf 1946361873) (lf 138553498501216) (lf 1946361873) (lf 1946361873)) (lf 7896134315035445444742) (lf 62129454243881) (lf 3326269))) (node (node (node (lf 2483200005) (lf 983047) (lf 2483200005) (lf 2483200005)) (lf 129205167055019) (lf 132505178579089) (lf 62129856929839)) (node (node (lf 1187857) (lf 109962706092076) (lf 1187857) (lf 1187857)) (lf 62125695639569) (lf 14967070931) (lf 17114783975)) (node (node (lf 10404368998033204142098) (lf 13422420040) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 17114325151) (lf 106993846205060452603936802) (lf 3350935)) (node (node (lf 2886000675) (lf 139654889193596) (lf 2886000675) (lf 2886000675)) (lf 128107668906181) (lf 132506789404873) (lf 3260747))) (node (node (node (lf 581639) (lf 14227767320) (lf 581639) (lf 581639)) (lf 3984766962290204688396) (lf 8043744303020015894674) (lf 140203773485287)) (node (node (lf 1812111379) (lf 12482895930) (lf 1812111379) (lf 1812111379)) (lf 1564823) (lf 68725718556701) (lf 68727732019293)) (node (node (lf 1946329101) (lf 15034081376) (lf 1946329101) (lf 1946329101)) (lf 1613893) (lf 128108474425509) (lf 3326231)) (node (lf 55528357437477) (lf 12175328519692063703106) (lf 16040943843) (lf 3318163))) (node (node (node (lf 109960827576454) (lf 10469629980) (lf 109960827576454) (lf 109960827576454)) (lf 3288719399) (lf 972894631594852500) (lf 141303419347177)) (node (node (lf 46731190542357) (lf 14227767360) (lf 46731190542357) (lf 46731190542357)) (lf 12752216218) (lf 105785658228184424664121374) (lf 69826438225983)) (node (node (lf 4228112411) (lf 126458065109076) (lf 4228112411) (lf 4228112411)) (lf 117111478853765) (lf 4353900032388126785574) (lf 3309863)) (node (lf 10846892702916925472774) (lf 7315497029) (lf 62129722466349) (lf 1105944)))) (node (node (node (node (lf 1204359) (lf 14227767303) (lf 1204359) (lf 1204359)) (lf 32438747488291) (lf 62127843418185) (lf 132507057627309)) (node (node (lf 647215) (lf 14362001448) (lf 647215) (lf 647215)) (lf 62125695688749) (lf 123709622493385) (lf 549504032302579762)) (node (node (lf 14429642899) (lf 15301640259) (lf 14429642899) (lf 14429642899)) (lf 69823350956063) (lf 1153045214564909264) (lf 141304291885280)) (node (node (lf 6510092317) (lf 15301804132) (lf 6510092317) (lf 6510092317)) (lf 40136939708425) (lf 66528037642341) (lf 3350935))) (node (node (node (lf 11074084997) (lf 17046683655) (lf 11074084997) (lf 11074084997)) (lf 1053944579064430763) (lf 1728595) (lf 69826438324327)) (node (node (lf 3288473609) (lf 117659287601196) (lf 3288473609) (lf 3288473609)) (lf 132503030849709) (lf 53332555817045) (lf 2023655)) (node (node (lf 120407194837147) (lf 123158724870216) (lf 120407194837147) (lf 120407194837147)) (lf 4362592305) (lf 15772475619) (lf 3195149)) (node (lf 11208532131) (lf 7969930299079227113608) (lf 131957033566408) (lf 3211601))) (node (node (node (lf 1630343) (lf 15435874328) (lf 1630343) (lf 1630343)) (lf 130303739125925) (lf 46734814781461) (lf 9372022478413690945710)) (node (node (lf 5570256915) (lf 123157785346106) (lf 5570256915) (lf 5570256915)) (lf 135252682260630) (lf 105181121517887267174711324) (lf 68727664902236)) (node (node (lf 86322065875085) (lf 15436734566) (lf 86322065875085) (lf 86322065875085)) (lf 46734143692805) (lf 1062977070778040516) (lf 3277083)) (node (lf 11611185315) (lf 1794255) (lf 1941613) (lf 3178861))) (node (node (node (lf 95117487743109) (lf 123155772080156) (lf 95117487743109) (lf 95117487743109)) (lf 7449468971) (lf 52232641372183) (lf 9445818464107210014928)) (node (node (lf 10182981046451145187332) (lf 15435874368) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 35738222026781) (lf 140202833862871) (lf 572024230268092478)) (node (node (lf 10671579287) (lf 139652204838996) (lf 10671579287) (lf 10671579287)) (lf 125908377182341) (lf 9076870068535266394278) (lf 3309867)) (node (lf 15503581351) (lf 14027432133) (lf 68726792233005) (lf 1105960)))) (node (node (node (node (lf 1597603) (lf 15033171975) (lf 1597603) (lf 1597603)) (lf 10994736881380318601250) (lf 62127843385361) (lf 139104127393965)) (node (node (lf 1433745) (lf 16107044904) (lf 1433745) (lf 1433745)) (lf 35737416605737) (lf 123159866671304) (lf 16510632146)) (node (node (lf 1677910025) (lf 16107044931) (lf 1677910025) (lf 1677910025)) (lf 11732696719620923834398) (lf 140752589619408) (lf 3187075)) (node (node (lf 6510092305) (lf 15436021862) (lf 6510092305) (lf 6510092305)) (lf 468414498119122952) (lf 66527500738601) (lf 3260741))) (node (node (node (lf 13221601413) (lf 11543085080) (lf 13221601413) (lf 13221601413)) (lf 59926403964965) (lf 6107619411) (lf 110621361578709332567638062)) (node (node (lf 5436219409) (lf 131952938975276) (lf 5436219409) (lf 5436219409)) (lf 131953275027600) (lf 68725718605853) (lf 8389615707)) (node (node (lf 102815008776339) (lf 13422755912) (lf 102815008776339) (lf 102815008776339)) (lf 565315) (lf 1876069) (lf 3244303)) (node (lf 15235080355) (lf 647245) (lf 7315742763) (lf 3178845))) (node (node (node (lf 22541666230281) (lf 17046683672) (lf 22541666230281) (lf 22541666230281)) (lf 130303739076749) (lf 46734747664404) (lf 508967238281003088)) (node (node (lf 14161191059) (lf 12483231802) (lf 14161191059) (lf 14161191059)) (lf 4501284810151336230954) (lf 69825498701915) (lf 68726725247036)) (node (node (lf 10537353356) (lf 1695864) (lf 10537353356) (lf 10537353356)) (lf 55531042021381) (lf 1062977070777794724) (lf 3277089)) (node (lf 15369347237) (lf 1925339) (lf 68726792478821) (lf 3211631))) (node (node (node (lf 95118293049477) (lf 10469965852) (lf 95118293049477) (lf 95118293049477)) (lf 11879702699) (lf 531476438915268630) (lf 9445818464106941382832)) (node (node (lf 10537312389) (lf 17046683712) (lf 10537312389) (lf 10537312389)) (lf 35738221912093) (lf 140202699579551) (lf 140203773386943)) (node (node (lf 14966841503) (lf 131955757547606) (lf 14966841503) (lf 14966841503)) (lf 8412670170696942895236) (lf 9076870067985174806694) (lf 3326257)) (node (lf 57727112241161) (lf 15906480269) (lf 110016824868412175078228012) (lf 12483354682))))) (node (node (node (node (node (lf 286727) (lf 1105987) (lf 286727) (lf 286727)) (lf 468396903785332744) (lf 778319) (lf 130307900350637)) (node (node (lf 918828891648401540) (lf 524328) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 9076798002144061571270) (lf 974899)) (node (node (lf 1237015) (lf 1695939) (lf 1237015) (lf 1237015)) (lf 11658900734477227884572) (lf 1843297) (lf 1148553160883421374)) (node (node (lf 4362330137) (lf 126458870415456) (lf 4362330137) (lf 4362330137)) (lf 98531217785703672605851654) (lf 57731273498665) (lf 3178813))) (node (node (node (lf 4630585349) (lf 15436144742) (lf 4630585349) (lf 4630585349)) (lf 129204227498147) (lf 132505178579145) (lf 1957999)) (node (node (lf 1695903) (lf 11543248940) (lf 1695903) (lf 1695903)) (lf 62125695672337) (lf 6241869851) (lf 8523800679)) (node (node (lf 50031738724379) (lf 16913031292) (lf 50031738724379) (lf 50031738724379)) (lf 140200551866543) (lf 7181492323) (lf 3285391)) (node (node (lf 2885984291) (lf 139654083887216) (lf 2885984291) (lf 2885984291)) (lf 128106595147973) (lf 66527500509225) (lf 3162443))) (node (node (node (lf 73735) (lf 13422362648) (lf 73735) (lf 73735)) (lf 2213825486369090469900) (lf 14698602707) (lf 140203907735783)) (node (node (lf 936845489248239752) (lf 12482797626) (lf 936845489248239752) (lf 936845489248239752)) (lf 1351829) (lf 68725987057693) (lf 8255266875)) (node (node (lf 1286173) (lf 14362001487) (lf 1286173) (lf 1286173)) (lf 1630403) (lf 486445941139456036) (lf 3211543)) (node (lf 55528088969251) (lf 876623) (lf 16040960235) (lf 3211615))) (node (node (node (lf 110510650499205) (lf 10469531676) (lf 110510650499205) (lf 110510650499205)) (lf 1062946280693858444) (lf 119311307415701) (lf 132507192107241)) (node (node (lf 15944596496403) (lf 13422362688) (lf 15944596496403) (lf 15944596496403)) (lf 105015911211163) (lf 69825364451415) (lf 2089087)) (node (node (lf 253975) (lf 117661971955796) (lf 253975) (lf 253975)) (lf 125907840344261) (lf 61029808136231) (lf 3326245)) (node (lf 25841275035683) (lf 7315529805) (lf 62129722662957) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 1695751) (lf 1204357) (lf 1204357)) (lf 32438747504683) (lf 1827023) (lf 132507057823917)) (node (node (lf 253959) (lf 647208) (lf 253959) (lf 253959)) (lf 1450033) (lf 123709622509781) (lf 811091)) (node (node (lf 10256777031044749778950) (lf 14362894422) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 35738356244511) (lf 53332622934096) (lf 141304224686305)) (node (node (lf 4362313753) (lf 139653010145376) (lf 4362313753) (lf 4362313753)) (lf 8486430125394151096454) (lf 66527500755017) (lf 3277119))) (node (node (node (lf 4630683653) (lf 1106040) (lf 4630683653) (lf 4630683653)) (lf 129205167022243) (lf 132506252353737) (lf 69826572574823)) (node (node (lf 1140957193) (lf 11543371820) (lf 1140957193) (lf 1140957193)) (lf 62126769446929) (lf 14967070875) (lf 17114783959)) (node (node (lf 10404369013426501156891) (lf 13893173320) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1144019321196232862) (lf 15504023779) (lf 3178761)) (node (lf 3422871587) (lf 128107668971721) (lf 132506789388489) (lf 3293515))) (node (node (node (lf 1122439) (lf 14362001432) (lf 1122439) (lf 1122439)) (lf 3984766962290204639244) (lf 1744981) (lf 140203773452463)) (node (node (lf 3422724115) (lf 13893058618) (lf 3422724115) (lf 3422724115)) (lf 2023615) (lf 68725718491165) (lf 68727732019261)) (node (node (lf 4093878293) (lf 15301640271) (lf 4093878293) (lf 4093878293)) (lf 46734412161093) (lf 130307766132933) (lf 3162395)) (node (lf 55528088969221) (lf 1695949) (lf 16040943787) (lf 3342687))) (node (node (node (lf 1155085) (lf 13892812828) (lf 1155085) (lf 1155085)) (lf 4228259887) (lf 117112082825364) (lf 141303419347153)) (node (node (lf 46730922074117) (lf 14362001472) (lf 46730922074117) (lf 46730922074117)) (lf 12550750362) (lf 105785658223678075989245982) (lf 572024230805094494)) (node (node (lf 4228112407) (lf 131955623329876) (lf 4228112407) (lf 4228112407)) (lf 125907571875973) (lf 4353927054535982366758) (lf 3326247)) (node (lf 10847144907794593103878) (lf 5167947789) (lf 68726792429645) (lf 10469212167)))) (node (node (node (node (lf 1335431) (lf 14228185172) (lf 1335431) (lf 1335431)) (lf 58827831861283) (lf 62128917192781) (lf 139104127590605)) (node (node (lf 9961593105864873607174) (lf 15033172008) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416622121) (lf 123159866687700) (lf 2023651)) (node (node (lf 14429708439) (lf 15302418532) (lf 14429708439) (lf 14429708439)) (lf 69823216705583) (lf 123709958062288) (lf 141304291786976)) (node (node (lf 4362280977) (lf 138553766936676) (lf 4362280977) (lf 4362280977)) (lf 44535120437257) (lf 62129454227529) (lf 3178821))) (node (node (node (lf 13221568645) (lf 17046757502) (lf 13221568645) (lf 13221568645)) (lf 1053944578930204834) (lf 5839167571) (lf 69826438324271)) (node (node (lf 5435957257) (lf 123156845821996) (lf 5435957257) (lf 5435957257)) (lf 132503030833297) (lf 68725987057755) (lf 2023639)) (node (node (lf 102814874558611) (lf 125357748158536) (lf 102814874558611) (lf 102814874558611)) (lf 4362575921) (lf 15504007331) (lf 3326221)) (node (lf 11476967587) (lf 8560226109437932765320) (lf 1925227) (lf 3244369))) (node (node (node (lf 1122313) (lf 16107044888) (lf 1122313) (lf 1122313)) (lf 130303739125901) (lf 51132995510293) (lf 1974385)) (node (node (lf 3025491222364862709779) (lf 125356808634426) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1531963) (lf 105181121531399715324264476) (lf 68727664902204)) (node (node (lf 86321998758028) (lf 16107044943) (lf 86321998758028) (lf 86321998758028)) (lf 55530236715013) (lf 1062977070778040484) (lf 3326235)) (node (lf 125905692565667) (lf 1925327) (lf 62129722712165) (lf 3195245))) (node (node (node (lf 95118293082253) (lf 125354795368476) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 531476438915366982) (lf 9445818464107210014896)) (node (node (lf 10537312403) (lf 16107044928) (lf 10537312403) (lf 10537312403)) (lf 68723839311931) (lf 123710025162911) (lf 572022031244836926)) (node (node (lf 12819095707) (lf 123159664394326) (lf 12819095707) (lf 12819095707)) (lf 8412670172896167502018) (lf 8781695141208057757862) (lf 3326251)) (node (lf 1035923583015338118) (lf 15906513101) (lf 110016824881924623630630988) (lf 11543085063)))) (node (node (node (node (lf 873787397950718084) (lf 15033491552) (lf 873787397950718084) (lf 873787397950718084)) (lf 96218878664867) (lf 62128917192721) (lf 9298240007368016167116)) (node (node (lf 1695889) (lf 983080) (lf 1695889) (lf 1695889)) (lf 26941055115281) (lf 1794139) (lf 2023543)) (node (node (lf 1677893641) (lf 16107724912) (lf 1677893641) (lf 1677893641)) (lf 11732696719070832476190) (lf 1859683) (lf 3195139)) (node (node (lf 10625756948515482959888) (lf 138553901154406) (lf 10625756948515482959888) (lf 10625756948515482959888)) (lf 468418346611163144) (lf 57731139051561) (lf 3293509))) (node (node (node (lf 13221666949) (lf 12482723864) (lf 13221666949) (lf 13221666949)) (lf 33538393350181) (lf 5839151123) (lf 110621361574202983892762670)) (node (node (lf 11879456909) (lf 11543707692) (lf 11879456909) (lf 11879456909)) (lf 131953275011216) (lf 53332555767885) (lf 8389615675)) (node (node (lf 120409073901723) (lf 138551887888456) (lf 120409073901723) (lf 120409073901723)) (lf 581699) (lf 59930162520133) (lf 3260687)) (node (lf 15235113123) (lf 630851) (lf 7449960547) (lf 3195229))) (node (node (node (lf 40134926016521) (lf 10469310492) (lf 40134926016521) (lf 40134926016521)) (lf 792728653582860428) (lf 50583239688212) (lf 508967238281003056)) (node (node (lf 10403111059) (lf 138550948364346) (lf 10403111059) (lf 10403111059)) (lf 4501284810151336230938) (lf 53332690034719) (lf 17181941996)) (node (node (lf 86321998758028) (lf 16912449615) (lf 86321998758028) (lf 86321998758028)) (lf 97926090784102505085681668) (lf 1892455) (lf 3326241)) (node (lf 125905692565637) (lf 1053962173398220994) (lf 59930565189677) (lf 3285391))) (node (node (node (lf 112710479093893) (lf 138548935098396) (lf 112710479093893) (lf 112710479093893)) (lf 11879702695) (lf 119311441748167) (lf 9445818463007429755056)) (node (node (lf 117108525670533) (lf 13422362691) (lf 117108525670533) (lf 117108525670533)) (lf 68723839311917) (lf 8265145767599913156766) (lf 1153061708850118878)) (node (node (lf 999903581552459926) (lf 14362280022) (lf 999903581552459926) (lf 999903581552459926)) (lf 8412670172895966150788) (lf 1908841) (lf 3195187)) (node (lf 26940786647049) (lf 1062963875027648652) (lf 132507057873125) (lf 524295))))) (node (node (node (node (node (lf 286739) (lf 1597575) (lf 286739) (lf 286739)) (lf 468400752277372936) (lf 909391) (lf 139104127639725)) (node (node (lf 253969) (lf 548904) (lf 253969) (lf 253969)) (lf 16040452263) (lf 9076798002144061571222) (lf 1007715)) (node (node (lf 47830433718291) (lf 14227767363) (lf 47830433718291) (lf 47830433718291)) (lf 11658900736126696652828) (lf 6510338141) (lf 141304359002353)) (node (node (lf 6509813785) (lf 131956428636256) (lf 6509813785) (lf 6509813785)) (lf 98531217821735768159698950) (lf 66528037642343) (lf 3195197))) (node (node (node (lf 2483134469) (lf 16107044871) (lf 2483134469) (lf 2483134469)) (lf 129205167038635) (lf 132506252353741) (lf 62129856929895)) (node (node (lf 1695919) (lf 11543273516) (lf 1695919) (lf 1695919)) (lf 35737416572945) (lf 6376087579) (lf 8523800663)) (node (node (lf 50031738707987) (lf 17046683715) (lf 50031738707987) (lf 50031738707987)) (lf 140200551866527) (lf 6913024035) (lf 3293443)) (node (node (lf 3422855203) (lf 16912449656) (lf 3422855203) (lf 3422855203)) (lf 128107668906183) (lf 132506789404901) (lf 3195211))) (node (node (node (lf 188423) (lf 647192) (lf 188423) (lf 188423)) (lf 3984766962290204688420) (lf 14430134419) (lf 132507192058031)) (node (node (lf 1204243) (lf 13087752250) (lf 1204243) (lf 1204243)) (lf 1343636) (lf 68725718556749) (lf 8255135803)) (node (node (lf 1946378261) (lf 14362992726) (lf 1946378261) (lf 1946378261)) (lf 1728707) (lf 468429893160960036) (lf 3227927)) (node (lf 55528357404707) (lf 876611) (lf 15906726115) (lf 3244383))) (node (node (node (lf 79174032212100) (lf 13087506460) (lf 79174032212100) (lf 79174032212100)) (lf 1433647) (lf 118761551708356) (lf 141303419363565)) (node (node (lf 46730922074131) (lf 647232) (lf 46730922074131) (lf 46730922074131)) (lf 104466155389082) (lf 69825364418591) (lf 69827243663455)) (node (node (lf 516127) (lf 123159530176596) (lf 516127) (lf 516127)) (lf 112713432342661) (lf 4353927054535982596166) (lf 3211559)) (node (lf 56627600613411) (lf 5436448781) (lf 68727060930637) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 1105999) (lf 1335429) (lf 1335429)) (lf 32438613270563) (lf 1958095) (lf 139104396091597)) (node (node (lf 385055) (lf 1695784) (lf 385055) (lf 385055)) (lf 26941189365801) (lf 119311441764553) (lf 811059)) (node (node (lf 10256777031044682629126) (lf 15033172035) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 69823350956091) (lf 123710025179345) (lf 1157564759124345056)) (node (node (lf 6509797401) (lf 126459138850916) (lf 6509797401) (lf 6509797401)) (lf 8486466157489704943750) (lf 66527500754985) (lf 3309887))) (node (node (node (lf 4630814725) (lf 16912449543) (lf 4630814725) (lf 4630814725)) (lf 837765199746654370) (lf 123709085524113) (lf 62129856897071)) (node (node (lf 5435957261) (lf 13892943916) (lf 5435957261) (lf 5435957261)) (lf 91882494582086001678942224) (lf 14698569883) (lf 2089207)) (node (node (lf 87421711769747) (lf 116561655005256) (lf 87421711769747) (lf 87421711769747)) (lf 35738356260913) (lf 15772459235) (lf 3227913)) (node (lf 6644129827) (lf 128107668906121) (lf 128108541542600) (lf 3342667))) (node (node (node (lf 1237127) (lf 15033171992) (lf 1237127) (lf 1237127)) (lf 97318390292621) (lf 51132995625029) (lf 8855513644349823500462)) (node (node (lf 1812127763) (lf 116560715481146) (lf 1812127763) (lf 1812127763)) (lf 1368215) (lf 105180088500219139439820828) (lf 68727731888189)) (node (node (lf 6241624093) (lf 15302516836) (lf 6241624093) (lf 6241624093)) (lf 55530505183301) (lf 128108474179749) (lf 3195163)) (node (lf 55528357404677) (lf 1679555) (lf 15772442795) (lf 3195235))) (node (node (node (lf 9887797112474236461060) (lf 116558702215196) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449485359) (lf 118761551593620) (lf 141303419347121)) (node (node (lf 46731190509573) (lf 15033172032) (lf 46731190509573) (lf 46731190509573)) (lf 104466155389082) (lf 123710025195735) (lf 572024230805094462)) (node (node (lf 6375596055) (lf 14228062292) (lf 6375596055) (lf 6375596055)) (lf 125908377247941) (lf 131407143526567) (lf 3162411)) (node (lf 11745419427) (lf 7315628109) (lf 68726792429613) (lf 10470088732)))) (node (node (node (node (lf 1335443) (lf 14362001415) (lf 1335443) (lf 1335443)) (lf 10994520702001000833058) (lf 62128917192777) (lf 139104127590573)) (node (node (lf 1187975) (lf 15301640232) (lf 1187975) (lf 1187975)) (lf 62125695688745) (lf 119311374647496) (lf 2023635)) (node (node (lf 963857191810515078) (lf 15435874371) (lf 963857191810515078) (lf 963857191810515078)) (lf 69823216705567) (lf 140752589668568) (lf 141304157569248)) (node (node (lf 6509764625) (lf 139653278580836) (lf 6509764625) (lf 6509764625)) (lf 468418346611163204) (lf 62129454227497) (lf 3195205))) (node (node (node (lf 10000375941) (lf 10469212184) (lf 10000375941) (lf 10000375941)) (lf 1053944579064422562) (lf 6107603027) (lf 69826438291503)) (node (node (lf 401425) (lf 125355869110316) (lf 401425) (lf 401425)) (lf 97318457409680) (lf 68725718605909) (lf 8523849851)) (node (node (lf 120407060603027) (lf 126457259802696) (lf 120407060603027) (lf 120407060603027)) (lf 35738289143856) (lf 15772442787) (lf 3162383)) (node (lf 15235063971) (lf 8560262138234951729288) (lf 7449976939) (lf 3293521))) (node (node (node (lf 22541666164741) (lf 983064) (lf 22541666164741) (lf 22541666164741)) (lf 97318390243469) (lf 50583239802948) (lf 62129856946257)) (node (node (lf 10134659219) (lf 126456320278586) (lf 10134659219) (lf 10134659219)) (lf 34638710399019) (lf 1826911) (lf 68727664771132)) (node (node (lf 86321998758028) (lf 16107823216) (lf 86321998758028) (lf 86321998758028)) (lf 55531042086981) (lf 1044961022799544484) (lf 3178785)) (node (lf 15369281699) (lf 1794243) (lf 68727060930667) (lf 3309933))) (node (node (node (lf 112710479126669) (lf 126454307012636) (lf 112710479126669) (lf 112710479126669)) (lf 7449468967) (lf 531476438915366934) (lf 8892402629997261095088)) (node (node (lf 117108525670547) (lf 983104) (lf 117108525670547) (lf 117108525670547)) (lf 68723570860077) (lf 140202833862815) (lf 141304358887615)) (node (node (lf 14966579355) (lf 125358687682646) (lf 14966579355) (lf 14966579355)) (lf 7822338331541218279556) (lf 9076843046387410583718) (lf 3178801)) (node (lf 26940786663461) (lf 15906480325) (lf 110016382146554406048989228) (lf 11543830572)))) (node (node (node (node (lf 1089541) (lf 15301640199) (lf 1089541) (lf 1089541)) (lf 102816082665643) (lf 101553310987325458780586000) (lf 8855504637150434525356)) (node (node (lf 1302663) (lf 16912449576) (lf 1302663) (lf 1302663)) (lf 62125695672361) (lf 6376104027) (lf 8523817079)) (node (node (lf 13745371906056) (lf 983107) (lf 13745371906056) (lf 13745371906056)) (lf 12819325103) (lf 6913040483) (lf 3227907)) (node (node (lf 10625756967207314882576) (lf 139653412798566) (lf 10625756967207314882576) (lf 10625756967207314882576)) (lf 468418346611146760) (lf 66528037642313) (lf 3211591))) (node (node (node (lf 13221798021) (lf 524312) (lf 13221798021) (lf 13221798021)) (lf 59926672416805) (lf 14430150867) (lf 132507192090855)) (node (node (lf 14026940557) (lf 138550008840236) (lf 14026940557) (lf 14026940557)) (lf 3959840803) (lf 68725987057749) (lf 8523833451)) (node (node (lf 120409073868947) (lf 139651399532616) (lf 120409073868947) (lf 120409073868947)) (lf 680003) (lf 55531981545509) (lf 3293455)) (node (lf 1017906985415508131) (lf 745549) (lf 7449960491) (lf 3244381))) (node (node (node (lf 40134926082057) (lf 94568469331996) (lf 40134926082057) (lf 40134926082057)) (lf 1062946280693907620) (lf 119311307530437) (lf 508967238280806448)) (node (node (lf 14161240211) (lf 139650460008506) (lf 14161240211) (lf 14161240211)) (lf 4501284810151336165402) (lf 69825498701911) (lf 17181941996)) (node (node (lf 10537304204) (lf 16913129596) (lf 10537304204) (lf 10537304204)) (lf 97926681079912863791333380) (lf 61029808365639) (lf 3178789)) (node (lf 15369281669) (lf 1679437) (lf 68726792478765) (lf 3309935))) (node (node (node (lf 112711552835717) (lf 139648446742556) (lf 112711552835717) (lf 112711552835717)) (lf 11745452199) (lf 122610110881943) (lf 1007735)) (node (node (lf 14295474325) (lf 13423370312) (lf 14295474325) (lf 14295474325)) (lf 68723839311901) (lf 9371954918371161129118) (lf 1153061708850118846)) (node (node (lf 2080612377) (lf 138552827412566) (lf 2080612377) (lf 2080612377)) (lf 1630279) (lf 62129454243941) (lf 3227955)) (node (lf 216195324652584968) (lf 1695823) (lf 139104396091627) (lf 1105984))))))
set_option maxRecDepth 524288 in
private def p2462740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f943ec476f8fca1dba3a6c7e50e9914ae3e8852a8eff1f3c29543cb8f5a0f2a161c78305851df63bf82c28e7f1e04161473b8efa0b0a04ac73f01291cde39b80948e4f1cec04a40098e4e0022391c72300111ca639480088def1bdc2e286670ca11c6e200871a8f4b10043d247a7880e1e9a554c341155128ee2078a3a80c701140314b25888212c2523c581148d07b602481ec83d701240f5410b808e042a295c3410a5518ee203863a88431004210435f86760d7a31cc4070c7118f6203863c89db101427644e9880a13a2275c40509d50d8619d836086bb0cec1ae4061808a01821c3c04b070d0e1602583848707012c1c1441f8802107a211c4010845043e023810e821b011c0864653881e194a591c32316350dde1a1837680cf0134033406b809a01aa08bc04f022d07d602881f48c9f103c32744ff881a13fa225c34708950dd61a1837486f30d0c1bc437b86860dea328c40f0ca126f61a489bc8a730d2429c4503881a140a27ec40d09f914062068500871f0d141c7438b868a0e2a1c6c345071901a60268068958b0a0c5624a37881a28da590c62d0a3e15a258fcaa50dad2c7635883890ae11cf639e8094948b0024522874496371abc382478d8dde197414b86ed0cba05c415583198f1a0c6258cc48b162f1a542ac49d389d20f2c4e987c48e3b1c740044b158b3616844c84b13897e1b4a53bca7702b52c460ad80d902bd2c3e29881be961b0ad415980a8961704ac1704b0984460ba2583c225037d1e9e1e586390f4e1f9c3ed4b0585ca0972581c04f00a220d435782d2958f23345634b018d32174257fc22705d12bf632086fe95f71adc3694af98c1a156a57bc5c905d12bd627384e513a92bce2bd85b095e3114c22b4aed95da0252577c52d0d6215ea576c7370fca1d5a3b0c7e70ec11e363c680948e7b1f7439e4aeb80ea05521bec34306f92ba62d586450cf52b9e32086010cf12b6e2168ada95cb10d422b44538d1a114c2a34ae38c4a1bba53ec69f14f92b860828476939318944e44adf845a0bb256ecadd0b4a163444c4add9116163c49b4adb8afa163c339864511e52b66194832b01512b5e36b8ad58d12115a569c43508f12b462f785e913212b3e20b8662959b16b42a94acb8d6e1b5a564c52d15752b1e3fd80a88ca714b42978652958b17341184ac3826a0562560c5ab0ae52afe35b86f08e331f9438c80088f331f8c3cc4abd8b5215c2397c7e30e5d2aee35586450ae12ae635585350d352ade236846f087e12623d7c7af07952ad611882ee9567174c3714ab1887e123c2344aaf892611ba20cc41907392ab635e82f50dad2aae17a89b49553149429389b6954f12fc22c4aa58d121162551c35115152a860f3856a953f0e042b549b39366025239cc73901292a761c08a9b8a3e159a54cc34b07352a5e0408262952b02543d887e50e6d2a4e21a84589523076c1634a8f8b4e1552546c05f04111ea63d483ca9517147c2a14a8986a216542a44a8783c60802542c5470d1a116a541c35113d12a061a8845c94ff0d2c22e4a7d8d42267a53dc14302b129e6040815e94ef098c090820b05c129d626b851894e70dbc2ac4a7183920822537c2a314db0bc419b47ab8f821c961e587250f5529ae040826494d3017c08f4a6786da155a36cc6d914cb1a1c2a24a63882e0e72530c52d0d620e242d4857694bf151434386d494bb05cc0a047a5882a10741e5806f0f4a1f94398471b817208041048275012a1cdc38d87570f62067402f841e94b7025418e878d8e7a1f743c64a598bc21b5252bc36f08cd2956220846c94a714b41b485a90aad294631f85330ae1293e2778445090929362208466949717f4297855294931c6c3d283ca948f147c2a24a458fce1c72521c2ad148310743314a3f85d612b43824a3d8d6e1b5251dc5c50ca20a2414182e8947316dc2de8542946f05dc25684fe8deb10d423b46f38dea19fc3794a3592da1c344b34a338e1a27b2518c68b0dad28be51480a9145b04c4515c32105d528a610f8a20944f0da42a94a258a621552511c7a70795288618f82e8943f0bc446e4a1d93160bf445a4a1b91e2182447a4a198e12285e27986ad0e01285611182ec942710fc2344a1189be1bc2507c245049a16ec10d4a0d8d3211a2505c87310fa21fc504c7090dc1281e111825e940b14b42a94a0383a60b1a500c6a10d46214c1c4884c93ff192405449fd8c8a1bfa4fdc3890d6212224fcc6b713ef17bc36a49f58d7a1b5a4f9c6890dad27c61b4855693df147c2c085468773102420583b893db184436f49eb888211a24f4c43508b5279e260845c8e9f1f9c3a749e581f227723b8c7e70ee12426484801c93c71a6423349e1902a250c05449df885a146a4eec44301c1231e46387fb0039276e38488ee93b305dc0a049d78c5e189c4eac09507961ce44e9c7e70f4d274634c845f0aad273e21f8488939b0aa44e5c62d0cb9272626b86ec938f10fc242472d89961b5a031c09500c61cdc3f2872c938b03fc16347418f461cae04a872b0e81270e1a5845a938318340ed8554937f10c428c49bd836e14e2390c009012a1c743f387388e3f0024390871e9377111424549b986ae26de00483cb0e3e1f8c3d449b58d7a1b524d9c7370fca1dda4d8c8c911aa233c1a88456935f06d411883d987b200724d6c36908cd) (ReplayFast.packedGroup 6 0x2f2c4788bf1024614a438e8057023e043c21a8a930d2613240a4814f0f7a170417041238872048c0a78458824b10dc09284b917da12a2294c69f17b214a421a88ed021e13a435a8a690dda2394312862d11e614b41c48abc8a53300422c8693099214a43de4123980210e409184590d260b8425c84c90b821ef2604cbed09d1301e32a8c058dca300e282871498030cfc19d845a97ff2524386895497fb2e7439b873d0f2a1d241af800117f7015c5fcc10f023d2fde14a830b066d2f6e47d870711e92f5e2d08bbd17ae2e7439c872717c21c743d0805f14d2105c1cf839d0872041c1a6838717b61a4a5fac7c509d12fce0958b5097e31b0c5ef4bef8f7a1f242748a9307d227a25f6c437093e11625f5cbd50e392fa65de8bca97cf10dc25984db09512f9615f81c3034a0c1c1704be3886a10e4522ca45021d2f8639b87390f2a1c7421c845908b60fa41af4bdf82ce05a43784bdd95da067a5edc5250f792f6620384050dd92f5e19f83410d252f5615f8bd297731b0c2718bb897a7071429184530d252dce331865d082a2dca5e8c6c3062a18c43774bcb97961a4415f82c108b60d6c38e4bcb979e2efc5e58a84979f07140e6871d08721a4c29f845a979b2efc2a48bcb86ae1ef25b0cb6111392f0e4478bc29793057c1638bc784b61b8a5e2c30f0de12f0e008801b00321f625b0cb61134d2f0631686a50dd92efe2ea85210a892ef621b84b308b12eee31485d50cb92ee618b86f0959b0d945664b6196c21b825dbc30f14d92d865b088f6976b0d942d48552974714742a24b6191b6215c5b089a117462ece30886e296c3215c46d8ba310ae2d845d8c18d10f52ebe353897c97431514100851d03c615ca5b0c8db16c21abc35989a916fe266a5b0c8db16c22e825d6c09905752e864cd885716fe2e825d5c709175306644c44b7f861e2dfa5d3c5970a892d864ad86e30c0e186c5b08b41058a2d5429a81f1037e1a6c12a84af02b52e8e5d188bc974b180c3714ba394da0c3c5d0c19913521c244c448ff802223fa5cfc1e3020a0b4a5acc8e916b12d0e0088b42973b011c022811e97370dfc31285709733185c3714b97870a11d25cac31106261c9a5c9c42114921ec25c8c7290f712e3e361830f14212e360e58544971717143274b8986a20e7a5c3c199170b06344394b8381d6130422c4b818d8628425bfc6c316e12df61a5854696f70a7c2f28ace96f312cc25e87ae96ef0c3c19b4b75882214625b9c6290f7928463538a1096e31a9431686ee96df1c9c3d0838496db147c2b54b6b8b3a0d445424b69836e1a6a5a2c01116892d060088b4096cf025439e87730ea6086409582e296cb136c27189d496c7017c2d1820896c3186c303895b1406057c0ac807b168204dc4034527841e149c0d84b5f915e22ec3078b4980222d225aec0190fc52d6e21c845896b3006c00c801110052d5e253812a96ab03ec07a880696a717945444b518d861bbc17182730b7e2d3e04a87df0c712d3607d815e9697057c0ad80f502852d2600c801b0fa92d1e2e9866294db0a6c5364b45803600644634b43803600643f248ff803623fa5a0c01b0032201a59fc35308b92cf614f86628e83100c3a0838696770a8c3314b398ba6151259bc5570aaa0fdc1bb4b3583960822599c9830b362252598c88d110e1c82597c07504b92cb6218870b0a352cae14c85d713a92ca635b8abf066e1b5c0b4849f09d202dc39587cc964f0ce43e587208df3146c37c851494471874132492995fe0062492c13505d52486297869a85df0c8c177491d8a2e14542168710923309541298040922b244413083f908d924461fb846c921b240c17542e782620c84173490986460ba2482c5230d2515e644b85e1113515d62ba86950af1240e09f83d691ff00643fb48e3868611b2454c21f04461f3c054471b82ce1c6a00ec8290039222640e88e290cf20c445448438fd6210a403c82d1111200e3ff88668fef205448447ef9032200a3f3c8250fcd1f963f787e48fc720843f147dd906a1f723ecc7f30fb11f563fb87d48fa3202c3e843dd90220f723e5c80f0f951e4e0218792868b014c1a24339900a0ce237bc2890ded0e3e205838e8717102c1c5438d88160e323e7c8110f9d0e1e2018386870b100c1c2438388060e0a1c3c33d070d0e1619e838487070cf41c143dd900e0f7200dc01b07b9004600883dc803300641ee401d923a0072471c911003922a6492801c9087210c00e488992420072433c8e30039200e486801c8fcf246400e47e590ce00723f1c91500391f76494801c8fb3222400e47d5915200723e8c8ff00391f3e482801c8f97240c00e4793900600721ebc3d700390d161a2801c86730ce400e4347868e00721e7c3cf00390d0e1a1801c86930d2400e47298f261ca23c8c7930f211e2e3c9878a8ef71e4c3bd47758f261dd23b6c7930ed91d963c987648ebb1e4c3ae47558f261d523a5c7930e951cd63c9873487971f2c1e540958f960252004c7cb00111e763e5879c8f6f1f2c3db47238fba1c8a3cdc7dd0f351df63f1877c8a571f8c29547698fc61da23b1c7e30ec51d1e3f187468e871f8c3a147a18fc61e8239dc7e70e751dfe3f3877e8f7b1f9c511471d8fce1c723d6c7e70fa91e5e3f387bc8f0f1f9c3cb47838fce1e1a399c7e70e651cde3f287368f03)) (q (ReplayFast.packedGroup 6 0x1b9434f8bb90332301c16b80ab00b63044092859b0b4a163c4318715058e239460788f111e6057c01c82390c1214b45da80849823038c14e8c0f981e1b8a16bc6e50e2a0b5c2cd88f116a3182437142d781da1a7c3618bd901d61b9438a87fd01ce0b5c5a886e297d7017c1024b5191c21ff40718c0f0c120a3c5f588f085af03ac37280e30e2a1b8c43181590242057c03682c703821a7c3618bd90ba6303c3048249049a23c416c82d7148e2d425f5cbeb0e71302e07580e303322f6c3718c0f053e302a607c863058e2294606c25b02bd302e0cc8bdb0b422fee0718bf9823a0496104812383820b1a003cb610246001c0cb819513b5001e0038bf3024a276e4ed88fa97e72fbc4d2870d13192fbe3848707130d04962d082a9030a0494531c401080e1982092c5a10552049437185d313cf198c2fdc3e307c211720d2c18d173a0c2c19887390e7a1d3c3a4812b021e0b8408f80570e3a06940d58200824b17ec2d08b9d055230040c68a630d221a2421b8439024a0c2c37185d30cba18ac13987af05c61d540954125855216845ce87370e7a279c3a4812514d1298e0c682a91802116422d853f14c60f2436384a517de29b437185d30cba2fcc139827705c6081c15f82c100be1c644f34bf38a7e1cdc04a875f13ce1f7c02f835116c618f410381e703a12fbe154853f06160cc439b80950e721d7c3b589e700be0d445b1820703461c740f681d105821a4c170856104761972531c2a90e3614aa2fdc5a1173a0aa460086850cfe1a0c350845908b62e5c0c685fb0dc6174c32e871b079212941718273012a1f7c31e471b89a21f0439e862b0e4917ee154830b06621cdc04a87bb0fa61f7c26883c9094a18f4170865d0cc21c6c2a0823b0bf5279e37187b10ba6107c33140078b82061c00347858c2e26422e0c19911cd001e0cc8006860f0d1c1a4869a800f001c3418b971706116c22c86a10d4619fc3428bdb0b420c1c29f835b06a60a5c5fe43078b4230044f38307052e1702183cb9d0e6e025439c87410f0a1e543c7831b060e0d7c02f8a62860f2e745df85d5038a072c38e830705b60b742df80cf0cba07f408f49e78b422e745de8c010f7a292439c879513ce0d7c2858be9852e198433182770a820802003c187000d2f963d78a490e521e545ebc2bf120a0d7a003c199000d049621a8439021d001e5de8c0111ce2f6c2d08125052e170400387bd082a12f433181a987d61172003c5a113ce001c34481a88427084c0f281b093cf0a5c02f8417040e1d1613b86608353168414b84590352142c33041a9977a30045cb8a490f2a116c2d082970a7e0d7c22c8277040215042858662800f1f143a282970b422e745de8007086a10e42768bf917ae015c0d445c18c5614ae559865c83532ef460087af14921e543c58755177a300439481e5040e080402f81c506be279c0958be4800f0a5c5ce8bbd1802116c5cb80070a7e06a434982bf0e3e1c643d487950c56198432e84170baa0d7a0d4c297035214aa29fc057005e08220d4c1e503520802003c297000e000416086930a5714ac2de85b90cb914ae14b8a490f521e5429586610cba105c29e835e8a570a5c31782770a5614fc1004125973a2ef46008739024a1a243628b970f7904965ce873d0e921f2439c874f012a1e3c3b587370f0a16845de8c0117d204942e08691057e116422d8b83172e0c6c38e802f02561ef402b8205041207b414f850b0c4e0c1c32d85bb05bd170660085a1177a170421a84ed17ae1ef45fd874f173a2ef4600871d042a063c095831b05c52f5e20a84bd0a1917063a78bbd18022e0c3498b9702561ef42de85c10b720b8432e829f060d0496003800105822f5a091c69f0d862f645ce8bf11802048c18786f10dde06540c68bed024a066429486370c6a1dfc27487c50e9e1ef45cb869108722fca5cbc45907d2116a3bfcc01086a27a422c83e90ea31c943e084d08a532fb439b873d0f761f24274843513d211641f484d0824b1a7c3618bd90dca19545e886290e2a1ce439e850517dd048e091819703f61a7c02d80b9016e02246008b9d0b42198c1038661041216dc31681a3024a1a44160845b03da00bc38e8766824b068c60086c3024a11cc3d68bcf0e3a00bc0e4845d07de17ea239c76703d904960d1843908b61a4c0f685410efe1d9a091c123024a07ee477870d11e9049634f8bbd18022fc45ce86c317b2063c09283150de21bbc283863704e618d4137845d08b21a4421c8b5105b604ac3a887530e9a1c943c2835907da0fac183871f03860922092c69f177a30045f88b9d0d862f6439c87270f42049434882bf0582116422d871d097a141c1a9835b0f7a2ff43768633172d049634f8bf10d862f645ce873d0e921ce43a787370f0a1ddc0c78bbd180204943468435087204ac0878a69023e015c38e8be511ca23b4239859b03f623c40d88b99041e2292239cbe51802052417081b1060e078c0f388f314c223c454283570a8a17743de4149841e06ac1588200824b2ef46008bd908b21a4c25e85070f7a16f43764123980e1a7c5f886c317b22e745e8873d0e921f2404a876b0e6e1d5c39c85a11802067c0928bcb02461a3c34882bf0582116422d871d099200bc1a980570f7a2ff4102811f0c5207b437684730acd048e34f86c3173a30045ec85a1024a) (ReplayFast.packedGroup 6 0x23e44d5869f0d860c3c0ca86ef1896047413b8206989b30f442c4c4b8e561c9c38f8523038a2f542a386c50d8e0d5c3d74c4983da081a623c1a1038a06c443381e3188b03741694bcf93462574491882f187a262c38588f9135606340ca869f0d860c3c37886ef17da14a413b86350efe080452184e90d222f3c3e24c41838a31045e74c3d833223e22ecc08107f9034e5b0800712e2237406988bf0bb223e25cfc62b0cb9176614f865510b22574491882f0e221abc5fd821185e20a7c0c6819517ee061439b873104222edc04a87df187a1e543958a6d061206642ec87af086e310c22d81c906be279e02f8a690bd72e7c10345d98bd6279a108c29f078217641088247049607240374c3d853e17940e5865d148e2efc31e40d3800e034c47c4bcb8e4e1ce45e58bcd81ce03b45ea871e975b033c1704a9781ce26da069c655000e21644b8895d124620bc15481850e2e1c44282818d10fa034c4ca81db058e038c07d80f5032a09ee43381a10a621abc54b827b1876181434d85590866270a13dc61904f52a5e24e869b0866116c1a5853f0ab2174c38d47458e8a09ce21b8c42824f1b1c1df805f00b6107c3da87b10e3e1cdc1608127061609cc17145d58bc617542a087af0e5210e4073845a81a714ec0038b6110b223744b882a9031a21f432a87110dca1c5c282818512be2574491882f01a62f3424e84371886070416380fb01ea219c13d8c3d003509ee0408a6b152e056c13d8bad0285310e36383c9077e0aa45b182010412015c02d85610cc2107c3da87b10e6e0794603871f02360b0409380d48ac309dc04a87270fbe18f4350856103ce1a4c620c2c10e3d30fe32e866304ee2a5654a841e987b070416380e301f603d422d88670a8214dc112865d0c4a17425e6c2a9187a2efc5b182010412016c3a2cbcd0bc61ef43d98739083e1d125e6c65d179a09dc39c4c3d855207040e681c5058e038c0ca871b0bc617542a08a4908ba1eec268471b8cba198c2fd871b16b60b5a61dc95f0036004400c886681a7195438887170ba6197431280d30c3a0f441fd815f02b603d40a184f702ea2c6a069c83107b617242e380d304b6074c0ec815f01ea0f62069c2c701f603d443381bf05921abc382869b09e6112a003cb61000e212c06986e09873135c37840d381a6166c2d0896916a225b261bcbb71161034e46780d30dc530d65db8972986723fc4a1808102be056c07a80fb02861fdc051809905763042069cc3312e6034c4b486171869034e619897301a630d64588bb711d5034e61989730ba625044838813047218444b680d311d523fe4a188fe81a71a7c5e886c3061e0aa45bf8715032a1bc43318bbb0a0a061439b87b101a62d8c2a483e1083d034e39e87c90e721dc439387690f421b0c0e681c50e3e07b410c82c1040e0b8c02f811b024e034c1c2847909d130ce38488eb186306644b34007800e1b82617c6090db92d766138b5c985b0a741044c2b96b2183c47a4c29884e1462612c6110c363092613c6090c2a30964ab801b0022006400e4b5d9322253c307801b00222d723c2c6110f09308e35186f4984310b428c4c1f9176182445b4c1d892223b2609c29f05522292003cb61000e304c4614c19838a151260ac0f501f6231a609c83d1826305407182c7183a236460c80e3058e20f437181c10c22228c14d8c06983b07042d082a9180d305660a88d90e1a306e0cc88d29833166c5a888d4982b065437288cb118a1fe432a85a105521c542828c15030a0634559869f0cc619742fd86290c621ce429487bd0d821bc260ac5a1032a232c3fc8ab31829305e0e08b62982b0c4415486630cba17ec3168bc786260aa45ca872b0ed21ee420f805f16c62f1c1034c1391be1c2446981fb833220f2003cb61000e07ec41f4b73838208021dec66316e6107439c41fb83f60ef442a8bb7176620ea608c1d314d6006a1dec1fb061e1b0c34f86e5108e1fa432a85a105521c542828b7f0dde2f4419b862905e620dc1de830f0d3e0cdc17986c317be1bc45f6877f0a5213a405887c7181f08241038769178f068c0f64a4397da11643a8cb970ea107ee42d87090e0e20fc42788550552064c41b81fb077b038c41f86e3058e057c2e981c100da096c41d82f1049907ee41f82a90b42064c41b8189108e1fa44208bbd03f61b8c2e983bd1486198c32e841505ae008c13b87390e4e1ef43b4862703d9008e1008023040d0ef60d085d3062e0b1c0af81c100da096c100883b0356092218bc0f501f6210a16bc71d0e3e1ce431587a883f72acc2d082a90cc610e42858458800f2d8400380e301d6039c07682d7077a0c5c1638bc7176e07ea5e3cc0f0e1a21e445d8bc702bd303e4c38bb31169302e45a81db13050c5e07185a1062e016c1558124862f1a7c5e885a10d862f640718c0b181e0a7c361886311c2303c16387fd02be05640e0806d00722d8c10088e518221c743b3873903da0c5c5b84c11838208e447481a1041e079c40181e1049223cc09b8ba50ba614b45da80189817168407182a917f1301e08e8208877b2fcc2d089db05520614603815f0dc60b1c1de825b07f600e40558084980f21cc384887e877b1b8c16385d30382198c32e8b63041208042008277008a1ce439b80950f621f7c20f83bd07821c740f3863c85af03ac07185051816))) (q (q (ReplayFast.packedGroup 6 0x2f3c0b2816314d2047c20f805717d129fe2e986d114fe1562093c2f7114a1ff447088e705f21af436488f10bc21b4c25b84c7024e0b1c0e081d903a615145df8a890a92200c340868d06b6031c5f2412791e2218c3ff88e90ffa2384473865501c603d407d88030342074c5fc828d052e0aac0938bdd02c20594054811f03de08740fe8ba3037d2fe638d86630cba02e45e7816502c629a420f8be98f6a1c7c160843901a92f3e0cf8bdd0eb218ac3de4bcb8caa1b2438b87110a0a1b943b14bc98a5a2d9e2d485548ec7068c4a08815120e204c17a82a90caa1af452c8185031a25a4437819517ee1b5436b87270e72174c2f485e70bae1d8c3de88b1093a128462181db058e30cc07a80fb0a5e0f640d0822503a206fc0f1802283470bd415486bd14b206140ca8bf70daa1b5c2f485e70bae12dc5318b6101da047410382090092068c393876303a12d865ce8c0113a929d645687f5114e2752538c2c70ab2288e07189c28e8b2534489881f13a908365b08007041a220a2fcc4910a2d1586222869a84231abc380420d841a1b8444f420d912220e444f820d0e1a0494442420d910a226c41c889f0fe2084407180eb01ce03b442e8bc902be0b1c440806d03820a8c1788185048a0654106820f1661084644d889f0fe2223410886e50d3e1b0c5e8830f0efe063438a86f10a0a0654294421191421c24092c1991129034e4f4810e800f2d84003897110b2237406981250afa166c2d2858f0b42265449e899d11f214b44d18c51176e268c4d58abb06fe0e244bf84350d4606644c5842d14ea11d2092c007024a23e20d2c05714e1049e04c807502be2d2c16283d107b6288a092cb61000e21644b880d311ba049c0d2818510b203b407380e312ba248c417812513561a7c2fc80e30421049642c80ed01ce038c4ae8923105e158409285f98bf2311c4ca412590b2038c626898b0e8a1464216893d00be0492546c1950e4d1d1626b84f312fe046437a456190b220c44af86a30d4225fc4ce86450ac106960038859030a0692139c4f30a3106965b0800712e2034c093885911ba25744178273034a1b0c18786f10dde135c3a2829504ee0664103898b00be1464216893c8e8b1b0c18786f1031a06540cc8528834b2d84003897110b2237406981271062257c4d5819913161d144ca81a504ce0c2c0c68a6d10fa22fc30681db0f460b1c28c80f501f610b4213886713cf0ddc3ddc5310ab106964b88859132a2574491882f13ce007c0c6887d034a0a3414d8c47117e03d430681db10ce29ac29889c10ab216b41bb41a580ae06340008003032a1cac62787370f7614fc104845b13d211740e48691086e13440d283c116cd279e4b88859032a26544f3828d0536311c45f860d151a2e260c6887c951b26540ed8265006e2574491882f12e203d45358867034214c45f0855907220dda4f3c859032a257441787370e62248c0c6887d151a22fc1788a6d06121abc1f889e717c10fc60e1820f048e09141f8806e951b257441787370ebe265442c89230472076c16380fb01ea219c0d08be103a22a323a2c8dd04e606644c589ab032a20c44af8b890a3213cc4bf89e906b61d14133830b031a29b443e87a3117d2e26208842d127a017c5c447a389ee13c4054807516951d164ae8923105e1cac39387390f46313c6208b6b127a10b428c84d709e625fc21a84750dea041c1c2871f0a3e0afc34942738d3a1a7c35186a104e626722b0c199131609ee27989bf15b21c0a139c9ab0c8a25fc37e84f31879049e4d1812701c60aa4108cbf910b1049e42c88dd134606340c2895d105e0654093869f0d862f441878199179d049e42c819511ba268c154818d10fa06144ae8923105e26ac2b08199024e265410888bf03b60b1c07d80f504f508464ae8923105e1abc108412783320aa413981270e37015c0e68208824f0aa40c2812714d22d8c1a881c517c6116a093c195055206340c28127177e1d1410041278552071438d83bf086e116c5f485410cba30fc09382068e37175438d4273833206540c2872b189e2f2c1398437039a310a627c6890d8a1b1c5cb87ae84e706540c287390e4e06645e58c4104e515864d58195055206144ae8923105e19fc34186a308b625fc29f8199131613cc28c8517082212443308663127a16dc02f8561040d034e5b0800710b223740698c4f11f1314e3128b1d12fd313e2cd89950b1e267429685a1134615f46278c51938222fa627cc4f176e26aa627c70b187b06644c542158412068c10340d396c2001c4b888dd01a6216410a89a30efe26ac385818713151dfe34f8bf0842b21643bf8c3d01c603ac07380ed10fa05640af8215132a23e4623c29b058e076c45f421590fa2574491882f042a23e42fcc2a7052a312a10ac83112be2574491882f0d3a1a14340869f135623e414d82a7052a22fc39b872700ea01ec3e9871f15b2071462385450a8e08541ab85f8987b268c61e895d105e262c38588f91356065414a869f0d8606341878bcf8a521bc23bfc859179e26545fd877e989b066442c477f934621644ae8923105e30f44c5870b11f226ac0c681950d3e1b0c5db830f10fa22fc37886ef03b62fb42948635058e1dfc13b8a4301f603d427480230872219c3e381a10e3d2f3e4d1885912ba248c4178bcf01ce03b4626898b0e16) (ReplayFast.packedGroup 6 0x49c10688cf08fa2364461883d119623143fc82ff05fa2184451828b11aa058462b86870d121b3c35c86bb0a8611640168357152d315e41e847d11b2230c36984bf096e131c469870b042f085c46f428b8c1a076c16380fb18ae305210bc8cb118a1fe40b0821701ce03b422a828a842f058434f88a3119623143fc819518821d9446482170f5e1ef439480c718da061439c83110dde189431b8c6a98db305446385c380f6057a10bc8a311961fe42da852118ce31b42e186ef04e2061410b8c6f8ee21ce2636c6250c6631ae46b8c698b563192633c8cd182a057c0ac807b0102231c09b8b4498cb1acc29a81f10ae511f6461883d119623143fc82a90cba11f4625c1950daa1b6c19b86b90d76131c0c2827913a911f641e88c30552198c46588c50ff211f434486cf0d721aec22b8459005a0f8407387af0f521ca43cc8161042a017c1af447d91860bf445182ff10c21b2432a87170e221b4c5f484b7107a230c154865d0c4a198c2088505119623143fc88cd0ff6312c46a81db058e03d407d8195118e11f446b86270c5e316e0c289d488fb14c40ed86af03e215ec0df8573043a16a43d1838b0a2a11f455c4c4b8552197438d81611896039c22a872914721eba625c16105521c6c32e8663032a1d9420f87b30f7206143de862b0e551d961a88a6908b605945f14127841a049c3b2884a98830d6c0e68a84840707b41014c1d8a620c5c1634765907e0bd442387e910821af45fb86d50dae12fc1f784b7109e1d9442a870b10b61a7c1878bcb066e16dc5ef82a713a91d9641f82f50d7a1b5c2658837096e1b541f78bf71092211c3f488410fd61b2432a85d7055217a42f087110f5e1ef419b883b10a21d94184830d03b61ce416386af015602c4071831704120854103853103a2078c01782d3037e27a410e884d022a02a2099c69f17a21ef46208c5a824f0834093813312da250448388130d7a23ac17a8bf7030a065436a86d70e560fbc60e87af096a127c4b3870b12e61a7c618c30f157d307647582f50d7a1b542db8bcb12e61c2c6184bad8bee0f2c3eb491d8a6229fa099c6bd18b223d447388e10ffa04cc36a86d7099612fc1f784b710c623bc38588fb0d3e0b643d7875508e6039c07684510e520afc34981af05c20b6c0b5812a88e70f2c3eb87a90f7a1ebc34f8c5b0112016c08f80b7042a081c10484730bee08ec0e4872905822eb216cc5d30bbe176c45288f103b60b1c07a80fb18ae200a099c7fd11c2239c47a86bd0d920bdc17c88a510c60b64368874b11e2176c2f6813311de1c2c47d869f1896038c07380ed17aa056439481210f5e10dc22b84a906a2135c27288e5183a2472625c45908ba10dc21c835b0f5e316c394805b044b02dc10a41338ba61ffc47487fd11c2239c47a85050e261b9462f80e302be056403a807b0102048409980a904ce065c112431b886e115a112cc5f01da039c0c3831a826704cc0978b591006190411285370ba10c6e39c8c4b012a1c7434287790f1e071418d814905c5317e5de8a93032e2a043de87b30f8a1084286818709d91d2e0ed82c701c603d407d8a7f0a62200a16cc2f7114a0be43fe88e111ce23d435e86d3097e12dc26388ef0e1623ec34f8c1901a71dfc16c87af0f7a1ea43a5876518b6022402d811f016e0854103820908e60744000853f01a511ce38d871f058210e4349851f08e5316e3d7875d0efe067a60cc8e701c6039c07684551522306216cc69f18b6218c3fe88e111ce23d462f805b016e02e410a82070412070416c88f10c1a0b1c07a80fb100614c45388555089e16b41cf88e485b3148438d8543089e1a4c16082d90e3a170c3b3863303d9317e3bf869f17ba316e18a86350ddd316635e82f517ee1b5436b84cb097e0fbc25b8c59030a316c0ca8b6108a2317462f870b18c21a7c18786f10232318c025880108f2274a631c9d516520cf423c4c619066249c4ea4c5f904e246c4ea4c5d9036243c4ea4c5b880e25244aa8bcb0e16258262cc5d30d7a177c2db85db1796315462c8c5b134a230443f81db058e03d407d8c570fb9316e38588791176076c16380f501f6311c00e4c5990e622d46058987058e314407d8c578a6215642aa86710b5a29ac1bb4bfd832a2e7434286830d461a8416d845b061a1cdc5fe87410f62017c211839c98ab26444c1870b132d2f2e34f830f0ddd049e1068bcb024e23aa627c05f07351eae3d584ce824f1af4364812714b21b5436b85d30bd2132c32a8c4f11e1314643980f501f62222627c8a50e22218c0ed82c701ea03ec4018c478a6229c42198c438d5e1a6a620c05b0556085410380b90cc218b42394c33823a085260cc8e10ffa23c40b0828b8516150a0fec6bd17d2239c47885e10da612dc0fe4bf98a0a1c5a5f4c4c70bce1b4a5f2c2ab0172198a5e7c401080a14325dfc33f0676115a340c53f06bd07f60b08b9d18022a2414b82ab17ba05940b18a69023e015c0fe8545177e152434786810d1a03545f24ba38f62107a145c521136d05862918c18824f0be417b86550d7a1b2447388e10ffa23a43ff88a50e2e1c444318505024e076c16380e301ea03ec40181a10a6229fc36984b7098e2a24146829705562f740b0816902ca29a44728c2311da13cc2488515082210bc32d8ad9015218940f7821d05152a26331865d0172)) (q (ReplayFast.packedGroup 6 0x2fdc39e87c10332063426742139026250404a87730e4e0fbc17a89070d7a176c2f789d5096a128425289670426089416dc2bf1209089610c82df05c20b0438f83330e35084e40a89430d3e1a8c350897312ca2a244b5416b85520bd40cc8b770ec502363de8759011a05ac2dd419f84ee09bc100408d811a067a107c6bd05f21cb20fec16305b905260b2811e826709bc3d340d38a42150a067c297173d001610686bd024e034c09980050dae0bd417b82f911ea218c452874b11e2176c2f680cf093a10dc22b845906a2038c472815f02b202040908b590952135c61088ef09b6136447d88ed0d5a190437e40cf8ffa239c5df87a9019e052402d81fd01ce03b4112871e83fb016c22e8541016e08220a4cbbf11ce1ebc3bd87a9114a1ff44ea82b10e3607f407180e702be056438f807b0242068415f8bd5038a148c0a481b105c6200c34e81e3061231120fec8f511ce2efc3bf88fb18be17e447740cf977e033c07380ed0e3e0afc0e285230425033e5df845908ba3104348868d08721504109871e800b083406981330ba61af436884cb097e12dc26380050bde177c0fe88e711c21ff43d7816b0b76016c14e8215041208ec0e487290582039c17080cf023d05ae3d4874d01ce03b438f82bf041e0b840b582da8e9b1ebc0b2816702c6047c16f82dd00ae083c16087288b771ebc3ae819e83fb06545fb818505362edc536874506122fec5b0895510d607f42398159058e07040ef82010f96078c06e82d30d5e2582239c0f501f61f2a0fec4030802075c29885590aaa0d2c2d683971255001610684c7096e12fc26580d30da204cc35e812703fa001447388e10ffa23d443188ef114a23ec34f85bb175a1ea45e684728b77174c2db85db0dda23c426b81db1522146407a80fb085a109c4f3880284af16dc5e540058d7a14fc09986d1032a2fdc0c2825717fa001229fc40717962582002c18517ee065426384b7097e132c35e844f16c2318407184510d3e0c3c0ac8121023200144008c6283fb083426384b7097e132c0698133024e07f447388e10ffa23d443188ef114a17e407180e701da115454882c711e207042ed854704e71ea4291871e83fb1b44099819517ee06140fe8257898e12dc25f84cb0da21af445687f5114e29d4393873d0b7216ec2ed87530a7e039c076871f02562f920fec6d1032a2fdc0c28b0b098e12dc26581330d7a2ff40fe80e308aa2a443a282730802100c4aa886b072e0b1c0af892b0382095c21689ef15d22542139ca910e8a09cc227c7ed10ca2752139c159024200141a081230a8d00164ea87af008a01240028775040e08645e941fd8ba62d844aa886b04e61d142fb81db0fa60b1c3a6876f01ea03ec3e581a10a6208640fe42738ba63104139844f150a07043b24273901e10141ff84070806116c139853d0d0a159c23a8951128a2a26322827a84e7116c29e83510d2624ac351842d04e625123b2c80f07fe30045ce82c701ea03ec3e581a10eca24ac2168519151213c43d182b318212ff626384b7097e132c36886bd078a0f1c2dc85bb0bb614fc07180e701da2a4443a881f02b21c9c38f812117cb0afc170453f973a2ff4393873d0ea6068c22d8693057e0b0438f812b0a7e2f4e19982de9617131c25b84bf09961b442e986bd1036252439e8c5d0ea616ec2ed898318160b1c628853103fb29c40d1c69108722c2a099c6bd034617842f488f1114a04cc36b82f90e96218a099c1a30bd222942f088f103b6238447385e70bae174c26584bf096e218c16380f501f604cc4018c4711f5034e10686bd024e1b5436982f505ee0be425f84b7098e239c47087fd114a218c4778c1903fa23d42fc88fb0d3e034a2fcc7ff11d217e43008a89082210b4472805f073e0d2c1a888f103b614bc2ac4a898a322b9c15987a28bf317e428c8517082210b4213849711ca2d64356805f14d20e74222810506fe122a2fcc4f109ee2d6423ec081169507f635e86d505ea1b4c26382f7114a12dc60c84bf11de0be443187fd11c2239c0fe81db17ca0b1c07a80fb10060684544829717ba1dfc0b2816911f629a461188e511da0a2e27985f8824f11f409388c3107a233c1068bd318ea235463b8c57118620f446784cb07de2184639828b0bbe228a63bc5d3118620f436488d90e2217a4451818d03b621841638c47182931d62f085db0bda23646398c579596315c46f4c73832a232c46287f9097e12dc469870b11be31c662d8c6b852a0c4419b4bd388fa049c461883d119e083436482ff05fa1b3436888611146247446a85e10bb617b446c8a9701c6057c03a807b00ce038c0af807b01020df40ac812100ea233c07680e711aa174c46188cb118a1fe446687fb001206840e2852318ce31b42298547025e26c41a88b0d158e099c3218c5711be1c4c34f842d17a619dc0d685ab0402235c153832f0ad61bc41bf8c6b09ca0ecc24888d098d71ea43d089d509ce0e0a62bc70b1835002646588c50ff223343fd872900121ebc161849d086e2d1422b84a90a7a135c349869d0d3e237c3208ad90e092a5e45188cb118a1fe40ca8459188210dc21c87af0e52068460a8c6d02be05640978075158e099c0c28b60923b230c17e88a305fe21840ed82c701c6247460a447d824e233c106847d11b22a5c51e86db11be12fc38588d2952f) (q (ReplayFast.packedGroup 6 0x24467883d11aa235c46c852d1192232c46287f91382228c0fe84bf096e131c469822111be230c35b82fd0daa177c10b4221885a23343858645184219cc278860b0bfa2d120fec52d1382228c0fe88df15960bf446141fd8a5a23343558abb07122344572834b0aa6155c30585fd03be075c5a28345024f112434d408d89962b2a004c0050b42163c2d2859b0afa00244258969125e25ac4b6852d138202344b388b111d630d4385827d1842182c2fe84f111fd02360cc88ea801300142d0858f0b4a166c2be820d024e0024428884510a6215441f852d138220ec04681fd0c8a2aec1bf8a010712213421a847514da135c1848702811b20fc35e808d03fb2edc42d408d8e160fac4274009841a00142cd85a50b1e168409386bd0012023436b857d0b3616942c785a103fa049c25f84b7098e08842e986bd0b4a15f4112825711ca23ec477842d18421a7c4e4867284af1af40ca8bf7030a14fc12b8bb70bbe318212bca7504ae2302112c5d30b1e16942cd857d044a11f40ca8bf7030a17e413e88b912a2208c48b85df13a909f6355827c8bf322d42ef82d888fb16944728adb11dd09f629686450ae619cc33a843104fa0ada16cc94918b907f609386bd11ea22ec4c889390dae26645db89a50d5614b441484cb10f226d42e98bc90aa6077c0eb834301ea056406f869a811b0834002859b0b4a163c2d081270d7a1b5c10680050b3616842d2858f024e00240fe822107e211f42e986bd0afa132c25b84c718b2239c47087ff11ca23cc43188a505b202342968bc90156154c56681df03ae0214588834288fb316447843f18d7a0fae25f86d68443166c2d2858f0b42049c4da41fd98b223d2004c59b0b4a163c2d081270d7a15f411c820f0dae1b5425f84b7098e174c00481fd04420fac4a68913044a2eb412b899687d7076c54889c115f214b4298803d04f721dc07a87e6844b15f449a898f166610b43228672844331640fec8f111e607ee29689c08013264449c80091331049e17a82f711e2239447988f5114a1834004c1db1791001610681270d761ae434480051186002441e88cf119623143fc81fb0d962b5c22c83eb005a039c3d7872903fa228c14d8c3283fb00143fc88cf041a20f4093868903f61b2c22c800915ae00b446588c50d761ae41f587af01ce1ca40d080e301d621840ac815f1186065403a8c6d025e2b1c1338c5a83f7001410681270d6e237c35d86b9107a002446788c3032a232c46287f90db6132c25f84c711a62924398816311b207ec451829b066e06940c2806f13aa09c412541638552312c32e4127800a233c106883d00121b5c26384b70daa230c0ca88cb118a1fe409388a30536177c2f78337034a29243d781850f2a27545fd8275040e080402f81c30d021ca421c845a824f001410688cf107a002436b84bf11a6132c43084c7096e1b544618195119623143fc8127047207f4524875f042e237c0fd88d90552296419b88d5030a2a444ea8c1504ea06840118162842f065463841fd8bae176c46c81fd11a9084e2908b8c834701d40af4009800a20f446788cb118a1fe410688c305fa228c00486890d9e1ae435d86cd08b2115c07180e701da2a4446a816b82c226e2004c00502d6236410688c305fa228c17f8861107a233c46687fb024e068c46981fd11aa084c2ed85ed0ba61b4454b80e301ce03b40af8159010201d4090800918ce31b40978ac7161a0884321825f0cf2070421684531361084e002820d024e20f44678861114607f446a88c30da612dc26381fb042d07f654881fd182907ee0028861024e23343fd86af03f63054633815f0c8201d456c86fe83fb074c00788cf0c1a14c44e0855914e216b41bb843507a2109c04088d10a3213d45a541fb919a1fec35781fb137e2b6438041fb8d5e005c46687fb09e613dc3d18117065207bc16941a383f6230a004c1a1001105ae002820d11860bf445182ff10c220f446788cb118a1fe4154816b0cc6068c34486cf0d721aec22c845701c6039c07683e115221ebc46a81610e51068e002883d119e230c15486630822197446588c50ff2049c1068be90da612fc25b88d30a32146c26b81a30f7a1ecc0fe869f0de20c443168195178d07f6469883d11be13cc24b8391032a107a0d1c8cd0b6a18a446f84f709e211f45a2416b8bc2247446a416383a20802002c20d024e0014425883f05ea1af436b84c7096e12fc10788370daa05ac42a81a317ee211c42087af0eea084c18681fd14da0afc10c816305bd084e42388410f7a1f144278bf70fd2275405582a7066e02c4184830f040e216c27581e310921fac35782d3020a308c426827b022a27fa0fec30d03f9068e2e9883f05ea212c35e85db0bbe214441d81db152230742aa855901f629c42d6869106ee020453b416b8ba620dc41f82f517ee211c3f488410d7a0aa452c85d70bd20cdc42887af10760c340ed87550eea1cac60e80b114e2085410c81a2800b0014093820d11d605ac47582f512da06144098941032a2fdc39b87310d7a1b5436b83ef0e72241c10982250bbe0a6c4ea818d094212940d283f105821d2c170811d0bf10fc61f8871c8e970b0406a82e1023617e611d82088b7703ec07a87f6844b23ac0c28813128206545fb80950fae0fbc2fb83c904490b8e0718a90844b204c4a08195030a) (ReplayFast.packedGroup 6 0x7c40e981be99cf171434d857b0712112a672c89112d2166c4b74ce399ca28546718cd3134d339650a8ce519c6334c65689a299c7088c66a8ce299cb088c484822319aa33940e9825c99cb0a340e98ce4974729245d14ce5942a088c66a8cd904c6174c66989951356164c32e862d133a14d40f881be99c7074c1314ce1804a0e5438c4cdf84c209742e98cdd8382151266dc993134217844d34cd983aa333c1314a7383aa18645394cd7912a0aa44c34ccf8c0a333a66ac01500ea28ba669c61b0c0e006a668c1d31389333e30c801a8aff15fc667898f0b162642667c5850b2e26622bfc897113615fc44c4ccd8bc21522665c9a913121c2c4d0441980ba106250ac139142931060768c4096b7039c5ad4cc98d82136c37686570a19331e08380d48f4b1e94124477b8ef6159a662c46d156e16b464d4cc383b62712660c351188d32fe09c815a997b075c1634cbb8de209e43764cb9812a1f7a65bc5fd0aa932d609c82ea8e9301c40af410f8e7a1d240874cb38c1617f461d4aed95da067237cc4930df132c60e981d910cd2cd62ce8b34995f1f5c1694cad8c26180461d4cab844e180431f85d0993f04e42584c9b8d32154a61fc049187d290e6008a428ef70cf43bd4b31867e2cc2486c01312191d7e29b875e9933014402985749617102c2078574857b12fc56542b98572026c15e478d97b21e32156c2ad16152f866008be0987f298c61f4529880a14a2112ca630449290e2028a4285af101c16b4b7b8b462dea61cc33b19352f8e3418c388d4f1a9c64c4adb880e2b6a390c0470e412bd62028af4964f1e4c5934b65880a2d924dcc6a913711dee202877a8e330cec38c4a01801e28023b1c33f0ec52cc60238be2889f21ac2274aa38fe22cc254bc57f152d160e35d841c8a4f0afc29343b98b062a8a01ac03507712a3e2968a8e97cf1b045f34bb58a5a2ed2566c60b15991d06025874096bf30945af4c338d6a327a610c5ab1841309e3048c328b7703fc2dd4c258c0e309260fc603184d1e163c28c1e969322bc5a44b45919a2d125a0c95b16810e3e029838e871b014c1c64c7992c6004463c4ca9837207d2653c58b05520802652c22705d931e64b1801b00321f72241c96f087e25f223fc48308fe0eca486c13f002e00341ed890d18f20bb2651c0b9016e197a4dcc9b908f1328634a85548ef7137c26d877a85271794149865c8717014c1c54b6d8b062db264fc4470226122a64ec13502b92a7e2c1851f153d326e1a78355136d326626f8a110d1211d264bc6b70dd9320643a80fb1901325619186fe9927112c34d417b8dfe1bf40bd84fc99230be44314c8f8bd228f20b9c0dd02e5323635283110c6e1bba645c6b716e1322607d8802990f178451e4c85958a1c12641c0e3069627a2640c7e301ea21d263fc2fd13f10df633b83b507ee0df263ec8eb054622c263dc46908ce03e41a14c79850208c263bc51f0afe151263ac6a515391b16207840d0df900d61e68409081600d41d8412b8e7a1d4c4ea812b0d8a0b720b9c173022d0e9e2b983a70af531ce278870098e314cc31f857a806b00d41be4b4389962a4a436c86d168531b621f848d0edd319e35981f498c7256c3018615168131864ad860f0bfe2d0262fc4bf154e315c3448a7f07d530e62198689187212c2142c281050a06fa62ec6ad0ac131661eb87ef068a013c35689ba93bf124c4ef4c57954a1b4a625c6b90bb61b52623c45b0d1a150a622c4170a1909ce2908272973f12ec5cf47198e321e541ae417982f213f261ac7690e4d27f635589fc9867169c50241fb8b4e07ea610c63f0a662c7260ec63f0a6615ca059c0b3016a198a60cc02506c12b262d38ac8982b124c0024c118d72177c36a44ed8e4a1f2427649f3897e27cc5534bfd8f8a13aa5fdc5db038a26da5f2c0ff08d12f562f0865c97a7047c5e6c0e701da1c725e5c4b713a92f1e25a8b9f8d761b5a5cdc6d70daa0fbc25a87a896ef081c0ca833704ea061452d4b2b8c5a1bb2590c31106262752588c34b08d92bf62eb8afc96170a6459589d515fb1ae436a4adb8c6218a44ea410b80ba106c55d40c98192042a55dc58907020e72556c57f0d4a18b454d4a9d8afe2c8254bc6a70c5a2a72544c6870da529de17e833694e31acc0f882d2940314c42ab85550c2a0dda482c9050aa51cc639b873100dd272635f89c893ff10d423a49d7887e119a4e4c6c113a926e63468566936314cc34d491d8d821bb2482c03f06ed232e1c08566918b105c2d186609053179432e4823887e1a6a40ac2a916c5200602f839e8ff711b42a886e28faf0a1414386fe8fa710941fe477f84fe1dfa3d1c9251612219a3bfc1b904611dee1c187758f421ea23b7c4670ecb11a401e8378842717741094763887610f44db475f845a06fa390c109020e1c823acc3690eb2155a3aec70b06461abc57e47598d3211aa3aac6d30d721aec3d7474d8d0e150a3a5c59107021aa41cd839d069610442a986730a3a18942b346cf8d4e137c37646cb8bc22aaa348c6a708ea2e6c37646438bde2e322fcc1db15f114fe2a1868d08ad11f629889c0883b12dc36b43ad83be1f5213dc87701f609ea13ec113088e27ea12bc0f5058d0896331865d083a10544eb4221897e2ab20fec519075a145a004c2f50da9001610680050afa166c2d2858f0b42))))) (q (q (q (ReplayFast.packedGroup 6 0x33a20fcc0a703ea0b2458440cd8d6a102c206840f161615c41678cf080ab23a41ea83d3079a0bd45a282ff10da01ac447870b12c61adc1468811081e10d467d892d19fa253c02a895316163194164824f19f1015620584090b1e1c6c28f869303f2080410381c500aa1c8c1da80cd138507e60f38723019a03445ad811f0da207e4523472392022034391873e99fb17e423e8a9106da03d41a14cfb80be169410381e31616254c1c0839b06960d442fc894e849f093c1744cef8812103428a4ce991520bb2656c1e9040d07f60fe895f150f1f3c004895712971c3436f47cf91d21b1667d894a842f102c206848d19dd07f64ab895b03fa252c474800910220f4c052809d07aa102420683cd042e0bf417a82ff115e2d1443686c5058a03d407d88a9195a097a362c54f058d188e16482e5037e098c03d87ce877304d41dc89248a9f07640e987cf026a1b1417643b98596038210bc957129601ac10b888e80d71a7c035870b12c5085e311894b12ae240440683ff07a60f541e686d50dae0fbc54389630772250c26584b710da153c4578c11042d153e4ab894b0c461b5c6748a8712c60fbc0048901101a0ffc2a78d01042d153e63586230dae0fbc480880d08160ffc1e983d5081a0f344a38b2918660c3c5a2854f129e176c10bc2171091153e40880a5013a076c163825f01f622a21dcc57d18d6188c36a86d707de252c480880d07fe0f4c1ea83cd19fa0a6c15388af19fe0c4c39587cd077221b45cf89d50b6e340427486ec87730f3407f89c519a20ee42a74d018afa16e42db85db129e16b42d3892d1196254a67fc6d707de240440683ff0de21bbc59485b715e933f61e983d5081210341e6851509262124496805f031a08244368cf583822712674c409081a32b63388518950f00244ab8409081a103c38586790e060a3418483369233066c395454f88da11a42a7803f07560de2362c25102a919be25f837d86a22b5a0feccfb11d100d60e981d90f9d00264ab83d30ba6223c004866b006a183460f88af12be23a414d82fd123100d6004888f129e23a401a88af03960df201ac95b111e23a44a78957001219ac2e983d3184a32b433781c1038a07343628953006a07f44b146c58afa19bc0e08901101a0ffc2d5892d0d8a258c35b8a3d0da633cc4a18351098e12dc0698c470f521c7c07388488d8b1aac362406b8d3e01ac4b1466f8afa0f4c1ea83cd148e254c2d5854914be24b41a582ff04b221b44a180ff19e611b40e983b983b2110c3e7437d92b6253c2be85d30816103c14d8a4712a608045c681e30a3a33a212cc3510a9100264ad888f19fe253c2e9895707a610342078a87184a32b40048963006a254c58586ab05921c1201ac8e9148e07043118409081a33d44a5870b0a3100264ab83d3111e256c67f8a87184a32b4474894f0b36174c480840b07fe0f5420483cd0d6e1b5417f886d02c21b4c004851f148e32342a181c1039a0d2c67a89c51296250c1dc8455125a00d424883b5128e0154424811f032a1c82004c5d312ae0f4c447895b19fe2a1c6128cad0d6e23a436a83d5079a0bd45a28409081e254c004867b04b2319467e400992a6174c4ab83d3111e256c67f8a87184a32b435b894f0b3623a436a83d5079a0bfc43680090cde0cd458581e3081610242078207040201540e0825d138a01ec1be892d00be2122543c8e9129e166c2e988af03960a6c5238953150e2c2a67fc5d312ae0f4c3068c1f115e257c47482fd0c461b5267dc1991091188e1e983d5081a0f3420786bd0d6e188c5a24cef8d6a271a150c2a113a92466206840f066e28f4184870312c501ae35786c480130f4c05383d5001230945af8b5d04621dfc0de888f0396174c6778953148e256a004c5d312be002403588af11d20bf4206840f0daa1adc311cb2312c501ae03589570c46095412980090446246430685d3129e223c2c2894311d2147c4af840b07a602741ea8409081a0f3420783b90a8624b41a583b519f62c8c4b18a3d05fe057c4364cfb8062019a311c95f12ae1834129800900d6174c335862292330b1c07c81010f9d188e206840f1646258c47481fd8d6e157420685af19ea07f44a5406b87aa0f344ab895319f6188c12980090446257c2e98cfd0afa16ac33588e9081e103459189630d6e174c51e892d04a6088c4a7840b013a10241e68cf519e6252c4a183750a260d4424b8c4700d630cc07189190f9d33f6207840d1646258c1e983d5079a2c2c51e82c7059223a417582ff01b233dc4364cfb87aa18342d3877f161533e60ad815f026a33de07d87ce99eb2c4c36a894319e70f4c1ea83cd05fe27144364cf18d32122a004c95f11d2233435e85d3001133be205840f19d31acc2bd4ce3802a02a466ac13102b129f625f86da933f33a4173499991362c544d042e7802a088c66a8cef05ce267c4cc83091611285645088991396226a4cfcb0d0c2609824ccccd504460b9c4848cef19c61b246688a1519b2074c13185d307ea1c4453e899112da26644d286a50d6e2c4c4cf898694fb33c44cb8973135229f40af899f01c6263425f8c5699e31adc5b8898f12d6266c53e8b13133e2612677ca1500362c24111853703a60b240df499f8a32146c26b8503157e12444b9899f077224fa676c11b040d33ae2cb81cd06b63332674c2230a6a) (ReplayFast.packedGroup 6 0x382669c53519a50ed6019803f0769284e07f8a1299e703e40808306975f2ebc4d44cf1807a155a677c07702bd3376008801b19b933ae01e8558849f01241274cd98e0e3362674c37303ba1562671c60b0bfa2d0227cc4f90575337600c88428ceb004400c801b0fc5030e33980c30ce933665648609184e0e2c1d0894699a707c42bb4ccf92420dba655c4fd0e09231615488c4826716dc0994c358c9614cc2bd4c2b98561a843518978985725f4354899a982b11a41d1846c968b1c1c3704b0d961a26442cc893896370fa41cb4b1986460b4a586c59f0b2624d2585c36f0aad2b66223869a957b004400c801b0fdd2a1e00c801100362222517c5a50b3624d24fec4210a190dbe1b9836f13a70f744cfc01900360d0a4b1c369184e0b3c4bd495f8a621a6a4adc36f0c32156a4abc42d128d250e4a1896a92a71c2438589a2929f2b9c5a049478c8a16ac339494392ca25b41c48ac8925b006c3e8492986d603f4237490191ea17fc61548e98b4a168449c48cd8e0e30ba244c04f00a61222457c40f0e021bfc27d888f8c9202a2424c3090e0120460b982ea901b1aa44b247cf8c8a15ca3e1c9fd0c8a0b242ba42cf887e0b3a004c00919c51d56004899e85cf0024173473f8012334a391c009199d18760048cd8802300240084019801200622a7c0091251006e004801a881f002456c440d80122c32205c009145d02a600480a8881312d43de43ff8a5a183451343d5946e121a1e9c467007a11a21e6c53319550b3e24789ac8577111464f421786d211ba0fcc74f0251057622383b880c7009403140a7807e0de2004c009111d02961c08474813b179c36d403581f601ec0ae4009859e02940fc86c9001219541e980a7013a0f541e688e9057600d400488e905520294206840f066e0c2417588cd061e2c6c4b1403585fe0bd417e886d168a22bc1768035042d0b3e0fc80090816103430e83ff01c6035c07c80db059e250c2e985e10bd22a4c4a788af08ba251c0ed834b16310ffe20481f907a60f541e683ff0a9e21b21ffc61d081207e44ad8009018e1684391894f0bc20ffc36989430d0e33744e2472383f22a4445782fd11d10ffe004895b03f21684480880d07fe17840b08ceb0da61ca4343875506ae150a30ec40903f202941e983d5079a1b44167861d02b221b237ac1c10d8b0d2c2a4461d83f2153e17f88e8859f0f4c1ea83cd01f203d44248943059e21b2204c8e903f2002420485e9115e17844a785d3002e1954053809d07aa0aec2a7823703b6097a2a7c00905520cdc18480a505d510260fc8009014a0f4c1ea83cd0daa1af45a282eb061223a41f3c2a9066d0f262f384cd0db5058e13a8200814b0f4c0528163119a050c06c83e70792253a1f3c1f90d7a002420486d50bd20f9a204c2f707cf2a4445743c982c607e446686bd0012296417a88e883fb17a436a4163909207f40b142cf83f203ac2658c5682c70ba41e980a707aa0f34474818d10da24940b181b5006a08c20b1c8e900120aa404e8655014e0aec105895b03f21b242d08901101a0ffc1e980a50282051410b88af0bd20bf4608824b0cc61b6c36a819902c60f9c35d87aa842f002432a8811014a02741ea83cd115201ec07d8265152218720fec84900121954053809d06120b9447482bb00120aa40fc83d307aa0f3453b88af031a21b409a8035058e054c12e41f991d2257c0fe895b0012168442483d507a60f3418481f912c60c3c5a282e9055206344368009014e0f5437185d30cba18b44a986b3042e08c412a8cf8842f102c20781bd037215ea0fec95f0d8a14144ad80090552168448083ff0812103420781fd1646258c34f8849030a065428a83c91286085c4a38491125a017c1038215059e1bbc32e86610de61afc36083e513a50b3e004880d07fe0b3a1e4c95b0012168440683ff09261b8c49685d300be19741038215059f18b4318824f986a07b210bc471081a1024004895b12be07f436285150b42103c59189630552102c2268497042e253c37185d30cba18b44a986b30a5a2af210bc95f03fa21240c68195030a103c2068b2312c62acc4ad80090b42310434f86c50a0a0aa4480880d07fe19740b086310e421ce437a8bcd0a5107f646686c512b6002415483d307aa102420683cd066e0bcc4368515182a24b4424800719ea20520fcc40d081e2c6a066c1d703be110c1a3400980121f3a035c4c500ab0c04565400990922a1c4af840f081200244ab81fd0ce619dc146895b120220341ff806b0e1623a44b186b700aa22bc17e8cef159606340ca818514ee28f460883110be6275439584b70f861f8406640558012255c204840f03fa223c543895f0ce61c2c4b186b711d2256c035850510922404408880d07fe0f4c1ea83cd00aa33bc5658c6b147a06541f7818d17be21b439587390f9a1f0c3f080cd089a12dc3de85b70bb61bb44a784e908e233f424b40cd8a0a250c267821709260f24250849f128e24b43768475070218e202ac1fd11d22124543895f12b60f4c1ea83cd05ea0bfc5a2886d00aa250c67980ff0a9d01561e683d307aa103c204800912ae19cc47482ff10da0bd45a286770816103402a8947186603340fc824f05960b3a311cbcd0e710b3e01a82c7161233da127c40d081630cc01a86b51022029404e848b05a60b1c34c862301f6)) (q (ReplayFast.packedGroup 6 0x243c40d894901ce114c26384b71aa5114e372802b089a03244c5884f1666260c22980e70d6e0c3c40d89490dae2bec22b832f0a7a0804104869300b606b43be8b949acb1e643404d619ac221f2373c139178500ae37286e70056066442c88391a3e2bc442881cb107500ee01d8376805706640154b3b93fa0b1a015c4bf0d921b9c4208847167620ec5658afb011a088441b883d0eaa359418b8a9110a215042ed85ed005611726c0c8bd1ade21ea373c6e5089a1b9a095c7f115460afc095410f808e043a329c1db0c1a270433b825f043e194a6bec7551522270407d80f5069107760ee8d269af7111c08984869adf1d545aa4d6181f6219a5a7c755062d2cee59d88588dcf03243738199169d352602f85a5041134e62ed86d29a5717b4369497985a61acc35a8978969f216419882bc8dcf03240cc884710821fa442c885710721adc25f84c504420af45898837107a0bf441d8d650dde066c0c487551af616dc18b8a9110a2166c6b085ed033e1ee2064c0c9031a1b9c0648d2b112a2d3c14d8bb70612234c174820b06622acc1234b4f9312206c48789490d92225414d8195030a2a9469c811d14861bbc5a78b789a7322544c48209169f347c5994aa58de21bcc34486bf0d822d3c08e87518ea22a925a7c1ff041209dc2d0858f169d34ae3738af111692f86364800696f308240cf811d0a512a0607a80fb003927f642e88810eaa03d407d87d88f17173c3bf402180421cc21ccc399073e16341c346e783320322353c6c30d7e1b04182878b0f5d19b62ce8a80876b0a6c59a434d889605cc4d88a7119ee08c2064c839109e27f442a80c9069a0c24187883d05d20bac1da80e308b210cc21a884d0d6a1a6c0de831709350d3606480e3109e215c4fe88550fd22104423834d098220dc18b8d1f10a22dac42286e710a61a9c2d5884d0d620e24669434d81c62ef442a87e91082211c0cd845d08b21a2434686ef069a21442cd86e706ae15140cf83598b6e1e9a1a6c0e308b21a24378845d069606243f48841108e14ec61388531a5632341a6835917c2064c0d083d5862e20da064c84f13fa21545bc8309061e20f417580c9076b130437188370bfe183c6b740c990ae213c184830f107a0b1c17481b51a722144175812117ce1b8418887e907aa03244268d490b560e246be83b50cda1b8a6a4c6b50b360ba40da87e91082211c4298d13148e044c42181d91076084c6a44d3983be210c492849b832620da1eac857109e1fa424d88451ac2214406481df109a210c35a83d496f3213c42b87e91082211c1638d1f10a2166c5bc84c1106e34e442286e710a61a9c2d5884d071235f46bfc03902bd34e61a88d390a8e1a1c3784b7990ae347c428859b109e0b1c3f48841108e2a0442286e710a61a9c2d5884d18420e245bc8d7d8d62334c67a884296f307641da883b084a064c5db8cdd106e341c41e46e78dce2de24fec6550e2a1b823dcc72b16ca1ee44fe4d7b8bce2b6a6bcc2750ad135de30d8b589aeb185437142a198220a826b9c3ef0b6e0b6625b82d89ae3023443949b38f320d72157c9b3055d35be09c8cdc9adb14bc2aa4d6b8c361b8a521c6890d7e290a6b4caeb1acf057c03d88429a7b0fa469e4d658d82136c19886f0819b0da452980cd08d5343e38a860f1a1d358e3b289d696770bf415e45958b2a179420b8b3a9537160454d4d618b322a026afc407080a1bca687c5ff150d340668782c682eb0ba40ba82ec898b13146804d5d917e0bd44514d5b95b62724377417582ea05026acc5ff11fd355e09a8ca50031355622281409aa711541398546940f074c503477b81320212373c51f0b0227bc1a883570dce066c69546e78d7e1b9c3bd4d5185ea0bf446d88bd058e1d540ec88069a9f075c0ef88069a9b07641634d4b83ae077c3f34d498be224643d74b798de21bcc34486bf0c6e06245bc42fb85360bec19b4919831224626a3c03b06f1351635b8be915b52de60cd872b13922de428683e108ad350e56e899b0b2224ea6a0c29b14ed34fe1ab8ae51a7b0fbc2a44d07827205623bac0b915d903c634d82c70a3a07042a3402b88ae1ea401584390e8603c2353c4710d4e341c5088403070a1afc36087750f3e12f43de4d3b916e0d444554d398a0e2a02688cd11058d34de2198474811b0bfc0464d3582da11da699c4af089534266358d089a63147c2c286429a5f0da42d683b09a5b0e041cd48e3868e238a695c6ef191a18cc5b24bc58d862f12694c1df03ae2222693c60d1a4b10341324ca984fe32a2691c337054e2bb2690c4df08e9347e37186e10c121c5268ec0b115d9346e68a8d129a330e044344d17808e012c23d4aeb802604d457580a881932f3c18984df1526308c064819b0e8e2e5268ac2d303720ba2689c2d305d209fc0fa4d1183ae077c4014d0f83b22222686c2ff173e30443d7818103221caa685c4df184531be34982dd05c214841858c6f043134260c081910e4d341e26f89fe96df100c5b74d0580161fba353c33d0d4e242a681c04700962b4c40b477589be28443538ae50a1a1afc360838507c21dd2680c2ff159533fe0e2871e95e31b8437186110e292a061a88af1150133f6613860906ee00fc5474cfb99761e9c3764cf98882327a67bc6b303e60c7c1694cf5888e044c0708a3718650f56223811307aa) (ReplayFast.packedGroup 6 0x1d0419b818d139a18c432e86ef0cc21bcc1f28a430d4e04741218208939b227c417892312ba269c3a089cd132a0aa40ca8185031a0cdc015850505b22a343c18769153a22fc18281db0d860b1c37880e30a512a762d08c491b220474331852904862a924e6c5a1055206540c2818d066e00ac282832f0dde1bc4318852916f20b640e28bcc8e830c3c46e831306220c244d385a1055226744ae882f005614140c68195172a1da432b88bf0e8226542968c4900be364408d893d16de19842d48ad318a51d062f285788caf21f43aa8aff1ac229e4691457982c2198c0f68d91040d0d6605a8858865f0cbc2f185e50d4d0cbe3438b8d0cc6150c1f086a6816b044435b80b51136246c42a808d10f2329c0ca8acb18d628f426384b7065e0d64377432f92362554413830f164223642ef82e3950222ea097c12f0de102d635b832f016a1fc4443808d191e2fa444082e303b62cec163888301c60c3c3788bed1b490b8e35b8be9191e023444688870fe2225c2bc8a5915f60bd425b888305c61bbc31486310ba90b8e42e8309196a35f205ac32f0d6e0444372871100560aa405a86570b422f6417186ef0de20cdc26b8b750da22efc1738631032a061415482d91a8a2fb408e821517990b8e198831306221adc5f48c8f15962bf40ca84b716c20b8c53a4657831a0aa432b8d41066e0bd45bf4657831a0c3c6478b7e816b1adc3728711153a2f6405a86b717d20aa42d08bd900561bbc3788337030a0654314863109ae2dd42f086d10cae207c4898745151a2bd421b8bed0f321d0422b811d073a1a0205ac6b717d2323c0c6830f139a168415480b4953b1adc48f882b1326336c6ca818d10f60c241878c8711b60bf46c08cb5117a2bfc5a08081193a3542197c8390d6e0aa454e8d73191e347419b82f5065d363e13d88d69a3b323c35b8d73061e0cba62dc0451a392f2e17f8b7e953b044442b8a9d05ea1adc5f48c8f1ae60aa458a8bd90dca1c440158bcb0de2135c5ba85e113992dd65ba866297970aa442880b597760c4415485e115f6364c0b08663096e1ebc3b681ed040e011405a8d8e953b1adc36a85e110a10446015850502222a745e5889f105e248c4ae89a30b160aa431686610cba0f9431186870d7e1b042b487bd03d20b62311c62d0b160aa432e866107ca2dc45e08c8d06262a5410a8195031a188c2944bcb8a761adc5e5889b104e255448d808d10f2329c36a8c5b0bbe16dc45d86ef15020c3c46c4ca785fa0bd46d388ba98b71adc36a819515960fbc25b8b211a822eb25e5c6b7179602345b88c8f061e22044418bd583b62cea5e5c62d0d6e162c15482e717b22dc418883131ae22fa432e85d7066206545e58aca96ff22f446d8d8115212a7642c811110aa1adc6478b7f1ae60cbe41d883d106e2d3c548411197aa04442ae857f0056141444f882f124625744ca89a3055218b46208a9d1776198432e81e903ce0f9419786c10bab1ef416c432f87ca2dc45e08313194e15042ea8437093e115a088c55d0d6e0cbc44d882712aa246c4c881111176023443c8c8d18b60bd46d3ca8111b134ae2638d2a9a2720446894c5b8d6e1b545658195189617b425b8c5a865f15742bf8da705fe0bd4647832f139b320446a432f8d6e157437285e1139a0cbc50a49cd8bc227326d3c6b7190e225c36a83e71596175c2f38311062612dc0ca874497ab216442a855d0afe18b441c82a917aa2142197c32f16e136963778185032a2b6a6d1c5c70a710b660c282d89b431c8423b492d803200444964d9f80be0ed25c8c5231721367642e8b3b1afa03242248c9e9afb21744408b3b13fa355c064473b832a31ac39c873b034e06b41024d0590e222cc0ed8d7d08fa095c6824bd3853606940ca82150e721c845e94d57993a02046ab427b90ee09ec45c4d9b85ca05526ccc16915d92a360c28a8c989308546244d6190fa03d46b04a818eaa2a026cbc659066d36563778185032a351425b86d2990321d445b875519020b1c0ec8ac30fc5364e19d83410a853646022811d0bf62a526c7c2a917762c826c6c05f040d348e65a8c3a95032a0416381d915860072653c58b0552329c10481e9152b016c02f8a9485cf0114024820684f70b9c13d82c703b22b0c3f3412f98d605a469141118afe264428f864281c3044409780e09b17104c57a4829854620a26c4c1b70691361e34d8175095e0bb26c2c1d903a6201a6c1c1cb048d323e17e8c8e9ae70bfc3964d71867a0d042b34d53886a029263bc1cb0bca31da512c51f0b0a2e323bec5e910f1032644081d903a61f62015c02b0192225216cc1950e71032616c86e5005611343be8d411316354c064477d8dca00ac45a877d15e2262a3bec02b109e0b6435b8d71011a1bbc3be88d305ea2b2c0c28c6b032a35cc36a477d8eaa31443aa82c703b22b0c444445383ae289216cc4530dca00ac427877d116a0b646a9c1cb1a3e260a3bec02b061e234c4278453031a0704439875518a20b1a229c02b131200ac372844d0192262c18788d3109e0234439845305b21d546288a9085b3262c1898311143a22d456581951822131c16c44538dca00ac22680c91316213c35b83130622243c40d89491666260c2298195150a0d5c3be84b713aa14842ed85448efb0cc436b44538dca00ac22680c91316213c4c18b331882))) (q (q (ReplayFast.packedGroup 6 0x2a346c88c0e869b3474364844d000e0aa401183370992357c0ca8185031a168401585051a3a1b2416a86e30ba619743168631122e363c546876915390b9e1738d1d06831b24226800685cf0fd4416802b1a3a008c32a86e5089a0d34032c2e706420c7c054818d10f61b8c1a08a3b0592019449d847f0ff2264a23fc1cb10290196359882d085e0e24248827d0a2a293c2bd87750d3214d41a48b4113f60d9c032847e869b34741fa86b3105a00ac01186550dca11341a68321063e02a42bf887b0dc60d0451d89510a5a318c34d8d07197e12ac5aa80bf0a2a07c41d3849692a308e437186b30caa11344c981cb102a24ec4a88b5501ea14d40f887750d36187c1e8844a92a3057c0ac80770c4626c430f434d80460fd4226834d17611fe6631857989de0aea1facd1d1336162c5bc434190f622f46c081a2815f3474364844d000e02bc359855d06220c4c184802b0a0a008c1548d1d0dca0ba43fc82e70b421324531857f07ea017c02d87370f6205443128579068214b434d8433088e254407182c7038206d40ef8201068a078c57743418a0a195464082390dc62acc57b861f0cc60f7c1a045798552298c5ca87691a3a0c44189850500462acc2bc43f598921da454642e78d6611341fa852d05ce2f3c34d82c7088e11140818c6319d50fd641682e90d6619544c9818d10f6249465a86e315ee28ec5a08d6b07ea0fdc45e877f0396205449d8389092215ec1d9853506922d5401982c68ff30c2417580af0d66157418883130056141401182a902e629c416981e300a21fe42d0820103820b1c681820714c6038c06c805f00b60c1c39b80fb0f6205443148d23031a21c23fcc0af089a0c241a6857f10f5188e06f8d32869b0bac0b98a7105d21acc4928cb516aa1d441a6457f831a008a057c30f015e236c3fc862311ad02be18480231a3a02bc35a8d1b009e044c4bc857f031a13243118877196a35d45d28c178022006c1834979861202bc174820b061e008c1548979031a1324311898f1b1e0cc40e585e5048d25e635a8d1b02260454175899b132631dc45e8b0915fe361429c8807058e1a6c07d8d54815f0c241748ca905d6008c1548173182e02bc29d857f0b42340c531862312f210d44a880e301d60b1c43b81b503be24943f34951832a116c5cb8d651729188e2d082a90046298c18883130056141468e86c90c5a35c4311457f9a3a008c5d882e7996a35d45d28b40815f305c18482e91952008c175817304160c3c18883130056141415486550afe0b9c4a88979131e2eec69180e301d60b1c6c781c10bca08041248d3f0cc602bc61f4d23886a06545cb89cd16de11d2173cd1d06220c4c015850500460aa4364862d05ce35c453186238cba198431183e5032a272260bc30905d232a401182eb02e60b4c34a82a90caa11341c885b11a46305c678c2c719e22cda691c0230552348c4c78b630396063413d4d238046168c1548a630056141468e86c90c5a0b9c5b181c1058e35c40c680e30222188a68ec655016a1a7c44e8655016a1a7c4d382a91a3a236c18782f5066d347632a80b50d3e008c4d3818d10f61b945d78c8f117a36040ae8d85058d339e17e86d48047008c34f8856979f1ac42968ad91a9d186e364820c865f0cdc05b8d988047321c32a80b50c36008c197412b911a04aa150c29105411dd629987748d4f1d54353434188020d0254ac6b5104509662cc825880430114010412b910e04aa3dccbcf0f710a8617e82a08eeb0f6c67341118d6e04421a0c045152902b62008774804302b40104273868209ca457c6af115d342638686e083bb002c0ee4cdb8d52354a5b7c04b16dd2a7e3548a9e92af1c2c4ab43ff8b4e0ffa539c53114e5335635a8d7a96331abc58c4c358d5630d2669c6b319a532ce3048cb2994f0fe46a3432f8056141442b883905520cdc42388410fd21b2437185d30cba198c31686310eea214c5ef816902ca1acc1978c2310a221346ba8ba50a5a158466e461b8c36321e42b85a11071186e05a80230c35314e359899a8c3720e4154819105f60cdc41d814d0302211c42087e90dc6174c30d86070cba198c66e8631093a17ec6ad402390ae13240114b3b8b42164c42e889705d635d45d286e68047008c42b8313062202d40158505108e20e415485a10dc6174c3ba86628993011402487f1055212e62d0820682a3197433083e5083d008e187883d10ae02d419880228297013c08a80a8804720e42d0830905d20bac15488470fd20c4c188802b0a0a3424397876903222de462488530d6620e42d0812110821fa40a58471086a05cc16981e30402008c0e08061058e038c54989e9172e12e41ca8adb0cc1052e2d0820b108e21043f4884d02a2038c0a582c7038206d4100824503c620ec4bc81d90226210a0a8c73d0f922cec60486ed18a62b6c264815108b9314e21b84b909512de61548b758c5a14aa0a8c3ed02a12cee3448b3a86b306141ac4b3b972e2722521cd2b0da612dc3de818517e90abe35b86ef00561414157833704de2ca2157cacb096e131c35b8abf0dde0cdc273826f054202dc15749cd830a2fb45b047518eaa24942e188068e831adc3778d970da91a9e66a8d6882231afc360811086b31bbc37886310a5104463448750816b00ac2828111016a227c491895d134e268c15485a106b2) (ReplayFast.packedGroup 6 0x19c443d8d0900561a945d7899b0b5609f41c48cd316aa0f4a338c96f10ae03ac33889890056130434184588ce30edc4b780231a3912564b7802313420edc05788570dca342401584950d061a944cd85ab0712334c342867110f51a166848b83131119c65aa8cf507a70b1c6bf8806876f349c4d383d30ce202bc1db8685113a1bac3acc3e713411bae249842d0dd634ba396c4930d3226b2342c30f11b60c241e98685076d1bae16789ad071e110c6a78a5287a7264c1e988bd076e02bc24987c710f62f944e284431b090f4e63f89a6876f269c1db896f011a21ec0578023134216b41e988bd08fa076c5aa82c687a722746a0802313421adc0578309061e236c1e98d7310f50f4e65a83d316aa1baa1e9c5ad0a62075c566852f16810ede4b783b713250e0e1c18aa0876f269c44e83b7011a350417388db05ea215c35b89591056247c0ca8c6b030a1cac36b84b7098e312c3d742e790f622f46c082e7058d0ede35b8309061e236c699872d13f2348a033c3d308ce0d8c4e9403386d20edc1d880c100ce00cc01887588bab1a6429a8aa2870f0a8c44d40af9a4e0e1c0578471105a34244d0802312de120c2468aa30baa0e1c68489a1004625bc0578471090612342338c6d07ee1b8a2eac531152902be2ea86e5070e347c1c385d5015e2e6445e40af870e34244d080af11b629be1878a6e97630a8c19b40af90ae2ea41c385d510ae34244d080af12de2e643718c63121a353c4e28bb08bab1754693c9890332215a629c3210819175662988db061e1b945d78d27113a215c53685d51179314e1c386e5175e349c4c9893b071625f468486e3147626842d98a97133620b46298cd30ae233cc34c80a7858e11b448880a69a4f0e1c4b780230056347668489a099e317241764ceb925e008c49c4133947a2b2c1f7849f02652dfe08080f9100d19c617a8b7e8c6b12d458243878ce218d446d889d070e2edc45e87c7198621ea5e9ca3d15963044597c3ef0f5519c631a88db10ae22741c3896f004606340cc89a110f626245978bb7117a183441681db058e2d5407d853108a615641bb83f907e629ac693867109ea1462597c85712de063443d802313420e1c4be8b2f117a183421a81db058e038c5aa8bcb8a62270c2ac4b2f8c6a236c5db889c8c6b227431a8b2e96ff0bf45e54b2f90ae0b541c38b2f031a2dfa597cd41134d2c162f985df0f5d18d631a838706121a1634287c710f51a1634289c48f8f063442b46359276215c18482d5113a017c1c3818d10f62dfc14d86eb01c603d45aa86351a9e14c44be8cf10d6a15f42f5c5eb023d1bae1638685924a353a31ac96f12b224ec4158857031a21ec1c383110626017c48f80f516aa03ec6a78531166e15f45e9438790ae2ea444e86eb11b60c3c4d388571a8222f41c3896f0bab063443d89c501fe36140af844319d50e1e37588db061e264c4d388571276017c2ce82f50a0a1adc4ac882b123e06341a8887b0b0617545828471030a06541c386850d060b74090815901c6116a1c3c6b7157e1bbc27487c70f921e8439e83870c6a34743924b0590ae24ec4d3859d06a2113402f830f0dca2ebc24b8abf09ae1454208839e8bab160c35b86d5191a17b42ed85d48dd722744c989a710ae35146a08b05165e1bac4b74b2f9a8222f44168023011a34fc4d0887b1b020c8418f815d081a02a46c280751b362cba6a2c3091326269c69fc857031a31fc6914b05913a24ec4d38993160a25bc4c9885718fe1baa699c2fd05fe348e45e887b1b021d4268ec34f073533ae653846c8dd722f40c6887b1b020b9c4e2443d8702147c2ce8a9f0ace079c375863308ea10ec21e8c39073532de39b87b108452c163728baf12fa269c35b882d10ae02d46b98c7f10f6360445e8cb713360f346758321063e1034054807505ce2c140aa4ceb996a2d041638081193a361265bc35100be16746964c818e761a4a607c60b0aa52f3e08080f911112de62db85258a4a159a577c7550b762a4207ec0fd02bd2a8e1e98c7a953b17b45904a4f893e10ec23a45d9884e184c2ec4a1585fa27da4fdc7550b7514be2978cb692f314b42d38a8f0aa6334c4a8c03f0685245e57f8cb519b91fe607b80fd10851cfe39f86e28eeb0bf4548883a8edb127c4ea45cf820203e4421457f90ca2bd4438404b809601242b5434d8eda1f82173cac31b0901962f685428047008c68e86c900c711341064023804602bc03181950afe0b9c68e80650caa1b943f8888710ba1b8c2e98a3b069a038c07380ed058e173c151835902be05643188039026a19743ec857d18c9173e42e8d071af90d660c2815f02b22a8c01c813503421f621a6c0230d3e06546af802b0a0a3474364811106b1018e2bf82e71a3a02bc011806506120c4c18882e9111a217459d8cb50d661b8c6be85d315ee08e45e1877f1aea0fec1698897020a018c071815e80c7047c6238cc1032a018a173cd1d015e01942bf834d0caa1b9444c862d0b0e1bcc37184d70ba60b9c6ce434d8dca0c241a643f58b9e06f429c434d8caa217459d8cb50dc635f42e982e785462852057c89d00cb008c057869f175202bc34f86a513361b945d780231a3a1b242268007105a19542268064815f00ac28282e70b4202bc6af84c9069a15741fa85d30dc634721fac023030a0aa4331865d0c62)) (q (ReplayFast.packedGroup 6 0x87c633437b97b21a3c34685210a3e09cc21e80e7198d096e12d8153058d09560ad825505d909ee18482ea809b1d54057869f016a09ec0268035026204d415987d8806b1d5401a87d906e303d4561427b8eaa35840ac8131026a0acc433404d86621adc3aa8239039202bc34f802b157e1bbc26b8625009a2e740e88371006a0dec64f86990d2e11241a3827b068a01442bd437b86f603d46ab437b806a1d5422687e7079a0dec1db815a86e302bc34f86b70dde18943aa802b089a04e4098813505661f9c1e6837106f70f7464c85d90b560dea1b8c131056604d4057869f0d6e1bbc3128abf09ae10341b8815304c222a421880c50cee14541d7806887670bb412882c6809b038c0ac8755026204d41598793015e1a7c35b81c9026a1d5409882b30fc634ac2cd8339068a03b407380e30dde2afc5ec802b06e2013424a834b06a211543e88afb085a0ecc2ed85410922067c3f78af500b60a9c1044495863628e413987a919fe151a1b8c13502620acc206837104c20ede03a840a86e3068c45442b3801601ec0ec8d2483a302bc34f86b70dde2afc6468633015e1a7c35b8bd9005614140ca81850e7a27343e484c7152630220e4c1c903a20acc17f889e85670dc444f82fd17aa0bf444041d1831a02bc34f81c9016a00ac28283b703a20acc17e829b12ba248c4178353127a169402f83311a92081c0e08185032a0b1c07181110dde1bc413b852886a721f42d68353196617f409c8cb505da0c241408be3046214c40eb81591446155a1a9c5ad085a21f441884531ac20b1c0ef8867026a24941768a2d05022b140548677017a0552159c1d1076e02bc34f81c9016a22fc42f86b706a616b4159860b0bfa2d2409c8cb505da0c2414086f10462135c29881d7193e155c16384450696038c4f488b2856702bc34f81c9016a0d4c2d681d110be0edc22982b3061232d424a81df124a1f5224ac5ad0a5e156c1b28b48856702bc34f81c9016a0d4c2d6845303a2217c1db82b303be0b14244cac30fa90d4e0e881c9117e1adc42f83b7015e1a7c05a802b089a22ac19886f106a6135c30585fd169204e465a8c9f05da0a0434c84450462125c00781d7166e19ac28b4353815e0acc0e083351a910ace0e881c9117e1adc057869f0de21bbc45688a70fea217c1db80b5058e2a3c07180f501f609ec0ca818517da1f5464686330a62275453f84c718ad07461db80af0d3e072405a802b0dca08e430681fb03b62a4407181d1085a16b43298ca115f2155415a82b306961a644f48d050922052c2448c531a350746057869f076e2a440718b9d0472072405a81fb04f6163c29d835310fa21ac0e8886886a702bc34f83b71522038c5ce8239039202d40fd827b0b1e076c29d875504ae03ec6b084730fa2074635b805f191a0cc419a82d90dde352410382150ec215940e8835307350fe66ae83cf85fa287a1dbc0af0683113400241c9815e1a7c01580231a12226c0c680af0d3e00ac68486c90a761414011844d10f20d041c88be11502072437188bb12f6174c60f829b086a127409c82ed0416056465f80e300da27a45498b97049200bc268835f0f361f021a0c0af0d3e00ac5d28d0900461b942268ceb11d2017c1a08a8103921b8c45d838b183e28ec14d8139196a0824176831f05920b340e08231140214c45794371913e0bd4441403b87f200ea1b3c9050aa907263718579183d023601182af076e2154046812f0c12252a097c8590eea0bfc17e82f5106e20ec5a7883c811b0d9c42388410fd20edc2828859011a04bc04688370046215415783b706120c3c41e83711076072441c43718fd61d5448b85d901020dc428083ce83930a6c11c83110626023441b88590046215442388410fd202bc15783b70a0a28f45658c5b15da174c25b80ab160a07242be85a50b1e114c4228853062e2a3c5da815f03be02120e4c8410fd2082410a81c103921ca4163843901c62f2c18b42af855e212a1e9c0af0d3e1d0218dc4b706350abe1578367876e008c24a42af811a216442388410fd20d9c1db850507a620f417a812f8d6e02bc34f8023025e0aba1e9c08d106e21641b383b70a0a19c417e883b0eaa0c5c1e9831f0d4d1a0e009800b108519c604688590d6e211c3f480af0d3e04bc41c43679096008c1b383b7092b342442a436786ce0ede057869f0056212a1b3c851076e0c3c18480af0d3e212c41e8859016a125417e82ff06ce20ea24ac4951095140609a815a892b02bc34f80b5061e20f41848495107602341b3c837122e1d5404085d9062e32741b38842892b27e442c43b7876e214221ecbd90f7a2fd467d43b7876e216417f82fd061e0c2441e83d3907620dc3aa8917062e29e21dbc84b076e11c4057869f1a060c44420884710b2211435b8acb1896166469584b716421ef441c82a700ba1d9c21e8c48876f02bc3f48841108e216442286b706a21b542c185ed0bb61ef459088390f3e017405c8398811b023442c40af90ae02bc1db83d3092a2ea41b484930e5a26b4221844118c6353c2ac44958f8e21ec24a8989076e0f4c05786e50a02236c5c7897d091e284a280c0ff0dc228b4371871518c211044f58c9f091e140224ac0af076e0f4c3e3887b1326342407f89c50dc62684557889d0382174c1a585970a910f4e24a896f004626841db80af0dca) (q (ReplayFast.packedGroup 6 0x22d445d88b30e16285a004c4c7013900060148009015e1a7c0118185031a0cdc05b8001007a000c0158505105e237449186c30dde1bc4137804d151a0b6407380ed0e3e1d3c15f8b5705b900a600480af0d3e008c0c2818d066e02dc000803d0006113435b8acb147a1bbc25b84c704de16dc0028b6101ce03b40958882804700041878035015d000600480af0d3e00040c2818d066e02dc01e8003016a00ac2828023105e21f4491889f18d60a6c0268a8d117e038c07380ed0e3e2a443aa8ac300fa265443383210b3607142918b390565008e00480af0d3e00040c2818d066e02dc146803d00061adc5658a3d0dde12dc26385d304de16dc5b0844f01c6039c076845502be056409a802314ea0a6c1ac82c68047281c548807b0e8a1f6419c87930b3605f2000c0af0d3e00f4000800397b21adc4ae400180060ccc0ca83110626063400480011596304463f84b7098e113c3a28b6101c6039c076811d058e057c0ac81c103be075c1ac806d026a07fc12281ab164d00060018333032a08e4188831305aa0634057869f007a02d4004802b0a0a008c4178923113e2a3416c87a1000204745e681c3042a35242cd893d06a62652000c0950fbe1dc43d687330d3e044429486ed00020f045cb86390d1a10e421a858f021e069453483830e390006038806f00420004014811f13d2043a038c0710b6e17d42cd81cb048a08040d58a0e80e3093412581c30b7e086a001c309031a00f4057869f00fa1adc5ec80af007a0b540c6830900fa002456584c7096e28f435b83330046000c07180e701da0474228807f00e201243fa82071522166c40f407186660c4454682d90f5a01c203fc85d110232d457f815f01022f0a038c0af0d3e01c42fb83c70b721c7c34981ad034e07fa001c0af0d3e00ac01e82d5031a0c2403e80091596131c25b8a3d0d6e065418883130a0a2e745b0873d012a312c2dc85b70f921bb4604843513d21a4c001888113fa2a4444b400386222e745468799000629a408f802506bd000e1888a8d0f320c4c057811b020e1cec16185a500060d7a03ec657117d01e6139854680e30c4c057869f0b3609cc640404d9abe300434f81110a521bc201ec44d0c360024057869f0056008c01e818d1a1222ec44d887905360cdc37183090ba62bdc65a82e916ba082c6c1403d815e1a7c015802314662a040c688788013063401e800900c500f600480af05ea00d61a08882801302bc34f802b0046002401a8d0910f100d600486c9039202bc34f802b0a0a008c370870d17fe264448d8827150222ec026889a801300d4004887d05fa217a004c035015e1a7c05a81c9007a00244ae8923105e265445f889f009b02bc34f802b0a0a166c14d81cb0412016c1988c070222061455286ef033e14a2004c13505fa002407180fb0faa02bc34f81c905fa013435b87f506621bbc0e8862518d222e2004c15f05fa04d4098813900e201dc03e87d5001208a4510407183920bf445b8b4900f2002c03880a90456288203cc5b5015e1a7c35b8d2b114e1fd45ec802b0a0a1f54042822d0a6e02ac1748309157e1bbc26b8625137e174433585d318ca22e46468af5148500f601e8159113e00f4057869f00561414491895d01c6044401a88bf039226542cd81cb032a084c542835705d60c2437786f1033e273201ec0af0d3e00d401e80b4809b22dc69d88ab08ba16643688cc0807b00f407d815501f600e4163403d85fa013407a87d5007a056c02682fd01ea1f5456f8015015e1a7c07187f50d6e00ac22682eb06122afc37781d109ae189445c8535050a01e421880770a2a2d2463484b1088a125a03cc321015101360e482c703c200f60da82ec806b02bc34f80b5006a21f401e86010c2621b403c813d089a04fc026800b081a0764057869f0056095412e821f015210c46a68031018901e6300861310da02bc0e488750d3e0bac176830904a62afc26b84b10d321a5c22282c710e2038c5418869015e1a7c35b83090dde18943f681d110ee0b24560403d806a2174057869f006a21f435b81c910ea34ac3f6886510d602d4015844d0b36310403f803d009a004c063813b027e05f4206834b06a221a4216807904c2089c1fe886c80f3004c06b8079145202a206bc42d10fa1adc3f680af0d3e020c436854f015616d41e6830910ee2afc64684d70afe124428a403d80fe02bc34f802b0016076412a826304ca089c206813d10da109c01e8d4c80ff02bc34f81c910ea166c62086b71a561fb4432886b0056113412d842700fe013406380d702fa0d2c1fe417d863609cc2a38bfb0a85035e226886b039221d443287ed04b601fc02680c7002602bc34f802b084e166c62086b71a560ecc07180d706622afc37781d109ae189424a887706a221a42d58677081a0c840be407f815e1a7c015842703b201fc163803d807a0ff212dcca5015e1a7c226886d05d60c2455f84d704b6013422484b084b7002c0ec825504ca28ac206425583b200dc163404d8206280c3f24035815e1a7c05a804d0c02184c12d82550dce00d212dc7551ac2341c61d42558c2618042e98755039202bc34f802b0a0a008c35b8afb096e131c12a8121027204c409a80110cea0f7419c8793068a166c6208349081a0cc4377862504b6057c07181d1030a33043f3837b0fa216ac66f85750ae2) (ReplayFast.packedGroup 6 0x25744178309000206bc03e8704835f009c000830b0e721cac2948bcd0f9a0afc27586c7094e1a4c0d782e080fb01f446e441d820a0b4c44f81e30552168467643c7913e166c4ca43b7804e0c2461e83b393461abc4188471089a09844a9809b0e021bfc63984d70c8a308c08282d303ea06ec00b8c92875f07243d1437b886e11621acc19906390d4e0e483068673006460b431d97de1b8218dc597039608020e1c1c303ce149a13fc27f05aa009c03142c3804e269a13fc027061209fc46e88d11432306a13fc27f0586000418d8185032a066419989491036262444a8a5b0b4209e4295431b804e30f2161c0270612000416186ad142e13cc3848705134e01f6312895d105e195417485cd0506193c44f82a90b42063432b807d16ee2b14414805f0cba06d429a8995127a174c5b342c3941225fa13fc309004e09fc1618199130d0b0e0138199168a262a13fc953142e25fc5a2897a82db05b40b88c22835725140d5425d89922234443825c84e322044fb889684ab0a3414d86790c2622f2013c02704aa09c4000844d000a2282138c255004e0c24138830b061a096c35e82f5089a1b5c25f827e850b113413fc0051129096e0ca825b0d7a0bd4226828514b2160c36a8afd00121d142f48a75000a09fa142c44d000a226a13fc1db058e038c4468b6084b71af417a86af089a1c2c50b87010dfe31cc26b86450c8230ac681820f0dae131c13f800510ba160c4498c230456046419e89e904b60d2c44085d9178509fe20189ff128909c612a8027006909be357870109ae13dc61180a9020a32ba130c70b0e021bfc27b888e84b7304412d425d8b062bf4004825b832a275212ac0011352009c46d830d06160c2446d8255041e21ea12ac8db0d7a0bd412a83eb1311095635788db0d7a0bd400082470daa2564415891f0bce175c0ca841d13a9091e2828ccb13421c0437f8c7309ee20b4324864101522d0403bc0771695009e0138959004e0c2412381991291091e00089610806101411589450d5a0f141e183bb012602440458407080213cc50b87050e1625541238a7504aa06344354255901e0bac1748131050602a4584807508e6057a123c2a30bd2197a115c6a313fd089e25689d883a308a4116801b19de02a20e4c0fb1a99035e30982b2804f0cc4013409d8c4a2c8a011c2e905d6008c2388173163209fc0e44023996a0ba417588b3004613cc1418b22804f0c24000818d004e0ba406b83090002063401382e905d602741998195030a0b5422681d114b6099c13c822b08e205cc3118227170e1abc58c8ca910ba091c59186ff09ae1c2c61188790497046408d85a10bd5091e2b78c42848b1abc5918a3f13b1089e492822703930bac098892516061abc68a80a903921f52115c18d033200040e8819505aa08ac5c3886510e2285c38588790b062bf400487bd10ba1ecc2d08b7700be0542115c2e905d632d40118925044f2c24581840b00ea1abc0af81ff81f60c1a011c131116a008c45986550d5a13cc5818705015217345628b49001e10a403b82b900d31454062849100d1074602187f50fda2c2420589250f2601d45a6413f8b4a3632013c09d066606540c282d50612000409f84710d46340c52d826704e21a8c0388c110b0610d42388239033206540c2818d00020bac174817303a220d4493887f0f7a1ebc49287c50e6a13ac0138c2313fe174c2f485ef02320dfc4d2899708b607144bc834b135e2c5c68d41d188e20bac0b982e900e230442c18239032a063400081d1170e21943d786af1a2a1cd411880270eba1df20e8c2eb02622494238817305d208e458186af1a2a02a411881c907b104fe11c8333032a06140c682d506120004174820b027e20cc41a892710fe260452d8cb5124a1ad41338583182201c43d78735004e17a42f789a5132e22840e287dd135e08b40de8d1500360b1c0828acd01c629a449f41c581f6077c163413f86120ba4105809d066606640ca8185031a00040e28b8710ca21c450b870b027e21e20e2c30905d60b544928131038a205c0b98b030d5e296c68a82670fde02a40e4c0fb0e91071618482eb0262249465a82e904160b5435681ad103a243c40d8a5b04ce02a42c18c1100e21ebc39a80270bd217bc4c38983112a07140da822d037a006c68a82c7159a04140718a69126507166288749111106b635682eb026232d4174820b047211342798a170e0a1c2c14185cd158a003c00a81b5037a006c05483df00ee10a40af851501c612440d68c010b0630443de87af0f661cd401385d30bd20ff4211893911360d2c40041ad8afa2cdc58641ab9216205c4ea409d831a0c2404e8d2281af230443f8b09044e32d44928c790fba02045a6409d866606640ca8185031a000404e847106120bac0b989a901ae174c2f485ef10f626844c989250d5e346c6a78a8e81af160c60886db098e035a04ec2d51056296c1388309123e26244d4809d027f17a42c18c1100121ebc39a802680df32d449286ff05d2112c56281bd0d35009e1258247004e01ba095cac50dfd035e16a830905d2082c48f824b048e1ebc01380d68223022418e40d78e6a1e4406b806e80e3131c038410f80be21a206bc089010e0c7204ecccb00ff285c4be40718be61b6a026c58318962754263803d8bda1b6a014c583146206c44db40239182)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13401382ff05fa217c19182eb10ba0654514886b0fda2194282807710f21684154818500f2038c08e8a91040e085443a8bcd0bc21ce413b865c80f3013401382ff0d5e0c8c17e885f10ba21e42d082a90232065443587ed10ca17ac534886900f2054c43a85e118ae033c33184c7096e2e8a0a9c32315fe2a440ed80d9048a1894327865d0ba62f2203cc1850552009c16c8d910f0e198c36885e10bce1a0422e407786462c24357870b142e1bfc3228d12806b12f4259845500f1008e0118035089a001c44f4035804e0bd40118035009901a639185588047008c357806903921d540008323160601da034c02703322872011c0230eaa07241b880690d5e0c1a034c04f00a22c62011c6af004e00042268069046e14141918909145a008c65a81d1158a0bf438284f3035d01a60138237089a03ec07a830700d20c8c1748cb5037a324a034c027046e03ec07a8307064613cc12382bb142e0ba4175870b045a04c40a982b9058602a42148068848f0c9417482830e0908de009800b002a20c417e87d4845f30945af85ff11750136185804c83ff1abc191835883771c1c4f6404d934e009c17a88db05fa0bfc43d8d811aa200de1918924804f00dc000804d1356009c45083e7000206645f986e0809b000401b88a1009a06ec4cb404d800200dc49389611066009c19b8195030a0a5402641bb83fe00dc000802711420f9c4d2818d10fe20d42d681bb118207240ed85f908fa095c1a141ff806e000401388a107ce26940c6887f124e2584419844d066e06546a08185051a0a54460804d0392265c548860d03b603d453589e70fb906ee0008037124e25844198027030a06ea0d6cb2d013504961c28ad282071af452c40c18bc21b6a055c0eb1685026e357840f04c100de0c6809b006e009c06080ab03322fba060c6e1006d02ae1f381248137282401b407f875619f203ec05f1669010630585ad0ce500de01b89a7187a227c020897f004e227c22683e701820eca020c027089a30f41f389530182285a01bc6af004e01fc0cc803708e21a8c6818337030a0104487894910e6207444a807d116a0d040e48755064601de49283068083009c23886af0002113402083e71a820d0419182eb160605cc68d80770e160b8c43c407786461abc37f82470c8a21e2020c027030a0cdc42e80770e16010203bc89b05320972020c6af0fe6009c19b828d08e21134020832b06520c8c228840f06a613c437d8431058619e457385c7045d010622684710d5e1fcc1238c7304de1bfc04c80770c822f0a01bc199004e000401b8975121e252440d889507ce261c0208337032a35040c2828d052a22d40268c5518161834548825f18a2088c1424041903a21cc40d8949121e009c19b81951a8206141468295116a01344c18c0b0c1a099403a88ae806f009c226804110e221943f6886b09e60cdc0c28195051a01f4150885f10f21c2c42e8295009a21d430681fb03b62a44614825f04ca00dc6548083017e040c04d8ae7002e044c58c82368083009c22680410e160ab40ff80c1004e07fc1f380ab11b206145fb825a81571abc279870500022c0c01381ff07ce25542828a2d12120b8c141829b015202ac0d641ff91361fc4443888d08790106013844d04aa0ab450b804101830c8c002404191362ec43f986af09e61bf419183290656103c1a981ff0586193c222841d18ba2ae41458519026e14b41a480bf018203241ba80fb008107fe2e685cb0d36111c06482c7059206fc0ff435387a201da156c97b07ce224a12ac44d04aa0d4c357844b0026002c00a8c59055911463f9844b937e103a1a9c32309e6001444942558d5e1c043578c7300022c0c22684f309ee091c37f82610c8201dc55e42478d5e2424492806f04460d4a117c69b0896003400b80f5045e0b1c2e885fd03c101fe43d889d004e00042268ba900fe11c422884730e16227441686af048e103c4df843109e21bec19b8d41051a09544a788bc88e7009c3ac42478caa091a228c6af12120c8c22882eb02e6188c1698d1b188614cc3bf407f913a009c000850500fe0f9c665407f92fa13cc44e882d00fe103c4df875888a335bc3a8443d804e0cdc0c282a0883b111425842ad8dfa190461482c2854300242c182ac83770cdc03ec0710b060a82013c18d00fa00044d480271356107421e85d312c220cc184844d030a06540cc8333041a2fcc16a8b3b037510f603e8001004e1b8c4d544358332263220ec07d0002009c37089aa87bb063443f43af8c1e21b2170c4a505c10d665168cb507ba32aa13fc6af0dc22fbc4c488950b42249417481c1036a080444481e30392071416988b5158a260c38285e5171a1204125c51d0d3506ee52d82790cb906be35782e905d60ebc0b9862305a61e2c621411b85d234540de84810d3501f6198827f023601f20b6c6af0e0206ec169411b823628245c3411b86121abc18586a3086a11c4226814514122d140b68d0306b2065408d8c2315a6135c19e870507ba066420281af11a5046e1848199112a335c1254119823604642f543dd85d60ba465a86230b9a0a0c34d81bd04620ede6b582c286731734141864e86172eac37042c387ba0ce20ddc7d703ea005c0dd869b0956112a03ec27f086a009c18482c30d461abc1db816d083a06346118199032a135c01386af1246) (ReplayFast.packedGroup 6 0x15640a1830705de0d020a1c329059206fc2e48232813727140d6801d01fe026c2368443088210fc41686af02b2057c0b98039068e06cc58c82d30656050a04dc1ad003a264c4d3882d113a03fc0a2834b0372068c04d89a104aa22f41738cd1138a07244a882bb0886124c23442558b2e072c666424d80da09320d1c0ff034606e412a86af138a05640af803f03c205cc65381b304ba0b4a0dcc1ad003a0ae20d6c6af01fe271437181b9035a181c2e385c90d3624240ac815f04c200e43bd41ad8d5e06b416141b98dc603fc1fd815e835b1abc0bc86e3138a2d1407f83d1181a187a0bcc9c501fe35d45d281530ff5007635780ff003a330c0228245051614c40eb81ad0d3610fc220828306820bbc56e8307069605e42aa85d30b9206fc0f181b9067e26720dcc6d50d0e1af446888c904b6235a0bcc6af0a9a16c43208b010e0a1bfc0dc870b02f20b4a183c559060e155a177c369155e0bba1a0c0ff0d5e1a6c220843f06de0b0c2ac85570c160c1c55787170dfe1c045c580a309f90a0e29886af14a607c41c581bf186a15ec1418232860f2adc2d8870b0cca1bfa0d6c01d0516075c298801519860114357830906520b240df82331242172421f84530f7615f41a5836908be0e2c61a85b1060e0cfc0d688b31076220419a88aa867f227c42c897f066a24f20d6c33f110a20e40cc81ad11290cfe6a0883f11da239419ac05f1a590c1e4ce88b911e6350444c428b803a330c37281d10026002c41887f316061ffc3ea83091a81074635780ff03a211b4234892106d20dcc1a1836f026e2774258811309e212620e8c6af0886071418340458dca0c8c4e28925008a0714581811983ae0d1a00ec0ff0dca007419189c505d224945168cb5160607446bf88e2803b007435780ff023233444e281c103b20aec557836309260d2c5f2844308820c1c161828b00a230d43f189ef0fcd0aee07f82bb05c711b416bcca702bd0aee35780ff08861104183809f14f5046600e82550a0a03fc0a2844d048a0464459883b114a22fc3fa88a7115a22dc44088a30d46166c35e82bb0daa176c2f687ab17ee06140ca843b093e129416d847718de1c8434781cd0a8e0d2c1aa8aaf11550466122801d04aa1abc07f82e30232265444f88590b360b5c14d8d49127a2abc1a5854913de174c2f2899d12ae268a08cc11911aa220c185c59b04e3072c0ffc5ef14bd046612a85050d5e1b9435e830b04e228bc14d8bf714ee1b54184830d0bde214440f891312ee065408c86a303fd0c2e36a8ad10e16277a171c8f9118623c4442883f0bde1af42cd81cb05c61b1455742e38396166c2f788e500be289452c88f311ea19141c582050c86078c28e857a803b007421f80ff04a311b4234848f194e0942156c29b070d09fe45288f1110a20fc47281cb1a91094607f815e808b03fc23686e5064627146218925160600fc6c4401d8d5e011407f801d16d20b1a00ec04501fe11b4234849906d60d8c1d5801d03c20b1a00ec0ff08da33444e2826f02b2057c03a825112121abc34d827f07b604dc4de8cb107ae200c3f188c719321b2c322801c84ff1abc27e81430586004c2e5840f0e09011635780ff0866110c22089c5008a33440e48307009e014404f8b1914f50116357804506460ba451681b509fa3212022c045048b0fe447c88a505ee230a022c27f061609141718045055a0c766258c11116d0916441889f0d7a09c2022c31d048a011442881991305091641d88b5117e228c0c28195098612d45fb8a74808b166c14d81cb04120cdc0588d3d04020114184816703c609d4169810508f2091423b84030ed90c764ba819910990c2e33f86a312ee25fc50a88b285df1abc2ac85fd0b8a1c5c0bd42e385760ab216bc1cb113d0aee36b86bd114623542f786da8573349c47b42ad989a262a150c1b3058d0a6652981d703be0d12145ccd103920d1213fc8f9114a230c13f88f0850b0bdc13fc5ef136909be04f80e10685098622184410285097621786f884b71a8c1c0858d0ad5095621f848d17c9091e2038cb90c7507fe0ff8403080a11ea122c33d067e11e20ffc73d0e561f240ff86d70daa2c1421d849f08ed07fe34486bb09d611da095c6af02560bba0d7c6010021054e22082c2823718146b640cf8bc225a204ec10509ae11ea03bc46d09260de2031c36f181d013635783231aea2e9465a8925182d009e3d486bb1735008e1f187aa800300040118027009a237c17a8062809b008c00083dd0046000403b8001004610d40008023019e26ac450829b009a258428286e10dc62fcc2e985a1030a198c32e809d058e070408d8208813b000401180cf13561b84450804d0a0a2fcc2d0829b0dc6174c33184110cba06940ca818501c602742fd8153053611fc61f831a82a706844d585050dc22fcc4508145124e20cc22689971aea2e942988c79093a32d416b82cd08722d6c34d845b09a2111425587bf0a2a125c3cc83910d01046e0cf8d90819f0004011802705fa01de03b88c0813b03ec07a87dc80ef1d541b881c90fb9013600089a90047013401186c9089a28240cc800711290136011802706461abc026844d0dc21c240c68199066a2e1c44a831d03fe168413f82c718a22acc08d809d0cb9008e013802300ee01e446e82f310f901e617f82f510c101de0118b89170e)) (q (ReplayFast.packedGroup 6 0x4c00582d3100602bc35b88190d3e0c24050809f012e014c341800113c21bbc312834d0fca08dc41285750af615f428e86990a5a271407f846d104207045be4237809e014458c883505a60c2435b80150026002c40180af0d3e1bbc3198c8d0de213945088001100a203c0a2823715962cbc51e4237812e028404f80150026002c0278051100600044f086c9163220d40578805008608dc4e28cc3032a07044108af50bda291a1a6c015031a1a0a19ac34d0d6a206441687eb0d6601fc34b80a1013e025c00a800b0026200c00089e10fe6163c1d48be50b76124c236880b06960cd21d4c0150016004c1b8c18d0fc90d363f580150016004c444819910050c0e1a6863c857f1bfc38082bf158a0ba215fc017044e0baa0b5c6bd02d502c6058839c84ff0edc30386e284db178462b42698e0e1b72120c5ad144d07f635d84b50da507962f48b3c83630a7c0d241978c721f8427181970e5505ae17b81fc82cb132c17c8aca820b0414534407f91e6214c000896b02ca03e403f88990886266c0f28985152211a445c8493053624dc0918d4880ff05944798853000225ac22180f903ca2614000896b08d2124c03f82e310ed0596479816b11e6059442981b104d101a6220846300d10596429899b11e607944c28241133a059416388b90382352c44c829b131e35242cd89370dc62abc2e986c4848323cc1208269831a21da120c99b02ca271445c8d4b11320bf4185898e83cb23cc0cc885282cb059416341b181fe05ae4b5800110a505960ec81d30fcd03f603d80fc82c72e941b98a550021008e2f48afd0daa1b6c33186bb0a16008a08ec5fd0c160042076c7230f7501a634c844300d20d1a070c6d70c6a1b52047c337040208240b3827518b501fe0c68852805300a447c807f11d612fc3fe88e711c220fc57d88fb16261a2435e86b90d76230c62b8b5b08ae038c07680e111e2166c0b5402991f201fc47584bf11ce23842e98029114a17bc2ef85e90be623c447a808f11ca16b4229811d07d609140e2880301ea05744768ae50696326c1dc411d897e1b3435d8a4915ae1e5458f802d06bd023e47c8029114a17bc47885f30bbe01fc47584bf107e2d6c1b883a9011e0af436b88fb0d7a230c070c323124a3442047c24104863522014c8f900fe23ac25f87fd11ce238401485a5011e23c441f866f18821b345ad80e0811f01fc47588f903b6095c25f883f058e017c1b880e301f6047c553880302ca0684598402980fe23ac47c80290bc209fc478402991ca174c47c88f5011e176c08e85ed005104762cd807f11d607341ad883f01da2a12014c8f511ca058c37282390ba601fc47588f9028a1ff447388e1107e00a4047c8f103b616b4163825708a63222014c4bf0b362d6c0be853d0a82065c014808f0562082408e826d172504760c3811c811f1ddc0c38736805312fc0cb8b5b011e0794134826b040a047421087b50f661c7c3c181b1057e0c0c014411d8a1a04745de8a9309d907965ad8201041207944db826d823a2ef20b1c8f900fe23ac25f87fd11ce238447d869f0d6e20fc5ad827f11e2166c6208d2b06821784070817d0a82065c20c819f0dde09b40b14419897e061c3dc43a98ffa239c47080e301ea03ec5de8803034226da13fc1db058e095c0718c5f0a623222070cd2b06a205f203fc8f90a0a1ff43ff88e101fe20fc21e827f114a334421a82c70382076c0ec88f11006166c00e80e111f61c4c20485d30bc2176c2f688f5081a01fc472846900be352424c82050d6a044c67a81e304d60dfc169841906122d9455f407f91ea03fc234846d075201fa13fc8f901fe09fc223844b11e2166c217444b81fe0da4236444791ca23e411c827f0b4a20fc07f842f089617cc2ef87fd11ce238416381c11a92090414e828f003a23ec5658b65096a111c4ea444b81fe23e416381d703be200c00e88fb147a0ee41224447888e10f634f843c888f059c55f843d808a23ea217c23911e204642f784099622152213fc239107e23e43fe88e711c210f447285a5030e111c478827f023217bc109829d051e10bc39c8d3d0811111e22180ff1a2110f622180ff0722344447c843f11da1a8c219823911ce238447881190b3634c42f782130a9210bc1f484b50f7a00743cf88fb070a348221ac44319a20724401442f95121512214cc1100e2160c3d443c995fa2e7c1e4819113a90d8e1b58363133d107658a88970b2626621bac37511490fe644288f3144a23c21eec6990a6e019a1ebc9eb08d21a5c16143b383da0d743ce876a875718bc0f4856c870f191464a43758c0e35da01ac59d188219b45b580e700690dc60768b3e86b316446c643538bd20c0436d43418d7234e219fc7990f690c6e18782f502650c1e3aa883a82671adc057869f157e1bbc19b8a3d0cb204ca177c6b110450b9e046884a8577059c62d42b98daa1b5c1f78b7917590a2e3fc846c8507189c29242618b263332116c22d05d109764b9800110b509565ed86e083a31aac3e741b9853e0c6a0d1c0f71585050e35b82ff03222e7c54e86d4823323c445281cb1109026e0ef8118808b06b400e8857105a2274357844d0136330c02281d10a62075c34d843f09060a0c4cd814306960da449d8d430669050e04d8cc3008a06b400e882d03a2075c07f86af0a621a6c21f82830882) (ReplayFast.packedGroup 6 0x193c47741a7931218d40e686a10c7e24cc44a89830b0a00ac1e989491036213c02f865711de17640ca898d0d6e32340d38a3d093217b42388ab716520d2c1898cb7073d07360e6863f91de18d407f864e839b260c4c4884f0c6a23bc0e6848f12ea195c32c88d30c7e2e1a32cc6a1112a00ac0ca8c4b1292243c40d86bd17ee061436a87390bda17643de898d09ca30c231fc6350c7e187a32bc8ef0c6a187c01582ff05ea21cc31f88d2839b00ac477884f0c6a187c2ec898d034e0bfc17a82c710e6234c0ec81a2834f1a8444a802b0d6e323431a884f0a3e2524487881b147a312c0ca85ed08d211bc219843f06961a4c4ba89ef034e2bd40e68da087a70f4c4774645820235321e9c64511a6193c01582f50c6a01144c6830f07a5193e5c3884e8c8b18d430f884f031a21cc31fc0fd034518d631f89668347187c3aa81a31111187e44a861f11a6213c477800112ce22d45c38bb70c9d187e477884f170e213c477800112ce271407f86590cae22d401582fd0c8a01141db898d0c6a014469484e3121a187a32cc84f11de00044b38989005622d417e88950b1e09c45c38d4113060c24022898d176e234c4e289251a51195e44a802b116a262447782fd109e196432f898d13f2260c35b81e30002259c322829b0b1e195c36a83690b5a174c5b9855a8cbf23bc2ec884e8cb3262401588ef116a0bf432c89830616225232cc8950c8a01440f1884f11de00044b381f1179e195c06683690baa11b232bc8ef116a0a6c4278989027e24ca329c5ad13e105ee21f844102f50cfe1f0835d067e107a327c045131918fe31f884e8c9b18941a64645930e191444a88b51312213c0158949121e23bc325c29f0b420bf400080228c8f07c40df4645909e0634477463f800223ba31ac02b0d6e22d44fb89828c5f14c41a441d180a2025c0e8461f950e0dbc3058cc48bef10bc0d686fe8beb025c34d45d58886026c4e845cb853203e4066402b931223bc427800112ce00ac07f8b868057213c44a85cb1266262c01588b5058e07046a48bb319ad172e4c585d50b9600ac42785f7058e17d40e08c0b088611b42fdc34b13de17e62a3824b876e092a2fbc0ff170917d601588b5140634022e5c8950b42172c4c345eb8c121342015c84f005617665c380450bab213c0008966805722544c5898d0d3e00ac4278967176e234c5c380ff0dc21b8c6838d0e8ba306b437e45cb912a163c5998369099116fe21a85b5876e1a6a2d8c6af192916be2bc82ea870f24241c38c4284871bfc061840e847b090c11e865c823f041c08f4175840a08f41034069802e088c3aa81748017002c034409b8016026a1b1c00b06c516ae0058950809b002c0264573801615ca2b7c00b0add16a60058aa2819b002c06645a78016238a2bfc00b19e515ee0058c7a8af3002c481434380160d0a1a4c00b06910f6600583d8868f002c1a3440f8016103a206c00b0819102e005840a8153002c05440cf819e25b2023c047148915de24784848aeb210c1b8c00b00021fdc47185bb06e1157614f865c87eb1a7c05743878aba0fd219cc55d067101fe1c3807e85df0bbc03f43f98aba0fe214cc29900fd07460e8807e82db15740b645738baa01fa2b8ca5100fd15be4bc807e8adb15746d140cd819a01fa2a7c55d1a8515362ae8d1a8a7b33f403f453999ee01fa29ac9b100fd14ce4b1807e8a5b251c03f452b99b201fa294c7c300fd149e669807e8a4b2ae403f43ff87fe01fa1e6c3cd00fd0e9e1d3807e8a0331c403f41fb83f601fa27fcb1d00fd13f6502807e89db29c403f44eb984201fa271cc1d00fd1346547807e8993309c03f44a7959201fa24ac69100fd09f613e807e89172ed403f4483979201fa240cc6900fd11fe632807e88fb2e8403f44738aba2b72231cae900fd117e529807e88ab298403f41f383e601fa0f8c1f100fd0e261c4807e88a3191c03f444b8c9a01fa223c64b00fd10f631f807e886b14d403f442f8d5601fa20cc6b100fd0ee62ae85ae876f1acc03f43a98b5201fa1c7c5ab00fd07d62ae81f4871b1574327434d8af601fa19ac57500fd0cb62b9807e84ff15dc03f42378ae201fa0d6c64500fd02862b7807e813f157429c40978a5a01fa03bc55d071d014e2ae838c80a3169c03f404f8aba16c2021c5fd0ce500be25b837a802b164c3304013948e00bc2a1400b8142014c02786af013e20d400a80130016200c18786c30d6a2064359807f0d3a1a5c04b880500862e3c64686ef0de2207431986830fe600040c68a6d032a27843f287d515ea2f9407f8cc307be01da027c05305aa028404f8051009e06b4372832c835b00540058013100609fc00a800b00261f7411b88030d0606b41b8427f84fe1fda196c32d05a509fe00087ea846f1ffc02982d50142027c04b8051002a002c02780130d0600044f0882d05a60cb400e837080a7028404f809700a6014400a800b009e004c5638b19106a0cd41698309100602bc34f823704fe20c4341800113c210fc24584d7157d0236000808c84ff08dc027805116320054009800b1006028404f809700a61a0c00089e1139e10fc246848b146e13fc1ed8af104620bb211bc0150026002c401868306e208dc41880970142027c00a80130016200c341800113c2271407f817903c2341c13f4237809e014458c8835002a))) (q (q (ReplayFast.packedGroup 6 0x25c439681328e57014432a881306220c4c395892f00be1cd44b886b70e5a1b5c51e819507de174c373839f069613f2395c72b0e6a25c2395c72b0722025c40989070e5a2b2c56688ff09d61ce44b2472b86260c444098907093a1cd44b886b70e5a1b540ca872a8e6323ac40989070b1e16842d28ce512da24bc04b8acd0e621cd44b8872d0e6e23fc24e82e702660c441898195147a1cae29487090e551cde2d0896d11d6163c67285a5125e1cc439a89710e5a204c48384eb12ca1cdc42587398d3e0634099831106260b640ca8a3d0f2e2dbc1f78a4f099d1cde2d0896d11d6163c67287310e6a25c43968aca8e6b18d4617473199ca16844b687310e672d444b8473199ca163c4758813120e1cb4394872a8e5b0bf4395c1fb11611ca635b813306220c4c0cd852901c11c9e0da85aa8a5f14bc5854577888226b2045c43f08320e242bb838f01151c964d286e104aa066431a4723800223ea021c43d0085174621785d08e432e946ba80188e2f0da42ec8a5500311c561ae87138f3212aa0b4cabf066e127c0b482a70ce91c3e2b982ee80470bf40b385e90cba008c13c83c88e1b0664425470b8bd22bea013c08d1121000e00180268c97000c32540e1800603820cbc003032d023e001808e8047000c011424f8006093a214c00308510ae600182b88577000c15d4035800600d21e4c0030791050e001814282fb000c0be470980062c1237cc003136d1bae0018bd28dcf000c65b46d180062c8216cc00305b11b360018a8c865f000c197402180060082363c0031a191b1600189c884e7000c13946b38006246218cc00306311ac60018aec8d57000c61c46a780061cc2348c0030ec51a160018720877b000c1de468380062f7233fc003172919d600189d48ce3000c5d6466d80061eaa1e5c0030795196e0018a488cb3000c39245c180061ef2296c0030f5d14a6001872a89df000c39c409580060252257c0030e6d12ae00187a888c7000c393440780062aa2201c00314b51006213851a878b167c44543c3815e23da1ddc8eb076321bc0c6884a857f0a7c5b141ab96b2069e00c801b002215d2049c0910226024a0d1c4ab0d3505ee257869a812703d407d8803089a221404988f682270244000844d10ae20e407d80f51086024e3aa8004812320ec00088a4802b0e2424883b08007068c42385c1000600544b0863f057d005600a866d12b1000e4ac8091129a000c2cd888c811710b424984ef071213ac1b183b08007069c045809309e6000c4b040938126124c42381ab1255024e4a281a70116024c201892a8127024c4aa81a7011602444a6842d0006258427b8113071e118c296842f035a0a3420685d3111a22b40e5847c8227147c0894093802a2574048894d080e10042f0865a8123024c4aa8959012224ac0bd864e835719644464093834e024c495809112b1024e24983690b5a292c049852913c62b32049c4ab08cd02464468659108d000e00a800281170f141e183bb01260244045869f0d4606ac4b041a7834e145a336c69f000519862168512880b10fc6b14403880a100c2008475072e10cc33641a7857e100c200848d092625644a2884712560e2c0d3894d0b3219820d3c671034e2232338c6a3002a129c00189608cc30e7402f888c857f255433082be8cdb0d2c233464f8752193a330c661129a164c4ac46618cc2161c4ac46618afa193c49585a31119193e249864e8cbf0ea404b8a268347068c473417b8b0e0afa00ac88d12b2239c00a86a10cc2197c1e283c30776024c048808b080a101c08986ed0a3e25840bd8745119a2552330c0150b1e256232fc0150d0e19fc08941ab89e606aa00ac847111a005449589590cb3100c20081cc889311242da42bf91ce298c154888c802b239c4ac840708020edc15f838f07522554446801512990afe4ac88e70cb2197c4a082bf0cc22514336869f080a100c69b84688cdb19844a286590cbe25044ac869f11ce1014201810101f215d421a8d370d351986473865f12820afc1c4843f108e11a408080f90a4e0dc232fc8e70002211a32cc961108e170432bc61f0dc1193e2e58032857f124c0cc884680df01bc15f406387a2018a033c49300cd109635480a48757162c1d5412b864604aa020c425008102d61fa80b48a0b141438745158a0a1c4a24cc5050931007628a801c8a33146400e45178a2e0072289c5130039146e28d801c89df13bc00e448d891a0072248c4910039143e287801c886310c400e442d885a007227ac4f5003913de27b801c89e313c400e44f389e60072213c427003918fe385801c8a23144400e46358e1a007230fc7090039124e249801c802b0aa400a45d98c06289a2c2c615091514a600d801900221f2a1e9c419071209fa0d1c1a3108d07362d2805f0739069e201840100be16441ce41a3800225020bdc58f080e100415486608227100c2038566805731f44b6401d80561b2400e865f0e25007601581cd1306069c31a861f1292243c40d88ef003a263418d88d30c8a195c0d18c4b0266050c439401d8c7e069c1e98987003a0e3c31a81ad085e05ec60a8528803b262401586c911de24cc0e68b33109e225402f863f034e18d430f890f14060b1c0e081d9076e195c102888903c6110c234849902260b4c1848133131a00745c341a7834e073631a861f1986) (ReplayFast.packedGroup 6 0x32616880cd115603fc68381c1117a1fd445b859905ae10fc246883b008a230434f82e3083214d45a4891108da1b8c1a588bf0a9209840ac86b7157e1bbc2ed8197026a067c06442e3917a2c444f742d7819a03fc17180cd071622cc45b88ab01fe341c0e088bd0d3210cc34b84430192011446082d7117e1b8c2e9822f148e19542d98a3b046d0b5e45e85990d461fd435b8abf0dde139441d862500be08140f1834d0a3e27bc1c0863303ce1a4c23c80d10d550b4616b80ff1a0e075c0ef87d5088604d423589dd05a2333a16bc0cd01fe0b5c23740cd8df6033407f81c1042e22dc45e846f069627ba066c0451182033437dc49310761b7e0cc88a4819b22f407f8d070382033445b846908de110c1a585ab06c603240da86df117a1a7c2a485470ba61a1c5718b008def11a423784430e4e0ba2374c381149e11e421285c102122ff20fbc1f70cb91b7e2cd858f019a22da35fc48d139d192e0bd84b08c6b0e2c1a645df8b822ff216ec68f0d0e0b722e1c08d12c916f62658b1e8393123421f86ad039116ee22183468b730c8c65a451b88860dac1a344ad9a0e355a24bc5190a2e10b424b4485892610b428d429d853a1a0a1c2c485070a1b3c3cf86bf0b8112163748693090a12b22d8c37f1a6e3052183c83d106e0c1c3fc455f838a075c42140298052218a256c5bd070a1e84255448589be1a3423a86870abe1b3a113c0b90a1906f64318195106d05b632c87c8827f1954392885a82571ae436a85b90b6e0272006c00d002e03e42d4846d09260de2067c2ff05fa0bd443788b115de233a04ec58d119502160118a76805700ac06788eb12de25b445889071122212c113818d0c9501be2f48301147900ae475802b013a18244b880cf11620bf42e98485010a25cc35786d50d7a233c191806e813b04fc242880d12ca23ac04289730056033c458812b0b5a22444978381013a23344b8409d8d5e35041848701013a05b2095c02b037a00ac4b78453112223ac06788b1027e121404289731a820c240b6817302560012242c8eb010a25cc242870d09e512160158c2f11d602144b980cf116225c444886af10923502042c89111d6021446780cf186d021624286df12e21adc47580cf11620bf409f8a3d0be6323444882fd0d6e1b5c40989070d8e0214437448591d600ac06788b10ba618244b8848385fa28f209fc13f1095090e27885d0827f00ac09f81bd985e25c209fc96f112223ac01580cf1162204c483872d027e25cc3948634827f033c458829b005607440f181bd027e24ba0dec42f0056025c1218acd0bfa06f447f402b819e22c44b4896f005623ac17e830b11210ec617e89f912d10e9e0f180bf8a3a0d32015c84b112223ac4b4896f12e20e9c01580cf1162066431a8973085e174427880bf0486367c49743a7819e22c44488969144a174c2f786dd12e10e66216849109e6144a1cac5ef05fa1b6a17bc2f713690c7e14d8d48805725bc18f88cf12da25a42c980cf11621794475802b1122197431285b112e60abc0cc80b2863f25b44b48593019e22c42f2889103960a7c4758a4714de0edc4b98a6d0cba0c2431286fe8167164c2f281cb053e08242a48663016600941ca833e85030e2c11b4243835a0e3c121427b83b6120a067c0cf046325bc108c005112107262798484819f23ac11380cf042225cc0e482af035e08c20e4c813120e2bbc0fd886f12da0bfc13d8132819f08444b98813120e07244b68227019e2bbc43782ff191609ee18883130791033e0678a3d05fe0a020e4c1c913da25c20e4c21112e6072418f827b06122bfc0ed8969055e06642e1431f815e1adc64683f51026241c18f86ef0c6609ec0e081d903b6074c3fb8969055e291c0ca85ed15ea2d944b28cd518661244029427b858e27ec1d84231831a21ba108c1c9064608420e4c23109ae0724113827b11d625cc18fc3f5157d0ace2068678839308c411381c909ae23ac4b9896f12d21a7c4098907157e050c140c1af10dd08c62d886fb046108f62f086d30d0e2e9a118c2eb095a05dc11881af028108c617588eb026a0ec2113c6e112e107265778a9101b2089a0dec5d1033213c205fc60f1ab102160578731053605144098a3d13f2174c2f485f312d225b46a08c6b0626021425a849f094218d44258195034a0b6436686e70f0e1e840e28361017e05562d684530b762b0c3fb40bf925e017c2128398810b177c2f98813120e1c24359866c801f04e40078cb480db28d4370400f82b6055445882f1119e0bf44b8800f19e21b8a007c06d02aa22c417888cf05fa25c41768281041608c43bf800f037a1b8c37085d307f61bdc425808511fe02fc19182cd12e6224434d81a305361cc422281990492007451a823d092e18b41d3415583921d54190831f015201d42dd81548393233c17a861b12e106be3aa85bb1a0e355c0e487f681af035c0d782b28c6b1cc447582e70e5625a439c8311062618d44588c7f03960a6c4b882010412016c1278ab302c118d64758739061e233c398872b12d20f342e189710c6a27b22e1c8eb061e233c1848813120e050c2e1886e82870bfc62581428b871d5465a85bb0b851ce647589070e6e25c46a08133063622c417f88cf079a21bc3aa85bb1a0e170e47f84270c2602042e183fd193a0d0a39bc6350dc11cae39589070e6a)) (q (ReplayFast.packedGroup 6 0x199c33588510356243414580ff09350a2e22085d3058e0f5c52a80a703820e8c2d58a4703660cd2095c5ff0c1e06aa090c2e702420bf417a82ff05160242090c6b7015a1fa44208bc70dae28f409083f50666141c378412189860fd419b819b0a0e1b442db8c9681c304cc35b86b301c102b609580ad0122048442c82e705ea0bfc145c83d060e20dc3aa8645095a169a095c12110b202b404886b705ce1fa44208133025620dc1458309061e20f41838a79122d0a2e1fa832f0de104ce35b8c8d062204ca095c12110b202bc35b83f50dae12ec51e83ef0ba602b404887e9108206040c883c90a5219d442a87cd0bb616dc42886ed09d21b7c02885ad02562112056c2e70242216417e89f910a228f42f985d3191e215435b86d7089a1fa4420883918d61b1c375849f094202b434c843f08860904426838b0ade109442240ad824221640578d4105fa31ac51e85f310821fa436382bb062602b441b829b05ce27e442885d305e621142d2839f011e0d2c0e087bb05150bce24989ac82430b9c09088510e6a215405786e30ba6180c30b8615012206ac151844105a221142cf89cb05bb025c2da424b888216d2090c1210e6e2152090c121015e0b9c22680b31071048604883f5015e164c173844d0fd221043718d6b0ba6181c0d5849d049620f4361830f17a21bbc314812109260e4c42284130e42198a090c3f505ce1b8c3038d6b03561b0c18786f109ae2c9409089eb0dee03fc16e82f3106d092e17380910dc6181c6b581ab0882174c37080af0b261ca420d88450926092c37b441b85ce110429d839108361d94526441b893a02bc2c982e7089a1fa4420851107261cac34385210e421974331863108270fd4209841b15ea1b44378472b85ce33e441b849d015e164c3f488410a860d3c390865d1776198c31885c1083606042774729815e0b9c226851f0b021cdc42a862d1052024437b849307262a5c4224727893e19b2392cb9901211c8615488388e271ad42b246f78dc635ac2e986070356150c1a58a4c8de71b845a88c028dbf0b9c22985cf152118363068090859b0b3458440df81be036423646a78d422a6a1a2c39d18320e5a13dc27b012107560ea8090803321142d188548023006c008801906891a7600088508d172704048463b886a0d222fbc84d00022592270c5e90cb90f662708d34816302e4058438589be1b3c1ec86f30d161a241c284748b3b12d466481fc82db00bc0b68c088743275c35684f30c3e271c1d085128aef1a7c27386f088af32ec11384ee80cb16741a88c4100ca115a2b6cc4b0ce9005621680148acf10b42a48a47069600561c7801488f70cec389836088770e04212847b0876042433a4565891a271a1c9c84b091a2132025c1930b32012c148856d039607a4100404b8d4216642bb851f0096159c1c983b50ad90f6626d891c809715dc1aa834f0676147c2cc86a1009616542b681cb04260a6c1008b350aca079c02e83d90312173412386750d4e1dc45db86c10de20cc450745cd8312066c27740c98ed20322296c6b30a5915de28f85990a8e072c2b6c199107115ae259845689bb09e46bc43d98a3e012c5b6856704ee2d9431d82470fb613742e0422f8d321a5c21f84430882026c2aa855906de0da41b983d90716013c0f8822f161d12ae21a81f1076e120431a4499854a29020a9c3b702a617d21d9c4150765058e3718d7501fe058c2a889c4868f1ad44af416382c62e9452a846d0e42006c1a3443988da10e4237446b8836198a21cc43f09310eb62f085930e9a1b5216bc43f091a11a2168c4930aed08962c3822485030004157422f8b9a0d320f5c09b058d034e2a180d30a3e18f20bec6b90d7612aa032c68d087201940be41a9898e06a20dbc5a517d5050e249848d0b660a02078c48d13ad03262b3856b04ee07aa051c11702e6028c55a409191020b5c455883b01e222fc45281b70dca024445882d101920c2445888bd0192229c3fa822f0286217c4e282e383820ccc6a4422f916e063442f89c5124a0eb2064c18d10be03244e241b7918220ec45280910dee22c20bcc381137103c616b88ab012222c445280f10882220441d846b0382205411786e281e3229404888b105ae22ac2fb88bd0d3a23040788695076e1ad42c688b3070220ec440805f07360e741a583e102f222dc2368b5101f2013c1d6855682f322f43fa851f153e2a5c1aa809d03ce22ec3198691014a137c39b40f190760244458869b114a0b5c45580f10ada06dc0bc82e28adb03fc17141b78ada06dc163456d8ada1b8a078c0f111791a7637b883a8bef22f434e86a10d4622cc21f80f18b7e17d42bf88b708da16641a580f085af024445882d7110217dc39281d7116e0b140e0883b117a166c37185d30a921b7c1a5849308dd1c964528091116217dc162883b03321bee249851b8b52146c23746f7808a0b8a235c46b114917de4528091116211ae41d818d08d514d60f88435071e0f4a244c3230a9911ae4e2885e875b075c1d642d7914a20ec16b82e3831a217a16bc881114a0244458883b008a03fc4e282d101920c2437b819909250b4645e88bf11821adc34f88a5114e1fd44518245061e0c6c5fb8185032a28f456586ef0de213bc24f83ef0c6617020cbc42d0926193c03b8d2e819b18fc2fb40c981fe03240eb81df0911) (q (ReplayFast.packedGroup 6 0x546430846b10c621ec0a8869f17a10c362e9886310c2015c23586e310f90ace431886100ae11ac0a8ca0b01a7066441b4057855221ec2d0817910de1fb419b8bf7061e0c3441b8199032a0b643668095095e1e1c3b487df0f62312402f805710d20544327863d10ea0f042db835d01a50a9e432831b10fe2aac2e98bf703f606b443a8c4b07360cdc15383f7019a18fc195840f08620aca1fbc6bd0dae2aac1f78189178e113a1cdc865063621fc35e86d715560fbc5fb87ed06120c340668371978e066c33a431f81f204041b885ce8047350414d85a100450a262f482fd0546160c0048afd14ee29f432c83cb02ce1d6c3ef819d011218f465142718c8617bc544426f8b360004144417990c6000441b416f852a32b20abc16f0bbd04fe17e8270824b088c3f2411f833200a207bc19910c50246048819911f502464d4813f135603dc450809111f504760e585ef06021b62048c997000206344b9887f01fe099c048815f09b61364040800d07ed03de07b88fa81cb039408f40f793521c8c4b98125127e04fc4d58927106619540ca8185031a21fc450805f01ee03c44c080ff08da1a64220844302ae1f7408e85590842070418f41578b4a017c0d080ed0536350417e8c11040e069413a824f048e1a140bc40ed83aa03b207bc9a9024a24fc2d2834b073603fc1bf83731352049449f85a505ae26041c08051012e0edc11b85270ae209fc22887dd0b7609bc1b781e3015203dc103829b00e903de07b8156859f02e42114125892610b42d683691a5e0b441678a4b18f201dc305848a820f041c0924157826e055a286c859000225c227ec591119513a64228001125d126e24d896889b712a423644138882104a26cc1d903a616ea256c41b00d216ea254c31709520b1a12fc6690cca097a254c1d90b75126e34e88f0892b139424a4093841e024c431446b85ea32421fbc1d30b5503f61fb8466812303f4048407380e60242166c6f7012108e61668090814708e4051446395de02420d7c1af01210ace159809088af27ec04844379ad60242210cce90121106e322809080d301a4048400b801602421e6c3cd012107ee0fd809087ff0ffc048431d84720c72209c73f0121087e10f8090848b08e412241198472046208dc11b0121103666180908817256c04843f5952202421f8ccd101210fb6584809087af29cc04843938c3a02421c6c23912190e2611c877e86a308e46094341922a024219ac40d01210cce57f8090865f28a4048431794060242188c40b012101d603a8090843b087404842b5856a0242185c2390c410c1e303809085e71814048425384a6024203dc07b0121088e111809083c308e40f042b784720ada119c2390465098e13180908103020404842e78c32024211ac2390469097e12f809084cb099404842bb8c020242152c61301210a4630880908517185c04841d383a602420ecc1d9012108ee11d82f704350a2625f834104a219bc36d8ad70336160c001854106b6170439785cd00c20a54104426785fa0c2a12bc85512da000447a423f80b630b20bac05f036e081c0ba823f0da909265038090844f0a241c6421f8a6e2c1a0a3c3f309f904a610f8090819710dc26d86c1077e1a7c376863117ce2f7c22b8bbd0ad6311411384630f0e1d3c016814701961c7c5eb8128844b1a7c595405591f6015443140fd81fa03fc66882570b4d082e21685ad0cf907f629d88e511f223d450d824081db03b404841db9a3221c208bc5d30c2e304c32e40bf83c61932010c02110ad0136090883e8043008441f40458bca2cf2010c0ad032620e40ed88550552321c090885b015a20dc0108309008a20f44848a2d124a07f4048820b0efe2acc0268b190cba2b3c42881170c4a211463b8b8d071202fa105c5c90dc507f66b58916808b20dc090885b008a0b5430d41db8242076a056c6e10c3e02b20eec2a508d502b642d80ad107d04f6248851280e70bac51f813d0af20e34054807303b907e61c086a683b72d1442d41bb8c7e13cc2e8415d871e13fa089c5d30bd2156406bc1db012100de0ef83a914cd008641b812110b606ec41e811301ae2d141638855004202446b585b906462bfc66e4021838220dc090885b0546062401b855f1072321c428890904121794414820b049215240cf83ed004100de090803710b5035e41b812110b6035c022884a81af216441b81bb107a044c090885b0fd2210425f819b044a0244548875510a20d04128818901ae19d41338d67124a0c9c57540d7907a2a4442888370eaa12fc24e8437005e15ac35d81fd06a2178442a81f90a1a13644268a2d02ba035c42141f98a12108425487b3019607e2128c35715aa34aa112ca7705fa3044148858300e214b2089c0e301fe212c089822510b20bf44f9422581fe212c0718bbd02260c5c090885b0fd221045a288550546062455982250a4a10cc22c850b190e198a0ddc25110960a2c19b83f110b220e4090885b05360f9c04881bb10a90a2e12882d505ea0832128c8370242011442d412185ce02b4145883d061e048415d883701fe2e04426843f04a104860908859015a1b94379428b85aa02b4173828b012219140c98837060e1d5456185748517048442c82f305161b82179c1210dc6216215dc19301590a2e05786e5015a300c11c812110b20b9c2ff86090c1e) (ReplayFast.packedGroup 6 0x4c1ca887d01a6002c43a805d002e012e512885c802701e4044804b00ba21ec0058875002e147c2c086a110c605e44378865144a15142a18013038e0d2c1f4809501e2133c1c888710f7e3464064404b80ba21ec0058875002e147c2c0886302f2219402585450a86073c04ac3e906ba1c543cc87bf09a60bf4608408980ba002c43a85e5012a21e203cc07910f203dc43e817910de002c43a8863002e21ec02e849d011210fc356869b024a012c434848f07ba16a2092c1c9091a0e8402940f790c6005c43d805d02f221943f6810e80f3128c24e805d10c6025403c8ce710f901e63838078812b017400588750ba617bc134887c811312842518017001621d428f887b0d421a4c24f83bf00ba16040bc87ed10e2029404484b510fa11dc068809501a7174c2f2826910f102562a28543039e071c38c408989460efc24e805d10f6002c43a80170a3e1604431817910ca1fb404488790bca291c08781cf09aa1efc4d9854281130174005887510c618fc03c8a1510f901e636e85ff075d017643d886300ba21f4044817910de002c43a80170fda034c2f085ed106e025435b8c8d10ba01e407b8861024a0c24189813b091a124c43888691a3207340de86e6827705e443783ed0b5104960bc886f01ee218420d807910f6218c02e887d106e025400b86b7191a002c43a80d30bda176c04486a110ca1fb40ca86f109ae2bd443886b5091a121c66a82cb024a0ba207bc85d10f6218c02e887d106e025400b86b7191a002c43a80d30bda176c35088650fda11ac07b407982f221bc42e887b10c6017443e8837012a005c35b8c8d001621d406985ed0bb61a8443287ed088212b4430807901ef0c3c0b48aca812b21fc02e887d001621d406985ed0bb6178443d8863011205e443780170a3e160435088650fda1abc42e80f710c201e435e81950dae06145fb866d012a091c24f84a1094a1dcc353856905b608641bf81e305be0724184887115c20b4a07bc38701bb110425640d382f221bc43d886300ba21f40058875002e291c55581c110c20b1c18f822301a605e4437886310f6017443e800b10ea005c52381c1058e0c7c0d080e3106e147c2c085430696004c04488650fda1adc64686d307d203c4438885d032a1a14534835d0f321b3202ec0890dc60a4402e40d3921221fa02ec6e10cae21e40bc886f10f6002c43a80170a3e160443f8c03059a2ab4246849303b5002e02e800b051621f40bc886f05ce0bcc43684410ba6034c431831f1556218411c895e8017034c02e886302f221bc43d80170d42037443f80f70842035c18f85590aaa002c41b834b06d211942be88690276218418786c30de2135c42e805f03320e7c208801c827708e434d40f781a6218c0bc80f710dd0376069805d10c605e443780dd01ef14c418f40dd82f221bc21086af01ae002c34d40d380ba0fd2039c3330d5e0cbc1f682eb091201cc06e8a5c8143105c1cf408981ee20da02ec86301a6218c044887d05fa21ec00b817910ca1fb4087887900ba05e4437887f0c7e02840e4839900a5043e2c3808585460212050c87b18221a840bc886f10ca21c40cb88691a32163406686d70db61a2435d85f30142055c23c40cd949e19b41f18b1a80bb218c044887d05fa05e4437801710ca323c56586eb10f2127c250805d014321ec350817910de21c40cb80a510d10226431801710f61cd443c85870546195c5ba887e80bb10fc35a82d712be0c7a02bc08900ba312200bc85d0142015c21a801702f221bc43180cd10fa0bbc25586e10cce1b8a066c65510f605e443287ed05fa35046088309106e06640ca80cd10fe1bac1df80b88143015c21a801710c6074c42e81f1037e088c087813b10f9015e00b80a100ae04ee14886e28143217443e8057002e218c050810f90c201e415340a1906e05e4437831f079a106c3f2810f014216bc43640a185d605e443784a912220b1c0e083b710f6037409d82d30a720cd40f180a9036e10ac43485b5071e028433b410f82f221bc20d87e509520c84165833513ca0b942bc834110d902e635b869f02662b2c18986d1012a127c3ef86390dd9015e431817910de0c7c42e82c703820a6c41b817910de0c7c43d8d4903321bec434401782f221bc43188790172005c18f82c702f221bc42e805703c216ec16e4057854621ec2d081c1040205e400f81df10ea20a42f28045016616540cf81610766152200bc86310f202e402b886102a2005c21a810f058e06d41db8d8682a321ec0bc88650fda008c42e410f90fa218c43c80b900ae218441b810f0dc6066421a887902f221bc43d865714760edc2da81f1069a2174230838b0166172c43a405785e2015c42e410f886a05e4177886e81732174431887b10f205e443787ed0b420aa405c841b02a20b1c18b81c10fca0824063810f07ea08f443a410f82f221bc43c80b910c6054416382a910fa043c19b830905d2094c371423d8b4217843318161199a08f469e8ce082a3106c16280f9063e18ec1118646821f21e405c82d510c60aa443d85a1060a1e243c1887d0dc610dc2e9830710da198c32e849d021e2194315863107961054505410f8fda0b6441b40b990c2218c02b82a910f616840bc886f0fda0cc40a8830d0cc6104405c82b30d3e1b0c3788bdf09ae142404a86b10ed600746248493021d))))) (q (q (q (ReplayFast.packedGroup 6 0x12e410a8275049d06f603684768377129c0dd838a828f22444978089012e003c01181bd028e071425380510a7a0e2c1b389710ba617f4555819311fe233c27c800a838b24bc4b785a504ae0aa456785d300561b8c5fc41bd801e008c31281ad118a095a0a3c3df12de16940a381c5037a00aa0e2c96f0b4a022404b800f004610bc29d81e303a20d3412b837f082e2314567834504ee16dc3ca87810c79051e044828d05520a6c12b860d00a2051c33b41bd811208040e081bd1aea2fe20dec60b09a102264b7808912d2071412b8891037a099c4b841bd801e06f401141c5912202244b485e50b26003c41481cb002f291c00b40898112212a0aacaab05ea17b42ed8bf703120dc2044c08902a906f6383802a835f187c015415592e2003c011802b0332187a044c9690112095c0d786cb119d04ce1918022811300ac0078023033218fa007c089001e0ec400780cf024214ec35b86c90dca241c409802b0a2a1c4432a8891007e04cc36a85d3032a1b5c1f78089053635043638bb7034a0c4c33f800b119e1b9c3cc8361037a07140aa41bd900224ba044c00f0d9202bc372802b0e22195428a81bd042101b62838726801f22444b886e5007e076c0f9806d001e2acc331400f92e207b446780af0dca00fc0078969055e076c0f9806d016607f438d8907102602240e081d903a63524104857500b6031c19f841f1722151a044c97103da233c057800f12d20abc0f9806d016602220fec5e30cc607bc0e08089858e115c04441f3801e066415741db92e200ac00781db055d07be1f083e50a91003e4b880af03da233c39982570dc62e9430a88ff0776003c65a830907cd07b616a820c83b706641548a34837b095c015863f004604840d7c1af0111069e31f802280c70b442498369085a16b46978a4b0022018c34c8a5682bf13cc01140cb8966032a0a9c62909c103fe6cf88f681c312a423440c3996a002a05cc15f00150266428859710a902066a78b0f100d019e29881d713e1015649d85a3134100fe02a803f11ed015601f80230afa16942c785a100ce015404b88f503fa2394364836907fe2b345258b5905a201ac0a8405580ce16842c785a5007e15f447288eb11ea025c3458055087a17f45258081085a19dc21684eb07b60edc271857103e60e8c15b80990a060072040c8f509d623b401184df076e15c41bf822a80ab025c47a8acd006e23ac0118b5900aa020447c860908a611244014081812e00dc34586c9097e020202ac097159a2d6434588eb00461cdc47c8055000a1adc04b869f02720bb465a838906120edc571832c810323e45658afb048a174c1c684531005015639b88f9012e1a2c00584cb00a9019e2cd88f1007f008c2be80af0b4a163c2cd85a103da00fc49a89131322008c0a98995018602040ed8991004606f403382fd0d6e244c40f80af1a820c7436a8acb10a20fbc0ca80b880cf03741e68066810306f4489881f098a038418d800b11aa0f340d38363054a02043e940c380462654489881f01fe07bc28a823d098a0384312831b0016030c18888d483df008c0de8441076e124c2b9869a83b70c6c46a40ff837a11044ca83b701fe124c21685730b52068c24086670a2503fe48981bd098a0c6c00588d501fe341a0a9c1bd1322054c22085bf063e29541b586e30f0a0784163415382561b8a01fc023015e16842c785a50afa025c11c81ef007e24e44d185850bb2054a01fc023047207bc057858f012e00fc22f803703b500fe2c785a5127a132401f85ea8473008c0f78023015e163c04b83b703da11c42d085a50afa08e4474838b0ae2018c496824388821a6a11ec6b70d9d08e622f82391236209c32780e101ad08e632f85d309060ffa10ec737127907b601180af0b42166c2c785a50afa0874498897b102e25dc485809703da25fc2e18369144e0ffc525860b157a038416841ed804602bc2c7859b043a25dc2d085a5126214cc0f6421d804602bc2c785a10b36169410e81bd126a26442478535011609f40c987e31252002a10ec02303de10fc057858f05b907be05781ed811a1cc201fc03f012e076e0eb85bb0b69073e28688f8839319541e18cca838f0c5433a41bd91e20a044b441978a4217742a24179910a0004448416989d223920b1c5f711d9055e14d835111e9054647b80298052221209dc4db058e0d2c0e08260824b03fc00540f79072066444240e185fa0382076c36905a203b203fc5930b02226c1db80f7113e0494011863f00fe0a14441412581ee31fc44f40f78b261cdc44d40d38486008a048c1ef043a2c3a02ec3810199008e01188fb031a216a011c00b1352228406989ab00ba249c419885b0122269447d800112e6008c20640d390b6017447d800112e6058c044405d91f6017449f88a110b6024400089a512e62054064c1c1058e025607f8089831a002a03cc9c50015017647d899704ba22844d4885b0122269402589a910b602444d288a1055211342cd883300ba26ac0c6800b07e2271420d85750382031c11e820880bb26a442d80911142166c3708c0309261b8c21b85d3060e31e42208a4d0b520d2c54585be80970a7c2f281cb0b36291c32e80178bca072c0dc819f0426058418181ec80270be44da400b802621fc431800b10ea017463f887d002e1b8c2e9804a80270174005887510c6) (ReplayFast.packedGroup 6 0x49417e80390bde0a6c0e5824d017101d601c8001013202a2018c0ad10b1002e01c81b303c205dc22680010502215400281390242028c19a80750862002c06280b901b200c42ba4281889a000405681cf0bc22aac41e80a300ea04e400580b901b209f607d857483c306cc0f0817684ef069c0d682b3095509a613482a283c311340dac00502720c3405141b3863a05de09481ae80ab0154370408f8552023a054c2fd03960a6c04740a38146048405441318b8e171427f4039807223c2095c2a305d20abc19c823c82530494098409f8d360a9c120809e807304ac4c981b502ee225c14d8851093604a40cc8d4106120b5c44b8851058e07040ac80b91a9205cc01c893503c2124c0d984690d2e0b4a0dac851132a0074370819900a905de428819902ed04d609a82e482ef126c0958129026309dc26d84930651048613e812081470a04051412b831a2142094c1250935048609882ea8143017c05040a7846e0acc1c540a382520ba2039c48d0605007600e8073014606d40dd8125015e05dc37180a7058e174c22080dd038204ac15685b301720fec01c81ab0b7604842e2847f148e24d46a4889682ef06ec05782cb024a113439b832709520ab419b82f102ee220a193c32908d90c3e05386e2860f0c1c37140a380e600740da80a284a7025409041b5831a0482051c30f061206ec09282c70242070405188c91106205446c81990e6d028e09282c705d60ba4371813504a606d457b80a707121a5c21f80a305a501ce00e82cb03761b8c2e98493015e01cc090818d024a09dc163846f00fe1bd2171c48f0e1d0a4637086e305223012165c199024101ce0908199112e04840dd80af09261cdc3718b151322174c154865d0c5a15cc1db824b012a124c2b9846f00e60d8a0bbc8d501662362039c6fb0dc60b1c2e281b3069a0e94196401d80e624f444f8995037621640cc8177003a25fc0c68125156105de249844d015e02cc14a401d90b211c449e81990926268c216818d024a27ac00e815902ee0b2a14ac18d04ef0494070407390b2066405781bb113e216404a82c705c602bc193889f10b206540dd899500be0ed403988dd01ba106c41782c708d2070424688151a9225fc14a846d072202bc1a583790a8e0e7c1ef86870aee1b9a039c0af0d3e0c9c44f899510b2017c1da8391124606ec18786c3031a01cc3778125058e12a416b846d038207644bf834b06f220540db89ef09ca0f7c13b4329994e02e2193c3c7015d0c9609a8158801f000400742b382be08ec15943238e6e227a190c15f04761592182c2390609034e026800101a50c7642b800111ed034e57d88f88023069c069823d00210c4e0d38239056509c62cd82708023004411b427784ee28e43d341ef8272230a0f6c8f50e6e23e2005c0750015041e47b869f11c21ff42cd81cb1882065c0dc88f50e6e23e432185ef15f634c40f68259096e23942e082730ace1e7c08388ec8373072c2cd869f047e17945a9829f0372011453281ef17be30fa188c69f1772166c2f2829f17a2032c1de430d85be0c2e03a80b8844f0454113430582660a9a176c13300460ce41744139844601a409c82ec804704cc0114303887e03f420242f5826a200a0a4c05f029105760ae869a85e70d340af838a85cb04cc17542df81f603d440142278566089c157421987020a0c10c41f989ae057c66d88ec828b124c2878679028a19f20adc62503f206b20a2c3b90359020e0a28082828305140a0400b82b6002a0acc159001501d603a800a80f701ec00540fb81f6002a07ac0f5001504e609c800a826304c40054137826e002a09ac13500150b6e372850485a31b9438842cd8dca1942165c6e50a05008e382802285671bf401142af8e02008a153c6ff00450a8e3818022851713dc0114285888e008a140c325004509f6193802284d30ca4011425d89f6008a128c44b0045093e32480228483190401141ad835a008a11ec42f004508ee356802284731abc01142319a2e10ea115c6c1092905b6600816c84331aa4374421185fe0f22106c23b043107f634f86ec83e716842ae41ed898e094204ec6a90139076e35484fc8143167c05041d586761c5203fc59b00fd01162cb8044801b110c00641d18d6e1bba052c6a3014901ce03980ae812307540484037812e00da021c051008507162dd857a83770a04007408d811a003a0d7c00f11d5051e04b864f0c690456278802281131ad408a84f5090d015630f8022807f00fc02a81470112153c25382ef07150226120808919c5051e02a8857012e153c03180cf833223da044c6531a9e1abc0934055807e15f44d080550b16117c0338097085e00dc32f8d4f01ae16ec5bf89110e2e248418540738d3e2f12007c70d046225bc0678089001e008c4838813005618fc30f825712e2043c231832300e5033e0448097001e008c2178147006e033c34d832302ba115456c81ba82bb188c17540cf819e25c4007802300561c3430f40cf82ba095c4678089028e033c0d741bb83e21fda0d7c6bd0daa05ac2e9827a82bb233c01581470112025c4b7800f0046195425381ad02ba07ec295863f12860dfc1e789710d461af436b85b50866141c23a4147801e008c0a381bb035e25c20ddc92f028e003c01180890376095c448884b12de167c04480cf07ce059c154805f032a)) (q (ReplayFast.packedGroup 6 0x5a044c41b038901ee05c815900f60bd2025c04b0926009441c82951109012e01c889d1116166400580fd110e226c0128885008a012c1c5831b11060374039831f058e136c0e0834b0bf101ce0e985270956088c12f404b9136227441c888b0072002c07e8885004a01144498599110e113428f8381013a18cc02582ff0251012e34f8acb031a0332022c025091a10fc4eb80730b52022465381d3066a099201ac31f100500ae0dd8884804b00e401a80d9019600ac22680b30056113400580d90d3e00e406580350096011413881cb0caa107469e8261042617940b08d9318ee0a7c5bd859d03aa17040128767040500ae00580350caa00e42f280450056032c07f81af020e0132015c6b70d922c4c16d802a8197011407f8884808b011401c80350016040c0e582bf0099012e01a800b01b2195420e80cb0071011601a800b01b200e40228103006206e405940458206012c01c8035001631dc00e88e10ffa2394476804505c606ba081c00b003a2212065c6310525012e01c80d9006a002c63b81cb0caa107434f85e509be29940fe86311422040c5d34045806a0a7c01c81cb0016036432a841d0bca032c025831102c2084c2a483cb03e61264022835b0ee618c456d821b03061e92081c4990d1a11d41ec8b6e81d313fc09883d300fb0a1c16640358212040c07480390212002c1e1807d023203fc472811d007204242f7800b0d3e166457d80ff11c206bc35b8035024a0b5c47682c70382065c20485490a8a34f4336843306aa148c24f888508ee32ec11f868480fb0424005803900fa047618089f880fb04741c78035023206bc249812500fa146c4f5846f0d2e0d8c15084e2823b00e408485ef01fe0fe208cc0e9089a002c01c80350002041c0bc4109806a03f6005801d03d900d601a80fd020723d407fc00b18fe00e207ec0350016007447a4035806a063c07440ef8afe0c3a01ac0350d9200e40058c7f02a100d606c800b003a00e447c8119006a06bc442859b01de03fc1258102806b002c00e88f901b203a408c87fd11c21a7c01c80fd076e22142cd804b006a08fc0cb88e5071e03fc34d8433023a23b4685822b070a04240cf8674823b0edc2b0810392021b8a07fc51d1566151207ec11901b203be01c8ab3148d03a6026800a81b30f0c005404b897a17c402540cf84ba0502051c13901820b1a025c3570a7d002e02588850016066406c404b8146002c01c80d9019e03a4025819904a903a606c800b0332033c06c800b0072028c077818f0b361b8c2e9812501d103be06c800b031e06d4067c0d9019e002a074c4db0dea0b1a06cc0a3018b08e401040c181ea09f2051c0a30182066400540c18146002c0c78150814720e442c883f0146002c01c88410fd2215c2cd813f0326049418b82c703b215d409a81551079028e41c883f035e002c01c8857039e12fc1338221177e1fa441e826f05fe028c09c83d50615027e07e876e80ff132c075826c80fb0494234407585d6057c0b9406185be024c0f7401382f220e2005c013110a20e40c6800a802701840058013031a00c2030c01300c2002c03e807f00ea069c0c6885480eb004c01c807d0b3604fc0098061001601f403f818d00720bfc42087e910aa01d401e883d032206045fb8b9f0ad901fe01c82ff089a063403f83ad02660d2c059841b05d60fb406f884280ff040c41e407d80161f1c0094075847204cc18280dd035a0fb404f403d899a00f2030c013001600e40d78001006201d442a8857034e018400981af000200e4005807510aa00c417f84cb06fa13a421681a702be04f2030c2ff0b36132c1be80010fd221042fb8a9315ca1b5c36d80e901de0d5c2a086bb0d7a1ae40be86f9107a1cbc0c88061040a0c140f381ac80eb000401882ff0996030202ac24f04d1004e04c8039001601540d3801280ab00e4005883f00aa06bc03a8485007223dc2cd883f001601540d780c511da01fc25d87fd11ca01f402f81cb0bde084c072854902c21aaa062c15f0153123428b407f80ea00e4005883f00aa06bc47b859b023a121403ec00b007220fc02a81af00ea23b447b88e5071601fc03e815b062501f61458115066a051415d807c80ff01fc26b851680ff239403f80f90202200c20082770ede10cc212407f847211a45068433084a06b41a682c9054d01f615281aa80eb00e4005801391ea178447b883f00aa06bc05980131186106c09d80f91006088c09982e880ab132c075826d11ea069c54988ed02be23843fe806511ca124413688f511c21ff4032866111c9005e17c88c2801700e40058885107205e409282c7113a070400b807f00ea015444f407585fa07fa00bc00b107204a40bc400b8072002c0e580750b36005c14d8267006200040d780a90e6e069c09282d712fe1a8c03e8201127a078c249842d13d611bc234851306960d8c34b84d713de16c428040a9802e00e4005807504ce00c400080550166268a00bc0170133015447c4017807201d40058017034e0264242883f002e02642f7859b03962394512823d035a049416b838b036e0e9c5c64099834e17bc2cd81cb035e289411e81ad01322394216838f0cf60a3423e40998bde072c12c401782ae23d42cd81cb09c217bc00b407580aa269c005807503920c7442b81af090a00e407f893a80eb23dc0058075035e) (q (ReplayFast.packedGroup 6 0x130400c8097060229f456b85d30bd20d2c044c25700a20222054c4ff02b902163cc80ca80d700640d782bd010a01ac17e8150810b00640d782bd012e050c06b80b5023a05340a84067812e0504074404b8dc6029407d82c2803302cc0548019123e210419d833d0096019c47e8085189e221a054c0b3015103c619d833d012223f2054c0f1123e248c42080f7038a02a207bc02b031a2382078c01901670edc04b80b3014a03ec12582c2816706dc221817301360512050c41701420a7c1a58b4700fd02a619d833d029e23f444380918b4a313a042c8e9113623a41e24019803223e442c818d037100e6154893d01922d8a012c253058d006601280a9003223dc42b818d01ed006604b80b301c207c401c804b00ce113404888390fd2215400c8085107d024604b80b301c207c401c83b7012203c414282ef028d03c60f8809701c206fc05983b7024603c40a38251046604cc40884ec81ef04940d94039843e00e2059c097049502a601a82c701ca06ea01ac1010069024607b818f023d00e609181ab016601fa012c15b076e025c07c80e103e206fc04881c500721d7c1148025059a051a048c1f101c2013416883b7012e00ac0908091043e063c166801b028e068c05440f9809a056c07c81b9031a01bc47a41b9812e04940bc85b4807300e418d8c8f11b103e620d803d006b03e401a4179888605e2033c14100ce00dc0dd415b837201441db809701c2090c0ad41b9812e01440dc81ba838b0f0c02680f700d6047a0ddc5bb036d06e604580e501dd001e3178006836f0b74003406380c6001a0dac347000d02060408006807f00fc0034147828e001a033c067000d06ce65e800681db03b400340918122001a0d0cce3000d045e08b800681af035c003419f8416001a0cbc40b000d060e1c980068227044c003417f8e4a001a01bc037000d05f64af800682f307ac00341778bea001a005c00b08f505ce117800682c32d44003415b8a5e001a021c043000d056613d800682ab1754003414f8c9e001a0a2c5eb000d025e04b8006828707ec00341418752001a09fc217000d014602880068137026c003413d80160ae209dcccf000d0106020800682731eec003411b8236001a019c033000d04be0978006826b353c003413188a6001a094cd11000d048e1b7800682430f5c003411d98be001a08cc74b000d042653f8006820f2b34003410380161a0207fc00b0ce103f62fe800681f7180c00340ef8aae001a072c1df000d03860eb800681bb16b400340d986da001a065c00b06bd02ee00583608173182c00340b385ce001a052c615000d027e2a8800681170dcc00340898aa6001a03fc559000d01f62ad800680f7152c00340798a62001a039c68b000d01a6306800680cb0d94003405b86d2001a025c007047a025c02881ad046e0bbc34d838b08860a62022c1150882192a01ec3f5000d00e6461816b11e900ae00380d700f10096003809705dd002e29d800780160134003818f00160f0c003802500160a44015800b009a0664003402b8052001a00ac76709de016c1558c48801b05440c7804c800f002c00681bb11ee001c0128015001600340dd813905be01ea00ac00d000a005200ec1d901f60b1a00ac00b001a00aa003c00d001606ec442800b009a00340d78039037600540f680eb0316164c47c869f004a001c16a86e30ba60dd4623849d06ae05fc00bc7fd11c22b6c3c6865d052e1b1200ac00d001601340dd8885001a06bc265800b01d606ec3fe88e10d3e00e42cd807f15262bec12b88ed0bb617b4620806516b60dec22e88e504e6170437c834b0f3e0e0c00a400d80160f0c02580390b360034012812509520b1c26d81c10bf50036005804d031a012c0058069009a00e42cd801d0ffa1234476849311ca017c072808900fa23d41c58025007a005c20d8073100603e400684db02460f7c1a58d49036e0e7c05d826b0562108c3db8778807b012c0058069009a00e42cd801d0926239402f88e100fa009401e8c4b173e17043d9804509b60d2c167839e808b002c00e803900d22e7c625803d09260134071810101f201140d088028113017c01c859b0016147c04e8a9f1a5a18cc0f383550d560d3c34884e50149020e0e281010a3501a6005804d031a0094025801d0016013434f8039013e022403e859b11c21ff447a8069002e230c625803d173e020c045818b17e219d2045c69f062a18dc0e8408391ea1ff447086b70d3e022c2408cfb11da189427381d10316071a034c02501c20b14044841b00720374034822308ce0d2c2df851f0a86174c1248263056a020a04fc01d0016013401c802501c2027c0718101002e0714625803d173e068404a80458072012c5ce807d0b36238447a88e50b82011402f87b311da039416786ab073d01f600e8039004a02cc00e80390bc2002c35b8a59029e2bea00ec00b003a23e40f686550072009418380b9091a124c1c588ed11ca16cc54b8527076e01f434c80ee80fb124c246838b0016050c03e827e8173002c00e88f9004a07b402580e1020203e440184130dc616fc2e980b880d30f44034409f804a038408081c503a60374111809e817300e42cd800b0c5a291c0fb8c74813f0094233809f194e098a057c21d1271012e012800b0072012c442801d015e178451e82ff0167049409d401785fe) (ReplayFast.packedGroup 6 0x6e1208312803300240d3842d003202e407e801b0355006621680dd034e067c3398241049e0adc05e801b00322d6200dc1150a31004e00088f511ee20fc004801100c6014c472832111da0e0411c888501220d2c00980b901fa06ac220817d006a11b2009c001107e018c472800900a60c84442805f047223b40d38119002601ec07080e50b761a6a009c139006a0b1a008c83f031e23dc00482550051003600688f5107e002400881af031e07b40d380ab041e058c461823b02be04cc15740118002221447a806911ee20fc008806300a6239406b808e802300340c7883e801b002412a88f5005600440e74009809a00340c68013001a002447a888500de23e400083c30b0e18b400d4013801a01340c6800d0012013447a8885002606bc012817f039d00961e1818f006d004e00088f502fe23e435b818f1782135c009801d892603b4041401380020f0c2c387fd0d4a014c472871300fa23b2006c009009a003400e800f055a005401280130596227c0108038804b0134004800d003a003c00a89a303320084036401d80020f0c47a88850c5a161c0ab801311f2006e08b86e2802b049416386e302f2027c236401380020f0c2c3862d09c10036000800907861a9401581af011a095c3fe862d0b0e05fc0e782d10d6e07440fe830909ae035c00a801300520b1c04980c111861e3411680c30226006c1f985188013000402683c30d4a195401281af011a23843fe800d03da1adc009858f001203ac26581650b7a062c0178afb08b20c040d480ff0d1a18cc0fe856903a205c40f4831880130004012808d11c206bc1e180130ffa013432a800d03da00442c786b70d4a00ec0b4817503d2079c00e80e3029229a40048683034a02c459883810ac61a4c0688046807700940d780dd003a038c060807901c203bc1a5845b13d210cc0da8162803b009404683c300260b1c0d980e500860012008c1af01ae01a4074803d002a00740088093018201fc1bb803b1186088c1e88182804b000432a804d07860034031805708e60094057808500be094c01e829b01920822012c057009a00340318025031a01b600083c3009a11cc17e8a3d0be6304456586b7191a1134352812505ae010402e8073032a2edc03688c90462234202ec001110e222c02e8892804b009402b4065831a00aa02bc00107860134006806300a61cdc32a88e111f223942c6888500be025c03288ed070234b40e6834b010e049402b4097800222141e1800d009a018c472805301ae01a4047c03d0002017c2c6803502720d2c696806511d90036165800c804b035c012400d801a058447c400d809a0664364800c80cb1ad435f806505ad022600083db044d021e1f0830118222e7c32d87b1059d01060928041036605e416385ab08d90216191889a80fb000402f862d1ae20e0455d806702160a0c1d58d8a80e703c4420406b869610e2033c001084a1a340ed406581c60412030c0d5080d015e0bc846c809701c40428428806f000426586b716e2089457d81710bae179c07580ab02d9009e00082390a9900862498125027d006603283fc802b03a403c801d0691004606b806901ba04c403e80d90685000600c8001063a25ba004c28f05390006000800900320edc04b8021002605a402f85a502c2095c0bf804b0dc6055c05a8117040e0e2c05f4009828200040db8433003206bc1db80970042003c02581270252026c07189c301dd000600c81cf0002002400c8097035e132c00a801104ae0d4c06b80cb002f132c62b81090b79005600c8001002600241db8097000a04cc0db80150286035c16382eb17f2057406d817b019e04aa00ac019016606ba004c019012e06bc0e7804d099603ac0698acb0602035c0844001802a00640d781cf0026005c0088257004e05a401b8001025e0aa44208008806f0064009801104ae05a42d083b7012e20fc030805f02ae13840b584b90c4a230c0f182f30045009e00c80150026005c0e7801104ae16840d780f5004e00040978841011e1b540e086bd107a0a2405140278282006400985a1076e025c030816b02ae230c27081330c4a02a200bc019039e06bc04b8151097e00040978a7d0ba62b5c1a581130111005634f8019011a06bc0e7804d11c21ff435b8057004e00540b485a500be00dc12b8be900c205ac0ab870b0bd206c40ee8153042a12dc37c801701ce0522030c01900a306bc06b8061058d00de2d286b70d3e0edc04b805100e605d40f1827f065a0dfc312809103a20d2c13a80ef038202da00ac69f003206bc0e7804d004e1adc04687fd11c20e4401b82570b422fa407a80d3096e019c0b5815703ca1e340a986310cb617043d88015010e107a033c141003206bc04b80d700ce00f40778c8302c500de01b81410032009c1db809700e610b4083806b048a029c07081f1090204c43af801b0cce068c28c406b806e050400c81cf147a174c0028131014d015e00c806b039d00262d0833715fa160c00481670cb60f2c3ab876b00ae067205bc69f1a9202dc5ef868281b303640ec807c81eb174c2f48158814b029436e40c181820b7a074c0f50079032e071803c814f006404680438082200a013c0271109010607a83248023025c0d68051034e029c216804100860042053c23d012e06b40d380a6816b1064222817680cf050c03381588167)))) (q (q (ReplayFast.packedGroup 5 0x213400b8b9f10720bec0c8818100261b5c26686c70bbe09e4033401780020044001800b0062210422687e9002a043c42a8063108a00240298321109a0e042c680ad025e1a8460880cd10721b5c6a0868702ce02c426e86b0802b000400586a10006004401880ad025e1fa44208009003a00ac0298845173e0c844268381107206440c080150756084200ac00107021634350813d0d0e1ae404e825b03d2091a008c00b031a002c001844d024a00ac0108041002a0b5c1e78011127a23744bf889f0002017c005829b070216344178bf70d9a1e640d28d2d073a0f8405d40118002002c00a802b000601041e780090042049416b844d0d423044239801100e60a6c6a081a5032a061400b805f1a920d640b7821500921b3416c85290e3e100c009877105820bdc36b820d05c21c2200bc0010d4206546088809119224c435e82f717ee070c36b85f30d221a140de4011800211cc350805d13ea220a001c0030326002a001c00d0006005442c4003800200343f4884100560494005844d0d42002417e810f10aa00444228bc70b1a304441c819b1a82062400986d700d6000a009c0010d0e1af426e84028007000400581890fd22104261850b0006196433a8397073e1d0c3a3875317ee13741c08059025a1a3c346810d01e60182008c001024a016c55880dd00ee00cc0aa846c801b0664005c00d0caa20fc00480110032002c00981af01d6005c47c89db014a006c0448b5901f61b7200dc0090471005e18085bc802700040058019002223dc0068587107e2384004801311f20c042f486d50db61a2435c86bb099a17043d98017072222140f2818b083d005e00088f70b0e1a84470805311ca0c8410c88ec8017004400480990002003441f800b035e006407580d700221954004820f0156005c46181630d2a057c176400b8002035c00888f7001a161c32a86a1107e00242268885003a014c472804f0642017c08d819711da34b455d8b5907020d2c1f0849d08820454258828301de002c06f801f000d004e00480128033000400888f7001a161c32a8009110a004c47c801902ae05ac27088c30c4a08e4099802300ea009a00cc02b00a1004e4ed86e0802320fc0c7800111ee20fc00685870caa1ff4470888502a205fc0d881570022070407080e5047e080440181e903ce031c38e818709dd0046000800911c200440d788f7110a20fc006858702a205fc11c865502ae0b1c07180c1177a01e40be80a10866116c5cb81030dc61e5408b86270cb5004641f818f002a0542006c00111ea002400881a7002606bc0068239003205a402981f900aa006c28c84970862109c0a589bb0355) (ReplayFast.packedGroup 3 0x36001800d10ad0016001800b10ae019400740038006002c0078009000a03140e740058002002c001800f0fd206bc3508009002a20e42c78d4102ce00146b9819100250016001800b001e20e400a80051a82059c0d786c9025e01c4420858318220f2c3c7865b0eae004400481110339001616a8004802b002c001800f01ae0054051800510710056005800f0d9204bc0d780cb0b790046000800b0d42000c00786c9025e1fa442081af001212fc1f58ad7163e038c016803d009616340cd88391a82062400940038002002c0088003015a04bc01887e9108211343508009002a043c608885500c6014c42283210b1a)) (q (ReplayFast.packedGroup 2 0x25400080090006004449d800d00a60c844be801300be002c01f8ccb13420634000800904720e040018041000a068400a8699088604d454c807e802b04ec2364005800200340048239000a000c1ed8441022a05f423684b100aa08d4045813703ea0202009c00311390046005800d031a0082007c00f10ad) (q (ReplayFast.packedGroup 1 0x4449d800d00a60c844be80130472001432a804f00be16241c08007002a055454c846e800f00340048441022a011452a84b1011604dc00340058016) (ReplayFast.packedGroup 0 0x2c001800f0006215c00580950016063400080090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462740 : (runProg 6 (evenMask 217) (s2462740,get4 s2462740 0) p2462740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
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
  intro h16 h44 h58 h64 h90 h91 h92 h94 h110 h122 h125 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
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
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2462740 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3911,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),Z2783⟩,⟨⟨Z293,(R Z3980 u84 84),Z293,Z293⟩,(R u71 Z1169 71),Z2209,(R u57 Z2920 57)⟩,⟨⟨(R u90 Z486 90),Z4082,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1520,Z2433,(R Z3260 u125 125)⟩,⟨⟨(R u16 Z761 16),Z4146,(R u16 Z761 16),(R u16 Z761 16)⟩,Z1773,Z2649,Z3559⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3928,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1053,Z2034,Z2803⟩,⟨⟨(R u71 Z328 71),(R Z3998 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1196,(R u37 Z2281 37),(R u57 Z3001 57)⟩,⟨⟨Z599,(R Z4098 u124 124),Z599,Z599⟩,(R u91 Z1591 91),(R u57 Z2493 57),Z3322⟩,⟨⟨Z811,(R Z4162 u124 124),Z811,Z811⟩,Z1845,Z2665,Z3645⟩⟩,⟨⟨⟨Z87,(R Z3946 u76 76),Z87,Z87⟩,Z1091,(R u121 Z2096 121),Z2834⟩,⟨⟨(R u71 Z367 71),Z4016,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1254 57),Z2342,(R u57 Z3117 57)⟩,⟨⟨(R Z647 u69 69),Z4114,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u37 (R u1 Z1678 1) 37),Z2560,Z3390⟩,⟨Z864,(R u37 Z1876 37),(R u37 Z2719 37),Z3746⟩⟩,⟨⟨⟨Z163,Z3964,Z163,Z163⟩,(R Z1126 u94 94),Z2147,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z436 u89 89),(R Z4065 u96 96),(R Z436 u89 89),(R Z436 u89 89)⟩,(R Z1472 u157 157),Z2389,(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125)⟩,⟨⟨Z705,Z4130,Z705,Z705⟩,Z1737,Z2607,Z3489⟩,⟨(R Z913 u84 84),(R u37 Z1906 37),Z2764,Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3915,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),Z2790⟩,⟨⟨(R u7 Z305 7),(R Z3986 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1175 71),Z2220,(R u57 Z2924 57)⟩,⟨⟨Z500,Z4086,Z500,Z500⟩,Z1553,(R u16 Z2444 16),Z3293⟩,⟨⟨(R u16 Z768 16),(R Z4150 u124 124),(R u16 Z768 16),(R u16 Z768 16)⟩,Z1799,Z2653,Z3603⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3932,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1060,Z2052,Z2808⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4004,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1200,(R Z2299 u173 173),(R u57 Z3013 57)⟩,⟨⟨(R Z620 u5 5),Z4102,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u91 Z1597 91),(R u57 Z2506 57),Z3327⟩,⟨⟨(R u1 Z821 1),(R Z4166 u124 124),(R u1 Z821 1),(R u1 Z821 1)⟩,Z1855,Z2676,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3950 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1099 u150 150),(R u121 Z2109 121),Z2841⟩,⟨⟨(R u1 Z389 1),Z4053,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u92 (R u91 Z1372 91) 92),Z2347,Z3158⟩,⟨⟨(R u16 Z656 16),Z4118,(R u16 Z656 16),(R u16 Z656 16)⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2567 u58 58) u178 178),Z3427⟩,⟨Z876,(R u37 Z1885 37),(R u101 Z2736 101),Z3754⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3968,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u7 Z1132 7),(R (R Z2166 u110 110) u122 122),Z2892⟩,⟨⟨Z447,(R Z4069 u96 96),Z447,Z447⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2404,Z3226⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4134,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,Z1752,(R Z2616 u179 179),Z3501⟩,⟨Z924,(R u37 Z1910 37),Z2768,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3920,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1032,Z2011,Z2794⟩,⟨⟨(R u7 Z315 7),(R Z3990 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1184,Z2254,(R u57 Z2928 57)⟩,⟨⟨(R u91 Z531 91),Z4090,(R u91 Z531 91),(R u91 Z531 91)⟩,Z1562,Z2467,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u16 Z772 16),Z4154,(R u16 Z772 16),(R u16 Z772 16)⟩,Z1818,Z2657,Z3612⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3936,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1072 u69 69),Z2057,Z2815⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4008,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,Z1206,(R (R Z2325 u110 110) u125 125),(R u121 Z3039 121)⟩,⟨⟨Z628,Z4106,Z628,Z628⟩,(R u16 Z1609 16),(R u121 Z2523 121),Z3372⟩,⟨(R Z833 u145 145),Z1865,(R (R Z2698 u84 84) u124 124),Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3954 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1108,Z2124,Z2856⟩,⟨⟨(R u1 Z401 1),Z4057,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u92 (R u91 Z1377 91) 92),Z2353,Z3178⟩,⟨⟨(R Z677 u142 142),Z4122,(R Z677 u142 142),(R Z677 u142 142)⟩,Z1726,Z2586,Z3445⟩,⟨(R Z889 u26 26),(R u101 Z1891 101),(R Z2748 u125 125),Z3769⟩⟩,⟨⟨⟨Z284,Z3972,Z284,Z284⟩,(R u7 Z1143 7),Z2170,Z2903⟩,⟨⟨(R Z461 u26 26),(R Z4073 u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,Z1502,Z2411,(R (R Z3234 u64 64) u191 191)⟩,⟨⟨(R u7 Z725 7),Z4138,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1757,Z2641,Z3519⟩,⟨(R u91 Z958 91),(R u37 Z1915 37),Z2772,(R Z3899 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3924,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1046 u5 5),Z2029,Z2798⟩,⟨⟨(R u71 Z320 71),(R Z3994 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1191,(R (R Z2274 u76 76) u124 124),(R u121 Z2942 121)⟩,⟨⟨(R u16 Z547 16),Z4094,(R u16 Z547 16),(R u16 Z547 16)⟩,(R Z1574 u27 27),(R (R Z2485 u80 80) u110 110),Z3317⟩,⟨⟨(R u16 Z777 16),Z4158,(R u16 Z777 16),(R u16 Z777 16)⟩,(R (R Z1840 u44 44) u164 164),Z2661,Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3940 u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,(R u57 Z2074 57),Z2829⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4012,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,(R (R Z1230 u84 84) u96 96),Z2336,(R u57 Z3110 57)⟩,⟨⟨Z635,Z4110,Z635,Z635⟩,Z1659,Z2537,Z3384⟩,⟨(R u65 Z849 65),Z1869,(R u37 Z2706 37),Z3696⟩⟩,⟨⟨⟨Z157,(R Z3958 u76 76),Z157,Z157⟩,Z1115,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2863⟩,⟨⟨(R u65 Z418 65),Z4061,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1452,Z2383,(R (R Z3183 u58 58) u190 190)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z4126 u124 124),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,Z1730,(R Z2592 u122 122),Z3470⟩,⟨(R u90 Z907 90),(R u101 Z1899 101),Z2757,Z3818⟩⟩,⟨⟨⟨Z289,Z3976,Z289,Z289⟩,(R u7 Z1149 7),(R (R Z2194 u44 44) u171 171),Z2909⟩,⟨⟨(R u90 Z476 90),(R Z4077 u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,Z1510,Z2420,Z3247⟩,⟨⟨(R u71 Z749 71),Z4142,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1761,Z2645,Z3550⟩,⟨Z973,(R u101 Z1938 101),Z2777,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3912,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z993 u148 148),(R u37 (R u7 Z1971 7) 37),Z2784⟩,⟨⟨(R Z295 u69 69),(R Z3983 u84 84),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1171 71),Z2214,(R u57 Z2921 57)⟩,⟨⟨(R Z488 u76 76),Z4083,(R Z488 u76 76),(R Z488 u76 76)⟩,(R Z1521 u26 26),Z2434,(R Z3261 u125 125)⟩,⟨⟨(R u16 Z762 16),Z4147,(R u16 Z762 16),(R u16 Z762 16)⟩,Z1787,Z2650,Z3560⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3929,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1054,Z2035,Z2804⟩,⟨⟨(R u71 Z330 71),Z4001,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1197,(R u37 Z2284 37),(R u57 Z3002 57)⟩,⟨⟨Z605,Z4099,Z605,Z605⟩,(R u91 Z1592 91),(R u57 Z2497 57),Z3323⟩,⟨⟨(R u1 Z814 1),Z4163,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1846,Z2666,Z3651⟩⟩,⟨⟨⟨Z88,(R Z3947 u76 76),Z88,Z88⟩,Z1094,(R u121 Z2100 121),Z2836⟩,⟨⟨(R u71 Z370 71),(R Z4050 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1256 u26 26) u27 27),Z2343,(R u57 Z3118 57)⟩,⟨⟨(R Z651 u69 69),Z4115,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2562 u58 58) u178 178),Z3415⟩,⟨Z865,(R u37 Z1879 37),(R Z2722 u181 181),Z3749⟩⟩,⟨⟨⟨Z164,(R Z3965 u96 96),Z164,Z164⟩,(R Z1127 u94 94),Z2152,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z440,(R Z4066 u96 96),Z440,Z440⟩,(R Z1473 u157 157),Z2392,(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125)⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4131,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,Z1749,Z2610,Z3491⟩,⟨Z917,(R u37 Z1907 37),Z2765,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3916,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1023,(R u101 (R u71 Z1997 71) 101),Z2791⟩,⟨⟨(R u7 Z306 7),(R Z3987 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1177,Z2222,(R u57 Z2925 57)⟩,⟨⟨(R Z514 u27 27),Z4087,(R Z514 u27 27),(R Z514 u27 27)⟩,Z1555,(R u16 Z2450 16),Z3298⟩,⟨⟨(R u16 Z769 16),Z4151,(R u16 Z769 16),(R u16 Z769 16)⟩,Z1813,Z2654,Z3604⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3933 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1064,Z2053,Z2810⟩,⟨⟨Z334,Z4005,Z334,Z334⟩,Z1201,(R u101 Z2313 101),(R u121 Z3036 121)⟩,⟨⟨(R Z621 u5 5),Z4103,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u91 Z1598 91),Z2511,Z3328⟩,⟨⟨(R u1 Z823 1),Z4167,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1858,Z2679,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3951 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1100 u150 150),Z2112,Z2843⟩,⟨⟨(R u1 Z392 1),Z4054,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u92 (R u91 Z1373 91) 92),Z2348,Z3166⟩,⟨⟨(R u16 Z663 16),Z4119,(R u16 Z663 16),(R u16 Z663 16)⟩,Z1712,Z2571,Z3430⟩,⟨Z877,(R u37 (R Z1888 u5 5) 37),(R u101 Z2738 101),Z3756⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3969,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R u7 Z1135 7),(R Z2167 u122 122),Z2896⟩,⟨⟨Z453,(R Z4070 u96 96),Z453,Z453⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2406,Z3231⟩,⟨⟨(R u7 Z719 7),Z4135,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1753,(R Z2618 u179 179),Z3505⟩,⟨(R Z938 u27 27),(R u37 Z1911 37),Z2769,(R Z3896 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3921,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1034,Z2023,Z2795⟩,⟨⟨(R u7 Z316 7),(R Z3991 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1186,Z2260,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u91 Z535 91),Z4091,(R u91 Z535 91),(R u91 Z535 91)⟩,Z1563,(R Z2482 u110 110),(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u16 Z774 16),(R Z4155 u124 124),(R u16 Z774 16),(R u16 Z774 16)⟩,Z1822,Z2658,Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3937,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1073 u69 69),Z2064,Z2817⟩,⟨⟨(R u7 Z340 7),Z4009,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1212,Z2330,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z629,Z4107,Z629,Z629⟩,(R u16 Z1614 16),(R u121 Z2525 121),Z3373⟩,⟨(R u65 Z840 65),Z1866,(R (R Z2699 u84 84) u124 124),Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3955 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1109,Z2126,Z2858⟩,⟨⟨(R u1 Z405 1),Z4058,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u91 (R Z1393 u89 89) 91),Z2354,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z683,Z4123,Z683,Z683⟩,Z1727,(R Z2588 u122 122),Z3446⟩,⟨(R u90 Z895 90),(R u101 Z1895 101),Z2753,Z3810⟩⟩,⟨⟨⟨Z285,Z3973,Z285,Z285⟩,(R u7 Z1145 7),Z2188,Z2906⟩,⟨⟨(R Z466 u26 26),(R Z4074 u96 96),(R Z466 u26 26),(R Z466 u26 26)⟩,Z1503,Z2414,(R (R Z3235 u64 64) u191 191)⟩,⟨⟨(R u71 Z742 71),Z4139,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1758,Z2642,Z3524⟩,⟨(R u91 Z961 91),(R u101 Z1932 101),Z2773,(R Z3900 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3925,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1049 u5 5),Z2030,Z2799⟩,⟨⟨(R u71 Z321 71),(R Z3995 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1193,(R (R Z2275 u76 76) u124 124),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u16 Z551 16),Z4095,(R u16 Z551 16),(R u16 Z551 16)⟩,(R Z1578 u27 27),(R (R Z2487 u80 80) u110 110),Z3318⟩,⟨⟨(R u16 Z778 16),(R Z4159 u124 124),(R u16 Z778 16),(R u16 Z778 16)⟩,(R (R Z1842 u44 44) u164 164),Z2662,Z3637⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3941 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1083,(R u57 Z2076 57),Z2830⟩,⟨⟨(R u7 Z344 7),Z4013,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1233 u84 84) u96 96),Z2339,(R u57 Z3111 57)⟩,⟨⟨Z637,(R Z4111 u124 124),Z637,Z637⟩,(R u37 (R u1 Z1666 1) 37),Z2541,Z3385⟩,⟨(R u65 Z853 65),(R u37 Z1873 37),(R u37 Z2710 37),Z3742⟩⟩,⟨⟨⟨Z158,(R Z3959 u76 76),Z158,Z158⟩,Z1121,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u65 Z422 65),(R Z4062 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1469 u157 157),Z2385,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z4127 u124 124),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,Z1732,(R Z2593 u122 122),Z3472⟩,⟨(R u90 Z908 90),(R u101 Z1901 101),Z2758,Z3820⟩⟩,⟨⟨⟨Z290,(R Z3977 u124 124),Z290,Z290⟩,(R u71 Z1158 71),(R (R Z2195 u44 44) u171 171),Z2910⟩,⟨⟨(R u90 Z483 90),(R Z4078 u96 96),(R u90 Z483 90),(R u90 Z483 90)⟩,Z1514,Z2427,Z3257⟩,⟨⟨(R u71 Z751 71),Z4143,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1762,Z2646,Z3551⟩,⟨Z980,(R u101 Z1941 101),Z2778,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3913,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),Z2786⟩,⟨⟨(R Z296 u69 69),(R (R Z3984 u84 84) u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1172 71),Z2217,(R u57 Z2922 57)⟩,⟨⟨Z493,Z4084,Z493,Z493⟩,(R Z1525 u26 26),Z2435,(R Z3263 u125 125)⟩,⟨⟨(R u16 Z764 16),Z4148,(R u16 Z764 16),(R u16 Z764 16)⟩,Z1788,Z2651,Z3598⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3930,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1056,Z2049,Z2806⟩,⟨⟨(R u71 Z331 71),(R Z4002 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1198,(R u37 Z2285 37),(R u57 Z3010 57)⟩,⟨⟨Z609,Z4100,Z609,Z609⟩,Z1594,(R u57 Z2499 57),Z3324⟩,⟨⟨(R u1 Z817 1),Z4164,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1847,Z2667,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3948 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1097 u150 150),(R u121 Z2102 121),Z2837⟩,⟨⟨(R Z386 u80 80),Z4051,(R Z386 u80 80),(R Z386 u80 80)⟩,(R u92 (R u90 Z1328 90) 92),Z2345,(R u57 Z3123 57)⟩,⟨⟨Z652,Z4116,Z652,Z652⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2563 u58 58) u178 178),Z3424⟩,⟨Z868,(R u37 Z1880 37),(R u101 Z2729 101),Z3752⟩⟩,⟨⟨⟨Z180,Z3966,Z180,Z180⟩,(R Z1128 u94 94),Z2158,Z2886⟩,⟨⟨Z441,(R Z4067 u96 96),Z441,Z441⟩,Z1487,Z2394,Z3211⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4132,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,Z1750,Z2613,Z3496⟩,⟨Z918,(R u37 Z1908 37),Z2766,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3918,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1025,(R u101 (R u71 Z1999 71) 101),Z2792⟩,⟨⟨(R u7 Z311 7),(R Z3988 u84 84),(R u7 Z311 7),(R u7 Z311 7)⟩,Z1182,Z2250,(R u57 Z2926 57)⟩,⟨⟨(R Z518 u27 27),Z4088,(R Z518 u27 27),(R Z518 u27 27)⟩,Z1556,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3304⟩,⟨⟨(R u16 Z770 16),Z4152,(R u16 Z770 16),(R u16 Z770 16)⟩,Z1814,Z2655,Z3610⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3934 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1067,Z2054,Z2811⟩,⟨⟨(R u7 Z335 7),Z4006,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1202,(R u101 Z2317 101),(R u121 Z3037 121)⟩,⟨⟨(R Z623 u5 5),Z4104,(R Z623 u5 5),(R Z623 u5 5)⟩,(R Z1603 u96 96),(R u121 Z2516 121),Z3351⟩,⟨(R u1 Z825 1),Z1861,Z2685,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3952 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1102 u150 150),Z2117,Z2850⟩,⟨⟨(R u1 Z395 1),Z4055,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u92 (R u91 Z1374 91) 92),Z2349,Z3167⟩,⟨⟨(R u16 Z664 16),Z4120,(R u16 Z664 16),(R u16 Z664 16)⟩,Z1723,Z2579,Z3441⟩,⟨Z880,(R u101 Z1889 101),(R u101 Z2742 101),Z3757⟩⟩,⟨⟨⟨Z247,Z3970,Z247,Z247⟩,(R u7 Z1137 7),(R (R Z2168 u110 110) u122 122),Z2899⟩,⟨⟨Z455,(R Z4071 u96 96),Z455,Z455⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2408,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨(R u7 Z722 7),Z4136,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1754,(R Z2619 u179 179),Z3506⟩,⟨(R Z943 u27 27),(R u37 Z1912 37),Z2770,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3922,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,Z2025,Z2796⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3992 u84 84),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1187,(R (R Z2272 u76 76) u124 124),(R u121 Z2936 121)⟩,⟨⟨(R u91 Z538 91),Z4092,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1568,(R (R Z2483 u80 80) u110 110),(R (R Z3315 u96 96) u124 124)⟩,⟨⟨(R u16 Z775 16),Z4156,(R u16 Z775 16),(R u16 Z775 16)⟩,Z1831,Z2659,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3938,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1074 u69 69),(R u57 Z2067 57),Z2821⟩,⟨⟨(R u7 Z341 7),Z4010,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1224,Z2332,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z631,Z4108,Z631,Z631⟩,(R u16 Z1620 16),(R u121 Z2529 121),Z3380⟩,⟨(R u65 Z843 65),Z1867,Z2700,Z3691⟩⟩,⟨⟨⟨Z141,(R Z3956 u76 76),Z141,Z141⟩,Z1112,Z2135,Z2859⟩,⟨⟨(R Z410 u137 137),Z4059,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1447,Z2355,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4124,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z1728,(R Z2589 u122 122),Z3449⟩,⟨Z897,(R u101 Z1896 101),Z2754,Z3811⟩⟩,⟨⟨⟨Z287,Z3974,Z287,Z287⟩,(R u7 Z1146 7),(R (R Z2191 u44 44) u171 171),Z2907⟩,⟨⟨(R u90 Z472 90),(R Z4075 u96 96),(R u90 Z472 90),(R u90 Z472 90)⟩,Z1504,Z2415,(R (R Z3236 u64 64) u191 191)⟩,⟨⟨(R u71 Z745 71),Z4140,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1759,Z2643,Z3525⟩,⟨(R Z966 u84 84),(R u101 Z1934 101),Z2774,Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3926,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1050,Z2031,Z2800⟩,⟨⟨(R u71 Z322 71),(R (R Z3996 u84 84) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1194,Z2276,Z2999⟩,⟨⟨(R u16 Z557 16),Z4096,(R u16 Z557 16),(R u16 Z557 16)⟩,(R Z1579 u27 27),Z2488,Z3319⟩,⟨⟨(R u16 Z780 16),Z4160,(R u16 Z780 16),(R u16 Z780 16)⟩,(R (R Z1843 u44 44) u164 164),Z2663,Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3944 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1087,(R u57 Z2080 57),Z2832⟩,⟨⟨(R u71 Z363 71),(R Z4014 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1234 u84 84) u96 96),Z2340,(R u57 Z3112 57)⟩,⟨⟨Z641,Z4112,Z641,Z641⟩,(R u37 (R u1 Z1672 1) 37),Z2547,Z3386⟩,⟨(R u65 Z856 65),(R u37 Z1874 37),(R u37 Z2712 37),Z3743⟩⟩,⟨⟨⟨Z160,(R Z3960 u84 84),Z160,Z160⟩,(R Z1123 u94 94),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u65 Z424 65),Z4063,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1470 u157 157),Z2386,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4128,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1734,Z2594,Z3475⟩,⟨Z909,(R u101 (R Z1904 u69 69) 101),Z2760,Z3823⟩⟩,⟨⟨⟨Z291,Z3978,Z291,Z291⟩,(R u71 Z1161 71),Z2198,Z2911⟩,⟨⟨Z484,Z4079,Z484,Z484⟩,Z1515,Z2430,(R Z3258 u125 125)⟩,⟨⟨(R Z754 u80 80),(R Z4144 u124 124),(R Z754 u80 80),(R Z754 u80 80)⟩,Z1763,Z2647,Z3555⟩,⟨Z982,(R Z1957 u110 110),Z2780,(R Z3909 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3914,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),Z2788⟩,⟨⟨(R u7 Z304 7),(R Z3985 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1174 71),Z2219,(R u57 Z2923 57)⟩,⟨⟨Z497,Z4085,Z497,Z497⟩,(R Z1526 u26 26),(R u16 Z2439 16),Z3292⟩,⟨⟨(R u16 Z765 16),Z4149,(R u16 Z765 16),(R u16 Z765 16)⟩,Z1791,Z2652,Z3599⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3931,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1058,Z2051,Z2807⟩,⟨⟨(R u71 Z332 71),Z4003,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1199,(R u37 Z2291 37),(R u57 Z3011 57)⟩,⟨⟨Z618,Z4101,Z618,Z618⟩,Z1595,(R u57 Z2503 57),Z3325⟩,⟨⟨(R u1 Z819 1),(R Z4165 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,Z1852,Z2674,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3949 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1098 u150 150),(R u121 Z2106 121),Z2839⟩,⟨⟨Z387,Z4052,Z387,Z387⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2346,(R u57 Z3124 57)⟩,⟨⟨(R u16 Z653 16),Z4117,(R u16 Z653 16),(R u16 Z653 16)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2565 u58 58) u178 178),Z3425⟩,⟨Z871,(R u37 Z1883 37),(R u101 Z2732 101),Z3753⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3967,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1129,(R (R Z2164 u110 110) u122 122),Z2887⟩,⟨⟨Z444,(R Z4068 u96 96),Z444,Z444⟩,(R (R Z1494 u89 89) u94 94),Z2401,Z3225⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4133,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,Z1751,(R Z2615 u179 179),Z3500⟩,⟨Z921,(R u37 Z1909 37),Z2767,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3919,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1028,(R u101 (R u71 Z2000 71) 101),Z2793⟩,⟨⟨(R u7 Z314 7),(R Z3989 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1183,Z2251,(R u57 Z2927 57)⟩,⟨⟨(R Z519 u27 27),Z4089,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1557,Z2466,(R Z3311 u124 124)⟩,⟨⟨(R u16 Z771 16),Z4153,(R u16 Z771 16),(R u16 Z771 16)⟩,Z1817,Z2656,Z3611⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3935,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1070 u69 69),Z2055,Z2813⟩,⟨⟨(R u7 Z338 7),Z4007,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1205,(R u101 Z2320 101),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z626,Z4105,Z626,Z626⟩,Z1608,(R u121 Z2519 121),Z3353⟩,⟨(R u1 Z830 1),Z1864,(R (R Z2697 u84 84) u124 124),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3953 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1105,Z2122,Z2855⟩,⟨⟨(R u1 Z398 1),Z4056,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 (R u91 Z1375 91) 92),Z2351,Z3168⟩,⟨⟨(R u16 Z668 16),Z4121,(R u16 Z668 16),(R u16 Z668 16)⟩,Z1724,Z2583,Z3443⟩,⟨Z883,(R u101 Z1890 101),(R u101 Z2745 101),Z3767⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3971,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1139 7),(R (R Z2169 u110 110) u122 122),Z2900⟩,⟨⟨Z458,(R Z4072 u96 96),Z458,Z458⟩,(R (R Z1499 u89 89) u125 125),Z2409,(R (R Z3233 u64 64) u191 191)⟩,⟨⟨(R u7 Z723 7),(R Z4137 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1755,Z2633,Z3517⟩,⟨(R u91 Z954 91),(R u37 Z1913 37),Z2771,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3923,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1044 u5 5),Z2028,Z2797⟩,⟨⟨(R u71 Z319 71),(R Z3993 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1189,(R (R Z2273 u76 76) u124 124),(R u121 Z2937 121)⟩,⟨⟨(R Z541 u76 76),Z4093,(R Z541 u76 76),(R Z541 u76 76)⟩,Z1569,(R (R Z2484 u80 80) u110 110),(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R u16 Z776 16),Z4157,(R u16 Z776 16),(R u16 Z776 16)⟩,(R (R Z1839 u44 44) u164 164),Z2660,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3939 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1075 u69 69),(R u57 Z2070 57),Z2824⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4011,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,(R (R Z1229 u84 84) u96 96),Z2335,(R u57 Z3106 57)⟩,⟨⟨Z632,Z4109,Z632,Z632⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2532 121),Z3382⟩,⟨(R u65 Z847 65),Z1868,(R u37 Z2703 37),Z3694⟩⟩,⟨⟨⟨Z155,(R (R Z3957 u76 76) u124 124),Z155,Z155⟩,Z1114,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2862⟩,⟨⟨(R u65 Z415 65),Z4060,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1449,Z2382,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4125,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,Z1729,(R Z2591 u122 122),Z3469⟩,⟨(R u90 Z899 90),(R u101 Z1898 101),Z2755,Z3816⟩⟩,⟨⟨⟨Z288,Z3975,Z288,Z288⟩,(R u7 Z1148 7),(R (R Z2193 u44 44) u171 171),Z2908⟩,⟨⟨Z473,(R (R Z4076 u96 96) u124 124),Z473,Z473⟩,Z1509,Z2418,Z3246⟩,⟨⟨(R u71 Z746 71),Z4141,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1760,Z2644,Z3545⟩,⟨Z971,(R u101 Z1937 101),Z2776,Z3902⟩⟩⟩,⟨⟨⟨⟨Z35,Z3927,Z35,Z35⟩,Z1051,Z2033,Z2802⟩,⟨⟨(R u71 Z327 71),(R Z3997 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1195,(R u37 Z2278 37),(R u57 Z3000 57)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z4097 u124 124),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u91 Z1590 91),(R u57 Z2490 57),Z3321⟩,⟨⟨(R u16 Z782 16),Z4161,(R u16 Z782 16),(R u16 Z782 16)⟩,(R (R Z1844 u44 44) u164 164),Z2664,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3945 u76 76) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1089,(R u121 Z2093 121),Z2833⟩,⟨⟨(R u71 Z364 71),Z4015,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1253 57),Z2341,(R u57 Z3116 57)⟩,⟨⟨Z644,Z4113,Z644,Z644⟩,(R u37 (R u1 Z1677 1) 37),Z2551,Z3388⟩,⟨(R Z859 u89 89),(R u37 Z1875 37),(R u37 Z2716 37),Z3745⟩⟩,⟨⟨⟨Z161,Z3961,Z161,Z161⟩,(R Z1124 u94 94),Z2145,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u65 Z431 65),Z4064,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1471 u157 157),Z2388,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z4129,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,Z1735,Z2606,Z3488⟩,⟨(R u90 Z910 90),Z1905,Z2762,Z3824⟩⟩,⟨⟨⟨Z292,Z3979,Z292,Z292⟩,(R u71 Z1167 71),Z2203,(R u57 Z2919 57)⟩,⟨⟨(R u90 Z485 90),Z4080,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1516,Z2432,(R Z3259 u125 125)⟩,⟨⟨(R u16 Z759 16),Z4145,(R u16 Z759 16),(R u16 Z759 16)⟩,Z1765,Z2648,Z3557⟩,⟨(R (R Z991 u28 28) u148 148),Z1958,Z2781,(R Z3910 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462740 ok2462740)
