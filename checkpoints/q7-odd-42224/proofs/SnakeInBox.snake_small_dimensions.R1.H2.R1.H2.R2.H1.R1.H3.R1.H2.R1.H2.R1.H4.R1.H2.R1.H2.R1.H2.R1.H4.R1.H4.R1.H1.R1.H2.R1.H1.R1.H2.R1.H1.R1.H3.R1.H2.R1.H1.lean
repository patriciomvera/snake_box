import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 647175) (lf 286725) (lf 286725)) (lf 90673421238059478307651620) (lf 12544200349672429731860) (lf 1085497268139327664)) (node (node (lf 14026940557) (lf 123157382692916) (lf 14026940557) (lf 14026940557)) (lf 12550824083) (lf 9224371956933029675162) (lf 16980476124)) (node (node (lf 102814874558611) (lf 2031811) (lf 102814874558611) (lf 102814874558611)) (lf 140200686117051) (lf 1013430876934635680) (lf 3440927)) (node (lf 8338730055520019054755) (lf 1053962173398220994) (lf 16040960235) (lf 3539287))) (node (node (node (lf 13221568645) (lf 2064391) (lf 13221568645) (lf 13221568645)) (lf 7449468971) (lf 1761367) (lf 2056419)) (node (node (lf 3556941843) (lf 125356540198966) (lf 3556941843) (lf 3556941843)) (lf 11437260579116744491030) (lf 123709890863261) (lf 70927023743073)) (node (node (lf 720662262378037388) (lf 16107823216) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115624206496) (lf 13134568226422340206628) (lf 3424565)) (node (lf 125906229436579) (lf 15906611405) (lf 132507057873069) (lf 3539301))) (node (node (node (lf 9195012228) (lf 125354795368476) (lf 9195012228) (lf 9195012228)) (lf 3288719405) (lf 9076798001593970114710) (lf 16712130775)) (node (node (lf 117108525670533) (lf 131953878499386) (lf 117108525670533) (lf 117108525670533)) (lf 16644489396) (lf 69825364451415) (lf 3482023)) (node (node (lf 12819112095) (lf 126458199326806) (lf 12819112095) (lf 12819112095)) (lf 55531042086981) (lf 108203214782563847118798918) (lf 3309885)) (node (lf 56628540137507) (lf 53331750395921) (lf 1957999) (lf 3457393))) (node (node (node (lf 1302673) (lf 123156845821996) (lf 1302673) (lf 1302673)) (lf 3691421747) (lf 123159866687700) (lf 8255266875)) (node (node (lf 118209782145171) (lf 17047224446) (lf 118209782145171) (lf 118209782145171)) (lf 33539064438813) (lf 53332689952801) (lf 3490067)) (node (node (lf 123708011454623) (lf 131956831289446) (lf 123708011454623) (lf 123708011454623)) (lf 12101532535098593296452) (lf 7047274597) (lf 3260747)) (node (lf 58827831877675) (lf 5704933395) (lf 9372026984762365821102) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 14227767303) (lf 1335429) (lf 1335429)) (lf 97318390292621) (lf 121510599237843) (lf 974899)) (node (node (lf 7674638256168252833928) (lf 16644472884) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387141674136125476) (lf 53332555767885) (lf 69826438225983)) (node (node (lf 981886983952621714) (lf 17047249022) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911309487) (lf 6778806307) (lf 3227943)) (node (lf 6778298403) (lf 6241755205) (lf 16040943787) (lf 3375457))) (node (node (node (lf 11074183301) (lf 94568469331996) (lf 11074183301) (lf 11074183301)) (lf 11879702699) (lf 103367511432038939215151126) (lf 1859763)) (node (node (lf 3557007381) (lf 16912924726) (lf 3557007381) (lf 3557007381)) (lf 11437512784544503480342) (lf 139103053717661) (lf 3227907)) (node (node (lf 990879889489035404) (lf 2064591) (lf 990879889489035404) (lf 990879889489035404)) (lf 680003) (lf 130307766132963) (lf 3359031)) (node (lf 125906229436549) (lf 663631) (lf 139104396091621) (lf 3457383))) (node (node (node (lf 42334217707533) (lf 16912711708) (lf 42334217707533) (lf 42334217707533)) (lf 7583703057) (lf 5973401685) (lf 17114783927)) (node (node (lf 954862087519248530) (lf 1572931) (lf 954862087519248530) (lf 954862087519248530)) (lf 94905178124558541550665754) (lf 140202833862875) (lf 3178765)) (node (node (lf 14966579355) (lf 139652339056726) (lf 14966579355) (lf 14966579355)) (lf 97926681115943859833552900) (lf 128108608643271) (lf 3342661)) (node (lf 819750800901554310) (lf 62128917192721) (lf 69826572574823) (lf 3359091))) (node (node (node (lf 1433735) (lf 16644407340) (lf 1433735) (lf 1433735)) (lf 3959873587) (lf 1794139) (lf 16980599003)) (node (node (lf 2214780949) (lf 14228676692) (lf 2214780949) (lf 2214780949)) (lf 34638576148527) (lf 70925010214945) (lf 3375385)) (node (node (lf 123708011454609) (lf 16644964464) (lf 123708011454609) (lf 123708011454609)) (lf 1477237858288402502) (lf 7584161893) (lf 3539277)) (node (lf 129204227498147) (lf 14430150867) (lf 70926084202545) (lf 11543085063)))) (node (node (node (node (lf 1335443) (lf 15033491552) (lf 1335443) (lf 1335443)) (lf 1062946280693907620) (lf 121510599237829) (lf 811091)) (node (node (lf 10134659219) (lf 12886392886) (lf 10134659219) (lf 10134659219)) (lf 1387141674136010772) (lf 139103322218715) (lf 115457138711704186097745982)) (node (node (lf 85837127663781805736280084) (lf 14362992726) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551866527) (lf 15772459235) (lf 3457321)) (node (lf 3557072901) (lf 100344827939109294114897932) (lf 62129722712165) (lf 3490145))) (node (node (node (lf 1105927) (lf 12886179868) (lf 1105927) (lf 1105927)) (lf 11745452199) (lf 122610110881991) (lf 8523800679)) (node (node (lf 5704687637) (lf 13087752250) (lf 5704687637) (lf 5704687637)) (lf 12819292327) (lf 9298167940976811344028) (lf 3293443)) (node (node (lf 4228112411) (lf 125358553464916) (lf 4228112411) (lf 4228112411)) (lf 1728707) (lf 130307497435301) (lf 3506487)) (node (lf 1026919682161262724) (lf 1712335) (lf 139104396091565) (lf 3457387))) (node (node (node (lf 42334217805837) (lf 102266124582956) (lf 42334217805837) (lf 42334217805837)) (lf 106114751766673) (lf 6510288981) (lf 16712130793)) (node (node (lf 2080563219) (lf 14228652116) (lf 2080563219) (lf 2080563219)) (lf 138001528610971) (lf 140202699612375) (lf 3211535)) (node (node (lf 1318945) (lf 16644833376) (lf 1318945) (lf 1318945)) (lf 954875284410613892) (lf 9076870068535266394278) (lf 3408201)) (node (lf 1333122667527847972) (lf 132505178579089) (lf 132507192090855) (lf 3187075))) (node (node (node (lf 927837191354318982) (lf 102266661453876) (lf 927837191354318982) (lf 927837191354318982)) (lf 12282405043) (lf 6376087579) (lf 17114816699)) (node (node (lf 153937533730836) (lf 15033983072) (lf 153937533730836) (lf 153937533730836)) (lf 69823216705567) (lf 106390194929471083827036192) (lf 3490073)) (node (node (lf 11208532131) (lf 17047683198) (lf 11208532131) (lf 11208532131)) (lf 1695949) (lf 132506789404901) (lf 3473749)) (node (lf 1417261) (lf 14430134419) (lf 111225344864161882050265136) (lf 12214255623)))) (node (node (node (node (lf 1089541) (lf 16107044871) (lf 1089541) (lf 1089541)) (lf 1062946280693858444) (lf 990910679573217428) (lf 2056439)) (node (node (lf 12013723795) (lf 13893025846) (lf 12013723795) (lf 12013723795)) (lf 99517749035156) (lf 123709890928845) (lf 1148555360443678910)) (node (node (lf 121506840682651) (lf 15302516836) (lf 121506840682651) (lf 121506840682651)) (lf 9371806279240076607646) (lf 15772442787) (lf 3391789)) (node (lf 55528357404677) (lf 14027432077) (lf 62129722466349) (lf 3391845))) (node (node (node (lf 1122439) (lf 13892812828) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 8191327264458147414166) (lf 7986798647)) (node (node (lf 99516339626131) (lf 117660227125306) (lf 99516339626131) (lf 99516339626131)) (lf 16711606453) (lf 69825498701915) (lf 3416479)) (node (node (lf 6375858207) (lf 16913170516) (lf 6375858207) (lf 6375858207)) (lf 6778626117) (lf 1062975421309026468) (lf 3522875)) (node (lf 6912532515) (lf 1712209) (lf 130307497500845) (lf 3342703))) (node (node (node (lf 95118293049477) (lf 11543371820) (lf 95118293049477) (lf 95118293049477)) (lf 864788446912544912) (lf 123709622509781) (lf 2056315)) (node (node (lf 5838725143) (lf 15436611686) (lf 5838725143) (lf 5838725143)) (lf 1126004372998013082) (lf 9371954918371161129118) (lf 3326223)) (node (node (lf 6509830173) (lf 131956697071716) (lf 6509830173) (lf 6509830173)) (lf 98531217821735768159698950) (lf 9076870067985174806694) (lf 3539273)) (node (lf 162734700625956) (lf 1080978823360118928) (lf 140203907735727) (lf 3383707))) (node (node (node (lf 5436219409) (lf 12080242740) (lf 5436219409) (lf 5436219409)) (lf 12550856883) (lf 16846135515) (lf 139105000063196)) (node (node (lf 50031738724379) (lf 15436636262) (lf 50031738724379) (lf 50031738724379)) (lf 11732696719070832476190) (lf 8302034753247350751392) (lf 3277083)) (node (lf 11476983971) (lf 1925327) (lf 131957033582820) (lf 3408215)) (node (lf 59926672416805) (lf 51132995625029) (lf 1085498367919587536) (lf 1572871))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1695751) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 90673421184014633310388236) (lf 12544182333624451366932) (lf 1007735)) (node (node (lf 11879587985) (lf 125356405981236) (lf 11879587985) (lf 11879587985)) (lf 6863008549520194945170) (lf 1810525) (lf 2089087)) (node (node (lf 120409073885339) (lf 2064451) (lf 120409073885339) (lf 120409073885339)) (lf 140200686117047) (lf 1859683) (lf 3522847)) (node (lf 1351717) (lf 1679437) (lf 16846266603) (lf 3539291))) (node (node (node (lf 10000375941) (lf 2064519) (lf 10000375941) (lf 10000375941)) (lf 4228243495) (lf 65427317907527) (lf 2056403)) (node (node (lf 5704425491) (lf 126456051843126) (lf 5704425491) (lf 5704425491)) (lf 11437512784544503578662) (lf 139103322218653) (lf 3162371)) (node (node (lf 990879889489084564) (lf 2031695) (lf 990879889489084564) (lf 990879889489084564)) (lf 1597507) (lf 13134550210374361710628) (lf 3473717)) (node (lf 99517413499013) (lf 14832738445) (lf 139104127639781) (lf 3359079))) (node (node (node (lf 1155085) (lf 126454307012636) (lf 1155085) (lf 1155085)) (lf 7583703087) (lf 1777753) (lf 16712130743)) (node (node (lf 117110136348821) (lf 16644522042) (lf 117110136348821) (lf 117110136348821)) (lf 1531963) (lf 52232909938719) (lf 3514795)) (node (node (lf 14966595743) (lf 131955757547606) (lf 14966595743) (lf 14966595743)) (lf 46734412128261) (lf 108203214782563847118798886) (lf 3277119)) (node (lf 56628540203047) (lf 7584096337) (lf 62129856929895) (lf 3482023))) (node (node (node (lf 1433745) (lf 125355869110316) (lf 1433745) (lf 1433745)) (lf 3959857203) (lf 136354006221012) (lf 8255135803)) (node (node (lf 118209782210711) (lf 647235) (lf 118209782210711) (lf 118209782210711)) (lf 33538661785629) (lf 70925010329633) (lf 3211543)) (node (node (lf 106113677893777) (lf 16644882534) (lf 106113677893777) (lf 106113677893777)) (lf 1477229061658427460) (lf 7584161895) (lf 3293515)) (node (lf 10994736874783114616866) (lf 6107619411) (lf 9372022478413690945710) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 14228185172) (lf 1597573) (lf 1597573)) (lf 97318390243469) (lf 119311307530437) (lf 1007715)) (node (node (lf 1204243) (lf 16912908340) (lf 1204243) (lf 1204243)) (lf 1387141674136125460) (lf 53332555767837) (lf 115457138711704186634747998)) (node (node (lf 1286173) (lf 14227767375) (lf 1286173) (lf 1286173)) (lf 105015911309471) (lf 7181492323) (lf 3375401)) (node (lf 3557138469) (lf 7315497029) (lf 15772442795) (lf 3408225))) (node (node (node (lf 13221666949) (lf 98966515908636) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 103367511405016791359471638) (lf 1728691)) (node (node (lf 5704491029) (lf 139650191573046) (lf 5704491029) (lf 5704491029)) (lf 93696104730988573316399126) (lf 139103053652125) (lf 3252619)) (node (node (lf 2214846487) (lf 17047347326) (lf 2214846487) (lf 2214846487)) (lf 811075) (lf 128108474425541) (lf 3408183)) (node (lf 810742502000967812) (lf 647239) (lf 132507057823949) (lf 3506535))) (node (node (node (lf 24740957888517) (lf 139648446742556) (lf 24740957888517) (lf 24740957888517)) (lf 106114751783085) (lf 6510288983) (lf 16577781975)) (node (node (lf 954862087049461892) (lf 1597632) (lf 954862087049461892) (lf 954862087049461892)) (lf 94905178124557991190806554) (lf 140202833862871) (lf 3195149)) (node (node (lf 12819095703) (lf 125359358771296) (lf 12819095703) (lf 12819095703)) (lf 125908377247941) (lf 131407277777095) (lf 3211591)) (node (lf 3288653861) (lf 101553901350691461298487312) (lf 69826572574767) (lf 3539315))) (node (node (node (lf 1433759) (lf 16912842796) (lf 1433759) (lf 1433759)) (lf 3691405347) (lf 6376104027) (lf 16980598971)) (node (node (lf 1261056276323024916) (lf 14362001475) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 34638576148511) (lf 106390194929471084095537232) (lf 3408153)) (node (node (lf 1008911880453079184) (lf 16913399920) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1477237858288402500) (lf 7584161893) (lf 3178833)) (node (lf 129205167038635) (lf 14698586323) (lf 70926084186161) (lf 11543830572)))) (node (node (node (node (lf 1597587) (lf 15301927012) (lf 1597587) (lf 1597587)) (lf 8707655931444491223180) (lf 121510599237781) (lf 811059)) (node (node (lf 10403094675) (lf 12214362166) (lf 10403094675) (lf 10403094675)) (lf 12148170917) (lf 139103053766869) (lf 115457138711701987074490430)) (node (node (lf 85837127663781805736230924) (lf 15033172047) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200551833775) (lf 15369789603) (lf 3506473)) (node (lf 6778429477) (lf 14027432133) (lf 59930565189677) (lf 3514795))) (node (node (node (lf 188423) (lf 10469531676) (lf 188423) (lf 188423)) (lf 12819226795) (lf 119311441649815) (lf 8523800663)) (node (node (lf 46731190509573) (lf 12482895930) (lf 46731190509573) (lf 46731190509573)) (lf 12819292311) (lf 9298167940976408625308) (lf 3326211)) (node (node (lf 6375596059) (lf 126458065109076) (lf 6375596059) (lf 6375596059)) (lf 1859779) (lf 1062977070778040516) (lf 3522871)) (node (lf 1026919682631049348) (lf 1695943) (lf 132507057627309) (lf 3211631))) (node (node (node (lf 9887797112474236461060) (lf 12886310956) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 132504104607917) (lf 6510288981) (lf 16712130777)) (node (node (lf 3691175955) (lf 14362869846) (lf 3691175955) (lf 3691175955)) (lf 855786745484361882) (lf 140202699612319) (lf 3244303)) (node (node (lf 2214846493) (lf 16913268832) (lf 2214846493) (lf 2214846493)) (lf 1026932878448541828) (lf 8781695141208057757862) (lf 3424585)) (node (lf 1333122667527847972) (lf 132506252353681) (lf 140203907735787) (lf 3219847))) (node (node (node (lf 1187857) (lf 12886376500) (lf 1187857) (lf 1187857)) (lf 12550840499) (lf 104576584825608357357961242) (lf 16846250171)) (node (node (lf 1269787) (lf 15301640259) (lf 1269787) (lf 1269787)) (lf 69823216672815) (lf 106390194929469984315408416) (lf 3522841)) (node (node (lf 11476967587) (lf 17047715966) (lf 11476967587) (lf 11476967587)) (lf 1794253) (lf 136904835916005) (lf 3490133)) (node (lf 26941055131685) (lf 14698569875) (lf 111225898279995991730552880) (lf 12214919222)))) (node (node (node (node (lf 4630618117) (lf 16107233392) (lf 4630618117) (lf 4630618117)) (lf 3288719399) (lf 972894631594852500) (lf 2023651)) (node (node (lf 14161207443) (lf 116560447045686) (lf 14161207443) (lf 14161207443)) (lf 1499191) (lf 139103322218709) (lf 1148555360443547838)) (node (node (lf 86322065875085) (lf 15435874383) (lf 86322065875085) (lf 86322065875085)) (lf 12953575601) (lf 1876069) (lf 3457325)) (node (lf 55528894275589) (lf 14832738501) (lf 59930162339885) (lf 3424613))) (node (node (node (lf 1237127) (lf 116558702215196) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 9076798002144061571222) (lf 7986667575)) (node (node (lf 117108525670547) (lf 123157785346106) (lf 117108525670547) (lf 117108525670547)) (lf 16711688375) (lf 69825498701911) (lf 3424517)) (node (node (lf 86441664369572614550798358) (lf 139652204838996) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 6778691653) (lf 1062977070777794724) (lf 3178813)) (node (lf 3691372583) (lf 6510223437) (lf 139104127393965) (lf 3375473))) (node (node (node (lf 112711552966797) (lf 13892943916) (lf 112711552966797) (lf 112711552966797)) (lf 1080961229026328720) (lf 136903762043093) (lf 8523833451)) (node (node (lf 5838921751) (lf 16107700336) (lf 5838921751) (lf 5838921751)) (lf 1126002723126591642) (lf 9371950412022486253726) (lf 3375377)) (node (node (lf 6509830161) (lf 16644866148) (lf 6509830161) (lf 6509830161)) (lf 963883583311200390) (lf 1908841) (lf 3162443)) (node (lf 1400875) (lf 1728595) (lf 140203773485287) (lf 3408255))) (node (node (node (lf 10035389090458612408332) (lf 13893009460) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 12282388643) (lf 14832853147) (lf 16980590828)) (node (node (lf 10404224882845128286226) (lf 16107044931) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115691405495) (lf 1013431976714764448) (lf 3391773)) (node (lf 12013854883) (lf 1794243) (lf 136355549880548) (lf 3424599)) (node (lf 59927477755949) (lf 46734814781461) (lf 1085498367919587504) (lf 1572999))))) (node (node (node (node (node (lf 1106053) (lf 1105999) (lf 1106053) (lf 1106053)) (lf 90673421238057828838834188) (lf 12544200348022960848916) (lf 974947)) (node (node (lf 14027071633) (lf 126455917625396) (lf 14027071633) (lf 14027071633)) (lf 1482805) (lf 53332555817045) (lf 69827243663455)) (node (node (lf 120409073868947) (lf 2064579) (lf 120409073868947) (lf 120409073868947)) (lf 140200686117039) (lf 6913040483) (lf 3359011)) (node (lf 3020202019) (lf 5436448837) (lf 15906726059) (lf 3277151))) (node (node (node (lf 11074117765) (lf 17046683655) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 65426780905495) (lf 2056371)) (node (node (lf 46732801122323) (lf 131953610063926) (lf 46732801122323) (lf 46732801122323)) (lf 11437512784544503578646) (lf 139103053717709) (lf 3187075)) (node (node (lf 990879889489084556) (lf 2031823) (lf 990879889489084556) (lf 990879889489084556)) (lf 565315) (lf 13134568224772871192612) (lf 3506485)) (node (lf 125906229502117) (lf 15906480269) (lf 130307900350637) (lf 3408231))) (node (node (node (lf 24740152582149) (lf 131951865233436) (lf 24740152582149) (lf 24740152582149)) (lf 3288702993) (lf 53332287348821) (lf 17114783975)) (node (node (lf 117110136283269) (lf 16912957498) (lf 117110136283269) (lf 117110136283269)) (lf 34638576050203) (lf 105784551419033653416149022) (lf 3522821)) (node (node (lf 10671579287) (lf 16644751446) (lf 10671579287) (lf 10671579287)) (lf 55530505150469) (lf 108203214755541699262988326) (lf 3350935)) (node (lf 88859811120685952352403462) (lf 6510223377) (lf 69826572574827) (lf 3506545))) (node (node (node (lf 1695889) (lf 126455380754476) (lf 1695889) (lf 1695889)) (lf 3557187619) (lf 136354476007638) (lf 17114833147)) (node (node (lf 819742003734659206) (lf 1695811) (lf 819742003734659206) (lf 819742003734659206)) (lf 1423171021246398492) (lf 53332555735073) (lf 3227927)) (node (node (lf 123705863938193) (lf 16913317990) (lf 123705863938193) (lf 123705863938193)) (lf 1477237857751449668) (lf 7584161895) (lf 3342667)) (node (lf 102816082665643) (lf 5839151123) (lf 1974385) (lf 10469212167)))) (node (node (node (node (lf 1204359) (lf 14362402902) (lf 1204359) (lf 1204359)) (lf 130303739076749) (lf 121510330785941) (lf 1007699)) (node (node (lf 1812127763) (lf 139650057355316) (lf 1812127763) (lf 1812127763)) (lf 1387137825643986964) (lf 53332555702301) (lf 115457138711704186634747966)) (node (node (lf 51129505521677) (lf 14228774996) (lf 51129505521677) (lf 51129505521677)) (lf 140200551866551) (lf 6913024035) (lf 3408169)) (node (lf 3020201989) (lf 5167947789) (lf 9224444023324234498218) (lf 3440993))) (node (node (node (lf 13221798021) (lf 100066027552796) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 103367511432038939215052822) (lf 1126035161941164210)) (node (node (lf 3556941829) (lf 12886425658) (lf 3556941829) (lf 3556941829)) (lf 12282388647) (lf 9298167940976811344076) (lf 3260675)) (node (node (lf 4228128799) (lf 117661971955796) (lf 4228128799) (lf 4228128799)) (lf 1614019) (lf 130307766132933) (lf 3424567)) (node (lf 1026919682631049378) (lf 778319) (lf 132507057823917) (lf 3539303))) (node (node (node (lf 42333143932933) (lf 98967589650476) (lf 42333143932933) (lf 42333143932933)) (lf 132503030849709) (lf 6510288983) (lf 16577781943)) (node (node (lf 954862087519248516) (lf 1572943) (lf 954862087519248516) (lf 954862087519248516)) (lf 105015911276699) (lf 123710025162911) (lf 3326221)) (node (node (lf 14966579351) (lf 126458870415456) (lf 14966579351) (lf 14966579351)) (lf 125907840311429) (lf 128108608413863) (lf 3342663)) (node (lf 7046750245) (lf 132506252353741) (lf 69826438291503) (lf 3252619))) (node (node (node (lf 1695903) (lf 139649520484396) (lf 1695903) (lf 1695903)) (lf 3691405331) (lf 6241869907) (lf 17114816747)) (node (node (lf 153937533648916) (lf 14362894422) (lf 153937533648916) (lf 153937533648916)) (lf 69823216705591) (lf 106389051217826615441096736) (lf 3424537)) (node (node (lf 1335331) (lf 139654083887216) (lf 1335331) (lf 1335331)) (lf 647245) (lf 860261) (lf 3375445)) (node (lf 1053937981860438178) (lf 14295916691) (lf 111225898279995991999184976) (lf 12080021511)))) (node (node (node (node (lf 1597603) (lf 15435874311) (lf 1597603) (lf 1597603)) (lf 1062946280693907596) (lf 121510330671253) (lf 679987)) (node (node (lf 12013707411) (lf 13087719478) (lf 12013707411) (lf 12013707411)) (lf 12148170901) (lf 121510733455517) (lf 115457101795695841518534718)) (node (node (lf 88521223397525) (lf 15034081376) (lf 88521223397525) (lf 88521223397525)) (lf 140200551833759) (lf 15772475619) (lf 3522857)) (node (lf 6778298373) (lf 14832771277) (lf 62129722662989) (lf 3539297))) (node (node (node (lf 319495) (lf 13087506460) (lf 319495) (lf 319495)) (lf 16040452267) (lf 122609976631495) (lf 8523800631)) (node (node (lf 46732801187861) (lf 13893058618) (lf 46732801187861) (lf 46732801187861)) (lf 9076653868811560468630) (lf 1826911) (lf 3350935)) (node (node (lf 4228112407) (lf 131955623329876) (lf 4228112407) (lf 4228112407)) (lf 1613893) (lf 1062977070778040484) (lf 3359035)) (node (lf 1368103) (lf 1827023) (lf 139104127590605) (lf 3260783))) (node (node (node (lf 9887797121271134814221) (lf 11543273516) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 132503030833297) (lf 729173) (lf 16712016089)) (node (node (lf 5838659603) (lf 15033958496) (lf 5838659603) (lf 5838659603)) (lf 1126004372998078634) (lf 140202699579551) (lf 3260687)) (node (node (lf 6509830175) (lf 139653010145376) (lf 6509830175) (lf 6509830175)) (lf 1630279) (lf 9076843046387410583718) (lf 3457353)) (node (lf 162734700544036) (lf 1080987069898670284) (lf 140203907735783) (lf 3416479))) (node (node (node (lf 3288604689) (lf 12080144436) (lf 3288604689) (lf 3288604689)) (lf 12148170915) (lf 14967087323) (lf 16846119099)) (node (node (lf 32437673631771) (lf 15302418532) (lf 32437673631771) (lf 32437673631771)) (lf 69823216672799) (lf 123710025212065) (lf 3195163)) (node (lf 12013838499) (lf 1925325) (lf 136905372803303) (lf 3539285)) (node (lf 59926672416811) (lf 8043744303020015894674) (lf 111225898279994892218925104) (lf 12482723847)))) (node (node (node (node (lf 9592613182896179609605) (lf 2031623) (lf 9592613182896179609605) (lf 9592613182896179609605)) (lf 4228259887) (lf 990909030104334484) (lf 2023635)) (node (node (lf 7748434236364146507923) (lf 117659958689846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34638307581975) (lf 123709890928797) (lf 1148555359906676926)) (node (node (lf 121506572230805) (lf 15436734566) (lf 121506572230805) (lf 121506572230805)) (lf 12953575585) (lf 59930162274341) (lf 3375413)) (node (lf 99517413499043) (lf 15906480325) (lf 132507057873125) (lf 3457381))) (node (node (node (lf 1368199) (lf 117658213859356) (lf 1368199) (lf 1368199)) (lf 8781505959783715651750) (lf 9076770979996205891734) (lf 17114800375)) (node (node (lf 117110136283283) (lf 125356808634426) (lf 117110136283283) (lf 117110136283283)) (lf 16711688373) (lf 53332690001951) (lf 3449251)) (node (node (lf 10805829787) (lf 123159664394326) (lf 10805829787) (lf 10805829787)) (lf 5704818693) (lf 1892455) (lf 3244349)) (node (lf 6912598055) (lf 7583965261) (lf 8855504637150434525356) (lf 3408241))) (node (node (node (lf 9961593105864873607174) (lf 116559775957036) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1080969475564880016) (lf 136904298930391) (lf 8523833435)) (node (node (lf 47832446984211) (lf 2031808) (lf 47832446984211) (lf 47832446984211)) (lf 33539064504365) (lf 1843297) (lf 3457297)) (node (node (lf 106113677910173) (lf 16913301604) (lf 106113677910173) (lf 106113677910173)) (lf 1035941177349128326) (lf 62129454243941) (lf 3195211)) (node (lf 32438747504683) (lf 5839167571) (lf 140203773452463) (lf 3441023))) (node (node (node (lf 10805715085) (lf 116560312827956) (lf 10805715085) (lf 10805715085)) (lf 12282388627) (lf 16846151899) (lf 16980590812)) (node (node (lf 10404368998033204142098) (lf 16107724912) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115691405487) (lf 1013431976714698912) (lf 3490077)) (node (lf 15235080355) (lf 1925315) (lf 7449976939) (lf 3473751)) (node (lf 59927477723173) (lf 51132995510293) (lf 1085498367919390896) (lf 1105987))))) (node (node (node (node (node (lf 1204357) (lf 1695879) (lf 1204357) (lf 1204357)) (lf 90673421238059478307602444) (lf 12544200349672429617172) (lf 974931)) (node (node (lf 14027202705) (lf 131953475846196) (lf 14027202705) (lf 14027202705)) (lf 11363464594523139899412) (lf 51133398294557) (lf 69827243663423)) (node (node (lf 981871590655615122) (lf 17046683715) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200686117023) (lf 7181475939) (lf 3211559)) (node (lf 3557072931) (lf 7315529805) (lf 16846282987) (lf 3318163))) (node (node (node (lf 13221601413) (lf 17046757502) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 103367511432038939215151174) (lf 1859795)) (node (node (lf 1946329093) (lf 16644489270) (lf 1946329093) (lf 1946329093)) (lf 11437512780695877238806) (lf 121510330736797) (lf 3195139)) (node (node (lf 990878240020267148) (lf 2064463) (lf 990878240020267148) (lf 990878240020267148)) (lf 581699) (lf 13134568226422339960868) (lf 3522869)) (node (lf 125905692565637) (lf 1695823) (lf 139104127639725) (lf 3424615))) (node (node (node (lf 24740957921293) (lf 16644276252) (lf 24740957921293) (lf 24740957921293)) (lf 7583703085) (lf 5973401685) (lf 17114783959)) (node (node (lf 810733704834072708) (lf 139650460008506) (lf 810733704834072708) (lf 810733704834072708)) (lf 94905178124558541550665770) (lf 123710025195735) (lf 3547567)) (node (node (lf 12819095707) (lf 16913186902) (lf 12819095707) (lf 12819095707)) (lf 55531042021381) (lf 108203214782563847118569510) (lf 3547567)) (node (lf 127005875298467) (lf 7583965201) (lf 62129856929839) (lf 3539313))) (node (node (node (lf 1302663) (lf 131952938975276) (lf 1302663) (lf 1302663)) (lf 3557187603) (lf 136354476007636) (lf 16980599019)) (node (node (lf 963870386419851398) (lf 14227767363) (lf 963870386419851398) (lf 963870386419851398)) (lf 1564735) (lf 70925010313249) (lf 3277079)) (node (node (lf 123708011454621) (lf 139653412798566) (lf 123708011454621) (lf 123708011454621)) (lf 1477237858288320580) (lf 860263) (lf 3440973)) (node (lf 102815948431523) (lf 6107586579) (lf 62129856946225) (lf 10470088732)))) (node (node (node (node (lf 1335431) (lf 15033171975) (lf 1335431) (lf 1335431)) (lf 792728653582860428) (lf 117112149942421) (lf 1007667)) (node (node (lf 82814444134824463330082835) (lf 102266795671606) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11363464594523139899412) (lf 123709890978005) (lf 115457138711704186634616894)) (node (node (lf 51131384602653) (lf 14362001487) (lf 51131384602653) (lf 51131384602653)) (lf 140200551866543) (lf 15504023779) (lf 3424553)) (node (lf 6778363941) (lf 7315628109) (lf 1941613) (lf 3473761))) (node (node (node (lf 7231862348606289805445) (lf 102265050841116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040468655) (lf 119311441748167) (lf 2023543)) (node (node (lf 5704425477) (lf 12482797626) (lf 5704425477) (lf 5704425477)) (lf 12282388631) (lf 8265136760400524181660) (lf 3285391)) (node (node (lf 2080595991) (lf 123159530176596) (lf 2080595991) (lf 2080595991)) (lf 1630403) (lf 130307766132901) (lf 3473719)) (node (lf 1026915284114751620) (lf 909391) (lf 139104396091597) (lf 3391851))) (node (node (node (lf 42334217674757) (lf 100067101294636) (lf 42334217674757) (lf 42334217674757)) (lf 132504104607919) (lf 729175) (lf 16577650871)) (node (node (lf 1237015) (lf 1695936) (lf 1237015) (lf 1237015)) (lf 105015911211163) (lf 140202833862815) (lf 3162383)) (node (node (lf 14966841503) (lf 131956428636256) (lf 14966841503) (lf 14966841503)) (lf 125908377182341) (lf 9076870068535266394310) (lf 3375433)) (node (lf 162730942447652) (lf 123709085556881) (lf 110620845065368920025317422) (lf 3449251))) (node (node (node (lf 1695919) (lf 100067638165556) (lf 1695919) (lf 1695919)) (lf 3959840803) (lf 8255168603) (lf 17114816731)) (node (node (lf 153937533730838) (lf 15033172035) (lf 153937533730838) (lf 153937533730838)) (lf 69823216705583) (lf 106390194929471084095537184) (lf 3473689)) (node (node (lf 87650737709102135901454371) (lf 2064632) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12175328519692063703106) (lf 925801) (lf 3391829)) (node (lf 1053944579064422562) (lf 14698602707) (lf 111225898279995991999184944) (lf 12080701492)))) (node (node (node (node (lf 873787397950718084) (lf 15436144742) (lf 873787397950718084) (lf 873787397950718084)) (lf 1062944631225090188) (lf 990910679573217476) (lf 13651140118577370775602)) (node (node (lf 10403111059) (lf 12214460470) (lf 10403111059) (lf 10403111059)) (lf 12148056213) (lf 139103053766813) (lf 1148555360443678942)) (node (node (lf 88521223397517) (lf 15301640271) (lf 88521223397517) (lf 88521223397517)) (lf 9371810785588483047582) (lf 15504007331) (lf 3309867)) (node (lf 55528894341157) (lf 15906513101) (lf 62129722662957) (lf 3375461))) (node (node (node (lf 581639) (lf 10469629980) (lf 581639) (lf 581639)) (lf 12819226791) (lf 9076798002144061571270) (lf 7986798679)) (node (node (lf 46732801122309) (lf 116560715481146) (lf 46732801122309) (lf 46732801122309)) (lf 12953510069) (lf 53332690034775) (lf 3391749)) (node (node (lf 6375596055) (lf 16644735060) (lf 6375596055) (lf 6375596055)) (lf 5704884293) (lf 1044961022799544484) (lf 3391803)) (node (lf 3691307043) (lf 1958095) (lf 139104127590573) (lf 3285391))) (node (node (node (lf 95118293082253) (lf 13087637548) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607889) (lf 794713) (lf 136905708339416)) (node (node (lf 3691241495) (lf 15302393956) (lf 3691241495) (lf 3691241495)) (lf 1126004372998078618) (lf 8265145767599913156766) (lf 3293455)) (node (node (lf 2214830097) (lf 126459138850916) (lf 2214830097) (lf 2214830097)) (lf 6912925767) (lf 9076870068535266164902) (lf 3490121)) (node (lf 162734700625958) (lf 1008921229322190992) (lf 132507192058031) (lf 3359103))) (node (node (node (lf 5436088337) (lf 13087703092) (lf 5436088337) (lf 5436088337)) (lf 12148170899) (lf 14832853203) (lf 139105067180253)) (node (node (lf 32437539397651) (lf 15435874371) (lf 32437539397651) (lf 32437539397651)) (lf 11732412989545260630046) (lf 1013431976714764496) (lf 3244315)) (node (lf 15235063971) (lf 1794255) (lf 136905372803301) (lf 3359063)) (node (lf 33538393350181) (lf 1744981) (lf 132507192107241) (lf 12483354682)))) (node (node (node (node (lf 11074084997) (lf 2031751) (lf 11074084997) (lf 11074084997)) (lf 7449485359) (lf 990910679573102740) (lf 2023603)) (node (node (lf 1220629) (lf 123157516910646) (lf 1220629) (lf 1220629)) (lf 65424633159703) (lf 139103322218701) (lf 1148553160883421374)) (node (node (lf 121506572181645) (lf 16107044943) (lf 121506572181645) (lf 121506572181645)) (lf 12953460897) (lf 13134568226422340206660) (lf 3391797)) (node (lf 125905692565667) (lf 13758931085) (lf 139104396091627) (lf 3506533))) (node (node (node (lf 1630343) (lf 123155772080156) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 9076798002144061472918) (lf 16712130791)) (node (node (lf 99516339626117) (lf 126456320278586) (lf 99516339626117) (lf 99516339626117)) (lf 12886393012) (lf 69825498701855) (lf 3457285)) (node (node (lf 10805829783) (lf 125358687682646) (lf 10805829783) (lf 10805829783)) (lf 6778560517) (lf 65427854647335) (lf 3277117)) (node (lf 6912663591) (lf 62128917192781) (lf 9298240007368015970476) (lf 3441009))) (node (node (node (lf 1187975) (lf 117659287601196) (lf 1187975) (lf 1187975)) (lf 1466419) (lf 136904298930389) (lf 8523833403)) (node (node (lf 84023517546408279781031942) (lf 2064576) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 33539064504349) (lf 53332690051105) (lf 3358995)) (node (node (lf 123705863954589) (lf 139653278580836) (lf 123705863954589) (lf 123705863954589)) (lf 8486466157489704943750) (lf 7047274597) (lf 3244363)) (node (lf 32438613270563) (lf 6107603027) (lf 8855513644349823500462) (lf 3473791))) (node (node (node (lf 11879456909) (lf 117659824472116) (lf 11879456909) (lf 11879456909)) (lf 12550824099) (lf 14967070875) (lf 139105000063196)) (node (node (lf 102815008792731) (lf 2031683) (lf 102815008792731) (lf 102815008792731)) (lf 106115691405471) (lf 1013431976446263456) (lf 3522845)) (node (lf 12013887651) (lf 1925339) (lf 109412288176133265261609002) (lf 3490135)) (node (lf 59926403915789) (lf 12544200349672429731908) (lf 1085498367650955440) (lf 1597575))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xda255ac6270ab12ace3c684f28a17142c286897a9563035c069898e955b064c54cc26105191e7619d879c8edf0f0c1b5471f8e3e1dbc545c28d14ff18542004a05896a1102388ca050e21289e06d863b054927ee1ab8544930709441258070918f115c54c46f388ae2a2a376c7cf0dd91b1e36386f28da31b4402e406b8cca25c4035892b0cce242435c893b1306289c33588c70c4627ec2da839d12be105c20e8443013e238415e888d14fe2ab24fdc6650d7224ec484892b13f52abe0b28750955b098c0c98287144b26d4078425b81260422035c66500d622ac12d82bb12e1096e33288e080d70a6c0a886651256199c48486b91276260c513866b0cd2188c4fd8aa3144a0e942dd839d082e1074556884b018602ec09282bf02120184035814704b52ab60a8892b02b223844aa845909fa136c030806b029e096e12d8320955705240844aa980b6085a360c6c10e212a9e15e8970954b18442904aa3872e0e54340470f8f9e1c3a550c1a505312a7e1cf8538953b15c429a4a9b81562a2a54cc3c309e51ae633286b912e11d7e3af836e8d73199435c88e0952f03c454ac7110f861bba549c9b30edd2a163cc870c8f3b141428f46b9857a199444689091256289c35c858f0b5e16d42dd8a8512da257c4368723032e1b043ce8a8e9523137c0754a8f867615a42934a8d816a2a26245897e92eb14142cb85208ee7148c30884028d731994333866b118e24244958a27111a29fc35c895f04c625d442580b505161c943c987730d02120c24f895512ff114c19d84068d731994484866712561ae4425897592ea1a0235cc665111a19ac463826315120a2449589090cce02d435c895512fe1a0235cc71f0d721bac2288a8b82b203c2544c665121224ac5138621030627b2543c45501e12a163358665118e098c484892b144e199c2da85bb14fe257c4d2886c950702c42014a81832e257a53fc92b12120b7c16e884b10da25d42dd868094fb0d2c29c4761831a0762357c36f0d5e1d8253dc05b043129e60dd82e905451bc63c986f094eb0b7453a4a7783d6085a53ac263134d29ce2b783c306d129c631c81bf054529be2ad8a6d8326149a535c033006a0a9a207c40f06a129a62b081bf03a1299e2e085c9108615cc2a84a65837e159c0ea4a63944a19ec1cd8a2694ab124c52a4a618936117c20f4a5f81620a423bbc7d90eed06ce13c82fb05ad06b60d68009036529761d085850701296e0498a5988f6041a3a1c6d50f6e1d0a52bc08300e129561f5841c94a7174428a854e94a3131c1f78436949f0fac20b4a4d8c421a62509c66514251d6e12b824f00e11a96352875b06dd292e3e986a6949316042f0823b046a0b52512c6810cfa167c2d78a248d2702c422a828b0c2a100a348c6930c061a42523c65f058d2916304860f0d1d290e4c58288948322240c9895a947f18d417682a48dfb1bf403880ff06160b5a37ec1e50df928f62e485ec9477188433f4a398eba0dba37ec30905a91b0e36186fc946f1ae43b784028623223c16e884e861f0c3c1888070946b235c2d488da9467132c323869a9463079c16d4a2f89520fa420c4a2d8cd619c44b942ff85fa0bfa515c4bb0d1d28a6332867c944f199c512c6690701288e182830700e128864d88402943f18f432b4a1d93620a3a50dc50f0a6528660ce82988df71f5437d4a17873a0e6c33c4a158cca19e2509c5d50d310d7e31f864106bd2846393828c941f0c0c3248698941b0a34505c98b0a450bfe17f807094131e743e18770940f08b40a08070940b1b0439146ff8d8e1bfa38dc7c30e35280e2fa852714031ef43ccc7d50f3127fe2d8867a93fb0fac20c46bd8d7a1e324fdc67b0d02199c4c149f987ba100a37ac7d30de91c663ea8718939713cc4e5876e93ef16dc33d48e991d2005a4fac80b121a01c23cdc7cf0f3522c645887f7002d27ce31f85730cad27c63eb878893df16d44f6c53913d70e6c34049e9854e279e4ca870a93cb052408349e385da1a3a394c7290fb21ba24f0c05d06de1b443e9875c93bf0fa419a841a93bb189c205853693b7127420c49d98aee195a4ebc41d13ab0e7434049d388be27324e8c4a90cf9273e332867a939b126c20c47918f261e424e5c7d50f1527261f4843c938f1f5c3dd47a78f9e1e9a399c6c70e651f5e3ec87d6828b19ac3164097828a025c07249c5895219fa4e1c7dd0e5b1f3c39649c18fba1f3c3bd49bf87d618b24dec58f0cf526ee0df85428e4f1b1c39349b987d210da4dbc0ed136b1c7c4d9c7d50dd526c64ce87248f931f2430b49af81860a624d6c6390a86184c15349ab80ae086236cc74d0d6b017435a86d89353015c03849a783160a224d2c197051126862bb89a0934716b40d28534934316b429a499f83260a224cec6c30ee5266e131828a82e7086410a817303dd26661f9862c932f18e4282818f037e14842a187970f471f643d149958fb21ca24c9c007002206ba4c8c1130222012c07b80f5131f000c02e86a70fa61b42355c0030d531aac354498d8a42262e39189898f861e724c3c3ef08812616130828a9307124c252838093031f543b7497f8922127c1c0497d813e0a624bdc00306de1aa43e6875e92f3126c33c47218d7a1c820b2c7d50e3d057e0b2815f00e10df61be801692ef18ec06d844d085525d624b84ab0701) (q (ReplayFast.packedGroup 6 0x1ea237dc2690dd21bac4ca87350df60a8c3018113036e011c4c84b3583ba263a599c1b715612cc62c786808e5303b43948a3e965f0cf42034b2d857a20c2595c8ad16530af44384b2791be2c9615e888a96471cc4382842a96431ba40764ab387861bb45594b1f848e17d258ec5f516371c3c3df4b1991b60af44434b17956206ec12081d6962b06dc0c281d49627186433e46d987561b641934975831e25d2588c4b5099625c431a865f0d1d2bf631f864112812bae2b9850f0a6e14d456ac39d06a128e631f89098aea195a482c18f03b1240631a82a28c0709a40dd81dd0546180c16348fd8c8a176c2a748f980ae083a47ac623083123c60f387b3002923b61408afd002523a613087cd0516232e0b2872a912b19d42404877887210ec325804090af1444316437b850209fc1bd4835820619d40d9481184ca099c355480b900e2c0410a839f0839201e1d0839d08391ffe33a87c305ad0c2e07f830b05a51f9e13c830d0ce20b523ecc24b04a20bfc03880ff05a51f5613f82da8fa7188c20d47d18c5610723e7c19310811f3613082a48f97098415145538aa6186c2ab47c3820a0dea3e0c0130efd1ede10a820f0b4216b400a800b03611ed600987868dc718ec37140179036005a3d8c8110f611ebe41187ae8f53207c3d447938fe61e4a3c3c7fb0f0d1e0e3f787828eff202c4744769901a1dfa3b3c8170ed11d8e3f387668eaf204c3b14745904e1d5a207c7eb0e890e06015840e86bf201c1c0432f807e0cba191c7fd06450d6e1d9835e86b30ecc1ad404187660102193c3ab064e0d621c0c7ff0701005600a83808017002c1c0401380260e0200bc8fd002d1ec647880168f5f241400b47a99202005a3c9c895002d1e1e46580168f0721dc00b477f91da005a3b4c8f9002d1d9e41a80168ec723d400b47579212005a3a2c857002d0dee1bd8016865f0cbc00b43238646005a198c331002d0cb6196801686670ccc00b46b38e8a1aca366c7450d990dbe3c3836e80bb1e1c02e40038f0e000a356c7b70d591d563db87b48e131f3438446e58f9a1b923a3c7d314711a9e3e986a68d971f4c36546c58fa21b1209dc747027500763a3801c8e2b1d1c38a46bb8f9e1aea3a9c7cf0ea51b763ea86dc8d631f5435847378faa1cda369c7930da51c163c9877e8e071e4c3ab457f8f8615fa03dc7c300f51ade3e186b68e031f0c3e046e18f861ea236fc7c30ea905be3ec816e811f1f6404746178f96185a2bfc7b10afd1b763d7857e88e71e0c23943918ece0e4236dc76907210dbe3b1836e82df1c140b7413b8e0604ea36bc7010275023e36f808e8da71b84047407b8dba01ea367c6db00f5017636b805c8d8b1b3c02e46bf8da6017200ec6c500391aee35d801c8d6f1afc00e46b18d6e0072001c6b100051ab635680028d671acc001499185c22642127cad5049d2ac60198ab08dfb09e437e475d875e1d72285c32b0a152a6e2288a9a94c70cb45314a49876e29224cbc561132d1b8e22486e295ab094c5754ac98c822b22207c32d081d29de2d38a76943309d450c4a3f84d228fa0e2c0350389173e1d785ce898b0eb42624349864a0d221acc03706b10f2e1d483ca81bf00cc06f45e3876e2b521afc32f06bd0d46196835087b30ec41ec43d787620f5a1eac3b107a9039601d80e481cf00ec07345df876e177a0e4c03d039113661da84d887eb0cc41fa4353865a0d4a2f0c3b70bc1136e1da84da89af0ed426b435b865e0d6a1aec3b70bc50106197835c807300e40204ad3846a2b4a52dc11d14b5025e01d8096961f1724525c5050a851d0e26584fa8dc70f7406d84288dab1b5402e42f78006292c37141398d1a17bc121868b0bde04e4124874305ed2c3606d88b88d4f1a9c0014b0b86760d9a584c1bf03a91ce63a387388e6b1f6439a4a078106281a583c61305191f263ec87c8960b095412680709607079c16a47b38ce60b52354c0fd00061aa437b475d86de173c3ae87d30f650b3e167820e88f311e423a869a94ff29fc1454b0187420e8c10a4ad9916a2b6257fc27915fb19cc0f582d48bfb0e541d085fc95f7064c4ac4af98b5a14ea57ac6730b02161457a8698849f093c5754af782f618b257ac61f05a90fee1fd83fe849f19c4180824f0eb603fc16982d70c3e09fc569869895e717542fd431980c6018418c443f876a0ec427f44398872187421f4a4d8486092417cc2f90e871d0c02e46d58f6e1b5216cc5d5149a1dea169c2d90c4a0b4a578c19310c52bbe1308a7095db0b9c1904aeb86020c82574ca2300e2092c1904ae7851a1c440e84ae58e220a32571c3350a750fee30883fb0a452b861ee84008d3f11dc23a8436862b09844d3431386260c54038469d8d3e186434e4adf87ba10aa259c50f0a9d12c6259837309612b76304860715892b6e287877a95b31fdc0384ad7819e12d421d4ad58a1e14442f14ad38b1207b2351c7d10d46000a568c0db01d92b3e06980ec8ef719142ea854e8d7b1af43bd4a5d8c460cc433e867b08ee2972566c5af0cf12b2e21e843f07de1362564c45d08752b1e3d1870a958b0a2c4d8840088cb107420f83e908c92b0e0548aba8ecb1d941b74ac188a602c455d4abf84e60a624d9c1930ad6076238fc0f113661c7a55ec5050ac229a45428520957703c44da828a957309841534ab7878a) (ReplayFast.packedGroup 6 0x3c2022c24704d2197c5b684530c6a248c40e88ff0d9e26543eb8a3f05461a3c34680d3036e12e42e28045013e02bc074812916861acc02183c90eca01ec244878f09e5011651f80d308a601145a1818d009d0116123815b079203c4377807b009201144bd404f947e035c5a186b50eca0efc244804f06861aec1c846cf848e09a432f8b6d0c6a248c40e88ff138e027c05180af0252048c02180f30d9e1cac39b82cb03be078435986ab15691b3e51f8b4301d20f243674ab58e5e1cb43ee868f097212fc3b286bf077e056c03d49c78dd2091c134865f16da114c49188ff138e06340c280f102b62ac439449c78e1613121f3c6e9153506be55a8440804706bc4e38022858b0bac17486b50d7e09a4103820100a2012c16281df03c21d943558ab107ce023a286c44915a105be0ef850d02dd2d361f080d3011d008e01185988f83091402382068f0b2d9c39186c10eab091c3a1c18b098b15bc0ec428788ba1d0a011c2690c6a197c262860310ba062c011872b0ea21f6c5138a71147e1f2c347868d125a24cc06781b5096a170433e86210c4618645648441087615444978355088615d453989348047180c42e82dd121a0a140b28737050e008c054883a8c0724345ab87c0898b197c31a826901622d345be871d0e4a265439a87d70de226745138a710f961a3c3468afd036a170430184c510be21944338a390aea11742a88a8710c2143c26f897f10c5131631a87cb037628fc06b80d304d229c4513865f05ba291c16481e10b9e1d5423887850df2131454d80fc94cf216c43385af16a1180e5a6865f0c6a09a45be871d0fae1a3c1d684b5132a1f2c0da8a3f01ae033c5388a2715fa1a34535872313121c6c36087250e061bc439a86810cfa163c310862317060b740c5824705922e0410380f30086049453380471536180a533ca6710812e0e57e885f088210ec5648355088629cc4304b7d816229d4146885b03261a0433e88630cce19a42da8b5180162d425a6c0b10cbe18d413486810cfa163c2d385bb0b6216dc31086190cd22df40c9828d0e3a1c8c4ca87d70d82262453887cb0d1e1a340da83ad0b822e044b089210ab22d5c5a64b818ad6149c192834716862dfe12481d896fb19f4334891916ae00545bdc0130ead2de6142829b057d2dce1f0840096cb064c19d8b4b851a2abc1b541af835e271e176859980d619f20d7cb73035e0af443e8b39057a09a432f8b4b11022d9431a82bd109a091c2cc8a2716262cdc22e850109f6195c59883b9096a156c4e34599857a16644264b4b857a2d2c5b2c88716a721ec340867d0b3e16bc5a94b4b857a21f4229865f0c6a213443c88750fda09a41238b6d1696289c5388a3f0546034c06b81b70ade0f0c340858f0bea1efc380875316f229cc0ad86d8969718d415e887d0e5e1cc439686df0de21e443ee868f0d1a12fc25c85c5169621ec43c88750fda056c36887470cfa0e0c3338b538cd22d2600a801300161e0a0d7cb7311a22ce40d788d511a209a432f8b4911b62d4c5138a7111a62d9446c4b5390a61cac3cc86810b1e16a446b818f169f0cec2b68526969318d442982471692289c469845d0ade140427d8b31077212d44e3c5f5138e1a3a5a4c8530b33091c31a872f0e5a1c043ee868f096a13f41dc8b490d0106be4688b3910a623442298599119e09a431a8b5311b606bc53882a3162623640da86810cfa167c2d786210cd2002c5a741af90e6233c46887310de22a6c5438831013e04a4340867d074a167c2d486250cd20a6400a800b035d2d4e32f8635119a23243fc8269048e2db45a94599919e1a0433e86670cd201ac2cc88db0b5e2dc600a801300161e1a5a9cb53144e29c451f82a301a606dc2b783c316e22de4360870100f607640ff85f496f30f0c229878f0dde1f7c2798a870d1a121424480af0b8a25ea5a9c72f0e621b7c3788b528b3309a432f8b6d0c6a091c46688c90ff205540ad86b50b32289c5388b430db206342b78a7303b22dde38a87588b33091c46688c90e5e1cb438087dd0d1e1a3425c84e10b8a1d942cc856f0be92dce5b98b7590f61a0433e8b570b4e16ec334801500261e0a5b9c2bd0f6b19f433486810b76169c4678b57002a1ed25b8ca3f01ae114c5a186d9015e2dc25aecb5d01e12dc60788b6f96ba29ca5b6c6350376172c1518b6b93861a32011c6810cfa19643338669059203cc091812500460e9400980ca96d302fc05c87a8968322d45a04b6781620a2a5b2c45d14712d8e2cb8a8e96c30f1403d4b5f8c421a5a5aec6df0ddd2d065ab8b4096b70efc4f04b0b8ada2c2a5acc0030e2e078a5abc67d0d02199c33485bb00152d563a98b538f222d2a5a8c013002a103a5a7c5750b5e15545a6c013002a0cba5a5c4530ade0f0c543836b07fa13ca5a4c56f0b1e17d24bec18312f92ace0ac848b08a62acc54d4b478cfa1a0433386690b7626425a2ca7113ce07425a1c2ed0c6a09a451f8b1105452d0633e86810cce19a42dd8b3f802a004c4584b3d802a004c3b14b3388ae29ca3e0c67d0d02199c33485bb0d6300543e040b38166012c19e818d0d612c460dd8b3288c7118c23384fd0ade2c440ec87150fc5180e176863505c209a44ca87350fae180c164868f0daa03e43c284c4967718f434d4b398d7219f259bc8d3057a21fa4c8c0150026))) (q (q (ReplayFast.packedGroup 6 0x8c06888a9178625ba5e2c0b103262eba0e9ca8503a52f0e15d88de96fb237c364c2bb1151034601180d111861b244c8893717862224131804910d22df40c584629787091c1c84bc18b22141c2904bbf87be12142004bbd85e21a3a5d8c22503891b2645382b711b91ac63c887128983199c2d1867e81a3008c068889b057623420eec00b0d61034601184c103ba0342352c2bb111d0c4629187a10f3e1c9c4ce828d0c2a2a0a100c2bb114103465d880b1176a0c440c58a5f0e4a1c8c4ce8989177a1a9415d8baf114101460c58a5f0e461c6c39287c1040e0804028804b01a11a960c58a5f0e462624392899d01622ebc46b4053840e080402981e10d4a1b225decbbd05762e5c4524bbd91b62eee2d4868097730aec4524bb78576228a0eecbb1176a062c12381dd06232ed416e8311057622b20eec46314bd0346058826303be07740f0875f0eca1aac35a83e101ee03443694bb590a60aec4274b71919e2dc25d9c55912392ec634087b50cfa169c2dd866905761e4a5d7c455168d2eb652f89b5150d2cf60058b3c975718f432188aa95e3062c57843cd879a18025d4c03301d92e9e38881d8871b2a0c00d838d00a5038e071843c974b1b843914a97952e26ca5cdcb9b10dd2e8e28285610a412e76055848b173a2a6a5d0c3670a461e643a84b9f8f42148a5cec6eb130225fa5cbc6810cfa167c2d786690f2513060118b9709822e6e15d88729733262429044c185722e5a1dec5c906ae18dc1ee87590f021eb41b48367084e10ac2a083bd067a130406a850a972f21bc15e8890972b16d42d18b4990f62d225c9c18f0a412e462c085de8f27226400a800b00261e4a5c7c4290eee1ba25aac3c30be61f1c3df87c50d8e2d52500ca010bdd038e07184d9086d2e3622980ab091610025c5c24710a52e2632f8212970f143c2b98534970b197c0224b838a9e155411c85e095a31a2c4e084269407091c2cb83c314052a4619d852294571214244876486c312d41dc84fc850f0cd41aa8360842718cc51540458c6217243464023804624e446f88c5104625bc1348b27016201144b9863d0426254c14389470c76112406d8a91051a064c4ae8ad1054e06d40df89650a1e15cc1ac855495a3036c224824b84961cc2548c0db136d092e37880ec842724e405888c504d21374125896b04260a3454889c7128d084e0c1818b032621ac4ae82530b5a15dc2fd85350c0214ec2e985d90a260e4c0f783d70102084a548c453016209a4146871d0e4a1c8c4ca86f1133a1b044c48a9115a12cae2b08b829523208c494829b14ca03b44b2829d152207542b6895c95a3208c494829b14e225945488b4712b92a462ba85d50c7a27cc28785510a9e06d421881cf0d3a1a5c11f8a23060a19b433785ff07a200540e4424b89ba24e4058826915a2092c4a3863b01b60a9c0df8965138e0a340c9895d08c227ca4e3c0db07ba114c38e87250eee1bc44ce8a9084972cac1738b850306062c0c9886b12ba1794229863d104624a42b783c3064208fc125898309aa1a6c34e866d0b82177c2f989c70ea61efa5c2c42110422cfa5c1c5050a892e060da81d4967f02c414687230d82299459f4b2b95a2114c0588927120620845138a7112ca15bc1e18b2b12ba15cc2878b3f0306061c0c889c70a6a1d64381858f0d8e1f142f685f5009e03b45b2c21f15612cfe058828d0e4a1c8c37887030d82114c027856f150e0754539815503761b62568c45301621cac397873102ca1b0436f86f1051a060c0c3819103262b444ae4a918dc62a442004ad1809e249c48189c712ca15940df80ed03ae090c55849c78ae6143c29b83350ade1dba022c0b104d2249c48186830c6a197c17689c712a6114c022896b15a2289c53882a312ca2bf40da8575167e1dd43d087e30d1a17042a8850f12ba064c5a3c56d06761dca59fc2690d8e1c9c027828d03222d0a595c56d16c92b4632f872b0e5a05943ee8a75051a1a3443581930b82094c4ae85ad159315dc2fd49c785da197c31a8269138e13ec25a868f0fc61ccc3938a71051a25940c989f312b9271e221845d128e0f9e06d8728808b25cc493882107ce1cac022816514e90f9e058845305da197c31a8269144e29c4151896515fa06d42b783c316ca257428785730aa215542e083550d1a29cc3a987dc808b02c413482ed0cbe2db422986350e561cc44ca872d02ca1cdc4c086f107ce1f74146804f0d1e1a340c384bf09721714078805d09be2dca011c023115a230c45b8b411656214413080b103160a3439287230de21b044e38044956b002c59f49c785ce0c8411f89c708aa03b24e3c29d039d01165a0885103160984058828d0e4a1c0c378871d0fae265459c8a71117e289c57e88b90c6a0a9415180cf036a1154543867d0c42188c32c868f0d1a12d42e08441159215441aa88bb0ab613841b44023804624dc02282ed167101162cc8045132325a437dc9250d02167c2d783430d9f19a433e46bb8b621a02231c7230d821312022c937009221a4123804512a2249433e86810cce19a41a185b5072e256c280818f08c50d0e0058990809324941a140459246207447f83910092211c598804487232494434834396ae2d1a02ec05d0daa1c5c37c81e301fa0b2a03dc4b9097e2782027c15b01e10126229863505c202ac0ac848b0df6) (ReplayFast.packedGroup 6 0x92c07681b50dd615540b2850f155a22f2640c26118c222ec05889c7051a2ab463e88bc95db0aec44782bd10e209846408c61117606fc64288b915da190445b8c8788b6195a576c2bb111e06fc63088bb08ae18e415e887104c232043fa88af0162092c0698c870de22a6c078815119121c7439189950d8229c457681d6991302c45b3828d0316000e0c3819100060b92643c0b1037e098445a88af11661cc4389872514e2075c5328aad043a061c0c888bd1562298c12488c08497092c1534c8588ae18e41ab80db054e1cbc39886df0de21c141b480ef09c210b2641c4a9015220ba640c56d117a22d42b78c7f94c6230263ec18303162e1c2db885098ef02c44e38aac98df15cc6144c61915a31bc45b8c61117a0af4638887098df117c24d8c5f18ee31ba63dc24709892c4e24d8b1298e315b419d8c7098f302c44744a0994120ffa63bc8b50c4619a43338417073a2ad263ac7a118e71c542624c7188aa0c46058831098df22d433d86810cd2199c24f8ab498cf31ac29785a318ce300c33e4c6d98d62d042d38c0298d719ec3408667180531a62b281bf0b920a9c625854298cf22d4334866718ae29f455a4c03916a124c6014c658c7a19943164c6382b203aa531c5a90cf6298c310853298c322d463086690cce315c55a849f0d01318633e867b0922315a62fc49b0cf931762b68c5b83b22a54077478f8dbe1e3a62cc19f034e0df262bc8b50b4616d455a4c558a1e1552629c0cf096a21da60fc06b17e1300e2528ab48a631074298867e97a7190422d89b88bd30cec2b6897f1412149a118c2310bd12e960cd828c960709fc5814b258502040416b4693944e307c37145e982f207b2285c6570aea01021e3c14b01c90d860b289810d25043e629896b0bd2156c4118c5512ba15cc4b28041078e1bc4381899d0e0a237c59288df08aa02ac4938821150e03b40a880cf06c2251c22e8641057610e421e88a909960f6c31c81bf04c2034c4b98a8308022f4c2e4833d090e043c285828b174a150a1b0c4550c6e0f741ab8c1506d2109c2418360878f31544ae857312ca314c4b5855b0e621c4c59388df124e240c4108c570492090c15d88a90c7206fc13082a714ca035c06981911805035637589810dd21ddc3638455015618dc1ee8357182a27e45e98adf090e0cf406a850b078d315e0eb81bf0d913156055855b08aa0cec593831183260c44309861114420a32629c0ab0ab615d42bb896512ba115419d8505164e0c460c9831098a30a34627c7250de21e440758ad709dd17a65be89530156156c627895d0ae615dc4b285e912d5313e5ce89528bd318e40df8ab30de61ba437586ef0f46260436081d70bd2150c3088b8c989b04fc0724c4b8dc21cba624c417188f1064622c02b06a5310e307868c981f164c6074c4187c60f944bd44c3885610b41f286ab098509f613d827d0659130e3af84c30d7d30fe06c80d5131d30f60c782470b2e2af2135c26b04da1a9a5ecc18f1579171e31c81bf0a8617045ec82a2878f0d5c22a87590f021eb41b3836915be15142a0833d066e0f1c06a80d90372171a61dc6ed0f1930e62b383570c6e0d9c1b48335077214cc2fc85030b82150261bc9a703161c8c61ac6c114c930ce129832098472b6c2ea8c22986318cc25d868a985f11442038bbf066e2782616c5670c7206fc5328b15054e075c0c68245156130ae31f85550a9e08e611c81c89853190422e8656984f100c612ca9301d9308e218869c98430cec2b6851f0c220ffa60ec57318392c8e31c845507ba0d5c06d8b23054d307e3828730983b18fc28785550a9e17740e4800902e22e1c56a853693f311244fc4c1b81720a6260cc6df0ee1305e13b82750f5130562248ae098270bb41348b891386289a175c26905da29c44e18b8485d30bac17486be98230fcc13b862c9347143c4d149ab84a226aa607c50717253036095813709dd0896112821f03a1302e09580ec95db08fc5764a7984d229e23a3c26901ae1d1a604c5d30cda1a5a603c75f0a121aaa602c79913020d1c0ca877298071b440c386a6980309a45384bff85da1a325fec2ed05952fee40c88fb13c12fe60aa80d701dd2fde2e2868c97ab0ca419283fe94d729ac3f84bd18a122f525d4cba917a227825fac3ef0c592f1e1518b1105491d965888663832a0762330c60d0cc2198c5e987648e8f0bac152459197822f1c2ca87468a3b16542c8851d0eca1acc1f080a308052fce49480150016004c3d741dd921a07725f8c5a90cf12fbe333866916e12fb6333866916f72f945bd4beb96e216bc46d4be982ae03c25f3c5b10b762f8a5f2c5a90b6a2f8e49080150016004c00b4b7b92b224642d7801500162dea3a0c5b10e812f8643385a910c52f7e333866916912f7611f83208f6b1ed44294bdb84c62d9a5ecc2e70d311b5e5eb8ab10da212fc0aa86d697af0bd417986d097ab062429045c78d4e1aac36885c70ebd2f365e6826911251d062db89588bdf0cc4199862c8447090c111822703a214742f7400380061d025e9c4010712100a5e8c329064a100a238c5b70cfd0bde1ee83e105ee037a046c47101192ef632f81371779023604686a8979f0ebc1d6868a979b0ca419587c89797197c25f8bbc9793197c17785cb0d192f1e5e0852706821d1a51dca3b0a7103462e085508047)) (q (ReplayFast.packedGroup 6 0xa22678c1eb05b533be2d3867a98c7036c2268c6299db06fc676419b867e066c2914bab8c7a18fc4b38bab037e19044a48ced8ace312a675c92b002a004c3a247ff8f4e21fa119c93707d22512082c10505020044003837f0ffe08cc16d4ce98676100a673c0c101761e0a672c66718af168c33d428788b60fa462b8287082d315e321845b07d232740718c57082d180e301885c99c71e9c46c4c618a1e153c5c183750b0231821acc03f06b1338620b8419005602441994c1998320ffa66fc4ab0d0133760cb85970ab91e9e2b185c90d421e9a4e5c1590916272c66dc0ab15113366080812693f7157c28289fa878b0f141b54cd786720cfc4bd4cd580560d42669c78d09d9334619d83c3183225fa1fac3f50c591c16382879e8ef71dec2ea835908621a5a667c41b08320e6c1a94ccd801a001400787869997222c16e886a999319ac13982d6846708cc0f64cc7860a176434c4b0f8c6a2f5c36884bf0d1d1576282855d0a410aae3188b0e842718cc06d82ed0556270c1094b3d876e0ed434b42ab84d20bb4155440586520c9420249cd88b227322a6c54d00812b460038011036120e641c8b3c8f4f0d5c319844b09761e9c305861115a133161f484590936312252bc9250b4616d41a1413d827a295a661c9250b5e167c1a14cc188ae03c265fc66b0cea2fca65ec233046e060265dc5b7139d2fd6337864717e92a7e1d28a9e99730b841644cb5802a32d265bc0130016031a65ac01300160d7c14185ee84cf064c13380a1051932ce20186110a3d32c61e184ea980f141c6034cab8c8a32aa657c4830d0132b620b8419066a027c583cb070a4532ae2ee83050d31282e20c8417013e0cd4505829099531c2435f421f843e086c2a14a138c8a284a653c5711435268e2b889a2994b12ac5664ca182c63282651c5d10a2a1542650c15d00e11eae23a84790f561a5a56dc57115b5230e06a88c2993f29c40df86130a8532761f4845b08312e3e22480db04c202c44db8b66918b02b405086a6897b055425e8b8f01dd035606a88c48d1326dc55642f981b6113c1e18c9d01de1ba437786ed132a1b0436f87010f1a289c1b585ed0fea088c34484bd05f132760ad824901de17d438086ee931f06ec0db898e9937053407249db893a276c0b384170a0203041c983529933094c2d685330a6a18040d3839306a1325e0c185368a8b26543d182a70a8a033c1aa843c989718e406d844f06ae325c21586150c220a9c6258544992f18e43c0877d0e661b8415386130a89325631e85750aad324e26584370872188c1f880e502961a6a4bbc3dd12ed155e2ea82d90ef6155c28b89f1846e0722277c68f13e213ba648c3e908b619045e989c90fba053420c847509b1323e05180af0d4d323605180ec96d7132c22e84388f9718d42aa854f036a17045b587ca99171b4435f86a7102202841454c898ad6064c0e84a2194420a42642c3350839320e2e585c513c103361e185630199320610c820f0b0a07ba60ccc1906d531f62b1835706d12c3e2ae8b0e856b098431c81bf14ca092c0c88187156109ee13d864d038e0ad2636c5130a6e14d42da83508feb0f0c27840d581aa22b23eec43d086e053404880e48e5b1cc439687050fba1fd2635c18b03b1319e28783750b4631865c387498e9214ca62bc02b06e60d4a5d6c65b1759300e1f48416975b19744f04a118eb2027c5084b5b8a2a18b25a0c49308312ca632e868a91830f245ad48bb81b611345138615085122e60588bac845f15dc29983930c0217e4117835c916702a437948518c0217e411785e28fef064c5d147f5885218341094749805a0d42367c6b30e911a961e1856f0be51a8e130899e8a5319a4249867c844f2d0442840d58d9e230463088bb0fee0f0c06a8529117a31b4428818f048e31ac2c786a5117211342ad87f5115e22cc15d888f057a18ec06d81d910e2316c385870d0e1e1a8c130815502b626543cc87bf014202b45e38bd10be21a9c11386d08a5331ac2948c6681ab22dc36788c10d4a22e43fb855b18c222ec3fa88af11662ca42b98c57117e20bc055815901aa2a1a594c6a50fee318445e88b7117222ec226855b06760c4459446cf8d4a22e463088bb089a1fdc2ad85770aea22f445f83570d9e22dc1ee833b05760d9c447874f0eee25da367c8b518d6167c2d78c030d9e2ad251ec9b50de51eae18285de8f4f15043d587a70e0a1f74213860d18611cee311867a819b1a8451e40c98192001c06646a58e761a9262bcc7d0cfa1a043348c5698fb22d424b84ab18ae2ad4576c6670cf51cee59486a3013e02a4058882f116e116c51746a398c222ec3fb8aed117e06fc31c82610ab61fd445788b308ae092c0698c7d051a0a2c556818b030e064445e88510d4615dc2db8c6d0e76230433d88b705ca1ae463fc6a1156531f61308457037e18e4125871d0e4a1c8c4ca86f10d8229c40278a6503ae061c0c8821d15612bb62ad88af116615cc2ba88bd11822ab40c983c308ae1c9439186f10e061b04076804f06d6075419f8b108fef318445d88b50fea0aec44782bd10e2098457688bf0c7e195c3fb88b908b622dc63888bd18fa2cfc63f47f795da22fc31f865708860af443882bb111e22d43fb84210c76036c64088b706b2321404f8c8318d619f431186690cce201c55a4c8584c2) (ReplayFast.packedGroup 6 0x324a032c92106ee0de4032891916f62f9a032c58f124216840328575123a096415e88ce84b3216c43d8a430fed019642d818f0b1e01bc03283b1076e17fc11f82590576226457d8abd12392bee1d9806f076e18fc2a78bcf0a2e07222d0c92106ee2f842d04ad78326075253ec2bb1131292615d88ce89670ecc1db863f0965290e0c787a10e2a233c15d8a651131281e15e887a835f192c0d74a018326290c3fb48f98956125c00a48f182ce128c27e47d587d224e23dbc45d06b11abe09a80ea8abb28042ae45b3816224c22c6c0090022032a28ccced11a50aa64ab819311090a861548609054113e65e086ae86f726d407542d190e6083663888d0823b0474007800906f6079c10682d109f234d449c895d0a32083c0ce8c7111151466004800f06f6079c27c8d350b1913e600781e7041a08543ec830f11bd0c5e56b868e861f19ac33d411d823a34dc4b7420d801e00241bd805b041a23c2116cafb110d050633589d0823b003c004837b03ce09fc0a0845f023a188c16a820d05a234c428c8627093a0c3c3db8317045a16ca168c19f05a2085a18bc30d06020afa116c27f03ce0b5416d8147001e136c18b8a07045a13e40438070862f079c13f8215041e05c418b45b388be15e432b451984fe079c16a82db028e0834007800906f62c142d94141801e00241bd814111e22c0c0f382d30c4603fc3ea85189017067c2dc8a7c8fab260c4058115064116363ec88de8283003c0a081e70fb2146669b88de861f0fa422d811c8617179469642d18b4a34ba0bbc261144d05061068d370f6e09fc69881e7001e00241bd830b0072085410785b30a5e05c40bb85790a3200542538141072e3384044414185fe0c3c18b82d1024a05040b543178c5a292418b45198ce6160431683178ab20fa41ac420d83ce003c004837b04fe016c02b801505fe0c3c28c87d50ce6051c37e8317197a08ec106858c86171edc13f8d3103ce003c004837b1a661f9c18582fb061201c402b88f90b6605c40bb865708b60d642aa88d311aa236c67188e09a67002401c827f1a62079c007837b057e0c7417f8057042a16cc69980889a6f003c004837b0cd612a433f8d358b76169c00a4d33872e0f523dbc61d0ca604722d9c2150b661eda698c19d135d34be2dc8014935326a44ab856512b126a62b0856b12c104760f3800f00120dec13f8d2f023a067c2898cbd1a620d2c00a85a50faa085c0a389a89a63144c0cf84170a72129c2d28014823b34bc0f3800f00120dec6678d31082e129c08e87d5002934c60f3827f001e00241a9839d07360e7c554821502ee281c11687d9024a0b440a3862d0c8618f418b4d2f83ce003c004837b160623c4169866b094e016c07f8417073a08544c188de9a5b15bc2b689589a570aec46a4d298cca349e33d83a10cf9231668680ed118a1b42480c2ed1201349624984a50f25348e05486f31a4326d41484a318b6e19a433f437b820619d41bd8a3095d3049402b8ae89a3f02c42004c05815e301268ec0a316e501ee124824300f5346e17e82d2940317245004a038676280a68cc393083d345e072843c9a2b15dc29d860107260f5a663c671198d344e2ff83970bf533fe34088a8972f33fc5cb88a89a231c8c36089049a1f040c0924d0d82b603ba685c6210d3534264c08a8a99ff33fc45447d58ce61f52683c59d0a6933fe24b84ab19fe2bb43c94cff874233fa682cc7111411ece2c287b29a070af44534d018cd2125c33e4cff892e33f62cf87928dcf167c33d46d58daa1b9c06f4cfb8322061c3554cf98c8a154c2a786210a2e283c65581c897cf16ac2ce8bf293e318f42ea8aeb17ce143c00489f10aa133de0c78cf3920a165c5428a8e964f043c42449058ada2412484c909164d2df61f489b90fba0534667800701c92426679857512ca15dc4ae8909019e2df467ac19304c218e40df82a7186b30d43974cf38c82195a484c6411212272449c86570aee25746388b2692fb1dd43d0840312fa148a484c909008103460da80d09213190448445a18b6616845f94ce182c6237a66bc48b016a0f742228ac4912b040c44a4cd18c4e14ca653cbab0cad327e03584930cf131b62c785b10a42065c43643bd8ac60ef2630c63f18c108be2d5822e9407063c5014c2f88a231b23d5c66f0f550bde19482f68a170d6c285426d814609b2082c00d020927361f489cc979f0ecc1db855285f315b417c42c585c20b1209ccbcf027110162028c2e80a30b8c02843bd888e0ef25aac56f16a92cfe1308b3e8ef719143bd4c3784c230da111c56b0445280e2b78a0299070c9466b4c6d8ad233423d5c37f0f5531a61d78c8291830ea4460498f806a263a45dc63b1175310631c8c9e987f18d46344c23806630fa03dc3ad00f5306e3138ce08427197c10949cb88aa272a2abc6450aad2fee0048c6c97cf15c46114b4d8652310217bc03305ed193e48f8bfa81c7193c07148f184fe23c216cc64505b1142e01f850a82df09bc0b7426d84da2d32082c67502091e762af879c953b143c54e46d984ee306a01bc0370db1299e5f08a6697cb16a46534be18b4e2f9a5a8c5a317c91d063a08be091fb145447e4ab590b62d4245ac8b515690d0e49283428a9b00f42a64cbf8ce632fa1adc03f06b5010601f804099d724ac0058cea8c2f1ccc30b47118e22)))) (q (q (q (ReplayFast.packedGroup 6 0xd2c1a149298c621ecc4b1850f0c6601241fb82330c6a229c31782790c5a19ac4b7492582b22aea3d9c6310f66236402486331222234a3d9c62f0c6218d431987b30091244622d89f28f670aec451889d0ae6321a024c6350c6201244888bb71222012431a87b30576226a48ec58f170d1ece48e80490a1e15cc492845307621ecc2f2868318c20d5453943b18162181c30483b0924b012448e85730f6617943418c6106b230a431a80491222248615d889e923b31c448880490c6a080248ccc7112b924463d980490c6618c434188d911a62344488891598e2235a488c573122230a446a49118ae6143c46880b10bca181c304845318c20d5453983b18eb21d44393898107611ece03280490c621ecc46c88d111b615d463888d714c6237a486c9f311ad1ece318863500921ecc3644835925a31c449f480393620a323d9cbb700ca0aec452889b0aea298c682431f90062562029c2bb1139012631886070c12258c49b80b112de01244a8845300a621a40c5828d0e4a1c8c4ce86c11312347c5418483066a0c7c4ad899100ff181403f431f97ca31ec4b4405380a625bc3188963050a0c7c0c18a410a1e16dc29c8219004e2a7c1a8431f926e25bc024895108a602c43038609051a1c944ce831f1a3d16362b58520809325bc2c6804910d116364b780b10c62258c303860903160a34392858d133a091c638896912b62f9422a83351505014e49b896f0162182411f805312a20124434818b051a16360c5896f0c62258c30387250e4626743608c7112b611542628a8312d20cd45f2407f8b2e15ac5c940498092127c24883430cce33ba029c93712de02c4318896311ba0a14303860908a601fc461805310d2094c4b4858d1a3e1dd4393828d0306290428785b70a7214d419a855b078630622c6c96f063f120c024405388a608fc4b780b10c62258c303818b05ba29d456e87250e46120c244848b090a1bc44ce86c10e36013c541833500a6256c5f284c512d1014e47f8923068e2cc4029407f926e114c4b780b10c6a229c46e86070c120bec13c807f15fe1ecc434818b051a1c944ce8caf1a3d01fe31a88a711ba24dc4b780b1050a181c03f8847171a1dd436386f280ff019417d82790cd60b5411481b3106a2c9407f8343095624340f6800f0b1a0c7c038807f02512436032811d0f5200144c148f18dca022c06f48e58aee30a2467cd2b113d2266542852290f72754662485b92de254c22e8946900731c449a47118c121c440ec472d8e8221ac2d6896a8b43250464e89328aff19ac33f44df88b628e2259c8a9113612a4416443f936a0a32213c937108e12a44b743b792722124253849517e50ed62548493094a20e21d9c947193a24e21d8ca83051a0cd464b43a786762a0a1c5c4bb0e590dde2e2857e86e31acc3a6417986ae109a032c065124901be65481c480db32245e881c480cb233c5038371125601b4524889900ca245422e845f122224346768c71123a12cc48c406591320bd417988990c6a098422180650bca239440183b3074e0edc03780db097633b448e863f09662464696819306ee06d40db8559118a140c37486eb0eee1e642148bc10a42066c291838b169901be03286a10c6a098422188e510060ecc1d383b512222f4c48680b1167e31c40c88187123212cc48e85c9037e092c558824902b62d52036c8cf05762264036863f0c822ecc48e406d92560dc444c82ed118618d4130817905ce0ecc1da84371222036c676891d09662bec48c855b0326113c638890d00de0ddc42d806d000e333c1bcc09f0d110dde15389e703a901be1d9806f076e18a413f81c90ab101b61bb806d05ae041c0a0892882f30dc4173892b119e0ecc03783b70c4e18ac30e86230576226417688c306f22444676891d0ab20b540bc81c886f30ecc03683b512410dc646783b300da0ed41bc864106e210dc21c82bb10f50dc61d983b506f22f4c48688cf016219041b8892b0886117448a8c71123212cc48e83b101da03c4067844107b610fc3f1873315de29f221fc0650b920f0c2b788e510061a4402284df0cb6100460c8771066e1c0403d86a4876301942e483c30ade239440186e90dde1f5c36f87010d2201141b586a50cb60cdc03d437986f22454488892b00ca23941d3844d0ade1e9c48e84b31232292444c8261144e036c395872f0e62059436086f1155a099c56b8bf91a1a02b44c743799222233c1bc8a491132289c06d87310de2113c07780ed02a202c421f845f12190dc6467837106f3098453e4371919e29f41b8837706f2233c495806512520ed41d886a1122a23c441c80a90c6a1684395873102ca1bc4556891909662cf448e8bcf08ba06fc4868b2312212cf61b8837706f2233c495806512520ed41d886a1122a23c441c80a909fe13dc0a8849b150e24322d0c5a1144e2442495c92b17562cf43328928896715cc259406580ca233a490c43910f70fc4072406580ca246449283b3076a0aec15e8899124221ec48e8ced18e2324a561c1591585248649289210aea2bea649c91117a624325e7c3b3076a2f4c5d9cced12210196492806512420ec41db85770bf12c160c58290948700b41a94901837e0a8242dc6190c420ecc1db81b5037e2eca2ffc269120116861d983b5076e29c415182a5123a06d406781ae80cb019449242598c8e) (ReplayFast.packedGroup 6 0x163c653855b1726257c5f88c7b12d92446488892a94c70aec4704911809201ac01c86070c12244449d80b108a62b1452ec4830cf92446304803900921f5443689a70e4626240c5806b0c0a24444af807f12da15b463686790952348c42549118092238415d88ab0c7218ec4b38911129123e6141862c8fab00e4024892b00d61f52032c06511f10476032811c9493019469a413d80ca04f2520c065196d288e0328cb49423019465049b580ca298a005c0650015004e0328012935701945ab498380ca260a3ecc0650fb10056032801486270194189498d80ca288a127c065049d20960328aca8fcf019452e475b80ca1d6a37ec0650df90bfe03282fe80e30194038415f80ca057a3eac6050c1219ec4fb858f0b62257c4b681930ad6162e4c6828886e30dc4193425b912218e446c4233912218ec469417f892e2dc201cc2850466209415f8039009225cc31788a9104221ac51e86390c76062c16e82e312ca230c338830114661a644a985db0baa05fc4b58657167e116c49c4039850a209415f8233009218bc50888c305be22a44108973147a212431c863b12ca00e4310866d0cde2fcc0bf865708b6216c49c89190b721f9c5758c9903062cfc4b5417f8ab615cc4ae819318e224e41db84b280730194454863912ca0a1415f804912e628f4411862f195632844da831b060e288c02b803906e60dd40b983a10252096c520403980ca015c4118cab19420a140bf8039000e162c0148c808b170484094847b021100e602b80390b1602220bfc0650a2e1f54107817f03d22fd400a47d5833e05d44ae862d18e21f522c5c057039229240f7858b0b0a176c4d585510ae606c2524c20f042a06c42d6857318520f524dac04912e628f43178a850d321a6c26889b4942301245168285104a0afc1198049149228441428825057e08cc5428a7c953f090c01b4a8580ca18bc34d86091152208c51e8639146613544b28953130632ac1908071194201f442480a90de61bac0b2828d155a060c4ae85b9043129f6119892a94230a1441282bf046601245088a49860225ca508c62f12561a6c50884d1147929060328ca115d128f6454863b128d28463178699136b22a45f986390bb62592495c04912e520961198bc28fcf069c1a6853a8467019402482850c5e1f9c035867d1a4e19ec24188251256230c16e82df1052274424b885d196a168c57882329257209402482850fce0afc035867b1a4e19f44da830100ca18bc57a8479002a24aa4dac04900d619f4241886d03160b8c4258141046624ea412c06500920a143f382bf00d619ec693867d0c5e27dc2d885a7104a26d44618cb505be124c24b883b141b31c442049b580ca18bc1808479160624ae009800b06be0cc4199892a904b01246758491104924ae032862f0d3611e43c9800b0c7218ec3b3832f0ed230ac26a86551a2d2096024882512aa22ac4af896d19d618ec0c98493167e24ea3f3c0490c5e0aec47086651a5219f433d892b16e2169c2c288530fce0b74461492b88f2125c1868929906223b616f88c290f7019457f88ed001617ba401c0c7199d1ece20b802b0831137e24984a50685119620b8419142e3112119c6090162200c029c60708aa347a024c053046625a43d98285148201241fb860912de1bec213849b015210fc4a842878e4a02a44ea4233850a1ecc0298a410c66251402483f70c120a1c22c89510466109c054843f887e1bca119c62f0d0618c4319804900a62514143845912a20f0c22187b30bca15ec4b7895b0ad60a1452083f70466258c302860908ca148c29083350b1e107433f809f0c42199c1468b830e4a0d543818a7288cb18243d0879f0e4e1c0c146836b013e0cd423242878c5e18cc024805312de1ecc4ad856b050a29041fb8233128a18241438483084e126c0548951051a1a8422b8159189d0a1e3028609082e0a1c20c44b388b60fa43028609193a105c143c09f066a2832029c0490c6618d4318862f1252014c143892b0aea2ee2143c8d309be236a029c6350c6601243d982870966014c15d88a90936227a029c6350c6612cc0298c9d07d2116c20b802b06a60e7415d8cfe8967234c46f88d507d2116c24d887b082d0a1e341863500921ecc1fb84dd08ae0f0c14389b500a6284464884b306aa02a45b786f294230aec1434a0785be2aea4dac30b0c12014c22d8c9d1806027c015833506a60dac1ce87590e4e0a340c9868112b9014e319863500a524ae6438052850f18bc34186350c6601241e184570d4213743d9830b0c12224446988d711be0fa422d8193050e120c25488310152056462842878c120a1c5088c9c9253228c15d88d8901718242998535066a060c1b58aaf05111ece49488c30f6601241fb860912de202c24d842712a202a416f8a3d0515202e49488c30f6618cc4a2863112c601244da89691016254422c856f18060d2c495852d132219e2495c9b5125625a24dacbe517e20d2c4c8c6670cd20d0a405c929118618c43d989630a1e18cc02483f7046626442ad880b10d2062c16e89b4901718242db8471098219a41a1834b1016107451d809f0052060c3d4828d01761c9442389d58de21bca4c8c929118618c43d98963009215bc495c991125621a40c589b5848e1c42495c5b708e2130450d86691255264616e84c110d216dc5188a1b1257)) (q (ReplayFast.packedGroup 6 0x4c00a832c918b004c00a800b0ecd216e25285b514290e9e01c804912e225441d380b108a6216c638895b101625ba42dc66512dd202e4058a5d15b9202e33e89cf13ee295c434849705c6211a1d3c03912a224dc22b83a712dd1f56289862c8ef70d2c2dc853a874f012401c89710cca27444e78711108e169c1d382e310d11c4633e8d2709260d0a317c5a90cf518263328c5e8c0f0d2c20e460591b6167c5f545f7807201244b845eb807600fc21e431386261a6c34c84d50bb201c2275c95d076331c449c43a78c122b0a157c06b13a10a7e49784a3107508b64aa84a3109504de09a80ee80a713444c34039826e02c402984430c1200e43038ac5090608b43ea8a29123104de11683a700a6195422181370072226c485880911ce24c431d81930d4624b4392872318521bc4360892f0ada2fe40ea81bb053e06dc462422d874e014c22181370faa00e43038609076208b40588ac5090628a415743b18a1e014c32a860709d6110c304803916ce1c944ce8a83066a14dc0c180b1158a120c1d88285074e0afc09b87d5183a0d641aa803f084228a442d8b8d14e622e4424896b02a2139c127802289d70e9c0298655026e1f5401c889b0c7624b4614892f183a0d5401f84eb127114fe0b881c889d7143c22186090cca1dec49a8a7313ee1d6442e8727134d108e638894a874f108c15d8915074d108e27582bb00a6110c09b80390092181c304842311a217dc0588ac50a57120c60f88de884713ac15d80530caa110c09b87d50072181c30488d111be108c46c80b116ce2b1461485650e4a1c8c24188d50e061b0450a8b330b6e14fc5c581d689d7014c1d3850f0caa181c221860900722d9c392899d15060cd4299853703061c8c360851b0576237c2db8a35084b2e2c26243a7857604dc46842b38baa1542029c05305660124653855b026e1f5401c86070c120e9c058845518e22b144ae848314510e9e302889b127224c435181930e4626245aa42b3826e00e430386090c5e27cc0208423045a02c45b384550e4a2b14378848301da033c21e86230cfa0abe4b28639115108b644d86391265014e09b82bb11a224543048039026e0aec4688b670e4a267437880b105361f5431789f30082108c1168a8700a6233c0a884e70906008c46f86710cf90ab622a83a6845b132c21b84390c460acc5194137845a116c211862f0caa0d6401c87d5055a2bec2b681930c120a2439186c103aa06d42aa86210c0a2624290858f11fa04dc5658a3d1a460ed433c41378faa08b422d84230caa0d6401c82ad15f615b40c9860905121c8c36081d5036a154c2ea89890a7a0aec27588db0bd610940ac8136855b116c211862f0caa0d64287855515b623f422f8443055a28f4615866502f605c44ee862c855b18bc14d82bb055a233c46d88df078615bc332880b137e16d45b8422d845a14ac15745f792c2236c31c8bb8855f108c1f48049194e156c3ea8039050a1814304862f055e17dc388819305121c8c4c48523066a106c484c0410fb917de3178ca708460abc15d890911b619942fb4aaf85662722388c9570c722282295c049194e179411685790846012465387d50c5e0abe02083e9086e13444e4814d055e1f74072841b013214ac1a58c650c5a19b45f942af80760aec15788df18ca14442898c1b096712945b8442388460aec5748af48847234c31b88d8845b0124653855b0faa00e414286050c1218bc2b985750846236c4ac822d05760a2455788a514fa1c9439183e90966152c37886c113122b5c291829f066a106c04f80ed08ae2cf44a744238846012465385730ab61f5401c862f0bd6257446b8afb0cca0aec1f48a7d08ca0d542a5848309521a5c42084b516fa0f0c22b8b330ea6056466945eb8c0a18240c982890e221c8c2f58b9888472d5c1f48049194e15cc29e855b0faa00e45d9819308462df25d9cb5707d2012465385730a7a156c3ea8039050a1814304862f05121c8c4c4842309d60afc5be84b30a46148419a858f08361f742a58bb3167b132c4ed8499091e2cf434b4bb3939e254a5bec95d1296199424d846496df163c4e74b578092329c2b9853d0ab61f5401c8afb0326108c5ab4afb91ae0aec57d4b578c0a18241448723131213ac51e8afb16ab19944de852089d7181414d82bb119e235c46f85210cca163c4bc442591be24ac418442388ae0f0c304813702b605540ac8b5505121c4439282430de21c0c3c88a7306d600dc19a8425084603b4275809f0906107a09bc4570c122aec0548b5505121c44392824904861bc4381879101de29cc3fa8425026e00da5aac1930f9e24ac4ae4b3d8cda2902591c44f12812bee450863b127d17de02085f713920acc34c4ae98c722ba257ac8a30c762502557c8a50c76250a484c96b1212195422d894706b218dc4b282d985b2175415885529213329c4848575155e251a2fbcca70cca174c2fb8679193e129425480131482002c00a835f0662333a00dc01b02252ba631b889c9597116c22f893d0c76227a557c63712c929f61f48b7d087924ae33289d09223107c296867890db326c21b47d592560124035891112aa1f5443680390c12062c4d387250e461bc44ce86c1131229f449d80b118e2257c470845500a60aec076848311560a7c5f881d5150b15bc4b64a7d80d618144bc845f0936) (ReplayFast.packedGroup 6 0x2c43fc88c9119a29fc375878b0fb6080c3ba872716ce183c1328a450d1a12fc2e581911915011646e88d50d42179402188d1008a04f6241848b010620c2093c7fb0cfe19a43338b7100b62aa453d822903de004400480cb025204f409340838306064c0c588d710a611c42db84c1146219ac5b88023155229ec114808304b9011646a86a10306114c05881930316235c42985b7170e23642e48045080e076c19a82c315ba28ec494817f895605fa022c5c90aca1a843b687710f461f5c38080450d22150c0e586a483b7062c22980b10ff223242008d1d0c1a33ec346873d0fc22754172404391a2235446e80430d42076a082c1050cd619a433389290c0a337c5b8410591b619f44ff867b10a634fc302404391a22374021810503b50c26335867c820b23540588a5f0e4a1e4438e87d7133a080c24584890906114c5df872313121c6c37887f91192233402781050c16183432f865b115a28ac2bf86cd0b1e0e342c688d70b6e214c5c582068407114c5df87f911922334200860d0d1e1a3425f85cb0b8a2304279815b0809010e46888dd0086076e46d8ce31229010e46880b10e3e1bf417182dd048e20c4456804308c60a32082c68d1a861a3a021c8d10e3e09e4335824703e2235422980b1050a184c54987190f321974241857f0b1e163446b84c10b6a2dc4081810505ae0b6c18481db03da080c00480430196049a549c70d09891c7e14282be8dfb235422980b10dfa22b4131828d0e3a1c943eb86f10e062f2c5e48b851712013c01b8a728dfb2374321845301622334161866b04f21bf4146871d0e4a1c8c3eb86f1133a26240278bbf09f2100420383db0c1a18b4346868f008a172c2e284bf11b22ea4287834111ad13e642988c9119a120c245848908e20b9446b873f0ad613e237ec2790cd6237432188530ff62a4c37e883102b21c7a549c66b0586214c3fd87f911921c7c0a8815910620b94684811d00ae1cf457f88111a3200642f7471f8cd60b0c42984530ff2232438f8483091611c417288d715261cf238fc45301621c7a549c0b10c2a20441a380f115262a0a645c04f191531963358d2e94ef2fc46328be486fb29dc1be4aff892e343a36ec981177e0594335865d051a120c244825f0c1e184c408867f05aa1d7c2c781db0b8a1b7243dc66b1a120474321827915fe0b5c081887a9a8b0d0420343bf89120efc2794d43897e31a26a0c5110a6934262558cab8b7619fa32ec1651a110ca632e84b90d1d0c9619483251506239a1c7c389071e149a56ec51115b93186373894e96830fac5a04c47995620f2562c8a50f4e22724d8cc47180502de05b834718c226c420340a5814a2b12630c0b71749314e1d783ad0d211f3625d844b18c10c5e4ca87d7062e1f323dccc530d1d051e16a814705b51d761ce85bc8b9f145c13f8144878323042e7875d0f720f0435a4bc38bf22f0c2fd4d3f892e0b8c4184d3d8ae6143c31f81711a772e0c2d18b869a7319ac33e8d378cf6125c3024bad98d22eb43464d358d221a3c32e8c6896e702945b94147828e041a699c65f0bfe270c347499985022662697c67d1a4e19ec24b859f03b908e611c8b529a570d6465e4ca5994a19f433d84970b3e2d2268cc281020233c40094a778cd611c424b84ab00b2069c53b800a80db15ac2cb8cdd00d92b161f08ac4949706fc5254d17837e17fa621cc43054512b60ca84ac9a0b06840d487a899ff068c14c460989261822675c94f19c715dc4da4ce1997a235a545c0b5151610041f08cfa99a702d44c24027804e0d4a65ec63f0ae632f2627c281189d30862418c20847312ac5ef41718aaa153c0b88238998b09cc0a24cbd8a1e30ac2aa800902e22baa65bc5b7061d12b61a38522805f01640948121005e11ec2564c8199020a62627c3f1189d32d6667802d083532c63a883669223065c14848f591ea2442657c00b06a1162e307860b0b1532ae42187a7108912ce24984b28303076c0c04ca985ce1564650c5c10d21266e45689291335326e25d8428946f0ed441d47a58f4a0cec51b46858ffe221a2a1c60b0d0a150a504c505067628242914a7f82ca260453f4c97895633aa649c5af169132060d081a90f0d2b8624580b515c131b628788d698cb0e6c54e4409892612942048b3d0c5a0d7c005801500260cca1fdc33b0f3226041fd897e953b2f942d48351005a2a72630c6a1196128860c9833b14412d6e2b98c60967b199c5ad45318a62130459e4c51817a03142f74c4f82020272622c66d0cde0052037c03500dd21ee1af887a983f135434e44ad873612b260ec34f034e14e260dc3b906d52fae4b9863511512f3e33784d10d2d2f0e04383d695d32ba44234bb98aee329a5d9c00b002600543ab4b998ae631525bec6650d312d5e42b891896ab238431a8890967b19a448c4afb8bb614542ac4af58b4e0d0a574c49709560d0a56ec5a30a712b6e3ee841a959719b442b4609894a28ca1dbc3f7076a0eda0b5c5b51015048e33789190a6d01f60918127027e01f40b545f7894a124c67543a787e218b2024cd190a0100e61d385f7009200e44b7895b0c122b0e638893694bb0b7c424480b8016004c00a8768809300e4024897112de182449b8455016200e402489710cca202a51ec24700a128ce009800b002a1ec24c3c00b035524661a7834b06be))) (q (q (ReplayFast.packedGroup 6 0x9e42c44b2589123512447c26104c6223a349c4b50d2512061f784d10901088e5a88b7b0b3e256203fc56b00fe088c5c942178e3a1c943bb8703133a085a269c4d30d3525d62ba82d8885728e42ba85d50aa615442188b5e877315944ba421782a20f7431b8357042e10ac1b484b501d20ee460a848309f9285e0c588b88bdf285c2da8a1a8b131a6433e84791a4e19ec2c083f4846b162411a85de896f1efc2f843f586be17ba0bec17d00220fd2239c4b708e52c061ef84008bdf004c2f741858ad6063c0e8416f830a06e40b74aff909212844a946af825a1aba1bdc0db06f5074e0c781d293cb11fc4f2432b817e33fa136c0f304d909be195852283bf09bc0ef8a4695f719a4009424d89461aea105c67319e1057e105824d02bd0f361e687498e9214d20e1c6671765070615182a50386070455841db81b6113425d81da871724a44bc41db8716289c0ed88ba8987308c2614ae18aee18fc51c8be514a6104448c866917e124a631186670cd224a255ec5a303b92aa63338608944b20f44168ced1085215e4ca8a3e8f6702a4362476b89262d22362ca25052112062208097090111f633988568797009c20e427d8d8a1dac1e540e38c860fa42f589c917a6038c070847508fa300c3d9832d04fa1f52525c63f0ae6143c2a78171185614d429b89dd04fe292a545c93d113e33b44a64a4b8b0218b4522c675123128ee32089c881a318d40684a318072008a4fdc9fb083128ae1f68cce8f731f5c4ca865f0f7228fa504c027083d1e3e278878f06d127ee20b87b301760cb24f8c45f1471275622d864114f9272e22d83e917a6038c1b98475136127062888d06805b00b419649299232105a492c5af19f9245635188cb15dd185e282861714e112561ce8416833301f42538495033113e632184f8915f22bc32f8bcc8bdf002c00a85ee8b971f5c4ca85cb0376310a478c64b0a1e0e9c682412f8fae2654099812f148a0a92053c9f113e50076053801c83d3091c0f448e98abe282225ec44d09791ef631a87bc8e5b18e43964445888a2b82460cc5317590c5e01c831690f72f54545401d867e00721e0c3af078107a62b081e8897b036425e481185e62db23dec2ed1a650cae1958c0686271924189478b807223a23b7c14118c91cb62b08a4a8093126402446fd83262af2372c57318cd1b7601c8c78842f18dc10b46d58c6e27ea304c49b0c111b4e3238bce8d9b18f45be464d8c8a2bea2fec51b0e5915762d48be68a8709d4698439f8f6e142a013c39f004d13e63268962884b16c4187440584c22d9a0e2c50503890fee2da8ab487f3199c334883887e716ec3c9438d89461a021becc6f1a5509761b08cb0845f0dd4117423999da21fa114c1a3157d089e67688a08447184c5e3415f82be04920cccd190ce6004a00ec04b033200745cf421787ba111c0bc41e9831e165c2ae411f8a0a15845c940d1932a1f5c2ff80d10d1901f6080807d19b2027402d862307e63462032c11f092e019452481e9042d080e5b4884683df00cc36a41db938229120b9c0af01e104f658083a30bfa08d40b94131895607ba093c3c3139503ae1358bc681bf19f43358226814b15b41fd4083846a0d72021c2391949008e46f802303b6008c02188d511ba029435088ad04c6234422980b1010620c449489248107064c46b81830316214c2db8b8711b215942f288d108a602c4041848302fe2b7419a84070ee21b7c3b740a591aa1a84052883111a22acc46a40a58cd6235435085e505ce2c943fd81930316020c46b885302fe04741be406d8b762dc2022c66702fd008e022804311aa234422980b10ff22334075883100da22b413182ed05de0bc414687250de2267402786bf0dca041405284830046139c66040238046054466040a58162029406f40eb88a602c4245865d0dd61bca036c66b008a34dc184404591a223540368a5f0e461c044c486c10e4a1a84022848b106212142448483008603ac0118151117103ae05888d508a61bc4027899d0d421fe446488cd0afe04f42c788d70ad616341888bc117a2184c308834704462ea43af86ab026204d4369406d91a2235402284850912010c22980b1119a03ac46b856b06220fe403688ad0cbe098c17782f1051a1c7439287c90de22674283804f175101b646a84530ad60c441a386a1090a122424182e701621fe446488cd058619ac2bf86dd0b1e1bac38687bd0fb6013c11181270e46262427c8591048e1c1c5eb806c824f0a3454c860f102204e42e2875e81d7234446a86a1008a122c41884850912120c021845301621fe446488cd050a04f445680230cbe098c17682dd05de0bc40a8828d10a61c7439285b70fae1bc4093804f01d6069c0cf8c690d7e1e1c61888f0827b130446a82e701621fe4335857f0b6a2dc408182d704be09e41468891138e2cfa022c04311a202c446a84530cba1bac350804f18e2235c09e88d111ba02c432e87db0dd60b9c3fc88cd008a22b413182ed17920bc414686bf0e4a1b944ce8d1d01bf305406f80ec808b02c432e870d050a01143ba87271532224443d842483df16d433f40458cd62c942038335008a05fc33f85b516e2040c16b8279057d01163fd8add18b21092021c043008a076e46e88db0326072e67188d6827b1bcc418404591aa010c46885e50d42011409e86a108a6) (ReplayFast.packedGroup 6 0x262405d80ed026e07543c3821b02da1afc6118709038a066a070c2b9018f027c06388d31916234444888db19da236451c841301c1031e28d88db01b2031c46840d993aa116c28540c781b2238446d871f10e61904210889100ea2354011809f173a20c405c8787018e25fc24180e188da237a063c16d067615b422b88cd11921db43ba8771018e1f5c36386df11b233040278bf906d60d9c2ba851709d213841aa80370a9e0bcc65040d98e3e21cc46d856d00ea235422b88910046027c46688c917aa234419d8b9d106202e43c3816d01b225fc3b880c70dbe23641b3857506aa155a06cc4831452237a063c1bf0a0a1db43ba87710f461b1c38a89890e5a013c07681d7095a2d9203bcaad0e461b040c98a6480eb236c063839f00ee234422a815f11ae0cec26e809f0ff2233406c88d30c82117415c8c291472224412d87dd0ab60a5446c83db037e14142018c2712fa1db43b880d70d8e1c543d186df13122a1c0eb836b0a3e01d410f838704f9036603b88d102be235c04f8388818f057c03b88d118da235a03bc15f11ae1374011809f11b61fe4466845f13e20e7c46c85050abe093432182b910e6064c082807711a60fa44e48a0b01c21274063407786ae113c0c980390abe141436282910e3a1c9439187a30de21c0c360854101da0d9c1b480d9067201dc112827c849b057c46d845f073e22444ea8c5911a5057e46d88e511a6057c468845f13b2190c62c889082bf0fdc46d88e511a60e7c0af82b9112232f4629415f90e60fdc46d857700461fec06580c90022024c126844715d6143c0d585ad079a1d24250815e888f236c47288d3013e236410b8105820a237a126c8730316214c12688de842f159c2238291042e22e21c4c2b91915008e46f802311aa00ac014809f146a1cec439810511b6064c638829111a21c8c1c489f11312163c3fb88d88e7700a40158a350046235406288d10572236c1cf809f1916234c320845d14a21f74302873a9917224422a833b07ba036c6134023805600a446f8a350046031405f8c8591a231e65ce88308047237c4398029005628d426e8c790182008c5188605092e28a263cc83110e6041404f815918dd008e06080230cf528d646d88d7146a15dc29d4c6f8326115c3624c6d98e221ca518ca3111c1150e2bb8af8833309cc2a1832b03321e1a633c5131341319615c887298bf304c4484a458ce629124e9c2b9112123d64e9849b0c3a23d432b4c599472314e67688d8988722b461cc183157d2db667688908e73092412189e086fb33b449642f193e60aec22f837c830309a439c873305460b1c0da818082670bc416481330d1d07e61e180cd0b9207e42f9499b84c6065c16e82888f6f28440f28d1a804700e4011806a877b19ac0d8438b8f5a1d6428d88db146a15dc61c8ae111b1011639380450522236c04f8a49193a2fc45b683590c422fbc570822e808b1c5436387270e8616dc02288d1077a20c405486f311aa126c22f838a877b12a434040458b6e02c44cd89f7008a1a021c6c3f7016200e43fc88cd11c2008c614865711a61edc6718b5b11b623641de87270e2a1d0c65b85b7071a266a3a1c85317161d0a606c2af10612b460558c6294d31ee43a78b32949302c405488d1095220c228cc45b0a310bbe143828884430bbc16382210d190ace32282b2935b338c46f49798e5a179c53441ad835a237a348c6f311a906b60d68691036319f433d8d270926168c5b841ad852e00a40d681b115a225e406347c18d021f0433e497991be12a44e886810f8319a4524479598be117c30c86568e33116c1ac40958126025410546918cce19a45b884a5058b16d4340420786e60dfc2de40eb85c21c2c38689950e3229e43a387c1040e1b44162804b01d51a2e22d8c028c671164601446d8d0219f43348604830b091c0c2438988be126c4bc8623082d09ee3d189950b9215940df89ac838f113425d86a109ba18cc21087950f021d641ac87cd07861e9c3fa848311b205640aa815b0c7e20c41c4842901b609ec4488c0d057215bc439836b00460cd40e343898c7e1f8c3ac87f911921834236868b0b8231a41c4836b0ab615a4636854e84f712ec3ca844d0d421fd40ac88310f4e236431f815b02aa1f3424183c308420d6426e86330fc61d643fc88c9019e036c448827b05ce34d434883890a1e0dac2b488d684f70ae413d88730ade008c1b58335083a030405d8786981b1e9c46c863f0f2a1f3424185e50d06189c31186550a9e2e0c2c0867911bd1a463f187590d2234d42e083890a9e156c1b541c78c661f8c3c08417083e189c1ed83ed018210a43c380cf01b622440e38ca904f5066605d8198980f235c0c7885297cf19140b841a983520684198410987da0fac084413783260762096c12d026d2f86187867d09262f825eac683173d2f3e3418bb883330a040cc4bcb8b4a350204bc09701ca04fc0904af58b762bd25e4ccef0e212eb604f8c84940b28143fa4b9f88b62ee451c804113a92e263738710970b0e842df493d925e116c49e41238c42048a5bec99502ed2db63328bf0891305d41414485832e2e8a0f9c1f3058d0dee1bd898487fb125c5a4426f891212141fe826e96d330340f74b5f97c2299c2cf886692eb170439642b192ea28e421585d508620ac434e4589873e25d2186c649061a)) (q (ReplayFast.packedGroup 6 0x1c5445682f505e603b468680ef04e61b4404f815910620a640c184c503aa2e2c0db8199191e234200ec8db0046011443982b9112207bc02388d101b2234c1198359018e113c67688e111b218fc2ba8a5313e2235403a88ad012e30e400e40978aea18fc55f81710c42093200ec89111b633b446c8a5311ae23344648853039612ec06d844f0ada056462e80ef048a1ba437789950eee1b0445d842903aa0bd430883e5003a263a03ac0db147e1cc446f86f106260564077404783de235c02288730572224446d807511aa029c0238c070aea041446c407583de235c022887305721154448802311b60e7c03a88d904b607140df8ced0ca21954469825911c204140c18c39180e025c456883104d20bb4055824b0cbe185c06783db08790416282833b0ada22645324075808a21cc46d839f057207bc46b863f0aea294c61488d3191602ac0e5404591b604140b6819b11ae15dc03a8443041a234422d88d306b20112106c19b11ae236c2bb81c511b201d43298225115a098c0b681050e3e0a240b2822b11aa16241c688de833708340b68225115a098c08282890e462624360871f0c86008c46d856d03aa06d40cd865508b607141ac88d914a6155428186270a460cd446f84b30839066e46d816d044a22b4131810505121c8c4c4856d0776235422b80230ff223344648a3911b214140cd838a8777008c46d89f111b21414291833514c2237a112c22511bd0e2e29189df11a505b646d819311ae15dc0b681c50a1e2362112c10511b619ac1dd838b17e219e446b858f0c0a1c7c3218279044a1c8c4c4856d169e14844688503137d0eee0c9818b11ae32dc429438b8cd60e2c41888db0776235c2bb8075038a23645f2841114ed0eee0828c7114920894468872509361bc4348438b9a72237a1c4c42f06b10d860548c628563159c36a8ac703a9031e44888d306b233b4063406d8b4e01b212ac50f13e6102c316423788620d62053c4dd014e319432183f711b628c463888d70aee2f3c0e2846105622362053c0a7008e1c7c43940a787ee137444880a70c82008c46d87f9119a15dc2ba88d711b201046388b9d10e620c410b81830caa025a10bc45314ca0294386409794321b6414c87870c56016404b843c814f236c469846119da01d42ba88d8808f08ac03a84430046236c3fc88cd008e235c0528183180e0a64312824c814b15b4602879913020292023c4dd0572071446c88db014e095402387590d8e2a6c0e540a791b60fdc53b88de814b02945a380a304dd011e44883f709ba01d4230822b1302071446c844311b6188415f8255014e085c47088db119a232445681cb09162a6c0ac8b9d05a21ba437788d7132a268c5a18853048a011c5b040a787ee01d422188db0baa3254159835508622c2c34e88d7046e029c0d081c884ab0dd42e88583178508ae0e288d90c7e01d4221802311b61cac3bc86eb0e1a1d441b08891045623845aa871f04aa21cc4698a9b10620e243108625071622b42ff81b51946072a1c5c443053205c41aa84331616313c64088d68713071446c80750046236c1c485d103950e2644883f70c7e0e2465e855311ae06d42b685ff188607521c4c44306aa10bc58588d70a1e18b42a88273036a17fc456422b838a23643bc836111221c341fb863f00ea236c2ea8c9506aa25dc46984310d2e071446c88db0baa1884336866f05662dc40da8d13047e08ac29f80a711ae15b40eb436189ba236c1fb82b910e628c403a84610c7e0ac212ac89101b62b7c37183550976155c47041cb8626237a0e2c075038a21cc15c889119da234c22e88d50a32234412a88db11be0c4c5ce81ca862720c40bf846c85a302bc597429587ba2b443758981171909f60bf867c84ab071443982b9112206fc46d82550cda19cc2c1858711c222b42fd85ff047e1cbc360825d8ace075a12ac8db0dce237a126c9ff11bd085e33588de83df26b446d41c5820a236c0e2819311ae05b431081830316214c2a183350b5a01d422187fb03de234c22e845b11a228c438f856706260d8412a8751183618020f7c07511b607140c1819311ae062c4298543066a07bc0b685030b5a00e4221856706ae085c468877b06ce1d3c3d185410b8217ec2fc825507ad085e03a88db038a060c0c988d70316214c2a1833503de10841fb846083df110c22f88d10ace0d5c12e41c580ea159c08281c503de117c46880b1042d07be46a80750ace04140e2842108861fe446688c908c207bc46b819b044a237a0cdc50506ae159c01c871d0e4a1c8c3bb87a30e0626245958541156e0da45d1819b037206f42be83bb09850896144829104c6087e5248309115907be29e80750ace04140e280410886011646f83bd008a0e2a0e2c44311b62334469845d08b623544688a31016231c445c8a5f0d06235c0aa815b0e4a1c8c38f86f1133a1b0414d80ed03b2075410d81ef0a5634720b6c18303162684429415f8d0e1f2203ac8db147201d2070c8571159031e64a88d880eb195c46c86410c862db4469402391b6008c4d688d68047008c06382b905a1008e063864300ea235404f88db08ae008c22d83e914720ae40208873087a04140c980cf136e0a42011c0c70ada01d446a84570536008c04f87f9119a232446980e110e604140c98c6f052205540ac815b0e4a1c8c41886f10d82) (ReplayFast.packedGroup 6 0x22ca08dc9330952210a08ac0c70956125c462823319dd031e0638964819731a461840c783f224cc1df813301960e7c44280c710860834154818b022a046a063c313018d07e61cf888518e20c4c4ab413392c6032c229844d0b41046e2388864822b188c303823281970e7c1778933013e096c4b088850072246c229896506120c4c1df88bf12ae19f4340859904c62f6c32f82330b1e1a8438e87250e460e0c2dd87350fae1bc44ce8865044204cc5df8ac102b62ea428381f88193032408a809301fe046c065898300520b3c1904115822a1eda1dfc39f110a19f41848681046622fc2dd82dd10c90dc60c3837116650bbe22b83bf117e258c219825b12c2100c35088d912ca259c5d5892b10860564177845b07d2104a177c09f073e2214177894088670e7c44282df05ba210c4b28865018202ec3e087668807258c201894107d2116c57e88d908270aec484440392ca258c1df88bf11b216646098bb686270c4c33e43bf86122592177c37b176d096e1cf8885077e064c20188bf04c6096c42182df05dd096e4b284130466096c33e440388060e7c44283bf18e224cc0a08964882716bc66f440390860564201866b12c9100e1cf8885077e064c2f283bb18e20b8c499896517c2219212dc67b092e096a1dfc957077e0e7c44289650b52100c187884305be22fa205ca110f6e079408b8214877f255c1df884312ca100e2d48cdf046619ea1fccbf904c200e468680ed054e02b4050898e879b12a45dd43bf92c623641cf88850576228c130815901520e7c44283bd88ae2aea1ddc4570f650e7e46c82bd12c50e36123876087170bcc2e543778cbe278a195c0db19350c4e34085b504650c3624f84910466315c46242658c36342a12dc59f1189093635081da80ff091c3b0807e846719a433388c48457191c34c42258f6e049210fc4c1069e295400541e9962a2c5a09cc5970ad6091c01c87f91192087c5c987970f421e6c3eb87270e2a1efc1338a75030a1d8445682250c1e099413086a70e0e04e446f88e1112219ac18641398b2e15ac35081e9176204e2112c5970ad6087c5c987a103161c9c53a88ad11be0894146421f91be091c0c584630c26062c53a821f051908965248308841b05643d9407982b613cc03c81d88417007446e41f98cbe07841bb41ef88fe2aaa0e5c0db016230920e3c03904c6197c3e441c58df62e2433384de81eb197c1648a4701ea03dc59a41b18aea175467c41ad812231320cdc88f0511066652e888a82e72454351894116fa1c72036c06d10a505b61af80150016004c1968331082d051630e83f481c7027c054863f018e038c33d867d076e14542c0855881c7188c33383f9076e275a063c4a9014f274434086230cd2199c20e880700160d4a023c24903ad008e011849b125206c2011c023008e06c2011c0230ae6029c0714023803a179450f879501c6190c053850f0046031c1ac81831a75038e071801d0bca34f4011835881c7238446a801d11b201043d38c9111a5031e46a801d0ade238432180a70a1e008c4698359038e155438a8b80814f2354470801d11b201043d380e311a501f617687b880eb197c5ff402391aa008c22d890d1122235422b845b07d2238400e84210a36272c1aa8a730eb21d443a987270d8e1c543cc878d18ca15bc22b86a1119a064c1338137195a090c124848316d203b452488de808f188c310866d0cde24645b887d3082e06b41d0853880470a6c15f8023008e237c332867b0cfa27dc03685a70966235c24b8c84808f0a6c15f80230c7a00741e1856f1716237c0238183180e01d43e2871303ae06d40df88d90a1e2e1c2b9858f0aa217042f840758046199422b801d078615bc378870306d60cd456e827d1062056454d86f301de234404f80db09663274469404785360afc011801d11be19945c5863d0d060f0c2b784c50e161c34389870f132a1ddc3cc87910f7e2dbc2f885c10d9a1a5c17384b51176234c36989cf0cfa115c1e18483074213b45b881590b46303446b8a8f11a101160ac84ec804700741e1856f11c21a8403e8183008a2ccc3a987bf0046214c5c58c0703f217d448e88d88047115c00e804516661d643638bf90ea61e343a787d70e6a265401188d311c21a8414d8b550ff61fe446688c903e2011c456826905da197c03a8a3f14f217fc346868f11a2034c0db85c509722acc02e815b02e60efc4bd404580fa007401188d311c2115c26e829b0ff223241aa8c9111a2011446c8327197a1d2c46b8c07032a062402386a7191e22b40698728808b1a842b781bf05d622b40228853171607e404bcb1b04b901f600e802311a6238435083c309ba15bc14d807d10a62e2c26287130e1e1c0c3df8b330d4a17d41aa85c90b2e324467088d880fb007401188d311c21a8414d8b5508ae0f0c2b787fb0ff223340f88047115a0bac46c807511a22acc03e8b3306d60d5419d8ce080fb197c350826910220bb43a78759132a1cd43eb8715147e1d1c2ff868d0d1e131406981b70b8a12e4124805c80eb0bb435084dd0536324422d83e906aa29a2023c641003a238435084dd04e601144688c9108b60fa402086570a92051446f404584e613745598831023a0cac3c380b9020201f4105817f11bd008e47086a105362d5422b84dd0ade1fe446688c901b6071c62f81db0d8e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ae575807e8a4314f43d545198f9601fa28bc55700fd14565c1807e8a1f286c03f450b994601fa276c6e500fd13a6509807e89c32f9403f44db985601fa261caf300fd13065c3807e895b23f403f44a1947201fa238c9f300fd11b62eb807e888f177403f44338bb601fa209c51700fd100e29e857887f3152c03f43bf8ae601fa1cfc64500fd0e66325807e872f18fc03f43838a7a177a1bcc55900fd0dd62a9807e86e7154403f43718aaa01fa1aec54f00fd0c4e2ea807e85f7152403f425b8a2a01fa117c50f00fd08ae29e835c808314f402041af8ae201fa0c2c57500fd0126117881f0092117c22e880d020f003c00680050efe1fec40f82bd0fde08ac0c24049801e00140068787001a019c1b9822f035e0e5c1d0881f0a02059c0838005001e1d8c0a8803b09ee05cc01f804909b619044e485eb0efe18ac31182bd063a115405587ef05ae098450388b0845f003c002800d0f6206bc1ce83a1103e01a4033805f045e27d4345880d05f6208c2dd87eb10363334189881302e6036c22b881f048e241415e870b0e261fbc4ca86f104b50c4e0b98313061b207c01f803d0c7e2e6217dc1af0b5e208a117c1af103e1fec117881b0b560e0a117c00f000a00343d881af0742208c11786a1167108be0d7800f000a00343d8822f104616ec3f58a03102508be0d785b5104508ae40f8173053600fc6768cbd102d06be0078005001a1e1c0d789cf104507b618086710455012640f82bd0fde05cc034806700be003c002800d05f62034676844f01b6205c4f9881318e227d4344809f015201240b38762835f07b440d837506e6207c034806700be00fc01e8005001a1784117837906e2205c31f85590ae6189c409830d035e0af43f78c7113ea276c401430d8caa207a0d7c173001e205c413806900ce017c002800d0f62136435081af101a304c1864371903e195415ac81f02e633b44068641104e06fc01f87fd100a003c002803b001a27243bf8455057a1fbc05883710e160974023824305690dc60b9806900ce017c4ca837086f307b440d806906ea1784117882706e6207c0b9803f007a154c03f8ced06f2203440986410cae207c0b98ced101a1904033803f001e001401d800d088611743d884d9078611043138cd10a6a0cd40c1836b16ee2c221bcc173037e0aac3d6873300d2019c02f83718bfe0c3656c830f104508be01f803d0ab615942a9881683db07b410bc55b103e00fc01e85670ada205c409863f18a907b6034806700be085c18689f503da05cc03f81bf103e0a6c01f8371189608bc2bb880d0c36195c22c8c9083db207c02f806900ce0c344fa87fb06ea05cc01f803d0c7e15d42aa8a390c42189c314850f0886116c15e8813101a1fbc06d81ed0c020e541c98379083907b640f82bd0fde01a40078005001a08fc129831b026e1fac0f682d50e1a22c40b2899a861b1fec40f803f007a0c3440b863f0aea1554287838390260af463887ee861b085c3fd837500d214f41ae830d0fde02c40b981bf103e01dc1c18ac910250c3640f82bd0ff5085e0078005001a0c343d88ccd02e600fc40f829b192a01fc0df868300be33b44068b9f0efe085c40982bd0fde098405883831a2a060c5728b08870705cc130823f04a61fac0c58ae6842f05cc4028031001e00140068b9d042e1d8c0c1818f081e094c53d4371903e05cc14d803f13aa33b4406430d85f620340b9830d062733b403f430d903e05cc14d803f19290bee40f803f00762daa177c9a5131633720fcc49303f10b3e16f8cd2835f00fc01e803b035d0aa61cc83d884b705cc3fe880507f108ce0568ba4844316dc20741f9894a0d7a0c2cc71102505ce0078005001a1e1c3f982bb103d046e4a18ced1149024e04981ee819319c434c869b01922b4c16a82d305022792064c01104fe279416b407f92c601fc4b240c782520324112407f91b201fc4a680c712662c4c03f894d018e24cc24d811b1452259a08dc07f129a031c499845f0576126c08d84211646228c06d8309117e0efc1cf888505da1ca40b9809f11ea255a08dc07f129a24cc22f89410b420fa448440c7976e01fc4a6839f110a31c44ab811b08aa010405880c712822bf422e89850e4a1bc407680cf087a0f6c4ce839f110a31c44ab84551a3e120c189411b80fe253418683be818f0e7c44280b103962e3c60a8483077d02de552842880ff031c12d8961073e221403f86a112c623644b28967175601ac3d580b7139e34a44628cef0b02219436682dd060222fa05bc25b12c225944b180c702362364241839f110a23dc40a8457030a24cc53f86eb0e1a1d440fc8725133a30540278cc1016e29cc0aa8a9f098907e6499839f110a10145db418584b6258403f88d912c61a845d580c712ce1eac4b2806b02360e7c44284a5118a33bc4328b0512ca031c2548843073e0a1c442407f80fe258a099c2fb04f20b5203fc0c70266210c03f84a912c904561e482490be901fe03f8964816f06442298703133a2dcc1b8407f873e221449988d90576228c13080b108a604cc42180c70906096c4b0891b11ee125c255811504662314432867b0316163c2d18a990cba255c4d487250e461cac375870d016e06144ce8989009e01fc5b986af131d046e1cf8885015202c408d4133818e120c12d8961073e22140ac88c71876) (ReplayFast.packedGroup 6 0x110c020845708aa113c024890b121e19041f489cd0ba21f721d7c923075e0eac1d480390ace23341b4874f0f46151c0df82bb112d175604c8b568ba30aec46645cf85c626922d0c7190cad145e12f82630c5a19d446140d185da034216cc2d90a2d0606176818089a708bc1df82bb0b4108a6062822882e719bc26940c9998e032419681728a27144c12742b3835e08bc1594225873e0c4c34c4217845e18b2104c21705fe082407f82248b970e5c20989bf0239160e1f681a913b9012646a895100920af44404541831e2d8a29ecc75151d0126024895089a707a4269807081c7077c071450b81e203b40ab8ab0884716c435d8aa90cf50966072814b027e0c8209bc0f505ad03ae17189108093254c075804912aa24bc467813710c232ec21141378162062c54c87230d82108c63d8cea809324bc21188d5125e04dc2418259118619ac1878cb71a4e168c67588611466125c23d883f0366227c17180b511de244c66987250e461bc44ce86c108aa0b445f4856f00910966497813719d609642348669092e19ec4fb883f0b1e142c430425984b219ec69385a31465096646a8455016204dc24186210cce19dc519839b0a6614e41df818304b2248209bc1370cf9142e40788ef122628f209bc30901aa188433486671466160c2da8cdf10c220fc13182dd031602d414787250de21c744ca872311de244c22a853d17d20efc467853316860cd402586b681d7254c07581370c12160c430850b0a8218843348a33123216d466f8533107e14f41df4541831627445f8883f129e02a42a0450b929604dc304830901aa160c43082dd04c6142c5988a008a1704dc304858310c20c2406a83f70a15160e3e089ab0d0219f43d885bb15f5142e4cd871d0e4626543608905048e253c250893d119e036c51f41378cce33bc4e88861107e0b8c28586790b46252c2c18397015204da2c1c94b11aa199c67788611242199c61e8c608a17142c32183970c82160a285c66719de21844e8883f05c602a429e81371296168c23883bf0822143a09bc19705221c8c360856d026e075412381b5129e0614285453d8152062c03387230d82299446740eb92a6255403580eb19de182451440eb92aa254c29e80d500d62eac43080eb11a915660c58541848e118c03340eb925620fc05482dd04c600e440788ef1226273c514858f0c12168c2c08c611296283c34c8197113e0b9c0f4878b00e6091c2b580eb0eca2b9a29ecbab12aa050429e88d50602032229ec30f1452169c304444b86ae18dc56f87050f3907de0ea81f703ad103e58c8968823b00440f3811d028d102e1f483990c590a2615e8968818f0a244c58526800b0014063435f800a102a112c005044906a600281a886a700143db407d800a01f2016c00500590d4600289fa866700143dc4331800a3142196c00514210c3600287c285ff00144c142b5800a0cb2127c005066508860028330842f00143ec41f9800a21da0f4c005131905ce002824e820f00143ad40f5800a0bfa038c00500e1038e17080f480ff08bc1df853680d3126c319406785c62c1202fc7150d8e2fa4024c1e901d900fe25489d117da1a0201ec82d00772e5c452403188b6005e436843c801f001432f82ed04d20cc4199832f132a1f5c2ff8a3f14e2289c0da80cf06f21da422085c1096a1a52006c5d9060a1a72002c00f001a00143c387af00be005c018804900761da440f8173007e00f467680db0aea01fc15e878301c61a2202fc005001e00343d78173001e0034002803100761da431d82170f62019c02f86a1049a304c17388c3061e0c240a081f914b21614169405f801e0034002803100761da40b9803f007a1d140358ced0a8207e433e403b903e00fc01d845b147501260078005001a085c3d8881f007e00ec221844b14761da2018c00f001a001402f806900ce27d43c3881f057a1e0c0188c710ead00c60068005001e207c02f806900ce27d43c382bd0f06041c3b48641042e1ec40b98049007e00c401d8351044215dc32a80170872209421e8b3f09a2189c0c1818b06be14e42d2840e8443003c002800d00920d4402f806900ce27d411087ae84b3299432e870c8443003c002800d042e1ec40b98031136a005c59f81830316088429d4217903e003c002800d042e117422f81070ed1085e0b9829b103e01a4033805f007e003c002800d199a085c00b82590eae0ad43b489d513ea0af46388782856b003c002800d103e085c00b817319da15640834259801e0014006881f02e623941788ced0ed1085e007800d000a207c01d8ccd02e60a6c024803f042e0c341788ced0ed210e412c84c7056a0d7c2d187ae861b003c0068005103e33340b9829b009201a4033805f007e1d5c1a982bd0f0631c44fa89d50ed2036c2278689013e02a420f849d0ec501fe409830d00fd020e29e8082846b14f411a45a197ce01fa071c0e300fd0bc6178807e84ab095403f41b1836201fa159c2b300fd162629e8b90885710ac03f45878bde01fa2c1c53d151515f629e8a248af3292c03f457595c201fa068c0d100fd15ce529807e8ae323c403f455993e201fa2abc5cf00fd155653b807e8aa714f46234409881201fa0b8c17100fd1546695807e8a9f2d6c03f454b997a01fa2a4ca9d00fd150e59e807e8a83193403f42d985b201fa29fccf900fd)) (q (ReplayFast.packedGroup 6 0xa42aa454f938e2a6227ec18b048e13da27cc0a90ab113de262846396ee2cca200cbab0c5909c613884f90c590fce3238aca8777199433e8cef1a490e6e2d383f285ef01a432b412b90e60074095858f0b6e0bdc46880230886194c034845b0caa234c1ac83c3171615bc3a187130e1e1c0c3df8c7d0be208bc2e0835c85ef21cc13e812b0b6e214c0588559003909f609585a3005209f441841b997f60a0a095c67b00530eec09581a5005a118c0c180290cca18840dc82f7003a17945c5856f08aa0e6c1df854f0a660d5419a836718e61d621cdc02d00d60eec09582f7003a15bc0d28b8b0cd603540c184fd13a50bde09582bd005906e6095802d00520af4468412b805204ac27b887c8257118c34080290c4204ac299839b0e9104ae303802d08c61a041dd818300d6156c1df866b01aa098c24180b1051a1c743928723132a1bc44ce86c11a2e115454380ed03aa1004168812b03720bda303c02d19c6118c340806b17be221c66f836918fe20aa302c2bb10dd17e635086a48a1711c40b38550805b00b446e40218042142a02fc02100bd01be010806e8bdf008439c40a580420292137c02104dd17ae010897a838300840e045e18042320a2efc021161d0be601082f88bbb00844c745db80422d322ebc0211859174601086608a3b008428e42e980420ba22c8c0210dad154e0108bc68a8f00845eb405180420142297c02113c113fe010859089eb00845d4436f80420dba152c0210d69080e01086d0835f008458841ab80421d7a0d0c0210d7d03ce0108b4280bb008402e40e380422932059c021156102760588936805b2644016888908c60eec0c1866b099e230c27d84fe8023001c00881aa805b13d4016855b077606940d08463030601ac6828869056e229c04e8a6503b206bc1238968813b19ac46182ed04d218d44c886590c46189438589950e6a0a9406780b3013a03cc65c84fe8167008438986f10e161cd43868455103a23fc04f820317d202cc0714501856e229a27ec26905da06fc5a244f5805224da016c3bb0342118c33486670c4214cc01689eb0025118e3338669077616d4009800b002a1e1c2318b95057a3412231c3bb0cd2199c2da800b002a16dc14281aa877719a4333866b0a36230c27a826309fa14042da8b7b0b6e0eec3c28ab4851f02c4231828e8a0300a433486670c4214e4340839b195d13f601486690cce18844f781dc89eb19a4333862109ea2e544f68b4889eb19a431084f5057a295c4f6899089eb19a4333862113de2dc21ddc6690cce19ac3108013002a002c45a82b505ba14e42db8ab4858b17fc58682a682d72d9c41d40298cd2199c3108919005214e42da8b7102d62e5415e8a56805300a425284fd058900a63338669123200a4162852f002600543c3816b16921a0415e84de858b199c33489190c461884299853709ea19dc14b841c805319a433386230052002c252841c82d70eec333866912320a1427a816b05890eee33386691232188414284f502d60eec333866912320ed414284f509fb14bc34043bb94ae14e2162c10b050a0eec33386691232188c178841d058a29021ddc6670cd22464335862102b213f429c818311da0eea0b5c57702d60efa27fccdf108d13f63348a5682d713fc33580d50cce19a448c806b0c42146c27e8501076a1a2c2a9803f0f4e05ac340450188ae0b7c459820d0dde060c0c587010a72219c2c780cc89ff0bc4034892889fb19ac06a86670cd2246431085b70d0214e41da82f1030613ee16f8d2289ef19a4333866b0c42077445b85b519be20ec16f868107360da429c84570306083227ac6690cce188429985370b6a16dc0cec015130d02fe0028c330173015c07a406590a6237c05c80bf0f0e067403287c089bb0fa44d844d98936021424c44d78cfa1a043e0866712521d72267c3690d01008601088cc899b2d0420c84b105e100860108879057a248a265c2f10cf9038e17080e2801f18d400741c18c720702199c63506650e2e31a838a849b18d412641db8c76076a097c635025d032618080c88993115c55b41798c6e05e2263c4571a1901d631a807486ef18d41bb429f85e20a7a233c4dd08cd12be26e84ae88c3137423043d789ba0f5a1eac4dd07a912c626e84d88947137426b449f89ba12c2024c4ff0091127627e8048893713ec024449989ee0122248c501009105a60b4804882c30584024448f898e012222fc49100911176247804888b3116402443cf879e01221e9c3d3009110b627a8048875f133402443ad899e01221d5c4c900910ea6265804886db12640244369893e01221b2c49d00910d26251804885e3126c024416788ba0122034c45f009100be0b380488043248c46683af0576225c1308069121602c46388917045e0efc178804906921d6439386c7051a1bcc6608183031620dc0a884c10a6e14ac42c802b004216dc0174349875e01a44858c71122e0bc4024845507560ea45998363123e0cd4270892680d30aec1a4890f075e0e5c1d583a908b6128432b891f0ab60da4599836500920cd4034892686d30ebc1a4890f08b611c448b88970eb21c9c556809f015220dc51789268693225c13088e306da20041d683ab075200e422780db085a1e043be86c70e661b7c07682a706c60da405880a1015a06dc2b686cf06910ebe4918927075e) (ReplayFast.packedGroup 6 0x12a40a088c30e0a15a40e289688e0b266c391870116620714330896907862c7a37ec1970a4d034632f80d082db05b44e884a917de00a434085af0b6a01a446e416d8952042c01784cb0cb2188c33386690dfa0054009816d001601a43d446fd89521a045518807074a127405d81ef0249128e34b8699060e128a0a3c66b0c560fbc1f887e7028d11fe310825b0cf6349c2de412f82aa0bd4097414988fe052425146e587d20e6418b413b87d2116420c412f81ae04bc25f813a8dc72ab45d68a6c8db310744038a43053106a60d482988dab0e7c1ae46cf8d32053e0a784a28b6b132c34086230cce1d7420b454996be1a02296c0290cf9085e014821689c32ccc3ac87270c9a1c542b784f71532075412480a10bb9135e117835d0a2a05c42c084c0839f0b9c5ee81ce843b087443544958bba02840d78688889706fc31d43fb8b4205c21e2c64108b60fa415d8ada843b087442942d9830a168416c421d90d208743674351891602ac617421d90d22ed41e28829043a218c225835110be31dc42e89d109520abc333866901be1a0453382ed04990d4614d886310d231c442e845b07d20364254835109ae300a1e2c21d10c6112c143c0a9050e2ab210ec8690d9e12541fd8829109e14b4054802910d2112c42a845711661ba437789950d821b7c10e839708e208bc2c383c510ce15bc1e18a7306d60d5419a81710a6d0f160148bf10a921044270421d88ae098401c851b0ace06fc5778a650496097410e8183030e06440598047078a1d04571452d84c202a401c844b10d221543f4855b077e15dc0df886708ae22cc12586e90dde035c06989950d822bbc532804704ba08741f24495857621a21fdc0290cf619f424b83fa889721a4429844b092a181c034852d0576152a296c869092a01a442e885310c631c436744958a5a21a4429886b089611c415e8863109a31c442e82f109961afc3118667092a05b2296c86b0b6a199c33484cf1569112e4348bb510d2112c0b38ced10bd112e43488530576213c29686190c82217c06d85b50b1e1b5443186d910ba112422546d9899621aa36ac86b0a5a18642da822507f516d633d886a8a5b214c434886b0576213c31c86570ab60af442681bf04c21b5443180290082312c42f852d10ba1154058824b019e10e4247867b07f7168c1fd452d8052185c2da852c8dab06fc28d804118961b52156c1cb05591b5e1c984908dab217c429886310d20aec15e89d5109a31c442e46d1884233b423880690aa11b3e15e884c8d7f124c33483eb08c914b62d1852d156a124c52746b585e21192357c4591391178e2f1874889c71c94391899d131232ca1dcc65f0072266c38e87250fae1bc4346869509c603ba0e9c56103a60ee22afc5050abe2a42348c95f0f4e2562343c94312920aac49f467788ea128a330c9690d4225c21f6c3ed04411966335829f0cf90f9667d81a081bb0f9406e8428843f031410f4653845e14d21d3c277074d19360c880ad1531192e5fc85dc8c8b01ac67785f70cf9190e0ca81d48c7f0efc11783728c7700e455c462f97f207640ea8243049206dc0598c8d0bb917ce2f9859f0c3b01ac33d45f38b3217b624b8c9683f717cc0fd85ec8c2f0bc433c46138cde1a7c240422b845624d2304c3a90baf059c21b437d8aee059c65342f388be0da40ee40f781ee03e42f5422b926e018c468421184222342112c45f0cf905860b0816900e1084615e893682bf018c49b402d805a18ba041c1bf14ca097458a818d048209140594063844a24ec30482bb1136098430e81bf00c61c7439189950d822bbc179815f10ba094c2b38a6515ae060c49885770b5a27042fd80830421057e47385d680c7057c32a86130c3a1824112837d0306062c0c9885d1262094c5e58c9915f216b442885fb072608ac03183d686fb184c30e86090576226c112893b14ca135438982ed0de222dc459861682bf187430482bb1136098401c822512760df44ec89310a0a064c0208ced14ca135467a892d0e16033c3d1843d0e5a0f6c0af437d8576226c1be861c8c27187415d889b0c2618ec1bec64106f918ee30e82bb11361824112893b13b224c455680a9107600bc31d82e705da0c8445b823f0dfa163c18789388c77064c26a463782ce195a30ec939030a187442e825313fe16c435d86670cd218041ca81dc8c3b187430482dd03160aec44d822512760bb413088e719c624c44cd856d0e3a1c8c4ca87350d8226245238905048a07d4079833f0a4d187630488b70c3a24e433589ff0ede338c42e8af1107618ce1718d228c3b22dc0c283970c120aec32b889b0886181c0b3854b125a24c406d86890152185e41d876f1271183e130803913d22b5a26acc3515dd0a8e0df826914ca279c15142258c6608940f482570c2e344c31e860f0cae187423081b10da608dc60481dc844b185c31e860f044a19bc336865703ba18cc34e8d13020e135423046338c3a0c4a112c2250c3b0af443e82bb1136185c31e861d126226d449c461d8ace06fc130850515ae1c2c4ca87a30b8e199449c46178c7a156c0c28577008224c428282bb057a195444d887d037e33b41308cf515ae24b4067870b087a26543d186230b8d183e30789388c27059c1be460f939e16bc2cf81dd08be28a2304c2bd10f9181e0b383588ab3117c1b48b708aab))) (q (q (ReplayFast.packedGroup 6 0x56c06542a188ae03bc0ac882b02830504445426b8c82116c1f48ada83db0e5c1df84d682d31094445413188aa18d426380ed17f202bc05185dd054209ac15340878f3226045d7818f08d6222a022c131110e1a0c43981ed07fe21fc04384570786329c2ad8045006221f41a888830676222c1b586650ea21e640b4435190e607b415d8683194e156c4378131110e11c41a884110e16265428883f2882306fc23181d687e7134c445435199ca222a018c2bb0c7a184c1f489c9006227541e2809907e62462022c1ed0c7a021c3418ca70262221c1ff887f008211c41fc841108ae0d5459987530f1a1d443cc888307861a5c25a843502d221f4445892b08ca20ac241804482d31504445821d19de0d42043c87307fe21fc1d4863d09461a6c0f481ed02d2012404384d9072a0c0c34b8683194e12141fc84330c262d22251c3ff10fe0ea40f688730c7a1a0c311866d0cde329c3048b4900820fe434e81e9063a0f3c02443ff83da21cc2a382bb10de18f46768471110621f42108131110e222c1ff86650d7e128c2198d291691151e0f6844f0262221c1ee84f108e2220c2b4833b11160ffc1e18a29090630620f6c8730c0a07b40b3887f0262221c298853f87fe220a298c29b0da1134e31e8a291a5211e45a443df8ce20c0434c41ed8262221c0f683df1106118e123821d1976222a1efc1ed0262221c1ef824708c610cc1a8887d1116199433e8d290ed50d4610e8351111620ac3328d0907fa19f2231c131110e07b41ef8247043a118c22d86d310fa0d44445882b0cca33bc6848b4888c721cc1ac86550a7d0f7e0f688730262221c31e888b0cca0f7c123821c83db04c444383c3088615bc0f6888309a61efc231875318fa0dac43f833b08b621f2269c1ed110604c4443856f10e60f0c221888b0cca26f4269887d06760dac3a8867d13021e6461044d388b618f433289bd0be2170425184931451118e0f688830262221c2b788730786110c31e87bf0ea60dac19d887d08b610444458a2909261294251843316911046332888a83db04c4443856f0786110c43984110f7e1d4c599836b06aa0cd40f684d300fd07b6098888708221efc3a98b3310e618f41ab887f08b607b4231888a8a230b9c181830110de30044384463910e1efc3a98b3306ae21fc33289cf172a162426883050d35104609888870ade0f0c20881ed0b8217c42c789cf111507b609888870ade18f40f6863f0a2206d41aa846303ad07b6439846103da21c415d886f04d206fc12e870b132a29c417386cd11151046445845b06b221fc09888870ade0f0c4398665082217c42e08a0f10de33b4288c22f077e1b52208c85b0d06163c50a8c9f08222d2428886550a650b6667682d889e333b45cd449984a60872242c2bb10de18f40208ced10fe18241d483f104b210e2098c88b0cca121428d8131093221f403486170d7e167c649449991161214098866510e627fc15d821d10de063c24c8105094112660b3860710fe33b40d8448599c6220a098c88b0cca1fb422b813110fa21cc4ff821d031e02943a88b0b06aa06c42af879f133a336c021882a8263222c332863d0a360b640208873090a04c42528acc890b18f416c86bf08b611ce43f8ced0c0904c631e8b490ba604c434c845b155e03621ffc8730ad2222c239844302ce01a443f887d07ba0cec242848308be0da41ff8bdf16921dc44de8cef1312149c0c7821c890b11cc034887d02ce21fc1ee8443111612146748771131215045ba821c890b027c055882b005e04a433e8681074a2f7a239c88b08e6121417886810b762f7c265448585e2146c2f285b488e7222c43e84730cfa1a045ef85bb043a091c67b447388aa0cec44584830692117c1b4882b17be2d240558cef080e08743b889890a8111be24c84d915460f62235c21d1186037c335845f06d233bc5a443e1853a011c32180b284d709ac2a343df99de34a433e852116910ed615a8536861719f467783b4807f24c44ae803f108105e63bb83e30f9211bc0bc423388b226e20efc1df09e5087e25c8b2883bf11ac278418187fe05b61f083df0bd504c62e986cf181102de170865f1972077c07b40a78cbe0602037c7770f3202da007c00f126e003c10e88d11012239c0858063057a0aec037893510fa226c4988af11a5a091c1308c3d098a165c38687130e2a05943cc86f114ea099c119858d17821bf45e880d50bc21aac353860b0c220c2437b874b09060d2422b84fd17f20c9c07d847280df00a429681310cf6125c55e400f82da003c10f821b095214b434089d1055e029c33380c319ce16f41ce868b06b21a14037421f801e05b410e830b0052271409884a91112295c061821f07d6295460b8531135d0c2e242830b078624ac10d866112b6091c0c785998b2e145658e84c4890b25a410dc4a916a6030c053400f801e029e254852d014d003e495816d09520874382859906120354296868113a2163c30c86670cd2003c00a839d0b5e1a2c1ac806f04361c8c4cd8691127d086e4c48701090a033401f406f8952274431186810cce19a400a839d082e16bc30c86211256195428a400f8b1e098c10e82dd0176030404f875708ae065c4d2871d0e4a1c8c00786f10d82262408f856d1982013c0ea890517a2055410d806e8e0b05b410e8705095214b44ad47059256) (ReplayFast.packedGroup 6 0x114c01b4055839a2a6439189890e4a267437882c303e608240dd80350ad606e42298bbf01e203b4592832517f2013c0ac80d309ea080c2ee85070d960d1c29286b70b260152168c2c303e608240e681bf0536142c17a82d115310bd62d980b10ad606e2168c7250de20a6c0df82090586142c2ad856d126214340fb893e8373018c49a41af858608240dc81cd037e0a6c49d80b1153206bc285856d12bd06be392899d0e061bc416181b91276241c0df81bb08a6271c01bcbf9009e03c40768037035e0b4419e84e506c50b0e10481bf072e156c6438209037e0e5c2ad81b506b20dc43108629045e195c2b6895d081219f20f9c1f304110aae2d081ec84130824153c56d12b50a8e37d896e8543199c373426d88be0da41a142098ab625bc2b789b512d107562b78934833f067c10e41b983aa06e4104421b8ce20c0459d41b983e606fc2ad839f036a08bc1b9843306e20acc14d821b0cca161c0dc8239802a002c009832e843715bc4b541b9873e08bc33782bd06e216842388cbb047210c45fa8b3b060219f40dc8007002214aa0dcc2bd043606e211cc39f0b42154210dc66f0d0611dc23c840106021222104c1bf036a0754159856f12d107562b681bf036a256c0ea81f38ade00720eac39f1a5a06c42158358839f190446941ab86c202a469040b38ad6036c47581bf03561c2c0238643039e02cc0c481d4839f036c0d5870b037e090c6448b368357036c4a387a30e5a17040df82ab1756179428d86870ad614144ca86650d9a171c13488c30602234a0b4c6390a8902e64ae868317d6237c22b80d9128e12ec05c4131831e15b406ec2470d420f0c2cc40b98ada240c41082bd0576008445480db0d12037430780ad01420016686864a8007116c49c88df0caa240c41082c308860aec15e88a9004213ac058800502a2330437486eb02ca2a640c5821d02822124001826d06a5001622d893911be195415e8021016213ac15d88a91042108422180050262062c241848b167e2a64424896b0e4a1c8c37887030d822a1c53284e50a960d54218842f06c6225419a855d0a1d001601084eb1272237c15d88a912062084161821d028221240b484830412001405c832082d3087413080b10072237c481882102d2000c38e87250e462654378899d0d822fe402782d10aa617741738c33064225ac11f856f03ad000e058840500062a620b4c0b116e6034c6124141816200e4459848b0dd21bac3d181651302197458084071a3e21ec0c18335066e18440d5853b00fe17f42b185c3137504c646f890305760af4454802100720984058818b051a1974392872b0dd61c344ce80ed009e0b440d781cf0aa5041601489f6810f021c1b48afe810f2fcc1a4883880fb0084444404384d20bb4523402180fa221c01080870262220c250804310fe05040b340438262220c043833b10e601f44438021057621bc250844301b60f7461380ab0085021e022888d10e601f44438021057621bc31a84a1088604c444187ed10fa01a422d887f0976036c04381f101ba03bc0ac882b001e222a06ec18f0ada1ba437586ef0eee1e6436080dd08522c5430883e3181e1784291408780fa221c022888d10e6008415d886f0942116c43f80db0886087404380ef0dd2265451f81691185021e03e88870042128403481591056086c4454021826201f44438873004221f415d886f01b208e2010c0210262220c43982bb020a21ba010c131110606240ca82a3015604c4441845505420104022888d10e621d415d86550ca221bc676887f010e03b401080cf0b9a10f439683db0f49021e0f981311106011444686e90dd6265468b8086854701f40218886854321cc15d886f03e608e40fbc6410c6d07ce03e888710e60aec098888309e221fc06c887d02832e74021c82b0086222a098c07d110e15dc4da888a814b06fc2b386350cbe09a41768d1705461cac39781830e6e1b0457c825d043a07dc0f9407d90e601f4052813108e20aec30380690a9504c603e853e814b01f429f8041008a21cc03e80a510fa01a415d886f19da21fc320823307d20ebc3ee84cd11150296445807d10e602940b38472814b0114446887300fa0aec43785c90c6233b443f80a5096a123c5ca830f10e2032e32f82ed1a2e270c34a40a580fa01144468873057621bc676887f08aa01042f2846f08720d24067882b04f602ac590407d819620ac445807d11063394014852d1a4e0ff203ec56f008a22340a0865f019601f443e84570d420f0c43988750fda0cec501836b0e9e1d643a882bb132a1cd43eb86c7014a3014437807502622fe40c4837704d20e2c2e280d316b212e43548bfc8283032c415807d10fa011444686a11186222c18783090cd612ac24b8b49172a33bc4418a030439032e03e887d008a31fc446407d90e6181403e887f008a223435080db1826032c461407d85420fa422d8641008a223422b86a1078621cc067843b139212d41aa82bb0cae21bc2ad863516661e3c3a7815900fa20ac0a088c28543116c022888d08ae21cc15d886f054203bc0768159013e20ac517888a8543116c32086e90dde09ec36f847116660d5453e40cb808a223435083c308ae179431a829b10ea1fb443f83590ffe093425d82f503da15bc44182a10dd21bbc37687770fae1b7c3c6842906d61fd430683e30672)) (q (ReplayFast.packedGroup 6 0x49c03b80c9015e15dc00685ab1a2618042ec83d1072607a4038853304ca050c190400d80ee03240578577050a041c2e9800d0c4219bc622812f0016004c15a81d50a65003608385d300ee03240578577050a18f400683f50016004c00a8629056a14cc29b819d03a900362ec80c900ee02bc2bb863d02e6054c300808507a6020415d800d0082338c239863d00621204029849f08f60964048812082a70aec0648077015e003402086830c7a16a40ea815304361a6c46182e705ba11cc1be80310902014c031849f019e1b745cb41078576032403b80af001a15dc142863d07be17ec2d4859d03aa062c083812f1446054e2688472825f18843378c450016004c0ce83b4820f1a7434b82e70cde13543c9400d8d062ee431e81b106260acc09782370d2e003462281c881930aec31e831b020e1264064815311860b7411f818b0ace2e9c0cd415383620c4c60f835880ef05fc1ac81b102a601dc67a82bb0bca31c406d80a9037215f4495894682a70aec0bf8359036218f42f2889d18e206e40a980a90079054e3f888930bca00f40a9821d1151054e1ab81930a0a15b42278ba106720ac40de8039019203ac171888f0e3a280436281790b26054c0ab852e82ff0aec0bf4181889e0f74156417f97aa31c403140af815e049e15e8044815f02bc4ae866509d20f640c582bb1142049c1308ae514c904be18981851a2502be2f2812f0626061405784c30da6088c4ae412f8606228418088c304d20b9c538872b02ca0af4022812712ba19941ec818b05ba0a42093c29b0c7a1a0c2d98b9f05b224fa057c359036100c622d8030811719f46938ce508be2dc2032c1a503c214e2000c2bd11be1194235821100020194418801d020a235c045806b0d42049a045c46508d60844082817f11ad000615e846b08ca007446487f911a20cf424482b9030606940d1889111ae1e1c2b588df00021db43ba87710fae1b1c38a89891782022c4708b550d4204bc19d826f0a4e198c2ca85e7043d022e23588d101161192000c46b11a2069446b84650002022e332817e8003022c00e856b11a222440c184530ff223244708b550d4206043cb87a10fae0e2c09786c70e2a09bc00080af16fe2efc59280ed07c22302137c453119218bc00e4181803a15ac468818308a61fe446484a306762f0429387730a46165413785090301128e1a380af0ee51226232846b11a20a64312848911ae237c0bfc7b50cf609440bf8c788913041446f448784a212ca242c7d108de107223fc8c718763302235c46b057a1ed415e846b092612940368bef0cf511e61aa874f14e50fb63118229023a0fb2237c33d08de0a62239c8a919da251a237c1a307d911ae15e88de88cb0af446f84118f6a15641ddc66708210e861ce83a1082d08761dd821c85870b0c10e413d827a08720f8c1f10b69081e0f8820688c707c423f400f83e2003a185c30b043910ee0f88cca87370e6c10e443599560872217cc1d043910ae322821c884b109410e40bf817e0872064c1f1019108a6114821c8853172c10e411d823a0872211c423043906760f8819c802307c4008441199de08721afc35f043910060f88b8487ff319c10e4095812a08721fec1f113250fce0f88c0687c72f2410e43db95ea08721ecc9ff04390f2e5f0821c87072a8410e437b960608721bbcc99043908c60f8823086c730cc10e436183e22e2a17fc2ff04390d4e35d821c86a307c4569433d9432087202bc057043907ae0f5821c866f07c42df42518b4e0872122c5a5043909060f885bc80b3016410e41e783ce087210ac2150439016e02d821c847716e410e42198b760872102c219043907d62d8821c83c316dc10e41a3834608720d3c1a704390686128821c831b25a415e801c825b19ac16a4083837e2994041825d162a0634480824504821aac09681a08147028c567410d84760e0a024c04909360e541ec4105820a0872028c8db12d602a4082821d00a21dd4393806680a3041410e82e300a2056450b405192d2041410e82e3005202a40fa8167128627e460a8337090619e42c780510612230a028c263090e115417180a911f620640c589a700a22aec3918241048a054c086871b0c9e078410241f5857611c461b88a4806f163c4b580b7006e211205bccdf0cf6199c3348be2806f163c4b4801d12d60c3c461826305ba166c2c988fb10320aec4cd88a50e3a1c8c17689950e6a1b042ff8043016e00dc0fa866283cb079410e420f841e087217ac65b17ed0b4606d883c85870bfc1904253842221f210fc21f0bdd04f62dd8253027a1aea14ec2b90a15082616e82ee834b069410e41f3879604a20eac5ad043903c60ac86f101e106ae2218309061e06ac17181f3109506ae18484a509260c3c0d581d503e70edc2cf85a3108a04c442041d582b202a41bd880b0b3e13e44a141ab9292212c2fb81ab0b462a020e6c6190c3e186c1cb840b128906ee12d83990b3e16042bd8372835f117c5d94037841207cc01b8055857a008201bc2c303e6082401b80b1037500de10481bf006e11c422181b5072e18fc2e082d1035e0b0c0f981cd15321c7439287d70de2267407880ed17f2013c192829d01a6177402a81bb80c6075202ac33d00722a0c203860d09ce1a3201bc2d1058607340df81bb15321c943788703133a015447989310a1a) (ReplayFast.packedGroup 6 0xfc15d8830807f2cb402280771076000c422803f108215ac41688330fca00843e78063014a183c16880d7010e0d5427040a5814a099c3268457036e1acc3a680a70dde2fe427085dd064e036c26340a7814a193413381b70d661d3422b83c3007215ac36086df131226cc539836b1782092419383390bba176c25e40a588ae0f0c2b587250e461bc438186c117f20dac56b89b3067e092424a406380c6212203bc03f108220c415e805398e2008201fc045007e20c415e802100ee0d540018053108901de2a583bf045e18f42d084db02e212b41b8807f024605ec12a4045807e01dc596804480ef20b401f863d0006211414282bf1092199433e8d270a4220e467283bb187a210201fc003108a212c41882bd05760084416803904c200fc2e481bf0afa0104320808700ee059c05280b108aa092c067843d087212d4065882f028e2122052c1670c8220ec1f487dd08320a7c424408790822754638883a80ef000c422803f109620c415d882d0d420bac417857d19da010415e80210fca01dc41d8b3f0316041442440778c82116c1f4826b1372272400b87dd0832291423a85d4807f20c415d82bd004200fc41d8003108a31c442081ed06aa014e42483bf019213f4082403f909620c415d82bd0042000c42283f7007e2104424806302620eec1858a370cd2014a031c8410006211403482f10d7e0c2406a8053048e344453a40538d02094410c8838807f0e5c00183bf055500f60fa867b0cce000c46e813d132100ee00181c48063031421786290705003613b80bd0705000e2f2801d001a018c05280630006014c01884a906a500c615e802100c6042c00183f7007a179401f8031057600ec06c8947089a036c1ac84730ada06141cb85730d12183c1db809f036a0dd41b8846d0c4e0cb40f9405380c6000c1fb800f057600f405c8030807b179415d8063021600f40018063079a00344b98003010e018c1e689470006021c1ac8063079a15dc15e802100720aec01884bb08e60e5c117810709b60dc41ae81711186014c0bd85c10876197c17680a70fc61a52031c0030576018c043835900ee15f42ba884880ef000c0318087057a008415d803100ee0244082847280ef018c001808706b215dc15e8021057600c411784db0122014a031c06300060aec15e8021006201dc04888a906a60eec692407780060aec06c82bd004200c400680bf12be24fc054844d01220f9c03b895c817f0af40108287006102be05480db0d11018e00182bb01b20af40108031001a20b44258841107a0b44226857d06b206141cb84a10ada183c0da837506e21704310884907b206ac46182ed0771000e15e80210bca06e40978003141a04bc0018ce31091000e2f281b9057a0084058806300620aec097803d18e202fc0c58a990e461b0453284a108c2000c67180ae817f0af40108063084a13ac24c8063057a00342bb81d506be18042fd8363017e0bf41ca85e280c7230c0a985e500620aec15e8021037204bc01e8141007202c42298063080a1c7439289950e6a1bc44ce8a6b14f21d1c0278bbf064a080c15286f50ba2055c1768a3f0592034c07e4157801a0292031c8c302a6003403180a58be625ca031c2bd0042230c16e8499001a0aec01885e5037204bc01e815300c6055c275857703aa18041bb83d7045e0e4c0524157857a00842f28ce318e202ba0a9c00d00620aec15e80210bca06e40978141007a212c32f82ed02a606646718a0c82a7114c05887e5007205ac3c5871d0e4a034c06b89950e6a1bc44ce8a790592013c5df80fd0dea080a0a0c261007904be15d812f1152240c2f281b900620af4010812f02162c9c410845309d602440a0412f8bca06e409780310bca06e422982bd004210940c582e3041904be0188159057a008415d88c3111e0b7c56041078af211c2043c64108b6276203bc42501a9018e12b816306320c82018c077057600c42bb8ce3019207dc2394031820e059c3208031000200842f2807700c606e405882bb0072021c450826108aa128402081bf0496033c21e862307b213aa043c031000200842f2807700c6021a083c0310002008403b85e500c606e463880310002008403b82bb0bca018c0dc80b1106a112445081cb182a120c1a9815280c701dc15d812f0062108c06c84728063179400e8031057a008415d81070bca018c450889d01b2021e63881b880c700c40438107057a00840c58039001a09840df8a650e161c344ca816500c6251c41a8949058a050e178830880c70af4010826100820aec4ea815f01620a32018c2bb010e10842398107057a00840c58421057a008415d85670062113c1ab8ced0a0a31c45d08063066a01a417886bf082e24943118616810f0af401082bb020e00342f2812f037212840b38143057a00842f2812f03720e5c0c282bb020e0d642b9883502ae054c16e82e301aa0c2422f808682af179409781b9057a0084083818b14be1c944ce871d132a02c41cb8185057611241ee8c150906054c18488c3038e140c1b881b50bfe28844504153915206044ae41439156257c0c08948825f01a4250412785760072083c5e50aee07dc00e82bb0192338c23940c9872e0bdc28540af9a02088c33d8cdf038502460c58632810b000401040778bca0072006c5e5001a0072029c19f07fd00c6113893e801b)))) (q (q (q (ReplayFast.packedGroup 6 0x17a2098c003026102e615080b882632b0c4ad40b9800602e41a182110006155409185af02062e744ad40b980fa000c49b80030aaa256c00183430676048c2d78103151a02d43ba87710e4e262405c835309322a8c1d18601040a156c0c18b068173048c2d78103151a1dd439380b882070834340408d8cbe0b2c046868e81db236c09188de81d70fa422c815303f1038602b812481b3007446e40c78326031a03dc45d13f901b60f3811d02060b6a00ec01d11bd00ae1f483a109b9008e22b81930ad61a84054815911662a5c23f86eb0dda12343cc878d178201ec3fa401d81b2235c011887301da00ac468801d02620384075806c8263000c27c8131043a04ae03481ae81c3104401588d1004621cc076801d0d420384340412188b63274601809f066a2d2a070c483043a29240ac847e81b304ac011c0ed0056234400e80d9004600a422d806911a60d6435087a7072e0efc117858306e2331413881b5115a084c44840d991ae0004076802b11a2007400180d911a6116c09882f1035d0366000800301b203b401588d1003a0ae4482813111221c2c0a180db01c103b60768891057221cc09588d700562344035801d099604e40a040ed803a2de403e800102fe235c2cb856b07e6000c06c829b00d62eac01588d1098a1c3438987990de2149c19a814f01da234c1f48a7d02421ad2076c0db089e316c076809f083e0bc40ac821c829f05fc46b8b7900fa00041f9801d0ad6165c00180d9098a1c343cc8527066a1c3c3df87130de201ac5d5802b11a2110c22d806911a60f0c06d85f101da170404f808303e629540a7417f96f201f414d806b175600ac468802308b6234c1ac8ced077e08bc2c1807709b5053610e867c828301ac01588d10f6a121c33d40eb89261ed204dc43d029a0822015c02b11bd011622a8c0b150d00ae015804511ad022e12d81e901060de40a98358805700ac6364045825600ae04582970002007400180d90352022c02283f7077e194c03f802b15a9022e022800107ee007400182b901360a6413b827501b21e1c11383bf01d601fc2a581410b1e0cd41ce845506aa0d9c3ac87530e2a1efc0eb81b502fe17042c085f1066e0f0c04542278002000c06c801d0353235c1f98cf281370a4c04d8001000603640c1801d190233cc46b409b83060ae4022839700020fdc1fe83bf045e05c41aa829d0002000c06c84f70039011604d8045003a158c0008003057206a2086c083021a07d20d4c0d9112206fc0eb87130de22a6c13e88de813701140d4804111be00a404d41cf9756054c2eb409b8136234c29889d281372eac0a98167087207d415c843701360f1a022c01d0002235c2cb879d0f421c543638797132a158c46487f9008a274a0d4c2b90002000c06c801d0b92158c0208891037e33b40d4825d11a6073c46b870b0e1e26543d1827b0f7e345c62080cf0bf222b4173816704e610f421c862307e20ebc16b819f14b614b446f422383020d72090c35509ed042e08584ae807f048401f4125824a00fa10fc349007d05760ae803e80af015c01f405980b200fa060c0c1007d058e0b1803e843b12a401f40bb817600fa02dc05b007d086e253803e841b12ac01f4103820600fa08cc119007d03fe07f803e822f045c01f4101820200fa104c6830961020e34b808283eb1a6c04141f38d32020a0f8c69d010507b61d6808283d310cc04141e3860e020a0efc30501050756268808283a7111c04141cb8602020a0e2c3030105070e1cf8082837b19bc04141bb8cda020a0dcc647010506c63248082808b115402241af8a5a07c2045c0290115032e31880ca815f113c05741ad8b4606ea0d5c27f085106a612381d2834b11240e5417d82f605f201ac48b0069068e00182a2806f165c01b419f8c5606a20cec3f70cb1066600186fa830b19d44cc411d84fe04720c0c35b0b41018e1398062805b000c016417f872e18fa0bcc003198505ce0dc88d081030204154416b903a000c40c41698756020a089c8ff000623ea088c4a50869012e0888113009603da0afc58f0cf625ba01ac0ab02b2044a019c033006a18ec3f84157870a0e1c29341538752020a033c0a900cd051e315846e825304a401f40b785ba051a028c0030a3602dc028803e828f1a8c46585fe828315bc46d413f9a5a000c153413d892e00fa09dc2ed066503e604f80a9017a04ea062c2c70592078c07c80c48247048c097c6690449039e09f81ad0276039a091c2a10006330c2678342820f0bc417940fd98d6222a075c6290a660d343a440d986c2236a064c1690e15030e061803e818b0dbc38b40bf84c6082205cc0b501d502de00180b71a02088a043c3bb010e06bc33e40a78f4e251a041c08312e2000c5424083814e24ec4b8800312da020c4468973055e00fc27c842a814f020c44680a704c202c405c803f017e114c4b986b90cf619f42c785ed04a233944af833b032e138c14640bf817225cc35c822d0cf902e605f895f12e225cc05c8104817f020c44680b1017e1c943918989133a020c5e2888c817f020c4468aad014d003e171800f007d02f61b2803e8127024c24e40b9800625b404184f91119029e4558a6312e102960ef851c805f00bc01f408786d210d201ec4250079020e55388e0807f00fc423407784ea1f52031c3eb07d901160518082807f) (ReplayFast.packedGroup 6 0x5e409941c184d20ba40e0417981b2012c15b806b0cf6163c142808702f2103c123818d17b2229a0c6c2bd01b105e6043806f01b2012c03582b7031a19ec2c7867d0bca000c01d81790126084423a8997052a17040f38944831b05a40c68c3d1a05012e06c8087009625bc05f8c3d0d9102fe001896a809701f4037808700d602fc0258cdd0f421c9c033404b80fa0b8c2b08505022605ac033815901521c7439287230d8626246078b930b1e166c18786791186120c0b7804a817f01ac06c807d010e02fc0018bab0c3a04042c78137016a223c0af8a00817f01ac0e285e5187a02fc45388c3026e09e411a8108838b01ac4b481698cf6066409e81788263065c24581310c2a05a201ac50519b60cec3ba87710dfe26242af851f03fe07f401a414594aa1f440a2841c8353070c209862c82fb00041f141478002137c2a1840d028d05a622888e88217349c33d810b0cf9049633d867d027a2d7a049c8a700062292045c21f0252024c092406f81b2022c15d806e829725a427c807c80df01bc06c806b026e06a406c806f00d607140b4817f02960f6c340408b80de048c035808b02fa07a40f881018cf6349c08041e982fa01bc06c806b011603ac091808703d22eac0e182c10cf619f4265858f085a0844190811b047e063c29e41e982fa01bc035808b03e606a6091867d06d2040433d417d80de0364035808b0cfa052c0fa8bab077609b20a5c1ed085a0b0a080c5810481022e037806b01b2132c0e582e70246021c461814b01160af433d867d042225a4453826d04d230f42c081c303d2020c34989448117021c06c806f0202072c461814b05c201ac26581df05ce048c03e82c1111e173c5d5867b0e3a349c1038995048216040f4808f05de022c0be81c8829701ac0a5812f00020f6c33d414b839601ac1608bab044a0eec095cd271445040603580f7843e19f2075c1b90201039e1d08c48811f2294513894280df25bc03780d900060af403e896b09f22eac0d280d9057622a415e807d0072021c03780a9155a1c744ca87a301d6230c3a3800312d6023c2ca82f70ab6064c391898917821b04481882100d2100c05784c5128e2b5c2f781a907d2039c0da846907f20db4045814a81d72eac516812b12ea02d2047c2bd00fa2eac17b855b0326000c4b580a9057622a4556872313122f04360871d0e6a26541308903104200e42c687f714da2f4430586110256230c19c84c5067e0b7c3a38a7915ae092407b80c507c2023c2ee40e782a603ac073849a83a731c403e41b398e2021a061ca2d036501be06c813300fa25bc06c82bb115203640d280c3010e00bc05e80690936054c25a8bab05ee156c0018197007225ac4a38597048e036c262844f0e1601bc38641a581b206c4099c2bd12dd030e06c81d30186038614d82008187036401780c30582036401780c3017a01a4099849b092207b417f80e103490806364896e83a706c4000896e836313ac03e4133945a04cc1604155813e04a2045c1c30376022a043c08712b904ae5d58a2d016a04ac099410983960b52051c155097e13ba022c453008a2cfc05183e481c302f407083cf02123122099cbab039607d419081ed05fd021e04388d680db09fc036412b83a6058205ac1cb03e5021e4ad82010256021c4ad80b50266163c09f800312b2091c1048883031606c44988233043a19f403586a1046108ce1048091110506c6104888304c2000c14789588257256c100808712b6000c4ac82470412220c0c58133025608244418261000625641478930810f082444180b504a208645d985290b6624c433481330cfa021c0d8848308a629fc37588b2834b060c190413392b6000c4ac8209110604cc0af800f03160b8c12383090162120c10f84530cba2a4a099c95b026619040018959016a082444183bb04322ecc33485290cfa021c0d8893108ea0b7c46181a50d4206ce0e581f4834b000c55989588267256c00180b50412220c49f81b302be003c10382e3061219ac1fb8483041a2ecc2c28133114216cc0d28c14836702d41048883077608645d986690a5219f404381b1126211ec16f844511861dd40d986c715a222820a0c21f0d0102d65768141176602d449880f1894a1a0205ac0b50466228205ac141176602d40358d26816b08244418103061e22f416f82630cbe0bb433d84cf0c4618644ad800312b21a841048883016a335c669893f0e3a1c9418b844301e108ce15d895a82d305a40bf42098466256a061c0c3017a0824242421b8436016c0944233857a235a085c207021508c61e1851483df07bc092412b80060bc409541b18cf619f46938251027a2eca09bc1c5036207ca080c15303e901ee4b4856912b50166034807a80af015c02c80f506f61ebc1408101026d08b650481288057116401542278c4a188c36c42138db219fa104c0270251001e0038a2a83f3105466a414b802608e40a981b9088207c40a58b71038a03920f4c15303cf06e404141a982a606e411941a3801608e400a8013049e0de20c1c1e303be01c20bfc1b1038a07d20afc8c305ba01f20a7c23106a20dca0a0c6690cf504e62098af6816f256c46188a7016e01f205cc03b017104c60cb80b515120b8c50e40b9817219a42aa813104a605040558138828304f40d141398246094c24581230006256c01e818f02be)) (q (ReplayFast.packedGroup 6 0x197c134881105da18d4003800f05ea0ca402e89950e6a28fc02b80d316b101760438189032a15ac0038453000a1db43dd8d1d0a3a1a9c08a85de80b7001431a800708a6197c17680a304d2204417580870ad6003c02d89950e6a1f5c2ff8a3f00ea0bd419481b701a60f0402e815b049213cc35881d880b7001431a800708a6197c17680a304d22044043856b0e161db43c4879700f2347425182030bba13fc25c87bc80b319ac08040538002014a003c00f000e016449c86030776041a02cc087001e31c403e800112de0eec136839080af28fc1768bbd0119010e02d8056800f001c06c4027801e19ac2bf806306621b62003c00f004e001c04240338c8202ca003c00f004e000c01982bb00d2001c05e802f045a022c248849b018202ec3118221010201b40f7403380f625aa013c07312dd001e054813f010e00e40078005009a2ab4130871d0e461c9c4ca8735131200cc00388c3115e010a003c0870152003c0268aad0e461b040c983f70286001c4b7805900d202bc26283b3128e08fc1b683e913aa08e420d8cb503d6009c107404d91520bc40474043810e064c5e082df000a197c01c800f05da28fc2ff804314f2034c0db8b59018a16541a2838f02ae013436d408f9152019e34085290735001e0548087032600e40078143120625bc4548069000e02bc5568261072e251c38e872305ee0fa44ea89950d820fe42a684c5047e0924033808b064211741b682e717e6154c047809500320cba033c161063a019a047c6730239022e20b86d7189101ee17885290a9101ce178839080df04a410d8057997e015a033c1e50479015634f809b086d00d622b815b16ba1322015c20d026d003e01580d900aa003c06c802b057600d4454400f81b200ac15e80d90056019c0078247010e063c2f2807d00de01a427c84c5005e02f4386849102ca02040aa8aac80df13ac01ac067001e13e401a406b85760362033c005001e1a8407e403581b2003c2f2802f043e0504184867d0cce00d4120402b80ce001406c800f0bca25bc03782f100d6050c33e8681035e230c01582270886251404f83e70a0101ae06c806712de01bc035800f0bca052a037c005010e003c2f2807b031e0372035c3f7005e05040bc819d132200d6551803480cf24dc0cb800e806b0e94045400f806a03b400780bf02460a2201ac00f041600d4144404b8c6a0caa01ac0030416021c05f80b9007600dc2b08034806f066400181690cce2ba2007c00f010e01f4002820b017e012c035800302e600dc03387231312047c1cb809105ee0aec1788a6f012602bc19a868b128501ae025803b017d012e05f807d07ee01bc0438969024601f4007820b026202e2007c20b017e003c049804b057600ee4b4803b126d012e05f806b12d2012c091406b801e049c049404b841602fc0b5811300fa021c4b480b90ac2114c1888341068e012c043850500fa0014461815f14ea098c500871d0b2605bc0b681c6801f01f403582610536001405f83f700760874007896906120c54461871d029a1a0417689950c46039c22d808e80d702fc03e806b00df000c18f406b853600141058969017206fc05b804b8cd605a200dc11705a500160258005000225bc035804b000201bc043817d02022e741084009819e03a45024005810e006c039888b01b201bc4b78193000a02a445986eb02ca2a643644007810e031c3644005803601cc44580d912de021c037804b017e15ac0c989031042080415d826108ae042c05080ad000e251c06d860f036e1aac39e80050dd21bac377899502ca1b040bb899f098a0b9412482e8800f01bc00d8073111625bc05f80d9010e080415d8bab0192042c04f8457078609842b5819307d2116c4ea8121194e333c00382fb07f20edc00480b5037623e2085c457010e2ab4344872501b61c0c4a38b3306aa2752064c2610ad6064c28281bf0216112c0598ad707d2116c064410b8a0a1cac39787990d821b844bc858c818f06fc28282610ad6064c5568ae70e3a1c8c3d189890e5a179c2c64073809601bc043806b07c601ac18583bb0a5204445a480a917560fd412f8193087d006e0d8804b01b201ac085806f010e01f401c80a90366239c49b817302b22eac30e856b0b1e0864128860303ba120c23a817f03ea226c17381cb0306098455688c300e61c7439282df132a1b0c063801b0aa5043623a810c826f04f40ee410b810e01f41d8807d0096021c035861d0432094433e813d18e20772080c3bb15d219f207ec087048e15ac2cb818f0461012e07e80d9021604cc09b85e501fa012c0e180d900de01ac33d84631a4e040433e82b7048207cc04181e303be19dc205827503920af40d6410b8336036407e8133026e1794037806b0215066e06c80fd03360844099806b0299066e09b8197848e33dc043413781fa012c06c80bf01720a2205fc0bf12dd02d651680b481fb01f407e809100dd03f6043807d032e012c0e180d900de04dc4b780fd118628b405a85c1017e165c2b58247098a0f0c38784b681fb021c03e813712de02fc2b5824713361c8c36080fc826f01f402581c301b2021c03580b90c3a19f4080858f043a04dc05a81f31186057c173818300e604fc44780b9032e00e40cd858b018e1c743918bcd132a1b0419d893511360e342a94179884e19f2025c0d90096) (ReplayFast.packedGroup 6 0x8e401a807f0a2e008c17180a909160a2c392899d080e0cd4031801102ea0cbc141814f004a007c184847b05a603d418e831b0111008e00a800700ce00a4039800900560aec03c80230471005600a806b000d00560038015003a0af40034015800e002400a8084806b001c001800909fa24d200ac007072e007401e80670cae002423080790862030c06a83550842008401c80151042240c45480bf016215bc59980350e9e1d644ca86c714f2011201ec015000e0024037842100f20d5404980210162208448188a9017e15bc59980350e9e1d641c586c7008900560048938800f237400a82b7000d005646e801512de02e40a5803c800f001c4b7803f805204bc019867a803300a407b40178c460fc40368220800f229c4b78007002e00f446e81c30052002449b88ff00ea02e40458969048e19ec33e858f006611dc23a84530156304403b80830f52170400c83c30ade017c3e385f0807b25bc01dc0290cfa01ec574401b805201ec02b400792de00a44538009126e01d446e80b912d21a8400b808b08a6091c23383c30ade2acc00d88c3182625141cc83a7007a001c2c780330bea0fbc09d87ba800f00a433f8007041a0cd40fc836b010204ec3a7401b8052006c0198023827a19f200dc009126e237422980b912d215fc241820d003625141ee87cd0d7a012a00dc273005201d41cc83a7007e33140408381000d005e00a800900fa25bc46e80b912d2229c49b881d013a062c2a78b3e802b022c4b74013887a026400b400f802a008c5f94009810e00740048029010e0e5c03380750576195c0c0817109b60dc401d81388013021c00e82bb010e0e5c0338075001e195c0c0817106ba136c1b88009003600ec2c0817b006e06f40d4400f810e019c1cb8075001e016c00985810445004e0338397000601d419b840100261a2c031835902e1016e0388086801f021c033839705ee024c03a8071002a008c02e800f00b619d4031823902e1024e35080be80bb230c32f818d0042019c1cb82f700ea22a405f82ed00b9003e007839700ce01d40d584db065e061411c400f801e023c031407180ce0e5c03a83fb00e1021e4b7802900f61c42032c08d010e01940468029001a19fc15a8415067902460dd8036800b144c002405180a20012018c03100090036006800480ef01dc002406580ca0012047c1a7000902360f08004811704140024087885e0012042c50b000902060cf800480ff085c002407b99ca0012014c029000900b6016800480f3152c0024075845e0012039c587000901c6260800480df15440024067877e0012031c07f0009016e522800480b32d5c002405388fa001201fc571000900f6682800480772774002403792320012019ca57000900ae2768004804f2d440024023848a001200dc5370009005611d800480270d2c002400f869e0012005c5330009002629a8004800f14e4002c00f006e00144738007005614a41dd80150016004a003c903000b001c06c82bb000e001406c82b7004d001e01b800900360014007893700020084003808704562024011402b801e08640784009801201f4002801b000e021c01587f10046024a015c00900fa006c0038087032600ac019803b09f6230a01dc00f000a006c003866b06120f2c241815901521a8423f40338036001c05f80a9021500ae0028009004f01f44b780370076207400d80070046021a004c005006e001c0078001114e00244b7803b0d420bac461866b07c500260078001114e001401b800712de00ec3508009128a304c0ed88c305ce08a43358273199204b4088837b061a07ac1a14009800a001c0078001006e00ec35088a7003605641f4839908ae009c374874f0f121bcc0778b3306aa0022013c3e90732009c461800f0002001401e857b000e00dc01d86a102760344310862908260cc42048212804f003c1398557028e009a00dc01b01b1004e00983228037003c00d8033057600ac10e83908067006c007802b043a019c00280070036014c350800f005600cc10e808705d6304c02d807d0d02163c10c8251007e15ac38e8797155a0164536809f0c460cd40a2405d8a32034422b847880b700ac10e800f00020e42029c00f005608741a98052807f07344ca87d70bfe01d40da85c10a52068a019c21d01bd006e07081a5001e001404388a912de02fc000802104c2006c28280c9006630fa00dc087001e25bc0008021032602fc2b58005000e1a8445483970036197c1768c13128e116c1f486e50e3a1d3c3cb8cad00aa0d54599401b9152003c4b78001004209840028007017e1a844108037010e230c02d803f02a205740b1801b01ea01c42c781e505a6046417c83b280b7003c00080211152001c04f810a807f003c0218007000a01bc10d803f076e32fc07f825b05fe0c8417382cd049a102c4a3401b82ba058c17f80f500e2079400d821480b315ac371402b806e003c30183bb0055014e1dd81250cd22d7c0818be2806f021c0078053006d015e33e813d025500de01b8087173a001a01bc007000a25bc02b86a1006d015e06c808700ae0adc0e9405792de015c01bc03712d1015e453800f12de207447f80591186015c241839080af021c2b5800708a6001402d81950312015c3f187db0fc21f7c39989810f221c0407981150792056c0524057810e016c0c48195000a))) (q (q (ReplayFast.packedGroup 5 0x3608d847309f2022a005c007003e003c00880250012008445984f90dd21bac377808b132a05943608821115224e4577844b037e0b3c09a80e304b9002600380090032002c23982bb003d002e0038009005e007c00780030082059c0a981cf0576012421c83f100c20392004c01f0576001c005801f001e2eac23980090035002e00f82bb000e00341e18017048e007c0078bab0ac60084001804108ae1d5438687130e1e059438187bf06d60cd400e8a2d016a170411a85f10212163c314862b00261954005401d802e007c0108a7501a9005e003801f01160aec00b802f08e6001c00f800f000601040b38153039e012421c83f10342096200bc007003e0aec045800d0ac6008401c82011042240c239845704c206fc6768011127202c459f824b0322061c06b80d30d4e1aac39e80170406090c12e870b0e1a26540b281c105ca2d9a00bc04f152a011a004c007003e003c5d58003039602d400480c28023001c00f800f1756010422d8bd307d20f140ea801301220162006c00d017d003e00e801f0042003c008801709f2006200bc01f00421d540c5870d02ca0aec00388a908e62a6405880f91271003e003801f0022003c011808b1272043c0fb82bb08e5003e003801f00220aec011808b003a172401080390082080449c847304c206fc22a80b10c82059c12580cf087210f425a83af091e032c17f800f01aa010c00b808f0409008e003801f002201a415d808b003a1724020804d08e619045e983e9078a123c25a8013006e032c02980d4803b004400f8021003a062c0118007003e000c01080410576046c45286410d5e2994067870b132a112a00ec08b017d004600e8027003e00840088007003e0084014867b0b1e03343e387150ea9007600f8027003a0aec04586a112722acc003801f004202c404588a904c2240c41084570f4e1a8401c82eb037e2cfc1258191030e035c06986a70d5a1be439f80fb05ca2614560871d0e42056c1c58590804f0074012c01f0042008e0b98051017d007600f82bb000e007c01080030082008c5628025004e0b8c00e4027800e007c00180410046046c053802902990096003801f00060104011811b0116029a011c64107d2116c02a87dd0831007e00f807d12de022c27c803a803f25bc0168968803b09840ac80a907790056003837f02190036014867d0cf604f40134005811a019400680310009004600380bf0b92024c15d88a904c206fc0c582470aca0744386870f02ca1efc1e181fb134d00260a4823505a5001e003801d0012001c00a8029072e019c001807505760af432b8085011601cc0108443005601e41ea83550712) (ReplayFast.packedGroup 2 0x172400186a100020af400380030d4206fc2e4803b156624dc0028247012e1a92000c0070aca06fc4b78001048e075c58d86a48013000c05f802d0511000e00f82bb000e007c004802100060034003801f0016003c020816702a6073c21c862307e203ac0f180e48017007c15d80070016002400f80210006)) (q (ReplayFast.packedGroup 1 0xc15b80031a06000c15e8007000225bc6768029005a19ec33e8945006606e400a40018006340c00480030002001415e803e800b04cc0014001800e) (ReplayFast.packedGroup 0 0x1b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  intro h12 h20 h32 h36 h58 h60 h62 h92 h94 h100 h122 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u84 := (R u20 Z970 20)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3917,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1098,(R Z2140 u58 58),(R Z2911 u128 128)⟩,⟨⟨(R u71 Z364 71),Z4027,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1280 121),Z2325,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z631,(R Z4098 u60 60),Z631,Z631⟩,Z1583,(R Z2487 u128 128),Z3463⟩,⟨Z859,(R u101 (R Z1904 u69 69) 101),(R u101 Z2729 101),Z3724⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3935 u62 62),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1145 7),Z2170,(R u121 Z2939 121)⟩,⟨⟨(R u12 Z443 12),Z4044,(R u12 Z443 12),(R u12 Z443 12)⟩,(R Z1362 u28 28),Z2370,Z3272⟩,⟨⟨(R Z699 u94 94),Z4125,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z1656 u94 94) u128 128),(R Z2563 u58 58),Z3566⟩,⟨Z899,(R u101 Z1939 101),Z2783,Z3783⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3974,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,(R u20 Z1183 20),Z2222,(R u121 Z3028 121)⟩,⟨⟨Z484,Z4061,Z484,Z484⟩,(R u92 (R (R Z1444 u76 76) u84 84) 92),Z2394,Z3335⟩,⟨⟨(R u71 Z739 71),Z4142,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1729,Z2615,Z3603⟩,⟨Z932,Z2026,Z2806,Z3829⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4010,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1239 57),(R (R Z2271 u76 76) u100 100),(R u57 Z3123 57)⟩,⟨⟨Z535,(R Z4078 u32 32),Z535,Z535⟩,Z1508,Z2444,Z3408⟩,⟨⟨Z794,Z4158,Z794,Z794⟩,(R u36 Z1839 36),(R u20 Z2651 20),Z3666⟩,⟨Z1032,(R u57 Z2074 57),Z2856,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3921,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1105,Z2144,(R u57 Z2922 57)⟩,⟨⟨Z386,(R Z4031 u60 60),Z386,Z386⟩,(R (R Z1310 u28 28) u58 58),Z2340,Z3231⟩,⟨⟨(R Z651 u69 69),Z4102,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1590,(R u57 Z2497 57),Z3501⟩,⟨(R u20 Z868 20),(R u37 Z1910 37),(R u101 Z2742 101),Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3961,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1158 71),Z2193,(R u121 Z2943 121)⟩,⟨⟨(R u12 Z452 12),(R Z4048 u62 62),(R u12 Z452 12),(R u12 Z452 12)⟩,(R Z1366 u28 28),Z2374,Z3321⟩,⟨⟨(R Z704 u94 94),(R Z4129 u62 62),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u37 (R u1 Z1677 1) 37),Z2568,Z3572⟩,⟨Z910,(R u37 (R u7 Z1962 7) 37),Z2790,Z3789⟩⟩,⟨⟨⟨Z263,(R Z3978 u62 62),Z263,Z263⟩,(R u20 Z1201 20),(R u12 Z2227 12),(R u121 Z3038 121)⟩,⟨⟨(R Z489 u76 76),(R Z4065 u32 32),(R Z489 u76 76),(R Z489 u76 76)⟩,Z1470,Z2411,Z3372⟩,⟨⟨(R u71 Z746 71),Z4146,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1737,Z2623,Z3641⟩,⟨(R Z964 u84 84),Z2031,Z2811,Z3833⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4014 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1248 57),Z2276,(R u121 Z3137 121)⟩,⟨⟨(R u12 Z547 12),Z4086,(R u12 Z547 12),(R u12 Z547 12)⟩,Z1564,Z2455,Z3432⟩,⟨⟨Z804,(R Z4162 u60 60),Z804,Z804⟩,(R u36 (R Z1843 u4 4) 36),(R u36 Z2659 36),Z3679⟩,⟨Z1056,(R u121 Z2093 121),Z2868,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3926,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1124 u94 94),Z2154,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z415 65),(R Z4035 u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1314 u28 28) u58 58),Z2358,Z3235⟩,⟨⟨Z675,Z4117,Z675,Z675⟩,Z1595,(R u121 Z2519 121),Z3512⟩,⟨(R u20 Z878 20),Z1931,Z2754,Z3762⟩⟩,⟨⟨⟨Z88,(R Z3965 u32 32),Z88,Z88⟩,(R u71 Z1167 71),Z2201,(R u57 Z3010 57)⟩,⟨⟨(R u12 Z456 12),Z4052,(R u12 Z456 12),(R u12 Z456 12)⟩,(R u92 Z1372 92),Z2378,Z3325⟩,⟨⟨(R u7 Z719 7),Z4134,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u101 (R u65 Z1703 65) 101),Z2586,Z3578⟩,⟨(R Z914 u84 84),(R u101 (R u71 Z1988 71) 101),Z2794,Z3806⟩⟩,⟨⟨⟨Z267,Z4001,Z267,Z267⟩,Z1222,(R u36 Z2234 36),(R u92 Z3087 92)⟩,⟨⟨(R u12 Z494 12),(R Z4070 u32 32),(R u12 Z494 12),(R u12 Z494 12)⟩,Z1489,Z2420,Z3384⟩,⟨⟨Z758,(R Z4150 u60 60),Z758,Z758⟩,(R Z1760 u100 100),Z2642,Z3653⟩,⟨(R (R u20 Z992 20) u28 28),Z2053,Z2833,Z3866⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4018,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1265 121),(R u37 Z2291 37),(R u121 Z3144 121)⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),Z4090,(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,Z1569,Z2460,Z3437⟩,⟨⟨(R u65 Z840 65),(R Z4166 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u101 Z1889 101),Z2674,Z3712⟩,⟨Z1076,(R u121 Z2106 121),Z2882,Z3905⟩⟩⟩,⟨⟨⟨⟨Z35,Z3931,Z35,Z35⟩,(R Z1128 u94 94),(R Z2166 u122 122),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z427 65),Z4040,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1339 u94 94) u122 122),Z2366,(R Z3259 u128 128)⟩,⟨⟨Z682,Z4121,Z682,Z682⟩,Z1605,(R u121 Z2532 121),Z3528⟩,⟨Z883,(R u101 Z1935 101),Z2769,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3970,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1174 71),Z2218,(R u57 Z3014 57)⟩,⟨⟨Z472,Z4057,Z472,Z472⟩,(R u92 Z1424 92),Z2385,Z3331⟩,⟨⟨(R u7 Z725 7),(R Z4138 u62 62),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u36 Z1724 36),(R Z2592 u122 122),Z3596⟩,⟨(R u20 Z921 20),Z2011,Z2798,Z3825⟩⟩,⟨⟨⟨Z290,Z4006,Z290,Z290⟩,(R Z1229 u84 84),Z2250,Z3105⟩,⟨⟨(R u12 Z500 12),(R Z4074 u32 32),(R u12 Z500 12),(R u12 Z500 12)⟩,(R Z1497 u94 94),Z2432,Z3390⟩,⟨⟨(R u12 Z771 12),Z4154,(R u12 Z771 12),(R u12 Z771 12)⟩,Z1791,Z2646,Z3660⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z2060 u100 100),Z2841,Z3881⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4023,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1274 121),(R u101 Z2310 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z609,Z4094,Z609,Z609⟩,(R Z1577 u32 32),Z2483,Z3446⟩,⟨(R u65 Z849 65),(R u101 Z1896 101),(R (R Z2696 u84 84) u100 100),Z3718⟩,⟨Z1089,Z2122,(R Z2906 u128 128),(R Z3909 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3918,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1099,(R Z2141 u58 58),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z368 71),Z4028,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1282,Z2329,Z3211⟩,⟨⟨Z635,(R Z4099 u62 62),Z635,Z635⟩,Z1586,Z2488,Z3467⟩,⟨Z864,Z1905,(R u101 Z2734 101),Z3741⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3936 u62 62),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1146 7),Z2187,(R u121 Z2940 121)⟩,⟨⟨(R u12 Z444 12),Z4045,(R u12 Z444 12),(R u12 Z444 12)⟩,(R Z1363 u28 28),Z2371,Z3317⟩,⟨⟨(R Z701 u94 94),(R Z4126 u60 60),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1659,(R Z2565 u58 58),Z3568⟩,⟨Z907,(R u101 Z1940 101),Z2784,Z3784⟩⟩,⟨⟨⟨Z247,Z3975,Z247,Z247⟩,(R u20 Z1189 20),Z2223,(R u121 Z3029 121)⟩,⟨⟨Z485,(R Z4062 u60 60),Z485,Z485⟩,Z1447,Z2395,Z3337⟩,⟨⟨(R u71 Z740 71),Z4143,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1730,Z2616,Z3610⟩,⟨Z935,(R u36 Z2028 36),Z2807,Z3830⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4011,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1242 57),(R (R Z2273 u76 76) u100 100),(R u57 Z3124 57)⟩,⟨⟨Z538,Z4081,Z538,Z538⟩,Z1517,Z2445,Z3424⟩,⟨⟨Z798,(R Z4159 u60 60),Z798,Z798⟩,(R u36 (R Z1840 u4 4) 36),(R u36 Z2653 36),Z3668⟩,⟨(R Z1046 u5 5),(R u57 Z2076 57),Z2858,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3922,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1114,Z2145,(R u57 Z2923 57)⟩,⟨⟨Z387,(R Z4032 u62 62),Z387,Z387⟩,(R (R Z1311 u28 28) u58 58),Z2342,Z3232⟩,⟨⟨Z652,Z4114,Z652,Z652⟩,Z1591,(R u57 Z2499 57),Z3508⟩,⟨(R u20 Z875 20),(R u37 Z1911 37),(R u101 Z2745 101),Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3962,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1161 71),Z2194,(R u121 Z2944 121)⟩,⟨⟨(R u12 Z453 12),Z4049,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1367,Z2375,Z3322⟩,⟨⟨(R u7 Z710 7),Z4131,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u37 (R u1 Z1678 1) 37),Z2570,Z3574⟩,⟨(R Z911 u84 84),(R u37 (R u7 Z1971 7) 37),Z2791,Z3791⟩⟩,⟨⟨⟨Z264,Z3979,Z264,Z264⟩,Z1210,(R u36 Z2228 36),(R u121 Z3039 121)⟩,⟨⟨(R Z490 u76 76),(R Z4066 u32 32),(R Z490 u76 76),(R Z490 u76 76)⟩,Z1473,Z2414,Z3373⟩,⟨⟨(R u71 Z748 71),Z4147,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1755,Z2626,Z3644⟩,⟨(R u20 Z971 20),Z2035,Z2815,Z3841⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4015 u62 62),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1250 57),(R u37 Z2278 37),(R u121 Z3138 121)⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4087,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,Z1565,Z2456,Z3433⟩,⟨⟨(R Z809 u76 76),(R Z4163 u62 62),(R Z809 u76 76),(R Z809 u76 76)⟩,(R u36 (R Z1844 u4 4) 36),(R u20 Z2660 20),Z3689⟩,⟨Z1058,(R u121 Z2096 121),Z2874,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3928,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1125,Z2156,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z418 65),Z4036,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u92 Z1316 92),Z2361,Z3236⟩,⟨⟨Z678,Z4118,Z678,Z678⟩,Z1597,(R u121 Z2523 121),Z3514⟩,⟨(R u20 Z879 20),(R u101 Z1932 101),Z2760,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3966,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1169 71),Z2205,(R u57 Z3011 57)⟩,⟨⟨Z458,Z4054,Z458,Z458⟩,(R u92 Z1373 92),Z2381,Z3327⟩,⟨⟨(R u7 Z720 7),Z4135,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2588 u122 122),Z3579⟩,⟨(R Z916 u84 84),(R u101 (R u71 Z1997 71) 101),Z2795,Z3820⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4002 u32 32),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1223,(R u12 Z2236 12),(R u92 Z3088 92)⟩,⟨⟨(R u12 Z496 12),(R Z4071 u32 32),(R u12 Z496 12),(R u12 Z496 12)⟩,(R Z1494 u94 94),Z2424,Z3385⟩,⟨⟨(R u12 Z759 12),(R Z4151 u62 62),(R u12 Z759 12),(R u12 Z759 12)⟩,(R Z1761 u100 100),Z2643,Z3654⟩,⟨(R u20 (R Z993 u4 4) 20),Z2057,Z2834,Z3868⟩⟩,⟨⟨⟨Z334,(R Z4019 u32 32),Z334,Z334⟩,(R u121 Z1268 121),Z2299,(R u121 Z3149 121)⟩,⟨⟨Z599,Z4091,Z599,Z599⟩,Z1571,Z2461,Z3439⟩,⟨⟨(R u65 Z843 65),(R Z4167 u62 62),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u101 Z1891 101),Z2675,Z3713⟩,⟨Z1077,(R u121 Z2109 121),Z2884,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3932,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1135 7),(R Z2167 u122 122),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z428 65),Z4041,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1341,Z2367,(R Z3260 u128 128)⟩,⟨⟨Z683,Z4122,Z683,Z683⟩,(R u92 Z1637 92),Z2541,Z3531⟩,⟨Z884,(R u101 Z1936 101),Z2772,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3971,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1175 71),Z2219,(R u57 Z3015 57)⟩,⟨⟨Z473,Z4058,Z473,Z473⟩,(R u92 Z1427 92),Z2388,Z3332⟩,⟨⟨Z728,Z4139,Z728,Z728⟩,(R u36 Z1726 36),(R Z2593 u122 122),Z3598⟩,⟨(R u20 Z922 20),(R u36 Z2022 36),Z2799,Z3826⟩⟩,⟨⟨⟨Z293,Z4007,Z293,Z293⟩,(R Z1231 u84 84),Z2252,(R u57 Z3116 57)⟩,⟨⟨(R u12 Z503 12),(R Z4075 u32 32),(R u12 Z503 12),(R u12 Z503 12)⟩,(R Z1498 u94 94),Z2434,Z3392⟩,⟨⟨(R u12 Z776 12),(R Z4155 u60 60),(R u12 Z776 12),(R u12 Z776 12)⟩,(R Z1813 u100 100),Z2647,Z3661⟩,⟨Z1023,Z2064,Z2843,Z3882⟩⟩,⟨⟨⟨(R Z360 u4 4),Z4024,(R Z360 u4 4),(R Z360 u4 4)⟩,(R u121 Z1276 121),(R u101 Z2311 101),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R Z620 u5 5),Z4095,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1580,(R Z2484 u128 128),Z3452⟩,⟨(R u65 Z851 65),(R u101 Z1898 101),(R (R Z2699 u84 84) u100 100),Z3719⟩,⟨Z1091,Z2126,(R Z2907 u128 128),(R Z3910 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3919,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1101,(R Z2142 u58 58),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z369 71),Z4029,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1288,Z2330,Z3225⟩,⟨⟨Z644,(R Z4100 u62 62),Z644,Z644⟩,Z1588,(R u57 Z2490 57),Z3477⟩,⟨(R u20 Z865 20),(R u37 Z1906 37),(R u101 Z2736 101),Z3754⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3937,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1148 7),Z2190,(R u121 Z2941 121)⟩,⟨⟨Z450,Z4046,Z450,Z450⟩,(R Z1364 u28 28),Z2372,Z3318⟩,⟨⟨(R Z702 u94 94),(R Z4127 u60 60),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2566 u58 58),Z3569⟩,⟨Z908,(R u101 Z1941 101),Z2786,Z3786⟩⟩,⟨⟨⟨Z259,Z3976,Z259,Z259⟩,(R u20 Z1194 20),Z2224,(R u121 Z3036 121)⟩,⟨⟨Z486,(R Z4063 u62 62),Z486,Z486⟩,Z1461,Z2404,Z3338⟩,⟨⟨(R u71 Z742 71),(R Z4144 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1731,Z2618,Z3613⟩,⟨Z943,(R u36 Z2029 36),Z2808,Z3831⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4012,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z1244 57),(R (R Z2274 u76 76) u100 100),(R u121 Z3132 121)⟩,⟨⟨(R Z540 u76 76),Z4082,(R Z540 u76 76),(R Z540 u76 76)⟩,(R (R Z1524 u32 32) u62 62),Z2450,Z3425⟩,⟨⟨Z799,(R Z4160 u62 62),Z799,Z799⟩,(R u36 (R Z1841 u4 4) 36),(R u20 Z2654 20),Z3670⟩,⟨Z1051,(R u57 Z2080 57),Z2859,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1121,Z2150,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z398 1),Z4033,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1312 u28 28) u58 58),Z2344,Z3233⟩,⟨⟨Z667,Z4115,Z667,Z667⟩,Z1592,(R u57 Z2503 57),Z3509⟩,⟨(R u20 Z876 20),(R u37 Z1912 37),Z2748,Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3963,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1163 71),Z2195,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u12 Z454 12),(R Z4050 u32 32),(R u12 Z454 12),(R u12 Z454 12)⟩,(R u92 Z1369 92),Z2376,Z3323⟩,⟨⟨(R u7 Z713 7),Z4132,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u101 (R u65 Z1692 65) 101),Z2579,Z3575⟩,⟨(R Z912 u84 84),(R u37 (R u7 Z1973 7) 37),Z2792,Z3792⟩⟩,⟨⟨⟨Z265,Z3999,Z265,Z265⟩,Z1212,(R u12 Z2230 12),(R u121 Z3040 121)⟩,⟨⟨(R Z492 u76 76),(R Z4068 u32 32),(R Z492 u76 76),(R Z492 u76 76)⟩,Z1485,Z2415,Z3380⟩,⟨⟨(R u71 Z749 71),Z4148,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1757,Z2630,Z3651⟩,⟨(R u20 Z974 20),Z2051,Z2824,Z3854⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4016,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1251 57),(R u37 Z2281 37),(R u121 Z3142 121)⟩,⟨⟨(R (R u12 (R Z570 u4 4) 12) u28 28),Z4088,(R (R u12 (R Z570 u4 4) 12) u28 28),(R (R u12 (R Z570 u4 4) 12) u28 28)⟩,Z1566,Z2457,Z3434⟩,⟨⟨Z811,Z4164,Z811,Z811⟩,(R u37 Z1873 37),(R u36 (R u20 Z2663 20) 36),Z3707⟩,⟨(R Z1072 u69 69),(R u121 Z2100 121),Z2880,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3929,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1126 u94 94),Z2161,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z421 65),Z4037,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u92 Z1317 92),Z2362,Z3237⟩,⟨⟨Z679,Z4119,Z679,Z679⟩,Z1598,(R u121 Z2525 121),Z3515⟩,⟨(R u20 Z880 20),(R u101 Z1933 101),Z2765,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3967,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1171 71),Z2207,(R u57 Z3012 57)⟩,⟨⟨Z459,Z4055,Z459,Z459⟩,Z1393,Z2382,Z3328⟩,⟨⟨(R u7 Z722 7),Z4136,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1712,(R Z2589 u122 122),Z3589⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),Z2796,Z3822⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4003,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1224,(R u36 (R u12 Z2238 12) 36),(R u92 Z3098 92)⟩,⟨⟨(R u12 Z497 12),(R Z4072 u32 32),(R u12 Z497 12),(R u12 Z497 12)⟩,(R Z1495 u94 94),Z2427,Z3386⟩,⟨⟨(R u12 Z765 12),Z4152,(R u12 Z765 12),(R u12 Z765 12)⟩,Z1765,Z2644,Z3656⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R Z2058 u100 100),Z2837,Z3875⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4020,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1270 121),(R u101 Z2304 101),(R u121 Z3150 121)⟩,⟨⟨Z602,Z4092,Z602,Z602⟩,Z1572,Z2465,Z3443⟩,⟨(R u65 Z845 65),(R u101 Z1892 101),Z2678,Z3715⟩,⟨Z1080,Z2112,Z2885,Z3907⟩⟩⟩,⟨⟨⟨⟨(R Z61 u4 4),(R Z3933 u60 60),(R Z61 u4 4),(R Z61 u4 4)⟩,(R u7 Z1137 7),(R Z2168 u122 122),(R u121 Z2937 121)⟩,⟨⟨Z436,Z4042,Z436,Z436⟩,Z1358,Z2368,(R Z3261 u128 128)⟩,⟨⟨Z685,Z4123,Z685,Z685⟩,(R u92 Z1638 92),Z2560,Z3563⟩,⟨Z895,(R u101 Z1937 101),Z2780,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3972,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1177,Z2220,(R u121 Z3026 121)⟩,⟨⟨Z476,Z4059,Z476,Z476⟩,(R u92 Z1433 92),Z2389,Z3333⟩,⟨⟨(R u71 Z733 71),Z4140,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u36 Z1727 36),Z2594,Z3601⟩,⟨(R u20 Z924 20),(R u36 Z2023 36),Z2802,Z3827⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4008,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1233 u84 84),Z2255,(R u57 Z3117 57)⟩,⟨⟨Z509,(R (R Z4076 u32 32) u60 60),Z509,Z509⟩,Z1505,Z2435,Z3395⟩,⟨⟨Z787,(R Z4156 u62 62),Z787,Z787⟩,(R Z1814 u100 100),Z2648,Z3663⟩,⟨Z1025,(R u57 Z2067 57),Z2850,Z3883⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4025,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1277 121),(R u101 Z2316 101),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨(R Z621 u5 5),Z4096,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1581,(R Z2485 u128 128),Z3456⟩,⟨(R u65 Z853 65),(R u101 Z1899 101),(R u37 Z2703 37),Z3721⟩,⟨Z1094,Z2135,(R Z2909 u128 128),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3920,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1102,(R Z2143 u58 58),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z370 71),Z4030,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1309 u28 28),Z2336,Z3226⟩,⟨⟨(R Z647 u69 69),Z4101,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1589,(R u57 Z2493 57),Z3500⟩,⟨(R u20 Z866 20),(R u37 Z1908 37),(R u101 Z2740 101),Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3938,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1149 7),Z2191,(R u121 Z2942 121)⟩,⟨⟨(R u12 Z451 12),(R Z4047 u60 60),(R u12 Z451 12),(R u12 Z451 12)⟩,(R Z1365 u28 28),Z2373,Z3319⟩,⟨⟨(R Z703 u94 94),(R Z4128 u62 62),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2567 u58 58),Z3570⟩,⟨Z909,Z1958,Z2788,Z3787⟩⟩,⟨⟨⟨Z261,(R Z3977 u60 60),Z261,Z261⟩,(R u20 Z1195 20),(R u36 Z2225 36),(R u121 Z3037 121)⟩,⟨⟨(R Z487 u76 76),Z4064,(R Z487 u76 76),(R Z487 u76 76)⟩,Z1469,Z2409,Z3339⟩,⟨⟨(R u71 Z745 71),(R Z4145 u62 62),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1732,Z2619,Z3620⟩,⟨Z958,(R u36 Z2030 36),Z2810,Z3832⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4013,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1245 57),(R (R Z2275 u76 76) u100 100),(R u121 Z3136 121)⟩,⟨⟨(R Z544 u76 76),Z4085,(R Z544 u76 76),(R Z544 u76 76)⟩,Z1553,Z2451,Z3427⟩,⟨⟨Z800,Z4161,Z800,Z800⟩,(R u36 (R Z1842 u4 4) 36),(R u36 (R u20 Z2657 20) 36),Z3674⟩,⟨Z1054,(R u57 Z2083 57),Z2863,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3925,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1123 u94 94),Z2152,(R u57 Z2925 57)⟩,⟨⟨Z410,Z4034,Z410,Z410⟩,(R Z1313 u58 58),Z2356,Z3234⟩,⟨⟨Z668,Z4116,Z668,Z668⟩,Z1594,(R u121 Z2516 121),Z3510⟩,⟨(R u20 Z877 20),(R u37 Z1913 37),Z2753,Z3761⟩⟩,⟨⟨⟨Z87,Z3964,Z87,Z87⟩,(R u71 Z1165 71),Z2198,Z2999⟩,⟨⟨(R u12 Z455 12),Z4051,(R u12 Z455 12),(R u12 Z455 12)⟩,(R u92 Z1370 92),Z2377,Z3324⟩,⟨⟨(R u7 Z716 7),Z4133,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u101 (R u65 Z1698 65) 101),Z2580,Z3577⟩,⟨(R Z913 u84 84),(R u37 (R u7 Z1974 7) 37),Z2793,Z3803⟩⟩,⟨⟨⟨Z266,Z4000,Z266,Z266⟩,Z1217,(R u36 (R u12 Z2232 12) 36),(R u121 Z3041 121)⟩,⟨⟨Z493,(R Z4069 u32 32),Z493,Z493⟩,Z1487,Z2418,Z3382⟩,⟨⟨(R u71 Z751 71),Z4149,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1758,Z2641,Z3652⟩,⟨(R (R u20 (R Z991 u4 4) 20) u28 28),Z2052,Z2829,Z3861⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4017,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1253 57),(R u37 Z2290 37),(R u121 Z3143 121)⟩,⟨⟨(R (R u12 (R Z571 u4 4) 12) u28 28),Z4089,(R (R u12 (R Z571 u4 4) 12) u28 28),(R (R u12 (R Z571 u4 4) 12) u28 28)⟩,Z1568,Z2458,Z3436⟩,⟨⟨Z833,(R (R Z4165 u60 60) u62 62),Z833,Z833⟩,(R u37 (R Z1888 u5 5) 37),(R u36 (R u20 Z2666 20) 36),Z3708⟩,⟨(R Z1075 u69 69),(R u121 Z2102 121),Z2881,Z3904⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3930,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1127 u94 94),(R Z2164 u122 122),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u65 Z424 65),Z4039,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u92 Z1328 92),Z2365,(R Z3258 u128 128)⟩,⟨⟨Z680,Z4120,Z680,Z680⟩,Z1604,(R u121 Z2529 121),Z3524⟩,⟨Z882,(R u101 Z1934 101),Z2766,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3969,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1172 71),Z2217,(R u57 Z3013 57)⟩,⟨⟨Z460,Z4056,Z460,Z460⟩,(R u92 Z1421 92),Z2383,Z3330⟩,⟨⟨(R u7 Z723 7),(R Z4137 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u36 Z1723 36),(R Z2591 u122 122),Z3591⟩,⟨(R u20 Z919 20),(R u101 (R u71 Z2000 71) 101),Z2797,Z3823⟩⟩,⟨⟨⟨Z287,Z4004,Z287,Z287⟩,Z1228,(R u36 (R u12 Z2241 12) 36),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u12 Z499 12),(R Z4073 u32 32),(R u12 Z499 12),(R u12 Z499 12)⟩,(R Z1496 u94 94),Z2430,Z3388⟩,⟨⟨(R u12 Z769 12),Z4153,(R u12 Z769 12),(R u12 Z769 12)⟩,(R u36 Z1773 36),Z2645,Z3658⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R Z2059 u100 100),Z2839,Z3880⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4021,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1271 121),(R u101 Z2307 101),Z3192⟩,⟨⟨Z605,Z4093,Z605,Z605⟩,(R Z1574 u32 32),(R Z2482 u128 128),Z3445⟩,⟨(R u65 Z847 65),(R u101 Z1895 101),Z2684,Z3716⟩,⟨Z1087,Z2117,Z2886,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z3934 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1139 7),(R Z2169 u122 122),(R u121 Z2938 121)⟩,⟨⟨Z440,Z4043,Z440,Z440⟩,Z1361,Z2369,(R Z3262 u128 128)⟩,⟨⟨Z696,Z4124,Z696,Z696⟩,(R u92 Z1649 92),(R Z2562 u58 58),Z3564⟩,⟨Z897,(R u101 Z1938 101),Z2781,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3973,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1182,Z2221,(R u121 Z3027 121)⟩,⟨⟨Z483,Z4060,Z483,Z483⟩,(R u92 (R (R Z1441 u76 76) u84 84) 92),Z2392,Z3334⟩,⟨⟨(R u71 Z736 71),Z4141,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u36 Z1728 36),Z2614,Z3602⟩,⟨(R u20 Z926 20),Z2025,Z2803,Z3828⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4009,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1235,Z2261,(R u57 Z3118 57)⟩,⟨⟨Z519,(R (R Z4077 u32 32) u62 62),Z519,Z519⟩,Z1506,Z2439,Z3401⟩,⟨⟨Z788,Z4157,Z788,Z788⟩,Z1817,(R u36 Z2650 36),Z3665⟩,⟨Z1028,(R u57 Z2070 57),Z2855,Z3884⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4026,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u121 Z1279 121),(R u101 Z2317 101),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z628,(R Z4097 u60 60),Z628,Z628⟩,Z1582,(R Z2486 u128 128),Z3458⟩,⟨(R u65 Z854 65),(R u101 Z1901 101),Z2722,Z3722⟩,⟨Z1095,(R Z2138 u58 58),(R Z2910 u128 128),Z3914⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
