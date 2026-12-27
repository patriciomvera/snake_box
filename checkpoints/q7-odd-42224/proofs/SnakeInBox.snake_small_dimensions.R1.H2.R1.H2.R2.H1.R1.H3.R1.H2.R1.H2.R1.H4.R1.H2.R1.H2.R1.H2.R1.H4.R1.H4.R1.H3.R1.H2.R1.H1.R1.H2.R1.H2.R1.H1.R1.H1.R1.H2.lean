import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2368220 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3490135) (lf 286739) (lf 286739)) (lf 90673421238059478307651620) (lf 1712209) (lf 68727060930605)) (node (node (lf 1695919) (lf 1597575) (lf 1695919) (lf 1695919)) (lf 12550824083) (lf 122610110881991) (lf 9445818464107210014928)) (node (node (lf 84122774184073) (lf 1491011) (lf 84122774184073) (lf 84122774184073)) (lf 1135011022429847708) (lf 9298167940976811344076) (lf 1711436585126035516)) (node (node (lf 53328528793629) (lf 14227767375) (lf 53328528793629) (lf 53328528793629)) (lf 8412634141899923931268) (lf 13134550210374361710628) (lf 3178761))) (node (node (node (lf 10000343173) (lf 3457387) (lf 10000343173) (lf 10000343173)) (lf 8707709974640019669132) (lf 8855446076609906966728) (lf 139104396091565)) (node (node (lf 1204243) (lf 11543969836) (lf 1204243) (lf 1204243)) (lf 1107989974220161190) (lf 119311307448473) (lf 2007251)) (node (node (lf 87421711769747) (lf 109963645616186) (lf 87421711769747) (lf 87421711769747)) (lf 105015911309471) (lf 123710025162911) (lf 9335178535360133824700)) (node (node (lf 6778363941) (lf 131955623329876) (lf 6778363941) (lf 6778363941)) (lf 119311039013063) (lf 131407277777063) (lf 3326241))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 8043744303020015894674) (lf 13503584176538449985582)) (node (node (lf 46731190509587) (lf 17046896766) (lf 46731190509587) (lf 46731190509587)) (lf 138001260044443) (lf 14967070875) (lf 138554908639444)) (node (node (lf 18143888187405) (lf 14228652116) (lf 18143888187405) (lf 18143888187405)) (lf 140750441922748) (lf 1585320401457250336) (lf 9445881521099734106302)) (node (node (lf 15503646887) (lf 138553766936676) (lf 15503646887) (lf 15503646887)) (lf 1925325) (lf 128108608659657) (lf 3522869))) (node (node (node (lf 95118293082253) (lf 3383707) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 121510599237781) (lf 62129722499121)) (node (node (lf 954848892909928580) (lf 139648446742556) (lf 954848892909928580) (lf 954848892909928580)) (lf 8389107741) (lf 123709890978005) (lf 8523833403)) (node (node (lf 990895282651824268) (lf 15302418532) (lf 990895282651824268) (lf 990895282651824268)) (lf 46734143692805) (lf 7181475939) (lf 1157564759124345024)) (node (lf 1400875) (lf 15906513101) (lf 16040960235) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (lf 97318390292621) (lf 53331750363153) (lf 68726792233005)) (node (node (lf 3288473609) (lf 1695879) (lf 3288473609) (lf 3288473609)) (lf 499749) (lf 9076798002144061571222) (lf 9445818464106941382832)) (node (node (lf 84122707067016) (lf 1695926) (lf 84122707067016) (lf 84122707067016)) (lf 69823216705567) (lf 9298154428528259072156) (lf 139105067180253)) (node (node (lf 2885984291) (lf 15301640271) (lf 2885984291) (lf 2885984291)) (lf 12027664488512300269574) (lf 125909316706469) (lf 3260687))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 1728595) (lf 130307497500845)) (node (node (lf 10134659219) (lf 1245251) (lf 10134659219) (lf 10134659219)) (lf 9076653868811560468630) (lf 977398781112287384) (lf 2023635)) (node (node (lf 120407060603027) (lf 117660227125306) (lf 120407060603027) (lf 120407060603027)) (lf 140200551833775) (lf 140202699612319) (lf 69827243663423)) (node (node (lf 15369281699) (lf 125358687682646) (lf 15369281699) (lf 15369281699)) (lf 8560262142083443769540) (lf 9076870068535266394310) (lf 3309867))) (node (node (node (lf 9731907717) (lf 3506553) (lf 9731907717) (lf 9731907717)) (lf 1369155862660497424) (lf 51132995510293) (lf 140203907735783)) (node (node (lf 5704425477) (lf 12886179868) (lf 5704425477) (lf 5704425477)) (lf 9224227824150619963546) (lf 53332555817045) (lf 16577781975)) (node (node (lf 121506572230805) (lf 1884352) (lf 121506572230805) (lf 121506572230805)) (lf 565315) (lf 123710025179345) (lf 9408965512754617893054)) (node (node (lf 11879637157) (lf 17047535742) (lf 11879637157) (lf 11879637157)) (lf 1925315) (lf 15638257865) (lf 3522875))) (node (node (node (lf 918820095555379332) (lf 3539327) (lf 918820095555379332) (lf 918820095555379332)) (lf 132504104607889) (lf 9003002018649834406084) (lf 13577312605488242360368)) (node (node (lf 87421443301523) (lf 13087637548) (lf 87421443301523) (lf 87421443301523)) (lf 106115557187741) (lf 121510733455517) (lf 16980599003)) (node (node (lf 6375612447) (lf 16107724912) (lf 6375612447) (lf 6375612447)) (lf 97926090784102505085681668) (lf 15369789603) (lf 3187075)) (node (lf 10994736874783114616866) (lf 13758931085) (lf 16846282987) (lf 3244363)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (lf 103915460010125) (lf 132505178579145) (lf 132507057873069)) (node (node (lf 5436219409) (lf 15301927012) (lf 5436219409) (lf 5436219409)) (lf 1387141673934684180) (lf 123709622509781) (lf 1007667)) (node (node (lf 118757524668552) (lf 15302312036) (lf 118757524668552) (lf 118757524668552)) (lf 106115691405471) (lf 69825498701915) (lf 141304224522429)) (node (node (lf 12013838499) (lf 16107044943) (lf 12013838499) (lf 12013838499)) (lf 8486466157489704943750) (lf 130307497435301) (lf 3227927))) (node (node (node (lf 13221798021) (lf 3408241) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 6107619411) (lf 8855504637150434525356)) (node (node (lf 10403111059) (lf 1695896) (lf 10403111059) (lf 10403111059)) (lf 94905178124558541550665754) (lf 6241869851) (lf 2056371)) (node (node (lf 120409073901723) (lf 131953878499386) (lf 120409073901723) (lf 120409073901723)) (lf 9371810785588483047582) (lf 9371950412022486253726) (lf 1720444884831944766)) (node (node (lf 15369281669) (lf 139652339056726) (lf 15369281669) (lf 15369281669)) (lf 8560262142083443769480) (lf 9076870068535266164902) (lf 3178801))) (node (node (node (lf 10268844169) (lf 3375485) (lf 10268844169) (lf 10268844169)) (lf 12953460911) (lf 12544200348022960848916) (lf 131407411994799)) (node (node (lf 117108525670547) (lf 13892812828) (lf 117108525670547) (lf 117108525670547)) (lf 4094124077) (lf 53332555767885) (lf 3080296)) (node (node (lf 121506572181645) (lf 13423370312) (lf 121506572181645) (lf 121506572181645)) (lf 1614019) (lf 141302345441489) (lf 141304358904033)) (node (lf 15637815463) (lf 5436448837) (lf 16175145161) (lf 3547567))) (node (node (node (lf 9961593105864873607174) (lf 11543085063) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 417827) (lf 9003002017000365523092) (lf 132507192107185)) (node (node (lf 118208171548823) (lf 123156845821996) (lf 118208171548823) (lf 118208171548823)) (lf 139100906021021) (lf 123709890928797) (lf 17114816699)) (node (node (lf 6375858207) (lf 13893173320) (lf 6375858207) (lf 6375858207)) (lf 125907840344261) (lf 1876069) (lf 3293443)) (node (lf 129205167038635) (lf 663631) (lf 62129722712165) (lf 3375445)))) (node (node (node (node (lf 1089541) (lf 3457381) (lf 1089541) (lf 1089541)) (lf 6936768500368374268044) (lf 132506252353737) (lf 139104396091621)) (node (node (lf 11879456905) (lf 16107233392) (lf 11879456905) (lf 11879456905)) (lf 135802505322663) (lf 123709622509721) (lf 1666398938913718322)) (node (node (lf 50031738724379) (lf 17047142526) (lf 50031738724379) (lf 50031738724379)) (lf 140200686117047) (lf 123710025195735) (lf 9445872513900345131228)) (node (node (lf 1351717) (lf 17046683727) (lf 1351717) (lf 1351717)) (lf 12101532530700077023300) (lf 9003056068993060733092) (lf 3522845))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (lf 16040452267) (lf 14295916691) (lf 1957999)) (node (node (lf 14161240211) (lf 15302066276) (lf 14161240211) (lf 14161240211)) (lf 105016045559979) (lf 14832853203) (lf 9224480056518695862450)) (node (node (lf 981886983952621714) (lf 1597632) (lf 981886983952621714) (lf 981886983952621714)) (lf 141300197744817) (lf 53332689952801) (lf 140204578693311)) (node (node (lf 12282290339) (lf 138553498501216) (lf 12282290339) (lf 12282290339)) (lf 12175328519692063703106) (lf 62129454227529) (lf 3391797))) (node (node (node (lf 7379382255801213173892) (lf 3473789) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879686289) (lf 119311307530389) (lf 9372022478413690945710)) (node (node (lf 117108525670533) (lf 125354795368476) (lf 117108525670533) (lf 117108525670533)) (lf 68723570860077) (lf 53332555702301) (lf 8389615707)) (node (node (lf 990878240020267148) (lf 14228676692) (lf 990878240020267148) (lf 990878240020267148)) (lf 1613893) (lf 1153045214564942032) (lf 141304224686273)) (node (lf 127555161342116) (lf 5167947789) (lf 7315742763) (lf 3162439))) (node (node (node (lf 1302663) (lf 12482723847) (lf 1302663) (lf 1302663)) (lf 12550856883) (lf 1540282755446358038) (lf 141303419347153)) (node (node (lf 118209782210711) (lf 138550008840236) (lf 118209782210711) (lf 118209782210711)) (lf 139100905906333) (lf 139103053717709) (lf 1711436586065690716)) (node (node (lf 12819095703) (lf 15436677192) (lf 12819095703) (lf 12819095703)) (lf 125908377247941) (lf 57731139018789) (lf 3449251)) (node (lf 1053937981860438178) (lf 1712335) (lf 68726792478765) (lf 3490133))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539287) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 90673421238059478307651596) (lf 62128917192781) (lf 68726792429645)) (node (node (lf 927837191354318982) (lf 13422878792) (lf 927837191354318982) (lf 927837191354318982)) (lf 837769598262853778) (lf 122610110881943) (lf 9445818464107210014896)) (node (node (lf 119307280507029) (lf 1597622) (lf 119307280507029) (lf 119307280507029)) (lf 1135012671898615964) (lf 8265136760400524181660) (lf 141304224768237)) (node (node (lf 53328528777233) (lf 14228774996) (lf 53328528777233) (lf 53328528777233)) (lf 8412670172895966150788) (lf 13134568224772871192612) (lf 3162383))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (lf 8707709976289488437388) (lf 8265082710607389065360) (lf 132507057627309)) (node (node (lf 1543675923) (lf 1491096) (lf 1543675923) (lf 1543675923)) (lf 1107989974220161174) (lf 123709622395033) (lf 2007219)) (node (node (lf 102815008792731) (lf 12482895930) (lf 102815008792731) (lf 102815008792731)) (lf 140200551866551) (lf 140202833862815) (lf 9445872510601273245884)) (node (node (lf 6778298373) (lf 138552693194836) (lf 6778298373) (lf 6778298373)) (lf 114912455614601) (lf 131407143526599) (lf 3178789))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (lf 62125695688749) (lf 1744981) (lf 132507192090855)) (node (node (lf 5704425491) (lf 94568469331996) (lf 5704425491) (lf 5704425491)) (lf 7010609527555859234970) (lf 14698569883) (lf 17114783975)) (node (node (lf 51131384602653) (lf 14362869846) (lf 51131384602653) (lf 51131384602653)) (lf 1153027620231151792) (lf 1585320401323032608) (lf 9445881521099733975230)) (node (node (lf 127005875298467) (lf 139653278580836) (lf 127005875298467) (lf 127005875298467)) (lf 1794255) (lf 15638257893) (lf 3359035))) (node (node (node (lf 112710479126669) (lf 3408255) (lf 112710479126669) (lf 112710479126669)) (lf 12953460881) (lf 134704738771093) (lf 13577312605488510992464)) (node (node (lf 954848893111279748) (lf 12215222316) (lf 954848893111279748) (lf 954848893111279748)) (lf 68723570745373) (lf 139103322218715) (lf 8255135803)) (node (node (lf 2214846491) (lf 1884227) (lf 2214846491) (lf 2214846491)) (lf 55530236715013) (lf 6778806307) (lf 1157564759124213952)) (node (lf 32438747504683) (lf 14027432077) (lf 15906726115) (lf 3490121)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (lf 95119232770189) (lf 62128917192721) (lf 110016382146554406048989228)) (node (node (lf 5435957257) (lf 14228185172) (lf 5435957257) (lf 5435957257)) (lf 499733) (lf 9076770979996205891734) (lf 9445818463007429755056)) (node (node (lf 118757524684948) (lf 14228570196) (lf 118757524684948) (lf 118757524684948)) (lf 1432179320012783646) (lf 9298167940976408625308) (lf 139105067180221)) (node (node (lf 6644129827) (lf 15302516836) (lf 6644129827) (lf 6644129827)) (lf 127008023060679) (lf 130307766132933) (lf 3293455))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (lf 4228243499) (lf 5839167571) (lf 139104127393965)) (node (node (lf 10403094675) (lf 1597592) (lf 10403094675) (lf 10403094675)) (lf 1531963) (lf 1008925627905540248) (lf 2023603)) (node (node (lf 120409073885339) (lf 123157785346106) (lf 120409073885339) (lf 120409073885339)) (lf 140200551833759) (lf 140202699579551) (lf 69826438225983)) (node (node (lf 125905692565667) (lf 15436791894) (lf 125905692565667) (lf 125905692565667)) (lf 7969930299079227113608) (lf 9076870068535266394278) (lf 3326251))) (node (node (node (lf 10268778629) (lf 3539321) (lf 10268778629) (lf 10268778629)) (lf 11879702701) (lf 1531274456545771588) (lf 132507192058031)) (node (node (lf 10182981046450943836164) (lf 10469531676) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 9224218816401005428890) (lf 68725987057755) (lf 16577781943)) (node (node (lf 121506572230797) (lf 16107700336) (lf 121506572230797) (lf 121506572230797)) (lf 581699) (lf 123709890961617) (lf 141304359002353)) (node (node (lf 11208532105) (lf 138554572243056) (lf 11208532105) (lf 11208532105)) (lf 1925339) (lf 132506789388489) (lf 3326269))) (node (node (node (lf 918828891648401540) (lf 1245191) (lf 918828891648401540) (lf 918828891648401540)) (lf 8855301943827497320592) (lf 8117540287063797563540) (lf 13577312604388730732592)) (node (node (lf 100615582834835) (lf 109962706092076) (lf 100615582834835) (lf 100615582834835)) (lf 139101174472891) (lf 139103053766813) (lf 16980598971)) (node (node (lf 6375596059) (lf 16913031292) (lf 6375596059) (lf 6375596059)) (lf 97926681079912863791333380) (lf 15772475619) (lf 3195139)) (node (lf 102816082665643) (lf 15906611405) (lf 16040943787) (lf 3293515)))) (node (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (lf 130304812884133) (lf 132506252353741) (lf 139104127639781)) (node (node (lf 9731940489) (lf 1884167) (lf 9731940489) (lf 9731940489)) (lf 105015642841239) (lf 119311441764553) (lf 811091)) (node (node (lf 1269787) (lf 1884342) (lf 1269787) (lf 1269787)) (lf 140200686117051) (lf 69825498701911) (lf 139104664527037)) (node (node (lf 15235063971) (lf 16107823216) (lf 15235063971) (lf 15235063971)) (lf 1646665) (lf 9003074085041039229124) (lf 3326231))) (node (node (node (lf 7231862348606289805445) (lf 3441009) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040468655) (lf 5839151123) (lf 9298240007368015970476)) (node (node (lf 12013723795) (lf 14228324436) (lf 12013723795) (lf 12013723795)) (lf 94905178124558541550600218) (lf 6376087579) (lf 1859795)) (node (node (lf 120409073868947) (lf 138550948364346) (lf 120409073868947) (lf 120409073868947)) (lf 9371806279240076607646) (lf 1843297) (lf 1720444884026638398)) (node (node (lf 125905692565637) (lf 125359358771296) (lf 125905692565637) (lf 125905692565637)) (lf 8560262142083443753096) (lf 9076870067985174806694) (lf 3309873))) (node (node (node (lf 110511187435657) (lf 3391869) (lf 110511187435657) (lf 110511187435657)) (lf 16174686383) (lf 1531274456545656852) (lf 140203773452463)) (node (node (lf 86321931657349) (lf 116558702215196) (lf 86321931657349) (lf 86321931657349)) (lf 4094124061) (lf 68725987057749) (lf 2056315)) (node (node (lf 121508719730837) (lf 1695811) (lf 121508719730837) (lf 121508719730837)) (lf 1630403) (lf 9445746397716005191888) (lf 141304358904001)) (node (lf 15637733513) (lf 6241787981) (lf 1080992019110461640) (lf 3178821))) (node (node (node (lf 1187975) (lf 11543830572) (lf 1187975) (lf 1187975)) (lf 417811) (lf 9003002018649834291348) (lf 141303419363561)) (node (node (lf 118209782161559) (lf 125355869110316) (lf 118209782161559) (lf 118209782161559)) (lf 106115557073053) (lf 139103322218701) (lf 16846250171)) (node (node (lf 10671579287) (lf 117661166649416) (lf 10671579287) (lf 10671579287)) (lf 125908377215173) (lf 57731139264581) (lf 3326211)) (node (lf 129204361715875) (lf 647239) (lf 68727060930667) (lf 3391829)))) (node (node (node (node (lf 4630683653) (lf 3506533) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488486564) (lf 123709085524113) (lf 132507057823949)) (node (node (lf 14026940553) (lf 16912539772) (lf 14026940553) (lf 14026940553)) (lf 135802505322647) (lf 119311441666201) (lf 2023669)) (node (node (lf 10404224882845128286226) (lf 12886425658) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 140200686117039) (lf 140202833862875) (lf 9445872513900345131196)) (node (node (lf 3020202019) (lf 17047347326) (lf 3020202019) (lf 3020202019)) (lf 12101532530700077023240) (lf 9003074083391570215076) (lf 3178785))) (node (node (node (lf 1122439) (lf 3391859) (lf 1122439) (lf 1122439)) (lf 12819226791) (lf 14698602707) (lf 69826572574827)) (node (node (lf 7748434236364146507923) (lf 1884312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105015911211163) (lf 16846135515) (lf 16980549861)) (node (node (lf 1286173) (lf 13423345736) (lf 1286173) (lf 1286173)) (lf 141300197728433) (lf 53332555735073) (lf 140204310257855)) (node (node (lf 15503515811) (lf 139653010145376) (lf 15503515811) (lf 15503515811)) (lf 1695949) (lf 7047258185) (lf 3424565))) (node (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (lf 16174686381) (lf 121510330785941) (lf 1974385)) (node (node (lf 702645114753925252) (lf 15436316700) (lf 702645114753925252) (lf 702645114753925252)) (lf 68723570860061) (lf 68725987057693) (lf 8389615675)) (node (node (lf 990895282651873428) (lf 14362894422) (lf 990895282651873428) (lf 990895282651873428)) (lf 46734412161093) (lf 1153045214564909264) (lf 141304224555201)) (node (lf 127554490237064) (lf 7315628109) (lf 7449960547) (lf 3211591))) (node (node (node (lf 1433735) (lf 12483354682) (lf 1433735) (lf 1433735)) (lf 12282388643) (lf 1540278906820018198) (lf 141303419347121)) (node (node (lf 6715326495144419672198) (lf 139649520484396) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 864795044787617948) (lf 121510330736797) (lf 1711436586065690684)) (node (node (lf 14966579351) (lf 131954818023496) (lf 14966579351) (lf 14966579351)) (lf 117111747289221) (lf 59930162274341) (lf 3514795)) (node (lf 1053944579064430763) (lf 1695943) (lf 68727060930661) (lf 3539285))))) (node (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (lf 90673421238059478307602444) (lf 53331750395921) (lf 68726792429613)) (node (node (lf 1187857) (lf 1695751) (lf 1187857) (lf 1187857)) (lf 417813) (lf 9076798002144061571270) (lf 8892402629997261095088)) (node (node (lf 119307280507017) (lf 13423263816) (lf 119307280507017) (lf 119307280507017)) (lf 1564735) (lf 9298167940976811344028) (lf 141304224768221)) (node (node (lf 1297054836638056464) (lf 14362992726) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 1630279) (lf 13134568226422339960868) (lf 3211535))) (node (node (node (lf 13221568645) (lf 3211631) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 8855378520966094717072) (lf 139104127590605)) (node (node (lf 1812111379) (lf 12483493946) (lf 1812111379) (lf 1812111379)) (lf 1107986125593821334) (lf 1008925627905638600) (lf 2056439)) (node (node (lf 120407194837147) (lf 13893058618) (lf 120407194837147) (lf 120407194837147)) (lf 140200551866543) (lf 140202699612375) (lf 2089087)) (node (node (lf 10773348923200854310916) (lf 139652204838996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 128107668906183) (lf 135805726941383) (lf 3195179))) (node (node (node (lf 1188959098322862084) (lf 3449251) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 62125695672337) (lf 51132995624981) (lf 140203907735787)) (node (node (lf 1946329093) (lf 12215091228) (lf 1946329093) (lf 1946329093)) (lf 9224227824150620029098) (lf 9224371956933029675162) (lf 17114783959)) (node (node (lf 85837127663780156267462668) (lf 15033958496) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 140750441922736) (lf 123710025212121) (lf 9445881521099197104318)) (node (node (lf 127005875364007) (lf 16108011632) (lf 127005875364007) (lf 127005875364007)) (lf 1925327) (lf 132506789404873) (lf 3391803))) (node (node (node (lf 95118293049477) (lf 3441023) (lf 95118293049477) (lf 95118293049477)) (lf 16174817457) (lf 121510330671253) (lf 13577312605488510992432)) (node (node (lf 1237015) (lf 102266124582956) (lf 1237015) (lf 1237015)) (lf 11658900734477227884572) (lf 123709890977949) (lf 17114833147)) (node (node (lf 2214846487) (lf 1884355) (lf 2214846487) (lf 2214846487)) (lf 55531042086981) (lf 15504023779) (lf 1157564758318907584)) (node (lf 32438613270563) (lf 14832738501) (lf 15906726059) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (lf 130303739125901) (lf 101553901283135817486237712) (lf 132507057873125)) (node (node (lf 3288604689) (lf 14362402902) (lf 3288604689) (lf 3288604689)) (lf 303125) (lf 9076798002144061472918) (lf 1007715)) (node (node (lf 972861642219094152) (lf 14362787926) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115691405495) (lf 1826911) (lf 139105067049149)) (node (node (lf 11208532131) (lf 1884239) (lf 11208532131) (lf 11208532131)) (lf 7896134315035445444742) (lf 134705812644037) (lf 3326223))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (lf 7449468971) (lf 6107603027) (lf 9298240007368016167116)) (node (node (lf 12013707411) (lf 13423018056) (lf 12013707411) (lf 12013707411)) (lf 94902964506261946789871642) (lf 1794139) (lf 2056419)) (node (node (lf 102815008776339) (lf 125356808634426) (lf 102815008776339) (lf 102815008776339)) (lf 7084410014100092207262) (lf 8265145767599913156766) (lf 1720444884832075870)) (node (node (lf 11611185285) (lf 131955757547606) (lf 11611185285) (lf 11611185285)) (lf 8560226109437932765320) (lf 8781695141208057757862) (lf 3391789))) (node (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (lf 106114751783085) (lf 1531274456545771540) (lf 140203907735727)) (node (node (lf 86321931657363) (lf 13087506460) (lf 86321931657363) (lf 86321931657363)) (lf 9224227823600260169882) (lf 53332555816989) (lf 16577650871)) (node (node (lf 121508719730843) (lf 16913006716) (lf 121508719730843) (lf 121508719730843)) (lf 680003) (lf 141302345474265) (lf 141304359002337)) (node (node (lf 15637733541) (lf 139654083887216) (lf 15637733541) (lf 15637733541)) (lf 1053962173398220994) (lf 16175145189) (lf 3277119))) (node (node (node (lf 918828892453707908) (lf 1245319) (lf 918828892453707908) (lf 918828892453707908)) (lf 1466419) (lf 9003002018649834406036) (lf 141303419363565)) (node (node (lf 118207768879251) (lf 11543371820) (lf 118207768879251) (lf 118207768879251)) (lf 103916399599773) (lf 123709890928845) (lf 17114816747)) (node (node (lf 4228112407) (lf 17047249022) (lf 4228112407) (lf 4228112407)) (lf 97926681115943859833552900) (lf 15504007331) (lf 3227907)) (node (lf 102815948431523) (lf 14832738445) (lf 9224444023324234498218) (lf 3342667)))) (node (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (lf 130303739076749) (lf 123709085556881) (lf 130307900350637)) (node (node (lf 11879456909) (lf 1884295) (lf 11879456909) (lf 11879456909)) (lf 100617327796375) (lf 119311441764505) (lf 811059)) (node (node (lf 32437673631771) (lf 16107618416) (lf 32437673631771) (lf 32437673631771)) (lf 106115691372719) (lf 53332690001951) (lf 139104664395965)) (node (node (lf 11476983971) (lf 16912449615) (lf 11476983971) (lf 11476983971)) (lf 44535120453701) (lf 9003074085041039229092) (lf 3195163))) (node (node (node (lf 73735) (lf 3457393) (lf 73735) (lf 73735)) (lf 11745452199) (lf 14430150867) (lf 9298226494919463764140)) (node (node (lf 14161207443) (lf 14362542166) (lf 14161207443) (lf 14161207443)) (lf 94905178115550791936065562) (lf 104576584825608357357961242) (lf 1859763)) (node (node (lf 981871590655615122) (lf 139650460008506) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115691421873) (lf 53332690051153) (lf 141304358887615)) (node (node (lf 1026915284114751620) (lf 15436873824) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 745549) (lf 1908841) (lf 3326257))) (node (node (node (lf 13490069641) (lf 3416479) (lf 13490069641) (lf 13490069641)) (lf 132504104607919) (lf 121510599237843) (lf 8855513644349823500462)) (node (node (lf 117108525703317) (lf 117658213859356) (lf 117108525703317) (lf 117108525703317)) (lf 8389107771) (lf 53332555767837) (lf 8523849851)) (node (node (lf 121508719730829) (lf 1597519) (lf 121508719730829) (lf 121508719730829)) (lf 1728707) (lf 1013431976714764496) (lf 141304358772929)) (node (lf 15637717129) (lf 6241755205) (lf 1925227) (lf 3195205))) (node (node (node (lf 1302673) (lf 1490951) (lf 1302673) (lf 1302673)) (lf 3959840803) (lf 1761367) (lf 132507191877809)) (node (node (lf 100615985488019) (lf 15436447788) (lf 100615985488019) (lf 100615985488019)) (lf 139101174472877) (lf 123709890863261) (lf 16846119099)) (node (node (lf 12819095707) (lf 123158724870216) (lf 12819095707) (lf 12819095707)) (lf 117111478853765) (lf 57731139264549) (lf 3350935)) (node (lf 129205167055019) (lf 778319) (lf 68726792478821) (lf 3424597)))) (node (node (node (node (lf 4630814725) (lf 3539301) (lf 4630814725) (lf 4630814725)) (lf 8707655931444491223180) (lf 132505178546321) (lf 132507057823917)) (node (node (lf 14027202705) (lf 17046757502) (lf 14027202705) (lf 14027202705)) (lf 135801968320663) (lf 123709622493385) (lf 2056437)) (node (node (lf 10404368998033204142098) (lf 12482797626) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140200686117023) (lf 123710025195679) (lf 9445872513900345000124)) (node (node (lf 6778298403) (lf 123159530176596) (lf 6778298403) (lf 6778298403)) (lf 12101532530700077006856) (lf 9003074085041038983332) (lf 3211553))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (lf 16040452263) (lf 14430134419) (lf 69826572574767)) (node (node (lf 1220629) (lf 16107372656) (lf 1220629) (lf 1220629)) (lf 138001528610971) (lf 14832853147) (lf 16980549845)) (node (node (lf 18143888236565) (lf 1572943) (lf 18143888236565) (lf 18143888236565)) (lf 106115624304816) (lf 1585320401457348688) (lf 140203773386943)) (node (node (lf 12282355879) (lf 15436906596) (lf 12282355879) (lf 12282355879)) (lf 1679555) (lf 7584161865) (lf 3473717))) (node (node (node (lf 86321394720901) (lf 3539325) (lf 86321394720901) (lf 86321394720901)) (lf 106114751766673) (lf 117112149942421) (lf 62129856913489)) (node (node (lf 954848893111279762) (lf 131951865233436) (lf 954848893111279762) (lf 954848893111279762)) (lf 4094009373) (lf 68725718556749) (lf 8523833451)) (node (node (lf 990895282651873420) (lf 15033983072) (lf 990895282651873420) (lf 990895282651873420)) (lf 55530505183301) (lf 1153045214430691536) (lf 141303419248833)) (node (lf 127555161342088) (lf 14027432133) (lf 7449960491) (lf 3227975))) (node (node (node (lf 1433759) (lf 1572871) (lf 1433759) (lf 1433759)) (lf 12282388627) (lf 1540282755446259734) (lf 132507057660081)) (node (node (lf 7895918115861830975622) (lf 12483739706) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1135012671898730668) (lf 139103053717661) (lf 1711436586065559612)) (node (node (lf 14966841503) (lf 138551887888456) (lf 14966841503) (lf 14966841503)) (lf 125908377182341) (lf 13134568226422340206660) (lf 3547567)) (node (lf 1053944579064422562) (lf 1827023) (lf 62129722662989) (lf 3359063))))) (node (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (lf 103915728511147) (lf 62128917192777) (lf 59930162339885)) (node (node (lf 2214731785) (lf 1105999) (lf 2214731785) (lf 2214731785)) (lf 3422855189) (lf 8191327264458147414166) (lf 9445818464107209818288)) (node (node (lf 119307280490633) (lf 1491023) (lf 119307280490633) (lf 119307280490633)) (lf 69823216705583) (lf 9298167940976811278492) (lf 141304224768189)) (node (node (lf 1335331) (lf 15034081376) (lf 1335331) (lf 1335331)) (lf 12027628456416746422278) (lf 130307497681093) (lf 3244303))) (node (node (node (lf 10000375941) (lf 3244399) (lf 10000375941) (lf 10000375941)) (lf 4228259887) (lf 8855446076609906966672) (lf 139104127590573)) (node (node (lf 1812127763) (lf 1573016) (lf 1812127763) (lf 1812127763)) (lf 1107989974220062870) (lf 1008925627905638552) (lf 2023651)) (node (node (lf 102814874558611) (lf 116560715481146) (lf 102814874558611) (lf 102814874558611)) (lf 140200551866527) (lf 122610245099679) (lf 69827243663455)) (node (node (lf 11611185315) (lf 123159664394326) (lf 11611185315) (lf 11611185315)) (lf 114912455598217) (lf 131407143297191) (lf 3244331))) (node (node (node (lf 84122371432581) (lf 3473785) (lf 84122371432581) (lf 84122371432581)) (lf 1369121227842879504) (lf 46734814781461) (lf 132507192090799)) (node (node (lf 5704491029) (lf 102265050841116) (lf 5704491029) (lf 5704491029)) (lf 9224227824150620029082) (lf 1810525) (lf 17114783927)) (node (node (lf 86322065875085) (lf 15302393956) (lf 86322065875085) (lf 86322065875085)) (lf 140750441906352) (lf 123710025212113) (lf 9445881518900173848766)) (node (node (lf 8486322024707295297670) (lf 16913318012) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1794243) (lf 16175145191) (lf 3440955))) (node (node (node (lf 112711552966797) (lf 3506559) (lf 112711552966797) (lf 112711552966797)) (lf 16174686353) (lf 134705007206549) (lf 13577312605488510795824)) (node (node (lf 1252017190627065862) (lf 12886310956) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 106115557187757) (lf 139103053766869) (lf 16980599019)) (node (node (lf 4228128799) (lf 16107044931) (lf 4228128799) (lf 4228128799)) (lf 55531042021381) (lf 15772459235) (lf 3162371)) (node (lf 58827831877675) (lf 15906480325) (lf 16040943843) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (lf 103915728511117) (lf 123709085556937) (lf 139104396091627)) (node (node (lf 5436088337) (lf 15033491552) (lf 5436088337) (lf 5436088337)) (lf 4093943829) (lf 9076798001593970114710) (lf 1007699)) (node (node (lf 118757524684936) (lf 15033876576) (lf 118757524684936) (lf 118757524684936)) (lf 106115691405487) (lf 53332690034775) (lf 141304224653533)) (node (node (lf 11476967587) (lf 1884367) (lf 11476967587) (lf 11476967587)) (lf 8486430125394151096454) (lf 134706081079461) (lf 3227925))) (node (node (node (lf 13221666949) (lf 3375473) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 5704933395) (lf 9298240007368016167084)) (node (node (lf 14161191059) (lf 1245263) (lf 14161191059) (lf 14161191059)) (lf 94905178124558541550665770) (lf 6376104027) (lf 2056403)) (node (node (lf 120407194820755) (lf 15436562490) (lf 120407194820755) (lf 120407194820755)) (lf 9371810785588751483038) (lf 9371954918371161129118) (lf 1720444884832075838)) (node (node (lf 15369347237) (lf 138552827412566) (lf 15369347237) (lf 15369347237)) (lf 8560262138234951729288) (lf 9076843046387410583718) (lf 3522861))) (node (node (node (lf 13490004101) (lf 3219847) (lf 13490004101) (lf 13490004101)) (lf 132503030849709) (lf 1531270608053633044) (lf 140203773485287)) (node (node (lf 117108257235091) (lf 10469629980) (lf 117108257235091) (lf 117108257235091)) (lf 1548349) (lf 68725718605909) (lf 1144050110474928310)) (node (node (lf 103914386137229) (lf 17047224446) (lf 103914386137229) (lf 103914386137229)) (lf 811075) (lf 141302345474257) (lf 141304359002305)) (node (node (lf 11879637129) (lf 139654889193596) (lf 11879637129) (lf 11879637129)) (lf 1679437) (lf 15638241481) (lf 3350935))) (node (node (node (lf 385041) (lf 10470088732) (lf 385041) (lf 385041)) (lf 483379) (lf 9002984002601856041108) (lf 132507192107217)) (node (node (lf 100615985504407) (lf 13892943916) (lf 100615985504407) (lf 100615985504407)) (lf 139100906021037) (lf 139103322218709) (lf 17114816731)) (node (node (lf 6375596055) (lf 13422420040) (lf 6375596055) (lf 6375596055)) (lf 117111747322053) (lf 15772442787) (lf 3252619)) (node (lf 129204227498147) (lf 15906480269) (lf 1941613) (lf 3211601)))) (node (node (node (node (lf 873787397950718084) (lf 3424613) (lf 873787397950718084) (lf 873787397950718084)) (lf 130304812884109) (lf 132505178579089) (lf 139104127639725)) (node (node (lf 14026940557) (lf 16107044871) (lf 14026940557) (lf 14026940557)) (lf 105015642742935) (lf 123709622509769) (lf 679987)) (node (node (lf 32437539397651) (lf 16912924796) (lf 32437539397651) (lf 32437539397651)) (lf 106115691372703) (lf 69825498701855) (lf 139104127525053)) (node (node (lf 8338730055520019054755) (lf 16913129596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 57729796874311) (lf 8707908163813707907236) (lf 3244315))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (lf 12819226795) (lf 14698586323) (lf 9298240007367613317292)) (node (node (lf 12013756563) (lf 15033630816) (lf 12013756563) (lf 12013756563)) (lf 94905178124557991190806554) (lf 14967087323) (lf 1728691)) (node (node (lf 981886983952629915) (lf 1572931) (lf 981886983952629915) (lf 981886983952629915)) (lf 141300197744829) (lf 53332690051105) (lf 140204578824383)) (node (node (lf 11745419427) (lf 131956428636256) (lf 11745419427) (lf 11745419427)) (lf 876621) (lf 7584161893) (lf 3375413))) (node (node (node (lf 13490135177) (lf 3441021) (lf 13490135177) (lf 13490135177)) (lf 12953460909) (lf 119311307530437) (lf 9372026984762365821102)) (node (node (lf 117108257235077) (lf 123155772080156) (lf 117108257235077) (lf 117108257235077)) (lf 33539064438813) (lf 68725987057741) (lf 8389615723)) (node (node (lf 846763051944411276) (lf 1695939) (lf 846763051944411276) (lf 846763051944411276)) (lf 1859779) (lf 1153045214564942040) (lf 141304224686305)) (node (lf 96768164659336) (lf 7315497029) (lf 7449976939) (lf 3227973))) (node (node (node (lf 1433745) (lf 1491079) (lf 1433745) (lf 1433745)) (lf 3959840787) (lf 1540282755446358086) (lf 141303419347177)) (node (node (lf 118209782145171) (lf 131952938975276) (lf 118209782145171) (lf 118209782145171)) (lf 139101174472861) (lf 139103322218653) (lf 2072701)) (node (node (lf 14966579355) (lf 125357748158536) (lf 14966579355) (lf 14966579355)) (lf 125907571875973) (lf 55531981545509) (lf 3416479)) (node (lf 837765199746654370) (lf 909391) (lf 59930565189677) (lf 3473749)))) (node (node (node (node (lf 9463472261) (lf 3359083) (lf 9463472261) (lf 9463472261)) (lf 8707709976289488486540) (lf 132506252353681) (lf 139104396091597)) (node (node (lf 936845489248239752) (lf 10470227996) (lf 936845489248239752) (lf 936845489248239752)) (lf 855784546461073558) (lf 123709622493337) (lf 2007267)) (node (node (lf 10404369013426501148690) (lf 13087752250) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015911309487) (lf 140202833862871) (lf 9445872513899808129212)) (node (node (lf 3020201989) (lf 15436775508) (lf 3020201989) (lf 3020201989)) (lf 119310502125765) (lf 131407277777123) (lf 3277089))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (lf 16040583343) (lf 14698569875) (lf 13503521126143666798638)) (node (node (lf 1946329107) (lf 16912679036) (lf 1946329107) (lf 1946329107)) (lf 102816351084699) (lf 14967070931) (lf 16443547861)) (node (node (lf 51129505521691) (lf 1695936) (lf 51129505521691) (lf 51129505521691)) (lf 1153027620231151792) (lf 1585320401457348640) (lf 9445881521099734106334)) (node (node (lf 15503581351) (lf 131956697071716) (lf 15503581351) (lf 15503581351)) (lf 1794253) (lf 132506789404901) (lf 3506485))) (node (node (node (lf 95117487743109) (lf 3359103) (lf 95117487743109) (lf 95117487743109)) (lf 132504104607917) (lf 121510599237829) (lf 62129856716849)) (node (node (lf 954846693886673028) (lf 138548935098396) (lf 954846693886673028) (lf 954846693886673028)) (lf 8389107757) (lf 68725718556701) (lf 8523833435)) (node (node (lf 8117414155484147122316) (lf 15301640259) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 55531042054213) (lf 1859683) (lf 1157564759124345056)) (node (lf 127555161325704) (lf 14832771277) (lf 109412288176133265261609002) (lf 3342663))) (node (node (node (lf 1695903) (lf 1572999) (lf 1695903) (lf 1695903)) (lf 12550824099) (lf 119311441748167) (lf 141303419314385)) (node (node (lf 7896026205551422750854) (lf 1573046) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1135012671898730652) (lf 139103053652125) (lf 14020088513050138345532)) (node (node (lf 999903581552459926) (lf 139651399532616) (lf 999903581552459926) (lf 999903581552459926)) (lf 7822338331541218279556) (lf 13134568226422340206628) (lf 3383707)) (node (lf 1417261) (lf 1958095) (lf 62129722662957) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p2368220 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1abc34e8b568aeb1bac372893504de25b44cd8b010da61ab434e87f10fe61fe43bf87770ef620e442087bf0d321b4414885b50aea06644e186250b292e8e0dc82a09743019c1114b9f846a06540fe4b9d82e604e24fcc6bb0d5a159c4fc871897370ddc2cc4b678aca170c5b34b9996ea06c40ed85950b320f9c012837e972f03cc152810b021e008451c4b9581e60a925c9c5650d920e2c2e085ae9723170c0ec4b8f8daa144c269873115f21bf25c6c81510a62e2e2bf868d0df52e2635c82cd086e05cc09a4b7789ce2dda5c3c8610ff92e1613c830d058d2e0e1f585e507992e06131834496ff1e2441487cc96fb16dc2fd86d113d21bea5bdc1b103b52de60d981ab002d2dde21b847096eb1afc0d8837d0b312dce078848896e3183c3404b6f8a3210ec2424b6d81de020a5b5c75d0ab92da621b846896cf06a42ca4b6584a6020a5b1c60d16c3159c2c94b5f838216ba5aec0d708dd2d6e0268375075d2d6632481c10b552d5e4ff836f08d12d56134825501052d4e20f855a8ed31da43f283b896a3102c3354b4f872217241c64b4d8daa1bea50ac26f05aa0a4450a86fa9697175c2ed857c969305dc260852e968f10ac23c4b458dc20aba5a1c6910e611de6269877905221a4434b86fd08a22afe42b87bb908a1fd23bcc7bb0f7e1de43bd88570ff22afa58cc25716311c7e38f869d0e452d0601e80eb01de005c04181b9034e092c0eb4b1189fa2c4259fc6910df92cbe5978083167b048c19082c6965f07ac5974b1b83d62c6a59dc75d06892ce6128833d0476077259bc3730b252cd6356872094ab1d3c52a4b338716123a598c7e707712cbe18f82c4965b08340ae4b2b8642020a3ccc9570f312ca60678108964f16d43684b2591fa0b444714b23864a0c9c0414b218dd61bc43af4b1f94620a4258ec9470b6e252a51cc27b14712c6e09180829633069c0eb4b1783da0b2a58ac0d5162713f435e8b11886a11b2567c12b07991e663cc85cf159d2a8e1878aa2961f144c3984b0d8496020a585c2f10e392c263bf885f0e612c1e0de831f053d2c16359846c9607103c2ae4b018dce1ba41e64aff89fa0bdc38e4afd862e0cf257dc4190946157257cca4710a12bde18d831d01052bd60ee818d03bd2bce18682a295e306e41524aef837a020a576c25303b92bae12d81af03bd28be517829095d30a0413f801695cf06a40ed4a8785ea2a1a572c5650b252b8e313859495c317bc3424adf8c32165256ec25b0c421a2a56dc6af0e412b661f383e50e312b5e0e081da95ab1b9438c4ad38d861d0a568c799075e0ec41b88426959f0eec1fc83fb07060eaa566c777159721043684ac98de20b32563c38b0d92122a562c6d50c0a1bea561c1b9002d2b0636d86fc957f114434786fc957b20dc42c4abb8eb60d1a55cc6bf06e6166255bc1b904f60a9255ac1b903ad2ace18c86c70e812ac6363875e955f005c556c35106a60eba501ca030b012aae1dd895707f20fec1c183ac95530d1c19e83190ebd01a610c821b07de01a2553c7f90da22a963bd884895470c440414aa1903220dc3fb4a97837a2a5c18a8a9f8d560a9a54ec017153706e413d829e9533204442d4a97862a0a7a54ac251037a07723ccc3f907f60ec23bec77d0f31279e4f38814952709440414a9190aa2052547c1a9002d2a360ef81dd031a06d2545c313058d2a261d883af07ba0e0a543c71b0e461b9c4ff4a718d7e1acc2b48a7108dd2a1630e825f08321d743454a8387160ec2540c6c5091129fe1c585ae94fb213c3ca4a4d949a1fca539ca7308a529ee53d825704b6252a53dc8e704ca23da53cc6bb0c4e1c6a53bc4a1019e043253ac4d508a529ce4fd884092b3256400b4a71819e005a537c42b089d29b621c80ba94d7211440b4a69923e21ec00b4a678e9a2512532c4a3021d298e3ad855c94c309943414a5f84ca1a22404c72d148e202252ec1770269296e03883b90f0a213c3f34a5985420a940bc80fc94af13f438e4a558dca1c6a529c4ef08d9203e408880e94a314fc527c853149b21544054a4b886a122a524ca0f106120be4178a4790c2217a522c84510c9290e4228842948315942e185aa947f05cc05880fa947b144c3bf87fd08f128ee0c88a3984fa005a51bc4fd0e4128d609382ca946713d427283cc94631df43e04a2f94261efa516c0cf087211b2515c19903bd28a618c89f0944f20e434c4a2582460b1a511c0190005288603082228f1b1f7c3bac0710eea1e3250fc061013d28760ca81c693e30c74132808300a227c250dc359089d286630e8594942f099c02881dc942b27bc42b4a138ef61fe2508c223043e063c0fe4a0f90aa214a506c41f0ab1282e21f86b89413173413381df01361a2a503c00300e21dac4278784940b000c3b7c76f0ed9280e3de8a01906e20624ffc4e709f20f324fec31906460bea4fdc8550fe527e627184f3079927de00183b90eda20f43f449f589de1c624f9c3cb0a1127c60ee81df031a071a4f7c7790f7527b636d86fa93d7107c13386888ee7000c3ba877293d3214c4f3c8551081279642a87b88f631e0c42687b093c70bb415d821e93c31bb437783cc93bf07044bc49dd8b8e07040ee49db8792005a4ecc4eb09fe0f324ebc40309b2150a287c4cd0a1e14fa4eac37308d1274e4de85b71389274648885b71229) (ReplayFast.packedGroup 6 0x12dc62083590ef202f402385950b6a30fc18c86c70e9230e42c6865500f608cc11e8a390b4300940eb458d8b8216841bf82a7004a03cc621404786b2110c351869b0b1a2b4418c82a305421d2401e80f301d603bc11e80830caa070c00b8047188b0ddc621c4a502212b4643b89150c021c04429885710aa211442087f5089610ac368890d0b7a244c617890500ae126c1c58ad09883166c2cb86a30d3616d461c8c3f922a180461ec70118772b344294c3986320a843a4823d0b42195261bc3eb0c660f2c2804c35952e0a9c084803f038201444c780828a170c6407782a70a1604240e7814d067930ce203866a986306fc32985aa985f098c028810903be2bd40768c2d8362005a613c945184e22da615c5650b51309e37b8c27130e223c0ff8c29121d142e0bf810b021214ac02b84a48a0b142c1df850498530c643638b81185206f404180ef05460d141a08279039e0c040a9810898531b1c15082a70d6203cc0778743096e14b2613c4c70ea6243c18c86c705be26dc300870110a621544208c27180626ca613c987111e257461189b4984b03cc0874c238b8607042b282a1054e16bc51c80f3071a2dee0278b7a984307045c94c1f8aca2fca60ec87b0105306e2b285670cb130662f581f8982f018460a8017009206b404f8219082a07c41e64c15834e07b410c4c138d361a7c0df864b0b5530461338c0f80aa0772606c32b0652020c13380510212302e14b81dc96bf09bc16a82908fdf077c02b88a68fcb1a6c34f8b5e881b1f543e9884f109a1fbc3f2840d0772023c265853e98131b543984c0780c20582602c84d0ece000a3ebc83d0fad300e2db86d09803031c0c24bff821e044405480fe97fb07045fdc05703b92fe6421884510651e765a3853d0a7e0594203840b06d606143ea884f0f392fde1d58b4f07652fd6072847a97e71b0c32485a897e31b0c2b686b897df187c38c4bed8916123421d852e97d7095c19f4be98db62f9e26d86fc97cb1fb41dc4be38d5211a2588c6bd09262c425f0cbd3157e1bf25efc6f317092f7616a8ac088e71acc2d9446b88d61a842394bdb80ae044457a8bd981a62f5e066801690331a4434a86ff103215fa5eac057075d2f4e269844c97a30e2c5b785a90ad60f325e7c68f08992f36203839c96031bfc55ecabf0899292637d8a490cd52a1e12e824d01051ec612387b100e1206655e881893ff17ec37d4777817a1b940e689a512da266c58086eb126a22744ff836f06f625fc5e688c101aa033c47080170da20b4c3bb49ff8dca07344d2899b0dce25b44ff8919150e2302547c7b90e061b944cd86e712da07344d289ff1602227435786ad0d3a0de42cd8471005a2a3c06788c0977f1e140384bb187ba1a2a5abc26513b91ee637288c10dca266c373896d039a26944ff8b010f72270c1bc8a8712311ee6372869d12da266c58081cd134a253c3dc88fb0efe25fc37389ff179a068448c8a8706b20f9c1ee8bb1102b2b3440a4a878d5e1a742348bcf08e11ee63158a868eff1b940e689a509422d5a3bbc26f0da61ac435686a5107e21043bf87770f861ee41488199123206e41508197060a2efa5e7c89d12da035c06780170d621a940818af0976316142ff89c9139a171c5d84bcd8dca07344d2896d13362c042dd8bcd06f2270a5e6c6e512da266c58086ad0d3a16d42de85bb139a270c30f859282ef05dc09c45758c4a15d25e5c62b17412f26349857e978f0fa42cd4bc58b7e16525e1c0f705492f063f483b8977f07841574bbd81e6122a5ddc35f0b7216125cec0b117392ee60638bb789aa1c8a5dac5810d26113a5d2c35f14dd1c8e1af8452839b1b940e68723136127662e185948e471b944cd889d12da1ba435886af0d4a2464460894f01e62a5c15282a303820c5c0418051021e126424d852f071e123a2bac3710b25073637586e5126a10ac39181cd11c20b4c0638575174a113426a89ba839b1c8c38287070dd61b944b6899b1602227437486b10d4a073448c88c101a6033400b81b9129e0a841528179062a2e74041806302b9073639187050e0e1bac372893512da266c58081cd05a223ec3d6c06702c1073639187050e0e1c0c37586e5126a25b44cd8b01039a1d644a7477b8226078415a41cd84de22744b686d3139a253c48c88c102c2056c02d83e900ce044c0e688fb138606842db85ff0da220fc420877f0eee1f0c3d682b1040a0c14120833c8e471b944b6899b16021b9c39180bd018e23844ec894f05ee1c7c1f781608e471a7437286e70dd624d44b6899b16021c8c137877b0c3e189431589cd138623ec2db8bb383420a445d3cacd0f711dee372896d13362c044a78ba713861dec2da85b70b7627344bf8411176309943454ba78dca1bac49a869d0dce25b44cd8b010e46230448c842b113a07341ac8575089d1dee37286eb126a09bc34e86e712da266c5808723129e10ac5d3844f0ff21dec3df8291034223ec17a8baf84ae0d1a5d3c6e50dd624d4137869d0dce25b44cd8b010e4610ac5d386d0975b174434541cd8d621ab4352869d0b36164c0d481cd03620a945d5c0eb002d2ea62518b028e47266c4b682cf05a60b4447088fb13b218ac3914ba786b21b4c356869d107e21043bf877710721ee434c8291033215dc2cd89c2974b1d6c4a74b578dca25b44cd8b010dce)) (q (ReplayFast.packedGroup 6 0x241c36a8a990e5a1cbc0b887cd0cca199c2da891308022a0a3e6c30503fe09041228243067a01c40a98789060220a415587cd06152a6631c89130d9217241c58bd107ca0eba4f9c317062a020a4abc2e9118909ae1a883530751011e02382df03fe1bdc4ab86c713e609ac45588a710da22c418c8a990e861bc44f084f506020d0254cc523068a15161318a9284d709ac18c8b81068a09941288a990a8e15146174a998d8e1d143a183ff0d6217a415081c10ca909ae0ff84c704d624e449f887f15861b1c2638a990a9615145ff8267181a0fb44f087430e7e19141e684e500da009c0148109052e075a5ffc6c715a61d143a1864d0d62020c07782a295871b1c028804b14722b4c15182a101d62b0a569c3290656020a54cc87f127e24e43638111021e02f407280f301de250c215844d0fe221843fe84790a1a156c20f841301062784194874284d721fc49f89390d8e07fc4a586010e02214c42a88410da216d42db85bd128e252449d85650382308c02b84a3186216ac0ee873d04d6106c2ad49f3898e1d443aa88a712961804380885310aa2104368887f127e24e436385b50b6e251c4a485650382308c39a85aa92af011c4ab875511fd255e4ab804708862a6445188ff0a8e152c0ff86f7188607fc37b88ff185a27cc03a805117fd27ce1ef83f913e6109457b825100ae0d04088815315a5310e2a58c4304c601445c0834702220c4c0a9830098870f7c1fc89f3084a094402b8a65007a310607880829533228c4ab804703fe23fc54c826304a230bc2a28877121207fc22186f715ee0d0456984f509ca244c3a2864f187f240c1e64ad38e8a0c0440b86f115a61952617c55b07fa148c0418c2d807a00ec0874a998dee0d141a3831306020554606890913e5255e02381ff0dee1d4447f82651532228c1a2834706260c0427a8155181a27cc1ff83c512ae1a1c4f88634981b014404f4747834222e23a2c7470d4a1d1254cc2650ea21bdc1fc841f114627ce1a2834706260c6c18e83010106054c54c4817878227ca3ecc69b0e7d011e22186f70a0a30e402387d9102e229c47f825390fe24fc1298c0c985306a40d88baa981b1b1c2e6887f127e3084194832b181a020c06980cd00a22bd400b4c2190fe24fc611894884a71b1c133825301060cac07782a70546073c51c80d30211205e37b84431872141440b89f18ea609941a3815302aa27c454cc03d007604224f8c75304ca173454c8345063a0c6418d808313e230bc028856517e6044404f83a107192a661ff83f90d11205e3a98a988fb3011c26387d90ea6205c54cc26511460c641a248178ea6131c16f88171086211442b8bdd0e021814496826506260d1240bc6f70ea6131c0ff88171122262c6148910902f0b7c0d086050e02214442b8861108a20e43fa88170da2308454c86930ae6112a54cca990b0530863a98265068a0c4c18c88fc953309bc36d8a15088e1a623ecc2df114e251c302870110a623fc42a8841012b1b44363887f127e16d42dd8949127619240e080570b56077460886b504a6020c19582a0808f1bdc2218c390a0a0b7c2638047114e252c300870110a6215442080951806251a04ac2df0c021c0442988551082214443087c310fe24fc0ff86f70da216d42de894912761b0c2b28057186223fc61181c1060a0c8c19581db03ba246c17e8083033209bc36d8a150562025405e811302ad011e37b844303fe30dc61c84c705be011c45e86010e02214c42b8855108a21043fa88a306321b1c60188b9164e21b42c6844b06b216740d88a3b0542070445d458d88561b4445a85bd1176308445640478dee110c0ff8c371872131c28282df008e06643ec858d06321b1c54c859d06b20f9428083cb07861bbc25b8749185a18043808857108a1fd41468452985b22646118655046608f40ec4c2784f20ba41634a9985be16d461d8bdd0e021804498827905d20a840e8833c8b1b0b7c2c687d9033216741ac82df051a245422986010ff22a6438049d190862104422885510ae1fcc37e868f089516762ce869f0b2d1f660d0819905be2b343808c3b13a226fc2da89d30b7a07044bb805703b5011e26382df008e1f6418c86c7159a1c04428885310c221543fe88410da216d44e98b8d0b6e16f4448898b12ee070402b82a7152a07740778c0184c6020a5c6c1c105420a9c35a80e501e616bc4d6838515a310ac23d4acd8c0a18044df47d985be24544e889110c02074e5668b8c808f131c16f8c270dee110c2828c3903a621d44808907121221dc48a858d0c021c04428885310ae218442a88450ffa202c42087f512261b0c2b28c31008e06a40d88017019a2b441ac86d10b7a241402b810901ca03a40768083121a02142158b4708f62f4c28a8385070e0eb43ec8401109a30042a141d3984e1bdc221850503fe30dc61c83190d8e1de4023869f0d6a15a415182a1007a03cc075801701a630b42ce81d301a604442e784a4985b009462247798dee110c61c85050ef20a8c150803d01d606346164c018f36300261cc3bd078e14023bcc779007a06c451c4779854e00fc51c80d300460422023c4c705be1bdc22181ff186e011c1dd83bf07820f942cd85970d461a6c34e8c410b1a0c6415180f301de14b22c6c5b5187d011e26382df0dee110c0ff8c370a020f2c1e383c30dde) (ReplayFast.packedGroup 6 0x277e2da89df03b9103626386d50dfa215c42287f51882214c42a88410da216d4132885d0fa21f0442888610ffa110c2dd8a3b120621dc48488a31222244c59d81dd15ea077c0df819903620a4400b80bd018e044408488c501d203b404184a5083e1d74272840c9677159448488771206099426386d50dfa2144430885f0886012c616869b0d9230bc1c6890d039616b431c872d0e5e144c1828b3b121d30b602580510aca110c48488771206131c36a86fd10ba1f443e0885110c2217c61681cb037e06ec041801701d230bc3518c450d420dfc6218597097a30dc2f780bb121a02f4623c42b160131161f283eb0b2d310e1e6837f0c1a165a61bc43d097a12dc05d8107091130be2ca859907d60dfa616c04b00a215944848877120609940ec85af0b5606640d4838d0c72192c148801701da1cb43978083018e14341828c2d118928ee1328c2f115621b445888bb11721b2c0e089dd0aca07642d78023147606a41c68bc3002d30be13286f7186e30ba620c697050a113261bc44304ca00ec028804b186e1b2c0e08c4113e60d14577875d187228e2620c3ff07f616c261bc04b00a200ec221826512ca263c51c89f3068a0cf4577875d0d9a14144da84a5135630c60a9810b0a2603945a34c2f93ba2bd40ef889512ca26f40cc81b10522005c05e8c2e97ff230448c826517fe27744e44bff913a25b44cd8051009628e44f98aef0d962722577c2a3054203bc5774b3f97fe0b7c2638843109621143e888570f822cfc37e87010daa18144b6889d1182270c2e5805704ca2bd40ef819903620a4400b80bd123230be075810897ff2ffc614c8b110da22ac4518c29117530b619e814d02fd30a613289dd03821b2c02a804f147227cc1504c25837a0a82600c4c70a1a12dc396853d0a0218e420083eb0d092ffe16f8148881b1a2434583eb0bc20f320a4c443029210343684779861a0c02206c6f70b6a10342828c3900ae09940ee803f17b6126c48689dd1355199e07580cd02111036251875d0832156c1fe84b704ca0d14344868b02fa0fac2f085310cce0f320a4c6d100ae05221e8c6d50a261cb429e85db07a210341b5414988561bdc22184c70ef229940848505017a054c0a4844d0ff2204442d86fd17ba1b4c36a8935170a24623bcc5b5098e110c37b82650ef2077c28284a3022202a451ec02d01c11de601e80e50b6a10ac132877913ba240c48c8bdb0daa128c37e890f147a21423bcc0e513921b5437e885110c21ff45a3842b0daa144c37e8857108a1fd422680bd0222128c4da4171808e0b7c2638171129622f44e686d50dfa2144429886110aa1ff442f884107b225ec3bc89c4971b126c61247799132264c36885b5122a1b2c0e08b8d00ae0c5418b8c0103b90f6636885b50b7624544e289bf0d9607045c685650ef105c602382df098e1804380885310aa21040b883d917a31b4454cc5bd12f10f661ec82df0c021c04429885510821b442da82df0c021c04429885510822144430885f0da216dc2de897712fe25c44568883120a25444b985650daa1b34549c1c10f3b308c3bcc5ab08f70c1431c872e87b30b7c300870110a6215442084750da2300c2da85bd12ee25c4441890512a215940e086cb071a16ba0b8c4c705be18043808857108a1fd442e87d10f5e214c42a884110162144430885f0ffa011c0ff84430dee05c42828c39186e11ec3bc842b0da211342258c030b6a02f4064828d06b22a4c3ce89191182015c1ec479d8daa144c396865d0a790f661a4813b03821b2c0ee8241040a0f643ce8513129e266c44e89c3152a098c611810902f2020a549c8b7111e26cc48780570aca165c61481088ef3131c37b844302e2011c23d8a9318720b7c02b85c9153226c44a18985111a243436a81c10d962a545be81dd03b626a413181b114761de4041817905492a6624d86c907161e6428084b9096e1212549c2df0c021c044298855108222d44518c0303822e4c45c447b88f622ec48989ab0bcf03cc24d8057021d11ee16f86010e02215c42287f510a221843fe842b089a26d405e88bb1392144c02b810901ca11e20b8c04708f605c44a4804708f605c426382df0c021c0402b887f127e24e42518857108a1fd42e485e7128610ac22680bd0221179e25186c907162dbc3cc83b117a20f342a3841b0ca23104246447b898e230423d88b51176125c45888ab0d9217241c58b6f0f322f441e685e70b5e0704451479987ca0f7c1d4447b85be1804380885310aa210436a885110c2217c3fe842b0da2300c2da88b9114622ec2b286cb038216ac2d78639070a1cbc23d830501ca0a9a0b8c4c705be18043808857108a1fd40238443094605c43cc842b089a02f4541c05702211e6626382df0c021c0425187990f9a21743e887c103fe1bdc4d8895b0daa015c088810f01522a0c40b80e1005e00b45fb84010a9e0f7c20d863315260c045518345048229242da85b70b3a26a2549c341068e05e45494a8380ae128c0878111015202f44ad84f509ca054c0a480d3079a005c48681b917be24a45af81990342076c2e789a882e3110c25187990cce05c23ccc6f707760f0c28480570f32034c08847cd807a00ec532466780ae2994079890282e3131c16f86010e02214c42a883110a2218442f804700ae299407984a30222180437b891910ea))) (q (q (ReplayFast.packedGroup 6 0xabc0f0814d129e1b1c56989e100c2303410f854f0a8e178439f414d829a252c2728939127e21fc519820912360b5436d8305189a18545be8946841309e437981f1155628d460b414d860a24fc49c8a3310fe131c3088209129e1b5462682cf05da05540a681530dfa246c428826f10c21f0c42f82af0e5e078431c821d034e06b461c4c4d8daa24fc49c8a3310fe131c62e891b04de0b545ee885110c21f0c42f82b1055e1cbc08981e10c72087c10d815100ca069c61cca39002e03ac05d86b30d5e17b2595c27905da1bcc0f882c493d3278432287408a0327a437c42098ea208245694095812a095c04a81c71656131c280803b007e21ec0ee8bdd0b6a30ea280c2f3067a1bdc2218b2b05e6313418c831513e601841a3875f0a02027c61c88a511820b5402a840c98731bdc2218c4d181a27ca280c3df0cf214041e58a1096570bcc129c30d0679025637b8443189a30e40e3887f012a094c48d86db05aa229c4a486cb03822cac1258259010603bc1528a39189f034c600c04b02112cae0e08b7d128e06bc5c8425390fe1bdc2218c4d038e229c555825904a52aae1768279155528760f68016812b251437b8443189a30e40e38047098e252c04a894f0daa2cac48d82d517ba2144429886110aa229c42f880b108229ec36885b5180228741828c2d186f24ec02b8c2f93ba2522616c87f0b76308e4a4894717071b2c6114a1d8b6a253c36a894508861bdc5c78a1d12860fac30e86cd01e614044a384b90b76123c49d838b12912cae43f86f7088631340e3804704f20bb44538a7b04a62aae59786a515de0c7c595425385da30e40308c15181a0f7c28084bd155502564a5887f0dee110c61c81c7098e2e0c48d8bdd10a6215442088a704a602544a34bd78c3a16725c1cc4d187209e417686f106462cbc16282c7189e098403081ed1706049c2808223002e0f7c0118c2e838f011c0e388e293e30ba45eb8c368cff0b8416a88c68413107c61641c7914619fc0e384c711fe241410488fd04de0b545ee885310ba215c42a87d1108a21043e087f518be2314063829108a6066461d857906b216d42de89f11221317e4828b7f05e62eba5bfc75d122a2a4e2de86d08413242443b844305ce082412b833d068e2a8c2a7854d00a23034088810f00be2dfa104c2e7121221dc4818a3303e21bcc5498209067a0d1c551854f18190826173824d04ba2a8c1044c5d946607c43798a93043d316e4b9844a95270bb4549467f808e19fc4714bd78de20c4c17482550ea62d5409182c3058e1aac13f8c190e8127c62ce861d122919fe47f81c70dee110c6268c390a0a131c451890510ee19fc47e82d517ba214c42a88410da216f42dd8915122227c420689188cff0bcc12b833d068e0c4c551875f00c201446068c150cfe19e40ef89e3035a2f5c0ab4c598c72198a62bc53d072a11da3cdc071030a1e0c426879a950b18740d7859c943b253c3b1872f0c721a0a0e3c04711fe2a140e388a2859301dc03a8332838f238c37b84430592128c3e6890304ae015c0888a650152287440b80e1001206b401381df03ae173c2e481c7046a08741f5862c943b015c12b82f302a2034c19e8017143a08ec58c448d87fa0fe42ad4487890e1aa42464c31898e2f74618893505c2315636a86fc97b7173c5ed450987760f0c2844c538946106c029809f00c2017c532811116ff02a40704a859146011c47188ff04ae2a12104c08302460b0c0f6820915572f640ab4a85808e23fc16486f708862a1428282f3067920a65bf80708f1320a43c44a8584ae2a1437b84430a0a0bcc43b86f70886313457b875f068d2a1637b84430a0a0bcc61c807300ee09740298061013e0f7c28084bd02ae03340698017143b069c57a8b190432172450e42c9950a228a161c2c90d620b0a542c05708862a145554b1b9636087a628c3850759313e25d84bd058d31361dd83c30a01312e49589350a2624a250fc41d143d2aae37b8c390a0a09942e881dd03be2bd401f8c4b16720cf447185d115d606b45558017019a04240bc80b1010601840ab4c4b85e6238a542ca8511c531163118686985f027c1f680610a112a16542805711452a1637b84430eba097c61785d1150a3114624c1ad03bd311620c85d10d160fac2218c45092e0e0c62483ac87070d441c14c498d120d4c02083910b4e0772622c26b07060eca621c2e7186f0c4c1a14c31923e28cc4634c2f87760f0c617813b0a1130be12f88d105e60d1a616c6450c221a1a5ffc0e902152cfe37983cc952701940a58ae9059525ce34984470b011e7607684888b2f01846064171835e15942cb4047808e05c44b988ff008e05c44b984c7129e0b7c36a86fd10a6215442086d1008e05c44b9879d0d9625223cec4c7008e05c44b9894f05be1b5437e8857108a1fd462088a70f3a24ec2e8885110c2217c41c8b3f0d32112c5498573128d2a4e36a86990abe229c43f893f12722a4c4a44b3f80ae10ac5c68942967703cc244479d85be1b5437e885310aa2104428886110be21fc49f89390da216d42dd8949128e1b2c0e085650f3925ce59f897317fd28ee215844c92e70b7c206c265098e1b5437e885310aa210442888610ffa110c37b86d1081a25c4456888312a224144ef8051009627cc51c8345067a2bbc3ae86cd0a0a25d44b984a51861) (ReplayFast.packedGroup 6 0x5c1e68123019a1426074843f01750fb60298a1e838f04740a6c0030ede1e5a0a4c3b90c7e1f9c4278824812b291c41f406985da0574023c2bb0431000622186f7008e071c03488e711d221cc47780010a0a02540a488a107da15341318251029a020c51c80ef081b012c08743ed808e071c03488e7000202540a486f706820c0413c8047038e01a447380950292053647388ef10e6098c0a68aee829323bc439826313e5025600088c305c21bdc221850511de21cc26380950eaa1d742a7854d11f61b5437e885310ae215442288410fea0534532814913e62bbc19e82790601053636588f482930144606811107da009c036409580021bdc1a28779068d00064508149098e04ec00088ef10e623a41318251012a020c06680d301de2a720a4c8a1029a131c09d800111de21cc19e82cf05d2054c4728bdd10a2214c43088550ffa217c42081490eaa1d742a688fb0222015c5c14149829a131c09d80010dee110c19e82e911ca2f7442988551082054c16788ef10e623a40a4875f0d8e2b0c28588f5186a04440e080f303ba172425241498ea623ec0a4840c829b2284263813b00020d141a0815311d221cc477809584c6094404180ef0212012c0e78a39053d0006477887311da21c41828319061a27cc47d88e5010a1b5413782d517ba214443087c310be2d14158872f18121774116816b096601c43c2884f0f2a1e9408e800103d101a60e3809500d2095c0a644bb8d9a03e4151426b897612dc3a1414d84d6053437b84430a12205c2828b2b0e4a2e5c618885310ae215442288410fea0d1437b84430a0a131c3ae8a64972f09ac0a682e706792cae135814d0dee110c28288c113bf1d541a2414d861a0c6418286f70886142440b8505098e30c4428885310ae218442a884510be21043fa88c10daa1cbc31c814d13be2996368889f117a031c2db844d0b1a22e24efc75d164e27aa135c6f70886142440b850513be0cf41a282e70eaa153c2a68c3110a62154420885110c2217c3fe83450eba1d5419e82cf08862cac5cb8bab0da216d45c1805704d629941d981df00622d025c1c6d10daa0f645be85bd153225dc4a88b8287b30f644bd4bab88862cac4b68a3300ae299408880f3168200bc5fb4b9780a23034087811100be03ac07049df88861bdc595850913be27ca595c00d007a001401d80e10211277e18683190dee110c28488170a0a0144629814b18622144429886110aa1ff442f884114661b5436889df0b7a0f62519c9cd12fe27a62de8c3a8297014418a83190eba107c4ee8347181a196410b868680d3229c0a584c7038e025446482e1018e2af4034887f0dee110c284804714f60964577827912361b6c4f042ff8c9a1a1a0a5c8a7098e071c04a88c905c2031c55e806910fe24e437b84430a12205c0a58aef04f209ec51c82ff035a012c0eb81bd052a07f408480270431052e0e386f708860254282806911920b8428488170296246c36d8a3313d12af636386cd129e250c36a8a2388561e9e55e86fc829709e443f893902961b1c37882a3054203ac0dc801700be30342a785470e85052e263894f0daa1bf44298855108227a4028807713ba19640a5406980d208c418280951192031c170887f126e24e443e86f70886142440b8505038e011c53d825915a6020c4a7832102f21b5448d8c3104de214442e88610fa21f0c42f87c1055e0ac43978b5f022e18f42ee8189129207a4365815183821e9c152883d14721db45114069914e054448d86db04de1bdc04a82ff060a232406382e110fe24dc43e84430a12071c02384c716562b4c4a78bdd10a2217443087d10f86217c3e082af05621cbc5af81e1031217741168117033207a403487a700322812595c09502a2246c36d88c905c2131c0288a3312962df45ee8a35928e214c0d7885503be21045934a33838e05560288c2e82a3025443f86f7088614240e38279063e0c8404188a710fe24e402889490d9607040eb82a5034e06b45d5414b883e2c9c04f8155042a077a04ac1c7012a052c12b81508413249460e415185e60cf417984c7060a0d1c3ae854f0a9a165c13786db05aa2f74428885310c221543e1884105620abc08981e1146601840a88209022200ec4f9805713262a4c4b84a338db6055c10f8219017a17bc0cc8a148b2f0c34492887b114a165c4f942099162053643689f2829702540e38047127224fc519814b029a2cac48d86db05aa229c4f08a7a829b052c04a893f127228cc43f81c7098e0c14453825915a62aac4a7891b0daa082457c8bdc8297025449f89391466071c453814d1656246c36d82d5029627a64f0894a8297071c04a88a7127e24e4519814d1656246c263814b17ba054c429885510821b44616893b09462a0a4f0c87f127e24e45be8c228297071c04a893f127228cc453814d1656246c36d84f5098e2f74428885310c2215442f88410296253c363875113d1052e49f89391466184443f8b2702aa18e42f586470e5a087c28680610296020c077817e82ab1a0c2a78684829b24fc49c8a3310fe131c182814d05da05540a9891b0db62f74428886110be08244a78ad3158630342a58110841321fc49f89390e5e18e44a486cb038215ac2d985ab169e12645cb414d860a24fc49c8a3310fe139427a84c70412246c13786db05aa2f7442888610f86)) (q (ReplayFast.packedGroup 6 0x2f74428885310ae218442a88450ffa20e442f880b10821fd43d588e10da21f0c05e80c9029623745be8785035e23620a5c8d1119e232c466865b0296235c3b383d111aa1b3407982a30212012c51c43d18856144c34c844b0ae6315c1e8476791a20c144f98b8f00a21d9c46a47c397ba214c42a884110ba1f443e08b5f03321e123d5c8d1119a1b1c18c8ac311b607040eb82a1035a28e23d2c6db11a2134c46b814b11ba2df446c81af11b607045c847858da216d446d81c103b1052e3d1875d068a0c5c4f9814b083e0f2c3c247a38632277a3cbc05113e51e263aa851f0aad1dee034805f05ce0cf4186830f06220c4c4518909118a020c48c82e109be031c02886d50dfa214c42e885710aa1f4442288410f821fd43b6c6d1188216d451582908ed71b241c585a88ec70e2c5ea462d8f1201c20d2c75d15f505463a98c4280d3017c000844305e601a4451833d116205440d245978d8e1bc43a4430b90520c2a0d2c2f3062a0c5c4f9806102ba058405580df0272002401683cb034907f63b58002834b07f410c418b8092075a0a8c2f303162a8a034c05f05e607fc0008347067a0c1403483fd07f222144a989090b2e054413786db05aa261c3ae85551326128c5be8971131616f40d787630da101a6179833d068e1bdc03481a513e60c5418b8061180e057406680d302720efc1e583c71422005c3b6875d0c5a2de410c819507d91db603083190dee1d7c33c8c0c834b1bdc03482f3067a0c141a381ff10ea240447e826f05aa0544487875d122a1b6c48182f316fa24440d781a5120a2dfc3b1c83f1086218442287c310ae0abc37d81e10bde086a0d2c4a317b5054616a86db04de134c5ee885110a6217442b886110aa1f4442287c310821f043fa82b1055e044c0d280bd02b501a6179833d061a2a8c4818061180e1e5c03480cd01a605422ecc555130d12c64218a450e5d0fb60288b18879307bc10d420f8fa21f220c4c8610f8505466068c15035e0d1c33c83e1002e0f24316405f80be23fc43f893f02a2062446482e109be031c55e88a70496096404180ef0f4a0a9a0c4c15100be23fc43f893f1272229c1258259010603bc6278a9b1472005c14f80cd039e04220a8c05f11fe21fc49f8937127221f40ff83050462083c46482e109be031c55e88a707da246c13786db17ba214442e88610fa229ec12c87c310be1f04569808305620abc5af894f01de045c0c4872f0c7a18ec0f481511291083e02f823111fe21fc49f893903fe000437b83ed12361b6c16a820f128a229c53d825b04b22df45698083128e1d840be8175035e155c2ac84a3084a0f841ee83e30b3a05740ac81d1040e03340698a39002e11162b48196841f0fb448d82d50db609bc02f8231060a21fc49f893710fa07fc00084d317ba2144429885d10ae218442a87d1108a09643e188410f821fd404182af02ea069405e8159041e056a1f6c05f046223fc43f893f06420964041405f80be229a105c6950afd062e030806902c20574016812701bd017e02f891b11fe062c46484df018e2f7442e87d10f822d7c0cc87631875062e02f891b05aa1b6c13788ff10fe24e4000820b0f461b4441f884310c221143e188570df617bc0c589490d9607041508a39035a019406981590ef608720c5c6db05aa210c42288570dfa137437d883f10c220e43e1826f127a24dc43e830505620abc25885d907720fb43f480c90186111441e86990eda062c00147a390fe24e43b181af035a069c4a380170b7603ac066893b0946042a3b1c5b50f4a07621f6c30505aa1b6c137887f127e24f449b81ff107e210c4258861108a1f443e1885f10ae1f0415786fb16be07842f785d90332062410e83b900c21fb456987cf129e1eac397822d03d1082e02f891b05aa1b6c47f894509a62f74429885d10ae21543e8884510821f043fa820b0ec602f41f6476781e604221f6c93f12722784368894b0b6a30b449d87ef00ae0fb40d68b4102111d8e26982d512722af45af84530da215e46108946841725142698bdd10ae21143fa885d0fa21f04429885510822144430885f0f860b5436d826f11fe21fc49f893710fa07fc00086f7060a0ac41578113034a02f40ad81590422085c0308ad3129e1d8c39786d10c7216d434187ef129616f449d41a589a62d7c5e984530da206242178579003a000c0d28767109a1e8a0aac9d10da1017e47f827900be055446482e109be031c55e820b05421e960e089488417252c43f893f06460c7c190894f01061b5402886fd16fa28d20aac8ff10fe24fc49c800105da2aac0308c07182a2f6202fc8ff04f221fc49f89390002082c46482e109be031c55e87a5128a055415082a315de06e4075841f002e017c60647a5957a09e443f893f1272055415082a315de06e407980eb00a2250c00b842b035a2f4c0ef87f9154a2c9a0aac87f127e0c7c19081550105082e176820b063e0c8404180610f2e05743118611159d1e564308a268f0b15742ac84990a61093e130824f0105082e3c2820a8a1707b4162420b85da142c3cb87a500ce019410587948f4b0bb458d815c8f2f0bb40308c07043e03340698a1c8f2b2ba416182c502562cfa3c2c2ed0c4618441e6812b165a0b0a285c2ed04460184285476f8de60b12285c2ed0446086c5d0806503d607b40f88ae90106) (ReplayFast.packedGroup 6 0x1cc251cc3f707ea1cb251ac63b0e592856370851714292566335866508062562519c6e1060e18f43974a2b943e16141b287d494532cd42cd49f185ea27c2513c3050679287e2f885610afd287621684c9089928561848730940f0dc42e0859292d725ac431482f905e19924fcc6e70c261c82259c00b096527c61a38341062e2a1a474c93f11d11fe600587f893c30e1431c85a893ab1fdc500858093a3178432a49a985420a940bc80a901f925b64848c3e92d72a442bf4969816a1ae24b2c6e1161d25862d485af047a195a4aec2f702c1256e119865492b318ec3ea478b8aca1e2c3f0866b0cd217bc31c85930b520d644aac3850731254e3b887dd070d210e005884292a305d40be84c492730bd4310871e923f144428b8a5a88e711cc2474903885e1132474c0150026002c40348d98c7627da41bc71d0dd21c7c3158617127e236400a8836919f2494467482b8bfe2eea2eec5dd00e220ac31f48cf91b2233a3d4c40314b507a62438489008210ec21e801506a9000e00187a903d1236638e871f0dce1ba4315800a91ab00540098816919f1c7438f86e70dd218ac421c015002629a23fcc01500261fe2259c0151085071e25981c683c7078c503478d87e61e341a548cd8b3216541f3837e919705cc05880fe918f1a74357846c91871a7c58248ab819e03ac42a81090ef6226e028808291330c34173889184ae0cf23b7c1ed0ede0052447c6f50989223624384890d920e22445c27906462b22443c28104fe0f1a442c053083a027a441c6bf13a909ce1388273140922061f583e708e121ce37a8845058d21c613c832310df1bc4162486d8092027a430c6f115150936173824d04ba214a42fc5630f292156140843901d204b405d48539546020c09182c2909f09fc165484d8d461adc23845ad8b5a1a9c2d8484582660f1a421c013100920f635186b704fe20ee1a88470907324fc0f8800b127e07b40f888378026201a41ac31b145105463a981508fdb0bb43f648298db6285200bc899002d20864478820903f226c40f481790da205a408c8771021201e43f8806900b222c4ac4801911a20123fec89510011fe643787fc8feb22443fc47f3913a1fd23e7c8830fe51e161fd8784879b22241e6466d910e1f3a1a9c04106a50e4611f866c871f0fec1c8438d87f60e321c4c3fb071d0d2e1f9834a870f0fcc1c3434b86960e221c3c34b070d0f3644083cc802b00541e6400b80160f32009c0130799005e4b480169043257400b481f92d6005a40bc8ab002d20464818016900f24e400b480592b6005a400c965002d1ff646680168ff3258400b47f592da005a3f9c951002d1f3e4aa8016878f0f1c00b435386a6005a1aac355002d0ef61de801686a30d4400b435786ae005a3e5c7cf0f951ed63e787b48f431f3c3d047938f9e1e4a1dcc807077101c640380708007201c0014791907a1e423c7c83d0f1d1f7641e87dc8fab213c59841fd909e07f23e8c84f0fa91e0e42687828f5f1f443d7469990aa1a623e2c8550f891fae40888008fc720443f14787906e1e1a3f0c83710691e2e41b87e08bbf21842ef44b590c212d234cc83b0d31177e40f85de8f0f20842ef44b5900a12d21dcc7eb077101c63c580708f071e0c03847718f0e01c2001c771000519b639a85e10cda195a0a8c15113e11fbe0058b988fdb09e4597414987ee05223f4c35714e11f9e5568a888f930d5c4fc415184be05423e1c30d184d1f062e88c1082e3170c0b847ab89422d6a3c2c353169d1dee13c8b068c83173457540e7806e039a1b5c34906d518fe1fb863e86db0fdc320436986920db2022c34906d100d601a8044871300e41c4438780720e1a3b6c5c718251d9e1ff8c1a8b2f0c8c2cb467f8d7a2dda1bfc35106fd016601d8058884b0fe4212442387f2108a213c3f9084d10861fc842081fb00f407e40ff807a03fa07dc03d01f519561ff86548a5f0ff4297444186aa11021c0c3510701195e1ff86568a630ff4298452d87fa14b21c8c35307210e361a9838c8cb30ffc32c438f86a60e3a2ecc239183116361fe8b48829700f451f406987fa0fe42ec405f80be0004034877b029515e620d808287b30c6414cc7530689052e33f814b09be031c3b387ab0da216d414c88a517ba217442b87d1108a1f043fa8b5f089a114c0cc857906b222e42c68bd711790a6633f876705320c641a287530f850a6633f87ab0da216d43b387850daa1bf4428885d10ae21843e888450ffa217c3e087f51882114c148835903320a645eb8c410522066436885b50eda076402b81c115320f6214cc857108a1fd422986d110ba1f443e08c41052215e44c58199089a10ac21485b50eda0764028804b037a0a6404189a912c228e425d429993e60a5c14c83fd07f6123c4c247c38f561b442da87670f862f7442e88570fa221143e087f516be1db40cc805703b2070454c899312d22b0a3e1c5b5123e24944988ac30b6e077c0d7892c8f57210c420884510aa215c3f987a5979e1bf23c2c67f126a2f74429885d10ae21543e8884510821f043fa8b5f08a6066461d857906b216d44e1876d0b3a015c30e8a328ecf228c47e8bdd10a6217442b88550fa2211442087c10fea2d7c2298199187615e41ac85b512221db42ce80570c3a24141e8c5bd1229052e33f88c7113e231413786db0f4a)))) (q (q (q (ReplayFast.packedGroup 6 0x29da0a2c0f30d9a1254525411f80ae174a053c91b11fa229405385bb0b6e2484497893100ae2d5a053c8fd114a1b4441f884b108221245c38a4714621df44fd880f014e047c07986cd15360a8c13e8a690096319a08fc91b02aa24ac47e88a50da220fc5c38a47109628c43be884113f6212440780a7108e1f84548892510f6047c0a2824104ca095c128893111ca020c2ff866b080e068407789210afe015c34a8109029b02f414841459252246c0aa892b114a1b44424880f10822a4441f8b870fee24cc19e834505ea1d3c3ac88e5189624c40d0853d0bfe101c2bf858508022484349892f06b2015c23b85c918a1047e494891b02aa24ac45286d1107e2e1c523884b14621df442089fb1092203c0538a910f5e1fdc499826317020cf43a7875905ea24d4625893111ca14f42ff81a1080215fc606868d00b62de432f8204814f246c0aa892b11fa2294492887b10f2247418289f30632098c028893518ce24a46258b0f0a7e2d0c29e868f0dbe06042008479181a039402d8109017a0a440a2819d0346029c0a6811e98cf03cc084810f017a126c24a89210e46249a3fbc1551256246c17084db0fee319c1328c9e98cf055449587f709b60b846338c9f9262323e2fd8c3c98cf246c0aa892b0fee136c17086d11082283c37e86d5126a0f6447e4a0d94861b423fbc91b0b7616dc490892f12622294132805713ba23f20aac91b11fa22943fb893305c2055464e8a0d0b7616dc490892f1262015c4ee4a0d82aa32743d189350daa249443d8b7d0da224c441f88410eba291c507834518ce28320aac4a3093e248449385bb06be137c0aa47f79236229447e813b0ae2249443d875b13e2239464784a30fee16ec4904c8f8eb6249443d8c9d0f460d144f98317193d1fde0d082dd114a1264251849f12522484493835f018e32243fd87f7146228046478290993f0144088810f052e02a407981d7005a038435e84ef0aba155c20d84150a620e045b44c9d924a21ec131825113e6020c0778c971536042c02581cf14d202b414f4abb85ea095c55d4c9b898e1c7a467c4cd0a2214f20e2c6cb03891f4e16782dd119e2392022cc050fa6011264cc5ff11c9325e077810e93eb1af44fa4c9583820a9c15081d701d609ec0258a689927070436582a09923015c1d84c8f8d2a1602646c19d1409322e2df8c869913031c5d24c878aca321635d85929907190c2b5876a9903190c2b585aa81170224045866a919f1af44674c7f86320d0260fc5bf183d2cde35f8b36810f022c043854098fb096c3414c7b86b211a2417c82f0e5d31e606a846a98ef2e1c5684c7581aa042a639c6fd0df60f6c2658bc098e305ec07f4c6f898e11b2636c35908e117ce2f986d70df531ae31e863b14b52f8621584d317c1294652886fc8043008401681da98d31cd411f832e8147028c0734a4f8df2293c29e4c67898e1bf2632c68d0a0314043684c6381ca043a630c7210d5a165262fc5690b321654312837e98bb101c2a040fb891612140bd80a901f52fb61f28382890f121c2458bed0d6e05f425d4a4d949a14fa611cc230b25314e08880a901fd3136526844a987f1b7461f4c45885611da621c1dd038224ba620c43508d130fe36f8a5a98730d741cc4c358ad61ae2618c4e708d930be36f872c985b0dd45ae47a988161ea22c1c6930b05309e345868104661d9a611c03106fd308637484e70e39038e289853c81bb037400380e2983b098c1a34c1b8856113423b89fb0ffd306631586171085233e60c88cf0c2e304260cc71b0e3e1b9c608c92509ce304260bc5650b5d304e35b846c982313e44214adf8b9a2b7a604c4a108dd2fde47e86db122d065611a81948a1709fc2854bdb8502049c1634195832a07e25b2c26716c92bce13c8af297b317c44fb4bd788d22f562368bab805e0e025ccc0b301fd15e62ab855d0a4615e25b6c4e10a36155a0e2c9f305420a8c0e28b6c972f10c421989f6882f09ec13e835084c3098420b8c44971f1afc1b9859917071a7c359846e96ff280442c86fa96f3144c39649e1970e291c23b89e10e592d3e2c9859500620dfc1e08413169d2dde2be869308952026404853c96b723c417988d68233046425a4b4f8d161a0412a8658969327ec05e8a6e944309745104b41885e113a0b7c16502de14fa59fc2750ac61a6213bc277085e1a620b1c16305612cd62b0857c96672f042b18a049663097c02f48238b8a182e365856d038616aa1dcc60b0772208a597c2410cc92cb631d872e96570fc41fa853c964f0d341a4844a96370fc41fb8662960f02f450d4b0588761ae257dc6c91665283618289f30e6214345064aeb8ad2166a574c065006528ae50f8a2b0bfa1f52567c82506d9207e4cb80150016004c40f44b3930612ca46ac6e90dce22c400588d495930d642cd4ac38d76186438c4abd8dce1ba44744aad91d2187c4a54837906e239a46ac8b10dce1ba446a4aab8306150a4acc66b12b2102c5df4aa58e9e1d6c4dd4a6794ce253a54ec74d0e9626da42fc35506ae1ae23b4cbe50ed21dcc3e9827510be0daa545c9990e9e24f2544c40309a214f2538c75b0eb226da532c34d0692113a522ca45129e1d2c4a54a458e9e1d644e64a3f8c4e1aec39044b5885a132428884b48f071e0c5df87d303fa10bc226844f07aa0daa0b3c16702d2) (ReplayFast.packedGroup 6 0x44858cf509f61d4c48c86d50eba243c67784c700ee095432386fd10a2062452388a3067a0c141878b0f11fa24341378495056231d4088811301da012c0ab881100d6069c1e446478c8e01dc43b890905aa0b7c47e88e30de62a8c0fa82c50c221ad42f64cef9a0633bc48b800119f7242c06a88a299df1d6427584ff19de33ec38d4d0388ce242c0008d01922e33fe3ac8cfd84ca0d1a67dc6e712d9213e379884e82a3054448c4cf98c1a165267bc759068d33d627d84e912d933ce000890a99df0fac6774cf180ba0582677c4eb19bf183c4b6479d887a1e72301c60309ae1c02661c4df144531ae314859a98c31bcc2f282cc98bf014408448ab801a22aa5bdc6bb16f521ce006887294a710d45294c578de21bb437788428c6f0fec1ff85ac806f134c36a86fd10a2291c5bc8b870856144c23b88570f76112c42d880f18ae2c3c1178b4702da0fdc01b853f0a7a023c4a9462f8c5e0f0431b476986921da23c1ca650f05177e1f885de969f1d745a74c5187ee31aa3d4c3f10f5115e62468578923f0fd448f4be98362337a5a1c6f316852e5e0068c50808b0d240224b7b8012317a1a6c34d172d214e17488528edf09fc3b747ef96f61fba525c5c314950b6e16d8be894531aec63046e38d7628a208cc6e3023120f6140883c90e71bd44394a7f84b229fa027c5cf009d32d62e78cb494a71af4529464d8ea619325dec6cd17792f162b28bc495bf1aec56f44b58dbe12d2503c565140d28861798a208f1b00e43c64a698d9a29a2645c6cd1985320e2e28c82954b186464549f98d7627e2533caa514cd24e63ac8938908724944214855819e21523c2c0410f090e3e020838e871301041c44ced83d60b12675c4b70a6133a634d86a71199339e0f882ca99cb185c38d466180ea014407f810e86c70d8c0d185808bbf19842ef4ce387ba1092650c30f0596063c0fc487382660a040088007079621cc65082ca99c30cf41a282eb0ebd337e2e78377009e32c42ce4cdd83821b2c60b4cdb84c6197a0c5c263031533461af844e993f0c3413c82a094ff06b40c540fd8d9a03f2128c5c90d9607041c58a7f0b5e098c1288cd094ff07042e48c9f14fd2dee2e78b7a993f1ad435381c10b92327a66cc3370e31335e2e7859296c3173c5b04cd5868230744f94c178b86305a669c6130e35286e2af869314361662668c6b50975296665b8a58871b01041c644bb93e612ec0414ccf813201640ed4ccd84f206f418f82a099970bdc27f871e97d70bd45f54cc984c601240ef4cc78ada06ec2d54cc5870211c2661c43d01ee123a204c4090a8133062668c72997f0a940bc82a098ef039463b4cad878232b265ec6ff10ae1eec5358b7699770b7c0d082908b7316e41af87bb14d605541468bba997311bc23683e5070132de01e803f054932ae0ec802303b92e8e13d8ba2809f013c1bb83ac995332a43d340fd816203f264fcc9f0542077402a89f297bf09e418682e905460a840de81b91956095c131808310a605cc5ef81f8996b013c659c1b103bd32c61f08426995f134c144828d0e022afc5e94cad8796140a1c1c3e7070532ae174833c99531a5c6524bc796be0b545e34ca784f609f44034ca5978e0a42651c6970521328611b81f8993f00ec01f81dc993b28c45af4c95861a0cfa326c31b0c9a1d02628c27d13e631440414c67859e2d32628c0f50545313602b81de8cbf01540ef45df8f52197c2ef40fd82e603f21d2c5ab074a16ca625c0d5188712842354a538922294a60cc27b03860a92105c20b05212f9e0128382978f1efc4f78a1310ae1e925e1c4df14752d5e13d83528133076404c81da96870f2c2f582cb016204d2599c60110512c1606388b294a3136c5284adb85c2253254fc6d517cd29a613e8bc2949715940d881a906a616ba3fcc8d10ff124a6626853c853f2a7c14f45b18d9217241c585b090f708dc11d819690f31bbc3628b048fef0fbc5e347d3802a004c00583cd0506217a1e4c611079117d65e786f8899b1b5c2fa86fa82ab113c0a1c6930af9029e452891b014e0b74472825711fa050c02b8c430b9224ba0a1c91b02aa24ac47e80a70fee24cc49085bb0da2210442489fb101e050c5dc89268287248416e88e5059e24ac43d87d30e9e1d64498840710f2131c0a18929099a31742868c4b01e6223243cc92b10f214f42868c4b0d9a10d459d49298d7a2494357843718321c8243cc92b092a128462589210f2f101c29e44cd925612542508c4b18ba2482053c91b114a1fdc49981551256029c26a89270d7a136426684c711fa24a4368884b108228c45488a4b0f2e0a4413686950afe16042f7835910f2239417a8721125e1abc35281c108e211a448ec103054921e61ac85ef0fee24cc35e891b10f2247449185ff0bee24c45e0875904e61c641b186af124212842344797923606640d088e504ae24bc492887b03821b2c64a879703ad292e0aa892b09aa249c26c84cd098e1fdc499891b10f2247449180bd017e03141468a4b12621d6453485618ac22cca494c5bb124224a44974a698d7a1b444208a910afe16042f783590e321abc2384a4b8d7a21e448e89230b6e1b444208a91143e2f0450285630afe16042f785ff06b2239423882f515b50a9e131825113e6020c07782a6925307042e48057094232740ee477d81d6)) (q (ReplayFast.packedGroup 6 0x2b4a4c1c069164525c60348af692c301a4577424f80d2093a49fc06916a91f2603487c8924b01a4551483580d220d2041c069010524260ab8161097a04e2477c94d05be239a468c37b08d522c656d88c89137292c5c84889804a0e02246c5c309191e1e1788a568e9311a4017846c8c6f01a42a2833901f20a7a2cbc46908da2b645d545018be2296a246c56514961fbc66744738aca27e44b043ff813602740ee43fd88da00bc20b43d38a7e0f4c2a043fb81ca0f1613c82a480d3264c03486d10b7a263c4b883c512110fe6177872080d301a449f43c58b920f121ddc63b0f0d020637082b080d30eec034899b0632242203fc40b155501a61dd808100fe1c94034898507f20ccc4c781c108e603cc45843f9961a0eea034c3fb1212263c36583c50a0217244c5897100d2265c1fe83f9162e23443ad884113f63224458848d13050fee1dd8305107e291c4c38965161a24921ddc3bb12121b2c4c743bb9212263c1fd83ff03820a8435a85b280d31d2431b8841141e20fc0c483bb1306264c49f80690db60b5445886fd16fa1bec06a84c7131617bc30088ef04ae06bc17988910436056c18281e102260aca034c06913360ffc1fe85968c6f21045078637130e01a44cd83fd07fe234416d8597924a165c484474980d2266c4c986d1131e16dc3618501131518de1dd898300d2266c49f87551162123624f848c8a030fec1ff8d10877701a44cd8993127e18dc4c585fb0b6e1b444208a0f131e1b0c1dd86db0a021be44c384c70eaa2eba31bc749130e134c034899b07fa0ffc48485970d8e249431b8c3b17b91d26034899b127e1d540008bae80d3264c37b865b07f20ff439287490ebe22c403489830002155425189710b7a1b444208a0f111101a64c9865b0e4a1bdc3a4875f116233dc29983f907fa127c44d8c0500d223444b884c705c216f4686cc3b18a9222636a8993127e22246878d0d0df5343e49f88891a1d34363008d0c9a2315942e185a8980b0fec1fc85cf180933de458898b13261b5449f888919ee260c5be8d0f85be34364778d0b84ae017a67bc9930cb61c9437b87490ebe262c36a83f907fa127c44d88d118af0b845be4c2b8bf616dc2804baf87f20ff42ac47498daa264c49f898f0e92262c5be82cf05be2ebc47747498b8633da31bc3fb07fe16d4615898e878b070431b43c386b216121ddc3c507860eec42183fd07fe315c18987489a13180437d4ca199420b1a239c3fb07fa0ffc23940fd854203f414f4d0781d60a920fcc1f9058934160d68027044533c65138b0e9327264c678898e980b0dcc1d44993932630144c74cfb902a15fa67bc63719e3070448444738d9211ca602c5c70c6d177e33285df0cc52c5e3ad84f70ab12c361868908909f06a40d3863087930ba460e8aa30681088665f8ccd010508561e482ed03da08540d38b0d0442048c60243c985da08540f6800f00120f2400a8b17109d32f60008940994b1b2c0e182a0982b0d7c4824c0587d605725fbc2330cad1e0660287808edf126c4654215801e00241e482ed00ce08543b74b1782462c360078c1504b22c3252bc6eb13c71af452b489b89e215523f6ca4706631b54587421583da003c00483c905da09fc0338061002a2a8c591856f109e1bcc0ba87ed066221ec11f82150bd921be3158617002920662fd85848f8b0dbc27d84688cef1c6c1f5871c8ce7139c27c896c8c470be431386e90e410f26176812b0dea221c58b42c98dd627e4390862512d90af6189886e857710a422641518d120f84341401f803e097c19e8151003e097c1e4887712122a8c030815d13c604ac311861112d905461e482bb02b6044c00f816100c223f449c891705aa09bc5fb825f0cb621dc484890111360d1c19e89190eba0c140ba890f0562020c0c487c5044a214443186fb02a21cbc1ed84cb0bae052215dc3c9003e24e448b825f10ee017c67d401f90ee242400f889b1231007e392801f079220640b0809300c6056c6788269068e0cf4164812b024e0aec15e896d102215bc57a86770ce617b2280c4d30a01206600f826910ee242467b891711360d1c48c875d121e1b5405e88e305be228c65e80d301aa01444888a8d121618140d085b509a620646524cf7803e09a467b4d038b760d7c0aa4cf580d604940ae4cef89a6114a00fc8771212007c47e8aa318e9007e48488771136246400f80bd11c61b8413283470eb21d7448b890f05b232f44888ac510ba28c465dc26f197532f605e85cd1146033406980d51022242c0d48af509a600dc3d381d900ae0404083890d085206ec1c48ce90915007e47183c910ee24240b0815b003e0fbc1f18cef122e226c67a88fd197a0b6448c887712122d54041833d047e1a142da85cd1222340661d8ac499eb2a8c0918b55067933be3ac8cca803f0f240b0806b19de242443b808316aa0f240b0801f00520cf411d81d699df0f240ad8cbd82ea31d6132833c91371d4c44d422f8e6208bc39641f5861e07d4162489b868e0d041348af68c8f18141af8cbc82a321dc4848bdd18aa054447e43c999fa340443b89090002242c67a83c90c8e0b5416f88fd11c6097c30881f1043e0184429464787923404000890b0ea6246436a875d121e33bc26386fd10a2291c43b89091146099419e8305161e243424a8c75022205e444d43c99a02) (ReplayFast.packedGroup 6 0xae015837e9b3b18743454ae18c722b822c1c5830df113fe27f8d9c9b4b32fc4c981d69b47083c3fd4da18c5623a26cfc6390d09367631287209b37189c5144d99878a229a585c6eb1615356e5618d5b1549365e30b81f1043536561b284529b27159c2ca4d9189fe363e31587209b1b1b7c288873087b70f541ed4c638d5e1bd43798c629b17035c3f44d158ace3452618c6bd086e30c25eacbd51881160e42b8a6b0f76160c2254b4181862d026c3c1b11b0d36260d681a710210f161e288fe9b0f06a44084d85819e361a6bec5130f2d04d61628135059510162b6827f1ae905263d4863f029220b420287749ae7139c5b2490386ee16723c0c0c3120500d63c08034826b05d409a4a0b8502282a673c281024e339c0094d2380ea01aa3f3c7e700620eba243c04d090d343e2738d0e98c72d942384b1d80560e02574c0d31a450f6e1ed858494ef02346b943c5878a253a52bc6bb14ad121e1bb81b315d10f161e2894487f729dc06b8352878b0f1443f89490d96070424389430a260fec41f86d11ac6015c6be88c918c625046c480eb163935f6365887f1b0a35f458ec0ef15ae34ec58e4c638fda1fc45c38c63168d362602b8ab7021a29dc6c3c0d7100d36166be8ab7021a034c4034d619ac21b4256bc1c10d96170c5258ad69b070144088448783821b2c079848714d22adc20683529b0301440874d7f80ae0dcc2e783ae9af717446bd4d7d81d603340864d7b883a0ec2243c0f3090d35e60758a6c93e7139c4f94d7782da11e2261c4c3088135d637586bd0d7135ce04885409ae31adc5ab8bbc9adf30ec37e4d6d834e075c1258259010535ae06687fc9ad306f40eb4d678dc21cba6b2c0d3019a20826b0c80f10910f161e2894890770d5441d40f784fa03da667caa3199e0a7a69ecc010ff90aee05e82bb091d219650688649a571bac69e4aeb807634aa52bc62715d52426484817502ad1c8e2898b46878b1b2c0e0894f128a0f14464872312860fec3f8883f0da2358c25089410fdb13540638a3a87f7250c28981c10d962e1c5238d610d1e1b8423c83fb12351c8e0e086cb01e6125424d82a5128224ec3f784d5018e251c39186998b762a9a1e2c945129e07043658d6512860f1448d826f0dc23584431886710ca1fac52186d10b6a358c25089410856311434c83850abe16ba1e2c945129e35944a1851303821b2c13c83c5196e0a8465f822101ca03ac08283051a761d944a587ed094217244a08099168e292c5c38947107e300a3f6c943128a358c52b86d105e21fb26b2c1c101e629a460c8c4f100d358e49d838d0b76305c4a34a579286251449d84a50b7a295c36887ed929a1fb441f4d618a2607043658b0f0e5a0c1431c82a10d6a1e12204c183081131162898c4492a70fcc4a94d5b87ca356a6afc6bd09ce13e422a8c350d720f34005801500260d5a6aec52f091d30663658c1898b70d7c54889fb18b61c8a6adcaa50c320dfc0188bc49ab31bac38d4d5783821b2c2e385af0d6a0a9465f81051a75294611781490e59163636a8a5081ef10f407b80bb0b1a322a61ac6e7186934c62b68d309a97008c01883ac95df00445774af181e612540a2838900ae29dc08680d716ae2bc43fe4cd59a961d0a3f7c6a30d6a07043f78cd49aab13e46a04d1981e612540a2840d16ad29e616786bb14f21c6c38e861311c6346416e88c49a83002c00a8d4096bb1afc5ae4d5380a2261a4c7c75b131d35460e08d29182e2d5c1524d4f83820a7a5aec37d16b935360e082a69a9714ac0414d4984d21a2a6a3c1c1054e07726a2c0bd0211350e0798af298fb171c63e4ae981a62ba2571c6bb035e2b8a58ac4951629350600988169a7f042c08880f100a2020a69ec2ef0e3534ee4c989dc9a73194c3c24d3789fa31e269ac6811a6702743414d31838616ba697ccb7130a2582573c1b915cd01760d8805d006534b602981109a57014c0414d298096070401081088fdf170c3f74d27805a075a692c6e70dd22d92691c0cd100d1e162d987850b5534862e386490b59347e05e846a9a3b253416a891a9a371d3c63f4d1989d613fc4b64d1785ee265a4f8c9f1007e327a68ac6130b35344e35a81c10b5e32ac5ab439f88da0e7c2384d118b8615945ba8cd50d71343e27c8baa99ef33dc4df85bb12f50aa61918279055133de2de85b712ed33560e08b57182d333e0de8082980b2d942cc47c5886a124c3e24b5784fa2d5a5efc4ed175f127458148018016004c00a880087fb13bc21a84910d720ff46204bab8026002c00a8820972f004c00a87fc96cb0df41bc8b55879a2c8e009801506a12c5e3a9864915652c36009801500161ff257fc74f15fd2bde2b486b895df070c52c4ad386ea11aa556c94b0c1e2ab2555c61f08221a02551c03d007e0a7a469c99d09ee234a543c0b70989286632485aa93e713e447447778b161c62382c1af0aca28621e4c1cd0eee1c1446389a480d301a41e4422180d2088210ac0690429094603482508a8b01a42a2486f80d221ba153c069054d1f4e03487d293e301a45ef499b80d22e5a25dc0690975265e0348cd4890f01a424341c580d207124c9c06916c9263e03489f0801701a4005401380d2004a455c0691155262e0348a8683d301a40f4424d80d20932429c06910a500560348014930f01a44f9498580d2))) (q (q (ReplayFast.packedGroup 6 0x253a1e6c3cd002a002c009835106aa11a24fec49d09de1d5c20c855c93ab1af4618846d10bf1aa442f496b8d6e10a45fa82a488ff11fc1c6495f8c2e3682240c481071921fe0cc81a114f6077a438c9d5174920be50182908f4b180417187008ec327ec50787a48e6f107434443fd8a2611f2197c6c71b950c3e34e86a3061e33b20b5c309056205ac398431f9aa211c2183cbf90da10c0e1758d588553139c6aa4191860a2c220c7c31f060e066419781a9031a069c0c7819303221cdc3b088a7128e239c00882cf017a21fc06a830305f61bac154894f105e0a4447f86910d2a0ff44a485b50b8e1b2c652878512960c1431c85ff12d61cba417c9e5108225242e48dbb12750aa637582a911fd1d8619781910326063c0d3818d00220c7c3b083068e6f0cbc0c88193031e069c0c68011063e0c1c39b85330ec3229c47f80d5078a0bec37882a985521b1c1918b888e6f0cbc0d48193034e0c7c18382cf017a066443f89450ec220745358a91146220cc420829111fe09bc453891b01aa0c0c27786eb07fa20bc39b8718905f069c47381a9128e1d5c6dd894b127616dc2ff805715ea09044a486650c72182a3b0c945128e239c43f88a701aa0c0c17d84ef0dd623fc1fe87610e321d5c533894b0b6e17fc2bf89490d1a182c60c8ca50c720c14417810104822bd23b0c87f0e6f25243058c19194a34c42f080ef13fa2fdc1c6432f805a1cda18fc02d0e6e1af418381a71bde0c0a183c31f0d7a253435f894708ce118c34e86a3005a02f40cc88a711fe033c06a8807034e063c4738605065e0f1418387611052155c4af891a865f1814438882912350c7e18f894f065e252c01688a7019e201c0c988ff16b2252218fcb43128e0cbc4a5802d03321c9445380cf078a201c24f81a711ce23fc6f58307817a21fc4a686051052246c4a485c7063e3292116c307055e08b43974a198d8628625a1c02d16850cbe016832f034e1cda197c02d065e2d0e0d48737900e033c453432f91ce37bc0168199036a00440c6818f0326064406d89470bfe196c05e88ff1292324c3658c19197e03cc3c2823f1686246c634832f10521cdc5f8894d08b61c725a1c8711686195a6f7c0d5114d37b6375871c9bd7252c3ab84ef0e3e1c743748aac95432a845d24bf783820f1402b80f301d634ec0ee8bf7004137a6354869b09de11a261fc72d0e66089c61f4de781b203444034de589b635ba6f1c1b91ad936762e68d9c96b31b1c2e38b589bbf251c4a688e7123618144f64bf38b8e2fca41dc605171500ee01d804b107534e60df8d389a47056c0b08ddf0052348a6f0c94d11ce0b6448d4ddf887210dc09c4ddd84ca0f626edc61b0d1536fe0e08c930d6a16ba6c9c6151b2536d65b28db49a4307046904c8d8352076259fc1a31919112626884c9089236fa1b5cb3f06d537660dd8196944b28940414dd786ce27da5d6c41d175937561ac85b50759374e478897513662eee0d08bba9b2b13446ca4dd184de23f26e7cbab0c1e26da6e6c0550759372e19182a09b9313cc3158ad49b8f2b643128c869b8b345442f4dc38bd608e432a485f879a004c42f48df91be13d44dc4a5d89822972267c6d9099d370651c86d5132936fe2b0858084eb09d40f28b4480570fa40154c23984616526dec2150ff92b8636a885d10d22d34570872e9b3f367c3964dbb8b761b426dcc5bb192625e25aac74908d20dbc5aa465f91ea085432f87fc9aeb1b544ff4405880a35d26dbc6e71a1d35d66ba860985020d4a0a5c48f029613122fcc4cb0c1217e45f24db58c36164a6c5cd8b08d936ce06c81609b1711a43a480d106a133e62b38cf8971f0dcc2e78ab91b162e3a1fcc6eb07f1302e2e8899315e92b4e06b8ad2863f0c8418f899301060144605810e9b6300c41a84da5948e08ba66fc61f19bd354606880d9102d21be43787209973015c0258cb892bf04d426082ca869f26bc07988be86930d241a7895f0b6e1602261c1270ff902e605c84c290bf002c00a885e82870d942fe814295c7170c5714b9583821b2c35686b1172a1e126a3c6cb1a8d0ff636683fc9a231afc6884d2f8d963542110c27904412bbe3638d2e94af1b2c57747638b921d8a0d5c1ab14ad350e3668d4295ff1b9457f46238d76188a1e4c6e50791365e1ef83e10e3d05261fb81489b2332dc6d2458d85c216321fec6bd07f9165e35e85968ac30d3c2b04d118d9634426a8c5c31aa1088665b822085931aec1644b7f85da2dfa6b6c00f1ad935363658d4c95df09ec5774d138d56344a02ec04900b91d8e24d876295e31b3457840f584fa03d268ac2f91b21254e1778d96807300e44a94b3d84f22cf2616c4a11859197e176865e8fdf1aac3f747058b7e1c1257fc6bd15fd329613d8ca48c4713ac3114d0f89de343a3dcc6bb1a290f261e487b885531b1c1544d318d9634c258ec3e916392ff62da89d317fa33da571c56515c536be02881d689ff1aec27f40f9807a03e40414dad81ca2b426d5c6cd172936a63108d2a9b4f13cc315871e99cf0d241a7857c96ff049c0ad84e509ea197e67386f3002503d607a8121017511462e889930cbe020a0a1c14308a11f263ab87c88043015c0e085c903ba1b2c3c2860b0d6a0d5c15080210462128c085811101de2baa56fc5fb16fe20623e4c6190f922b7a267c4cf0df9) (ReplayFast.packedGroup 6 0x10245878b79045e0c2c0c0816d0a82143c1e983fd14a20e545a5407181ea252432d898d112609bc16982db0dc2285411689c716f21dd4038875917d620b43d988f50c7e09240d085d703ce080214ac94904ca03d412983d9125e272437082950b6a17441c486d1107e21045238a0f0cce0cf416782f705e6271c56288f48ccf0c1458787311356143436680f319162adc37942959292099444a866715ea077414a8987052e317c6278d6a852b2524132866703ba2a540ef83d9139203d42b88895067a0b3c17b82f3138e23d45468ac5189e00a442b80ef052a290c04186d1110a36e2333c94904ca0f644e480f5112a015c0288979130e0cf416782f705e6271c47a80f78b76340207ac949112a26f413285cd12261d9c07b88bb0c82015c02580510ffa09f407580cd021603d44c389608c831d9c0ef81b10cce1ff2129c2e904a503de4a489bd1712173448982650ece19644e380f7125e0c3445d8d43135619040ef81b10ffa0f6445589c9141300dc4cf464184f2012c02887fd15de03ac4e48ccf006e21544cf40f79176236c4a489bd0cb2271c2e6891305b6217451882650ece225454280f7009601443fe898704fa03ac14f82a3039633a407a80cf021503de4a489bd0b9a244c32c89c704ca236c16d885d14622a141c48533055628243a989c910a2291c3b386db0c82077c1808199036233c45af87fd135602f407b4a858ece015c65a81df0ffa06640758d4516bd28261328a0900ae19041808346941317341328347060218745428d9d035e0f7450484228cb3225448988bb04ca173432c87670ffa2e5e0258cb28ecf06e464646598eb2099430c85cd0d061aec0758a9707b20d1432c8767130e0f0462f8bad019e308a5c4c949172e271c30c87590d762e2418188db05a624ba5cbc2cf1292225417082df05aa236c47a892f042a2e5c101c06100ca019c49287fd04062f6a5cbc8951292187412f8215044606cc3fe812702ae034402f899e971318643ac86bb19960bdc594871a96ff10d424a846c856b09bc15a4a378d7a28da5b7c74b15a92db636c84cb0df121164228b0c96c31b6c47a8b4f85b234225a1ca991bc92cf62718b0c95432a844154b298dd21b9c5864b238db61b54497831313912c260c0853e960702f462f43c38bde0f0a52acab70ff91bce62787fc8d9f09ec0dc8daf15dd197e075827d18be2bba311c12b0cbd15d64e382cf05be0b8416a88f511b624bc278821505821ff40688b7e858301946d9424d837203f205ac2cf05be0b8416a894911ea236c49782150406019c12681ad016a1ff44cf80d1024e13ec0af424d80ce095c5d0821907d60b040ae42038dea1bcc58640b585c2236c16f88f505aa24bc37a86f3161a019c4a482cf112a000402f815d0582093202ec65b0b6a14cc02e86bb016a252410186ad0dd215d4586448786e613f46254203890e015c44a82f709fe2c3427582030ffa06a457a8cdb19ea1512101c0cd0252056a05ac6bb00ae16d444a86e70c26159c5b08595035236c44a480cd05ee29540888109093603ac05980b50d9e1ae202ec05706ee034c0d8805d120632c45f483b309360e3a02dc05b0405121e35d86231a2a121c5cb49eb93f20df433f800a906b03544ae46fd912a2d3416782e305b2236c49789f1061a1a9419e8b3d0a8917e636a8c551b4a214214cc6fd0bf21bea07ac69b0d4e2254132829912261b3407a84a5169e1d743068345062a261c32c89ea81eb0994354869b0d4e22545ba883500a2041c0828987199e2a6c1a2833d053e1ff43ac81cb115603d42ca861d060120d657a81dd0ffa0a74594429984ca20d414c4ae989f60dbc6254a6b8d7e318a529cd1d11de085457482ed14a52976632857e94a708540b0815b00ca049c40349d980ae17240ed43fb8aca2762086c057092a1b340798145156e0fec0864a03887612145b785250789240e2e7890287771b840f383ba82ef13040bb4a0184de1b843ca49fd836233224eac5c71a26324a0f1c43d01da122a08bc4db0f49045637082b1168a045408b81e2913b26ac4da89c711b61f3619882e110c6283c54f47898256056a2f2c69b17c515e61ba836f16450f265c785cf1afe2dd40d48352804312741e480210bca127427786bd08da1aa4235836f0d6e27543a689f50bc21d042bc88ff0f12228a2bcccb7065215e22f2c49d079214cc2f28a6713e9179624e84ef004211ac1ba86bd08da10e43f983c906de1adc4ea86a91186294c2f285e1139206346ec402193fa13bc24e83c90d7a02f450187cd113a273452e875b13ea1c7444585ef059e0bac17a83cd126a23ec30985e104de270c0d082910f7a28044e485b70b0a0d642348c41087223040108918831b06343c24a5d893a0f2450187cd129d222e2778bae8f9b13bc35e849d0e9a27d438e8a6b1612035451687cd05f6222c58183cc91171d342f2855d0aae106c52e888b168621dc4c14b438bc21d043558c608f9b13bc24e86bd0e9a27d45ef83cd0bc21e2624e84ef0f121d342ab85230d7a28b455980ff0aba106c3e6810f12e20e9c6f48740961313bc35e849d114e2d0c58483cc968713bc3a68bae96131d344fa85e11566228a535c74d09de1af46e486170799257e4af88e6940714cc53384ef093a10dc44186bd07960efc4fe83c913ea1c7431882f516da)) (q (ReplayFast.packedGroup 6 0x28cc5ee81870f36271c04681ab12b219a44de85d707ae375a0fcc11f133e02f4368884113f6037c29b8453179e02ac29987251b32287442387e1107e291c037818303fe01c44e2898d12c622544498d0b138e0bd444883050e5e18f462887b107ae256206fc0ab023e14cc3928d99133e02f403889c50da221044fd8a1d108e1f84424880f107e291c037898d12c6224c54480df028e22ec0fc818311b507e6179813f125e1b8439883051121051e628872d187e2f3c29d866881bf01c44e2811f133e1b44424880f151202ac29987251b3202f442089fb143a211c3f0883f148e01bc4c68963112614fc2a084d309aa102c4e388db0676314417a85ef0e5a1b4c3708721125e1a6c4f889128157047c4cf86d11092203c41f8a4700de285428b892f0156236c09f88ba81571354584406f823e267c03889c5017a14cc4c6896311ea02ac0a386d1107e21044248b87148e27ec4078a1d01be24bc4a48b210986271c3a782eb13920b040fc88bb00de145c54483f90faa1b7451a43f98fb60e1c622816a80df224c4b1898d00e2271445d86d1108227ec50e88470fc22124407883f148e01bc19d851302d50cee544833a80df01bc1fc433b98a230fc33242c18bde17fc39086bb137907e603889c5080e130c4e382eb0da2211c3f0866b04820cf4186891281bf047c4cf80bd00e227140a386d1108227ec50e88470fc2212440787e3109628c441f8a47015623d44c68963112609bc16883bb0522037c4a481990336067c4e388bb12261d3c35d89c90dc228cc50a81f9071225e4160855f0d26113422784d506b2236c2cd82f70cce17bc19e824112b10b0603889c5080e09bc4c68963112609dc3ca8773140a10a421587df0ee226ac1a580f30d9a0e6c247850d010d07e62b88a1d0726173c02b878303be091419d89590bde28a20a3c0ab11ea047c4cf8071138a02f44b188931292274c54c81f9125e09bc16880df138e22ec489874f00ae01744e488db0dc213545c689ab085628ec28987f10f76291c08c8795101a28cc50a814683f301c44e28a9913a6047c4cf89490b6a02ac47a80bd0a662c8426189c705d627e40388533112a22ec489805704f20c341608a9503f1130e03889c509a60b7c2ee40ab91ea047c4cf8071138a02f4055892f098625244e9850f0a56271c26985dd8c021c0442b88bb12261eec6a18a3b135514ae17586bb1bd9143e16e82df11b6143c4e344c391ea252408f899f0da202ac49784c31175143e35d8b0a898721044fd889500d2236c3f6816b935605266a189128157047c4cf8071138a02f44c68963112609bc16888bb1292244c1dd80ab01be271c35d8b290e321c742f7861305ee2c3446d84ad09aa0524368883f109621044238189148e28c44fd87e105222f3c3c087ed0336067c4d58a0501e62a5c4e8832f045a05ac3b883f9848a25620a4c0df138e01c44e2826f1226252445d8963112616d454c8057152a274419786e1171a26ac2158a3b0a261fc43dd8189148e1e54406822d02d6051e5bc85db029214f206fc071138a244c45d84d30db62f846b789ab0bce2a62055c0bd00e2271408f899f05a2244c4a488bb131a258c44983cf0156271c26986011052066406f86db17c21e9c6b789c9135610a42da8a990632126c0798a8119b614ac66740df89a60b4462a8abf028d02ae03880bd138a0eec35d80df01562a9a1ddc2d104de26f44e98bb2828f287437082d109a618044148c550f4e1e040cd819f10b21a4c1dd89f681bf02f403889c504de047c4cf82d1129202ac368884b14620a440cc81a1137a1894665871911b61ab45648a748157274c54c862506e21c643568cd6808f03740558123028e037c4c5802d008e0d0a12ec34706820974492430f85aa0b7c170892f11ea236c09fc0cd01a636f208fc30f125e09bc03889c5112a22ec06a80cf01ae236c3fe82d31292244c57881b904f626ac08f81a9088a07846e183d312f22a643688841027e283c19782db138d0f4e2508b8e865f2724547874f156504fe2038849101e20fc0c482d30dc2144c6be82b5027e150208fc0bd138a26f4601884b14620a440cc81a111ea095c58c811f03b10c3e45d80d7019e1ff40388533112a244c160c27f03720cbc1e2830d153603bc2a28ce0855f1af41fc4295842a056c16084c284931a8c1798925061e2892108c341068e09a4492416d8d8a25c466a40f585ee0d1a038c9131176252413280f50ae214cc44a829500e20c1418c8987062e2724028816d12f2174466d87c1110a302c14b8201021e0d1c24d8759113905b64a4807106322724186892f0dc20a5446d82d304de22544c38085060a196c4c6889302da16d4368883f0312291c157822d02d61774397416d852a236c4a48071061a24bc169826f112a261c028826501ea196c43f81df15ea077414b8109017a00b414887fd0f7e033c5098bb9133d01c64a48ddd139201c444a89491bba272413280f50ae2015c2e881df15ea2a5419e8345059e1d644e38201110a020c0b68c970d9a128450489aa8403084401481b482db22544cd80830ffa03bc016810880e303d44bc85bb052a236c4a482650cb626344b188930da220fc4258841109206245c38a470f5e27ec5488a0f101e2ee44cf8af11356144c2048071125e05b436a89c70eb20bac64a416d8a26) (q (ReplayFast.packedGroup 6 0x1ec40448a77073a144c4bc84931355023600e89bd00e227142fe89d30da2211c3f084030cd6198c11483b70102267c424880f0fc62104507803311b6011c4c688930a7a150c0b4808d0eea20b41b685130e4e26ac3c686f9086a271c35e8b1308e2124c1ac839912f1020603889c5003a274c3688841152227ec4de8081015613440a140ab803a26f403889d3138a021c4e380b5010202ac0ce81a30da221044fd8a1d152226344b1889301be05545a08bd881bf00cc46d89c70a661c946cc82f7033200744de81a111ea095c5e5819d034620fc023835f0af615dc4bc816d0c2e2c343c4892f140210ac45d80df135505b601988db0a661c946cc82f717962ca442387e1107e291c4208071003a274c4e2898d12c6225444987211442086c12481e1125e1b845198a1504ee23642ef40df80ae126c08840ab80e22714368884113f62874548883f170e26344b18bb514560d7c3ed8387015631144d5408180e2271400e89bd13a6021c4e3803311b602d429987251b320bdc3688841152227ec41f8189008e26344b188951126030c064815b02c2044c25a8081143e25cc224844b06ca27dc2b082710afe1e5450085ef0bfe1b4c497872111ea301c1244081822626f414781a1050e23d403280671122188c1828081125d021e3688841141e2a444fd84d30bf6021c52e828f0e0102d64e4803311b6252417b80de810f134c2fd85f4806701c400e89d3137a27140238033138e021c4cf84d5018e1b444a4884113f62a443c08a3b177228742268143135625e421480b51392073445d89bd00e2274c01989c70e9e1b44424880f10822a4424d816d0a7e143454080f3122505b624d89bd00e227144c68963112a224c0c08183028e0894696816c828f1dc40d58a5a816b031c26a8071138a1b4442089fb089a10a45dc8979147626ac5488143143a2f3c42387e1107e291c4c68963112622ec24d80b50302060c0a38c510a7219a43978663044e140205ac6d11092203c29f850d12261b3459d4087917601c44e2801d13a6011c4de8033138e1af45bf89ab0da2211c3f08849101e20fc523898d12c6224c05a84a112f2101c4a48913030e2724372874f010e31645594187880e233c6be851309b21504204818118a230fc33440b580e2271400e89d30da221045488047137a00cc4e386bd08d6231c61883591292021c2c281a111ea0bd439086170c562c32043c5ef0bfe1c8417a88f4806701c44e285fb09b60b8461e401d808e01c44e280b5133e00cc4e3801d11b60b8445d8087125e1b6c5a183731885021e01989c7003a236c45d82e1129202d44cf86bf008e01c44e2889514d6061c238846d06fa0dcc1bc8495107a2d0c04386d5164623d44e482e7057a218428581f11089061e46d86bf0d661adc21b8439086a021c47a82e7026a07b40f887fd161a2d940d98c6a810f0e3c45d84db00e227143d28857148603d45e8401d816a267c00e8373189622ea00ec9490066271c05a899f0ae201c44e28047131a258c44989791532101c368883f109621044248847031228c450787e30fc207e447a82f3030e24bc1378bdd05aa1b6c26b84cb0be631cc5f287d50fae1f743da801d073a0e641a5808702b6044c158822b0569021e41286d11082283c16a85f3108e1f84424880f107e291c123866906da0cc4184872b010e2efa00ec3690036007414842478112091a0fcc6010cd6198c12182df16da17cc5a6870109ae1f54567418785da0a52019c949016a267c35f8071138a011c44a88bb12262bc41c780f512f22a6420386d110921f8c019804300a20e744c38359109a11c4354896080671afc44a810901de03ac2a281730ffa0df40d880330cfe1ee42388b0d0d661fda0b9c1a9156903d62508d7e816b02d446d8443008e03d20a4c6c7112a012c02887fd130a2e8a08fc15b067a05cc2a240f580e214cc44a88bb1292244c03780f500ae012c02884a5130e042c07780eb0a8a1ff419e834517460bdc55840f580de2254084811101de12942a285cf0c8102d603889c5008e225426a80c7129222ec489806f135628ec4fd88410da216d454c805715ce042407780eb0a8a32d43fe406f8d9a03cc62f8ab7152e266c69e404780e2271408f806f008e16d44a489d3153206bc12b80b5189a037205ac071008e01bc4e981af023e267c4a485b5112a0bcc6cd8d0b138d011e02389c9023e267c3688841141e27ec03780b511b603743f68949135603d40a4892e81eb0b6c4e382f501bf346c48940b5808e272408f899f0da221044fd806f017a02d44d5842b17a6271c4a482570e9e03d2023c11f133e1b44424880f01be144c4d58187008e150c26a88db016b22ec48980f3019a034c3668a5481571b444208a9113f62ed4489835f12f2179c45d4047823e14cc3928d9900de01c44e2899f0da202ac02389c705ea037c28989ab017a21044fd8a1d152220fc523898d12c6224c205853508a61e041ac80b5125e28cc3d48771035626f431381af0dc506ae59f8a1e816b244c6a188ba808f267c03885330e4a366405e8841141e225437b84d30ec22f743af82cf061e02d4497804701ba1f0c4894187823e267c03889c50da221044fd80bd01be14dc22983590f0214e40558a1d108e1f84507883f148e01bc4c68963112622ec0fc88db027e034c066892f0ffa) (ReplayFast.packedGroup 6 0x107c4a4889502930d144c389128113244c45d889500be23d44e286db169e2174518885714861b442da8a99150a2ff2040c00100d200744da88bb1292225404088f5027e271404484010aba155419c854502f6244c0878145839e0a7a09fc2651291022612086db00e201a445d8949112a18045248a990a8a015c64b89128103252444a8d0a80e300744da8071138e15d4044899e80e300744da89490eb601c2034c08100d10226167800105be0b8416a88f511b602244974081929222ec00e89b500e21d6c2a689c7061e0202038c949059e22541a383410a8a095c18888f505a224ba034c8bb003a26d424f899f093226ac4a48895027e271c0a481450d220a141378cc300e224bc46d89c50eba01a20a4c949003a26d445d849f133e225409f89c71a1623d4489828d034226f403889c50eba09940a489970ef20d12038c949003a26d445d849f133e225409f89c71a1623d448984991356128c3008a990da221044fd8a0f17861bf446d89c900e21d5463f4145828a252400e89b51176127c4cf8895027e271c68588f512260a4406388db02da21045488a0f02d220ec4de8149138a180437e807113921d544cb4149803a26d445d8949112a1d7413285cd029105a600e89b51176244c2518979129222542da8a990b7605a20b6c01d136a22ec48984a312f2252444a86d11b7616d454c8169937a27143ae826502930d146a98640828b04fc4e3801d136a22ec48984a3129222544f28a3110821b442da8a99138a1d741328ddd068a27241828987083e2b8209fc01d136a22ec489849f133e12644d584a312f2252444a875b01fa24bc1378d1711b6031c09f82910f7e2794509884119121b444de8a990cb2271209fc01d136a22ec48988951292263c47a84a3033206844de87c9027e27143e38a99141904fe00e89b51176244c44a8949131e23d40cd8199093e267c3ad8d1711b6031c07e892f093226ac21584a312f21aec32c89c515321b4441f884113f629bc1ac83610f7204fc1a2854512b603bc197829f1402074450d413f84de25244c68963112a224c1828319130e2724042811481fb0bac1a3834104c62492044c8bb129204fc044816081eb035c46840e7803a26d44fa861309de22ec24f888b110610dc586407185d20bcc5b0892e80df1b6c5a7404f803a26d43ad804f05ea369c594405d832a03f2027c01d136a0bd40468da7167a1c7200ec8bb122600742638071138a26344b18949009e271c000899f15e20e3c02e80f512f22a6420386d11082211c50787e117ba07e4497889911e9017603889c5003a131c4de89d30bf6300c4208a91141e29741448700809f252403889c5112a01bc4bc80570bce0e3c4d581450d361aa436389c90a26013c072829d01d603bc02e8545133e07740eb80f5185a16d40cc89bd0ffa1b446b6883f108223d45c38a910bfe2f2423c404f80de25e42f389ab028a1b1c4e48513071e015c038801d098e042408780bd08c2267c02e8a3b18361eec4fd8387101a21043ef853d02de1b443c984010b6a274c073804f15ce02843fe4145929201bc4bc85e700ae00740388533028a27243bf83191a361d3c0a1874104d60bdc296807d01de325c32a810908c232b20a2c06f12f2179c4d5838f00e2271400e84c712c6224c289814501ca01744cf84fd09f2139c07a88db161a26f42ea8c03107e21245c38a47101e11e429e853f0d1e10c40c0822f0f51017603889c5168e1ffc5c389fb107e1fb436888db00ba274a0a2c9490bce26ac289805700e2271400e84c715e624bc3708109021e02f4230899f14761fc43dd89fb148e2034420872d0a7a1974368406f929201c44e2801d098e0e4c20385bd07121b44420884913f6203c29e850d0286272428989ab028a03cc03786cd0576267a0a1c6c70dca0c643a78742823f117c232811081570c3413c82c4811b0bd46724089842a22541014081912a0b3c17082d505be236c49788f5180e056c492812313160cf2023c4d3158100ce028814904fa2bba00ec03311b601c400e89d3137a011c44a86d1107e21045238a910102267c044808d138e1af4055828d1176252448985850afe2c5457f82f706b21a341c789c9109a11c433386a9023e0a8a055c08d138e0204055899e81bf0be451b408d811201c44e2801d13a61b444208a0f152226f42fd828b051a2e2a044c071003a274c3688841141e2a4401988db137a14cc04486f71292244c04688f505be02d60d0883a811b0bcc12b8aa8811302044cf803311b6271c04489c915fe2522044c081133e1af40468071003a274c36888470fc2212440787e310822a4441f8a47170e00cc46d89bd008e14cc39280ab01120d6433f884d08e210a435486af086a26ac289847901ca02d447a83bb125e1e1c4898af30ec902d635e82f91b8a185c51b40ab8066236c00e89bd008e01c44e285ef0bfe23d417c8a370f5a2ca2044c071138a26344b188930b0a2cd42be81a10d1a23d40558407073a19ac33180890452247c62e81670f6102ae17c87250a6625e458889ab161e0c1445d889107890236040899f00e2271400e89d30da2211c3f08849101e1f8c4208a91107e291c01988db137a011c4c68893079e100c2fe866b0cc608a404684d707b60f544e381a1165223d417c8a370c2e2c343c48c31125e252457f89c9142a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17d60028d1681fb001407e425d800a09721e9c00507a5084600282108af300142bc45f3800a36c21e4c0050791179e0028d0a8bcb00146c545df800a302a228c00508a11236002848c87b700141ed45dd800a34fa1c7c005071d0ce600283388baf001431b4251800a09422a2c0050a890a9e00282a68977001425d4417800a105a0e2c0050389174e00289928b93001444345c7800a262a2e2c00510790d46002835086af00141ab43c7800a0f1a2e1c005155d170600289da86ab00141aa43bd800a0ef22dfc0051119017e002805e8b6700144c345b1800a26122d7c005130516b600289708b5700144b0424f800a093a2d4c005127d169e00289248b4b00143f44083800a020a08ac2d70229168e6b880f30819167e0dd807a803f23fc462801f1229145e28b81670a7d15ee24984848aef1b345de80f3093235722bac5d1083a37322b6c149001a05b4039456b89be031c170856b05221efc4f78a1310ae2f3c37f456b8d221a5c580401d97e600722b2cd39003906360c6801c87f70fec00e454f93b200722a1c9d5003914ee5ac801c8a6f286400e45359b7e0072295cd210039143e6e3801c880b101400e450b998e0072280cb9500391366649801c8997337400e44c395c60072247cd5b003912366ab801c88e7358c00e44319abe0072214cad70039102e60c801c87f330d400e43db9a9a00721ebca5700390f56520801c879f1fbc00e43bb9a2600721dbcc7d00390e96382801c871f34ec00e438b9a9e00721c4cae500390db6688801c86d32c5c00e43619a6200721a5c76300390cee694801c8673351c00e43319a5e0072197c78500390c4644d801c861f11cc00e42db891a0072128c25100390b0657d801c857b16c400e42bb874a007215acc1700390a76525801c852f1dac00e4295990e0072147cc8300390a2e640801c85132f1400e4287954a007213bcc1f003909c64f0801c838b071400e426b940e0072124c8230039091e305801c84571e2c00e42278eda00720b8c171003908963f2801c84132d9c00e4203972200720fccb9300390786563801c837f06fc00e41d18b4e00720ddc1bb0039070e0e1801c839b0e2c00e41c18c9600720d9c653003906ae327801c834b190c00e419b8b4600720b9c651003905be2b6801c82db070400e416b8d8600720b4c6c9003905262e3801c827f170c00e40e78b92007204ec5c1003902262e2801c810316cc00e407b8b5a007203cc5ab003901ce2d7801c80e316a400e40698c92007202dc5a50039013e2cf801c808315ac00e403f8aca007201ec9dd003900ee2df801c80671e5441f40218eb61c7a007c3e30849001643b8005001b1b2c00e400590ee003c002800d006600ec0108877008200fc01e86e1054a0a7c35a8305112a16cc2d786390b6a2194397403b8fe60c64551402190ee01e4039807b0412003c002800d00420c344034033801e0034002880680432a8c43b401d8066008400e89b51292016c3ad80691176225448989971a2e00ec2a2833501de051464b403b868a261c028810f01520a5c69380e08067016c00e89b5009e138c4a4875b00d222ec08581110076244c2ad80f301de00cc298404f803a26d4034894900b6298c01dc01d136a252402d875b00d222ec44a810b0222244c077809b130e15141a24021803a26d44a4805b00d222ec44a86bd09de298c516802108da1aa408889130076026c4c38ba2804300744da80691292016c3ad88bb09de155c2868a6308021af402788f500e202f404081a500422ea44e28b2901ce1c6438e89bd0bde0bac0d0892f04de1b8414887b70f7a291c3f08731060a0d1412089d30cd5020605e894900b61af402788f500d200744da84ef14c61d6c04084690d5e10dc38c871d07c20bac586892f0c1e184c1dd4081803a26d44a48913117601a402d86bd09de28b406b87fd14c61d6c1ee808116520e045618425013a1d9a040c01d136a25243ad83dd16521ddc1c0405b8102271400e89b512921d7402d806916d6107c44a82650291016e00e89b500b6267c2708081138a01a44898949003a26d445d875d04ca0d1444a8ddd062e2bc44c3853116a5020602d899f138e01a400e89b51176252432d808102d6244c578838f011202f406780d70ffa05a41a28a9b027e04042a7811f15ea05cc1d585d282d306e44a488bb112a0c344c3892f00a20fb40eb88f503322cca09fc8bb00b6267c06b80cf0ffa06e44e3801d136a25243d189c90daa01c40348a9b174604042f281d715ea05cc1ac81990b6a2b7c4de4089938e00744da8949010205ac45d89130f46272436a805b133e01c403488950216044407580510096015c3fe898715322e8c34d86a918de35ba040c949117601a403a805b133e22544898987192e03bc025810b1536033c3fe405b938e2524040892f0112271402d88f51132244a02dc01d136a25240348001027e05ac0b689c900ea01f41208071112a18045a6885d10ae1ebc3dd816911b60ba4091885302ba078402d416d8eaa148c2ab416b929222542a2413f9292225402f88f50c0204fc42b87bb02d2236c129891282d3252445d80c7178605aa09fc071003a26d44a486fb169a2c8c4ef89c881130204497800100d200744da8949112a2dac3ae841f124a04fc1a24081800201a400e89b5129202040448b6b0eba) (ReplayFast.packedGroup 6 0x2124423880f0fc214f433184c70bde17ec4ca86bd15162b521f6c99907da241a1e9c3f307e20f4c4c485bb06be16961cc87e310921b421f6cddd12790f4e09f803f07a6265414383ed132220cc2de8a0c87a70f4c4068a4315262644295c53b120d0fb601f83f707e20a1c64289910bde16f433143d389a62caa1e2c26517f50c5613f880684bb0b9c12e425386e612842d240df916e243c4a280df11ae14ac32a831507a607fc5ad8253067a1c142d9882103720fb218ac0eb019a317c32f8083199e0c541e2465587a6037c46b852b03fe03bc62786551042359432f83c516b62bf232ac0ef034e2a6c367831707890f4e29582571289096612c824b0105037e48788b70a56037c37b894504ae19544d981af07a61c440eb81d900a217342d9875f06891c460b6890e87a722dc48789450a5619544d981af01be377439589b7113224ac36d85e7133a0f4c35f89750b7a1b444208a0f0df617bc1fd4655916e037c487852b0e221c9c4db86d11082283c39589ff0db61952395c2e101bd1c9e48788b70a56095c16947118b6a16ec333897481f705a40e680fa8e0b001c069806512111bfe2e88c4c8dfb09f468346f98d1a33ea379c1bb0a9d1b8e36d89e9169d19362e78b9a8a5723c406f82df121e22dc29589bb078a193437189b3158a2174006838b14622bcc2d9892b18be02f465d46e391e222dc295890f13760f14198864d81e61934361c0e70ccf015c19c464d81be0b7c4ba838d01ee132c4d9452b916e243c478864d01d603bc333852b1366132c36184288a57037c333852b136e05b436382df128a327c49586c98db62df2295c52b071e1b0e02b838c8c9b1934487466781e619361c58319128916be0b682650f8216cc2a145378c9a020a23fc03b007e14da230c03f0d71116e16a89ec88b3137c32344578d6a02020f1c1cd03c50a2630c8288886301a439f436d829201ea07ac49303c1037e4dc85af0d7a251406f88f101ea0efc37484e7086e243c45b836d13660684218865b0b6e17fc3618359102a1612218c9b706f70994169c6670a8503d607a88b685371af46878b5481eb037c4dc80f50b5d04de3738041034a17b207ac94501ea04dc5d5837b07d20f744878417028b0f6c60681c4826f03d41ac894511e21af4373804104ea26dc48783db02da003464f892b04de0b440a289b317fa06842ff8585103a28c414880bd053604dc1fc827d082e17cc2d0429b8d6e115c6c181c4828b00340b6836d08720c4207ac94505a603d40a2890e84eb05243ac82650c1e0694341414588b2118413a84550a8a03bc0a2810884eb11842d98c5f05360a4c218411584ea045222cc2a71a1e1af423780cf01ae20842b7827b0d7211642d9829b1b01116654d80ef0a8a115619e871106890a9e35b86a908aa116c0888051031716cc2d540f5928a0b4c35e80f508fe196c48786c30d5210e40c584a115a6208407386c883171af432d86c308721aa4210818b08d634dc06b86e28317196c21084390d521adc22c818b10421b8c55b81b905ee27c46918105054e075a0c5c04b021203bc2a281c502da21b4014818a8dc701b441082150b662e8a361c46908e2128406780d701aa040c210806d10422a6c10a85b288ff29c46e78718879312841e440f5928a0b4c35e83c10ca21b0c35986b70d5210e421a86e3077a03d406b804b094211fc487810901de14b40a181c502da01dc32b80808dc70f0448781b917460c6418a86cb8cae0cba364c1b917460a9c2d98af50126026c60646c38d7a11a42388103019e035c1de840b121d19463ac8bee85a71af435786a50dce343c5d5846908e2040c06780d7077a2adc48740df928a26e42d786bd05ea095c06f8d0f116e0b4c35786e90dd62eac315865108e211a468280cf020e0ef40dd8b188ca3095c1f4821f142208dc19e42d3928a037c68782f50d7a1c8451f862b175610dc16981ad034e208451680cf09423312169c90f086e1af417a87210c5628fc12b86510cfe033c06b82d3104119460b6854f03ae012c1c045b1902a15f2169c16f026f003413d86b881bf251417a86e701be07c4055890e81bf185c37380df11ae0bd41e58257125609bc169890f116e16c444885b3062e014409b8de30ca205b40eb4651833206b41488821017a09f46bc45b18986279442085b1116e243c12b8bfd0da116c617a86bd0eb2188449c8db70e3508c632d8a9d0dca05ac11845af8ca22512118c06902921d0439f86831a6a05f42d782310b620cb234ac5a7058d1966175860a8ca3196445b86950ca226da34ac265121e0d14333c2650b66014401e42b78b660d12134c341068e09a42d941c78d76334a001c26f0192031c0618003038e0ada32cc8b7128a26e453887590ca1195644c892a853f03bc14f46538d2a21044fd884b14620a440cc8a1a8ca325144ce8653121e0f3c13d827d02da0f6c41083bb17fa012c07381d7035a1b444f386508ca725144ce890f038a00340b68051054a0ce4079813f01ce269c25289b312ea36ec088835f16922102328c9b311e217fc6e9464f82da153a325cc4f0c9303bc041464385a60a42123c1c3048e11ee23d82a08ac32d0406485608c830b8454f421584c6303209ac01103da085409a462f83fe18ba31bc43502d21ae2313c30d0c4709e426c4005800a2cc2305c005132d)) (q (ReplayFast.packedGroup 6 0x13c424f80d5145a155c0bb815a8b4b1bac2d286bd0e391d6e2518a828e5309540a481bf03b1176e52385db070e2de43ed86dd0eb5176e39487950bb60e1c3e1c7dd089d1f0601f813f16ea167c1e347bd83760f1a326c1b10c99023e047853e8f6f015c3dac4a102211ece2de8d611af914f63ac8776811f023c29e47b18a560d123d6c3d31b511ea61f9860a8f4f14ac30547a386b20d7c4d2849f09e231e23cdc09701260eb2096c2810d2a04b404142d788320b5a3ccc3d30ab51e4e2dd8d6e8f17173c55c44bb8d9a16cc61284ba82ab2a444fd85b70bf605521d9c5d108320eca3c4c1bf15d91e1e0a4816d05151e0e4fd8a9116ed062e3c1818a8f0b1af424e87188f0709ec13e87f288530cc407584288e2316a419a87108f03155c1ef80de8eff05ec2ab424f849e1a1a3bcc0950e591dde08a8ac28eeb107c06f42b7883e0ada3b9c41f0d0d1b3e2e886ce8d2f003434b463f904e18fa3b8c4e309e623a2382c4190112125c0e687050aba0ec43cc8be68edb1afc67c8c048ed710dc27088828e131b6c49a443182d610c227fc11513f213fc009457b82d210d42bd41ef83de185c10d47038fb21c6a135c4ed09c225b20a2c63900e104563848145035204520a2c1b10e11045637386e9028a23a41de81450e061aec37386e911d209ac3a888fe8043008408a45618042158214cc0210531061e0108186828f00840a34449804211223b4c02113ed0c2e010830a8ecf00843cd476580421ec23b1c02119810d36010834c8ec3008452d475f80421da21dcc02107711d760108a2a8eb700843ea475780422f923aac0210ee918b6010862c8e0f00845df444f80422f021e8c0210ee10c3e209855c828b113c0a287030d5a1aec187837119ad0c3e383830f0e061ab42e6826517623212187c2f7059e1c240cc830f0dd61d5c48283d11ba21b444258755163d1d5e38481b103520ef43a8c4cb02da29a41c6469782da0f52227c7030e121ba437386ad0d76004c00a85f30ec10516381830f0d5a051409f8c8507d20f743ae88b2828b1c0c35886ad089e1b442da8c8507d20f941b883dd0e3e1d6c1e985bd117a051448a444f8e060c3c356844f017a031c09f8c8507d20f941ee875f0eae058444f444f908227ec38186ad0d761d4434b844f06b21d8609f85928ea31c240cc884b14621c0c0d786eb0d5a0a44592813f190a0fa41ee875711420b4445247038e161c2437486e70c4a004c0058015100e1c0c3058d868e131d4437486e70d5a1aec3848013002a002c1a8859b0e161c0c305896c8ebf02f44ae87548e131aec384475d8eae242a3adc905115a1d5e10a86a50d62062a3aac8c5018e242a3a8c6e90dce1aec47487098c4a0fea187c6e70dd22d9437286a50d5a1aec09f8c850b322dd4312870b0c321c24427801306a60c3a06dc13b01b51d3613486728e57106c1d545c786820d1c18b85c68e4f106c06f47118a461d12382c1cd092e0ea20e7c689039e01ea25fc4b7097e11a2369c43517a9027604e803f166d15ee0e6857a8d9f106434543af87620ebc1ee800a85370a6c336c49d0e390b5e251855c822b0b5c08a422d8dc208b2333cde11bbd197e1df8db48cab17fc5dd43c58ba20f120f1c49b03c50a6e1f8829a8b4b127446943d38eb20f4a299c5330ebd129629984a4894f14cc25345078a66141a281c5330a0512ae29984aa8ab714cc3b244238a66108a213c533084d108629984208a5f14cc297452d8a6614b2282c5330a09037e2ad80de8aab155406f45598ab2037a2abc55701bd154e2a980de8abb157406f45198a32037a272c4e501bd138e27180de89c3138406f44918922037a24cc49901bd125e24b80de8947128c06f45498a92037a2a5c54b01bd105620a80de883f107c06f45518aa2037a20dc41b01bd106620c80de8a8f151c06f45218a42037a291c52301bd147628e80de8a37146c06f451f8a3e037a209c41301bd13b627680de89eb13d406f44f389e6037a207c40f01bd15363a880de89e313c406f44f789ee037a295c75d01bd13be2a680de893f127c06f449d89de037a23fc75701bd0fde3a680de87eb1d5406f43f38eb6037a1f8c49d01bd0fb60d28b7087a71d2c3ab8d9887131aec312826a86f70bac67f4021927a0084457430797f2198a010c02112de039c333890685371abc37386e9053509de0b481cd00e5008649e827701be00844ca8abb11da0dec2de83f307e20c1c36885ef0bfe21244c487e3027e0e641ac8294804324f4010898106f60c1c2f3860111d9008601085ef060f0fdc1bd4021927a0dec2de827701be0c1c0108989027e1afc1e9838911da18044ca875b1a4a27d2010c5ff0bf623b44ca82f509de00821e9c6bf035e0fea1bdc991115e241c1bd893c84ef14cc13b87251b320f4c4c88265115e0b4c48343d387ea0fcc1f885bd07ee1b442f7883f1092291c3f1880f1b8228e41cc853d0da61b84263892305d61c8435d86bd13120d7c4c0427787e60fc413b835907a626442de85a487a726641f685bb07a626221f6c27706b20fcc1f885a487a700fc295427793320e4c1e9898107da262409f803f0d7e2dd42cc8389035217bc33683f7132209dc23f8b630c360e340e5801310f202cc0568109115d0fde2de8307860e2c6a1f6c99907a626041fa83f707e216ec1f689910da2) (ReplayFast.packedGroup 6 0xfa43c584710d5e28da20ac6bd09fa0e4c23086d9082a229c58a80d51a6e0e34238849f0d661aa420385bd11fe1b4442387e1099605b419789470c7217fc3314415914e0e4c58a838d06b2118447f84cb128e13fc54884148db313f41c9894b07a61b6445388ff162a03541c6848d0d7a15dc4638aad0e3113fe2dd85ff0b490d5627e89eb13f21af433f847109fe00541aa478b8d7a13f41f383ef110211ac41a878a8b4b06842c241778d7a04ec1f986490b4a1f2435786e70dd2350427e871f0d7a365c44083ef0ab203440bb815c8f1710d4255429b8d7a0fcc14d4491886a1244236476b87e21daa395c639165d15a62b4827f0d71162e01f85990b3600ec31945878d46304a0a2c5ef0b16161c0a286628db30f4c3bb46d78dae1b642274447888e1e52384c5bb0da2316c42040918cca024433145558df22df2230c55511c5114608a846080a710ac251807700a6114458381108a5b05b4073852c8aab155447346cb8a561b3a048c0910ec91b0e006816d079e0a82336c27b15ed19261f9866c8c871d4c2ac45e98fbe11aa2a9c50d0a2612741f8847f0832154a2d1c0e70fb916862b4878a88c31aec230459781a203641de402182fa00822bbc4e70dd210dc2cb456589ce2da2138c42b0a2609c22aac01711410f5e23a83d6806300c42d0452d862e16cc2a28c0e8a031fb40638a2e8963096c37f44a58a36138c2ac4455871a0202228c08315d61cac08783851b5910564208dba87bf1adc35485aa87b715d4018845086630b4c3fb847505670e3426542ad855a1a4415942d385a61b340798ab7002e0f6c1ef880701a6035c4648941082a24ec22a8499002e0cc222ac01705a61b340798ab707be1034403441580962e321efc3df05a50f6e36680f3156e005c1ed880707bf05b453443db81e630021c5cb4108910cc6198833b128e16d45538bb8869f033c536433983fe06d2169c01712850a9e1258d6883ab012c6244029805221b20c5c6d5195105362988554820b127c088410384de190a04ac0570946043a037c6d1012a2592019cd830c92042a010c4b70a59005e361800d02da0f6c169801703ae080c0258051038a16cc35a86a30d6e09f413d838b0fea17043e783c7077a039407780f3020204144008425010632e46dd8565100a20fc420818b0a620d7c2158b8713f6112c39187e8802f0f6c00b805103aa0eec0e2401780de01dc19c85b5085206641ed82d302da003408184d91b560c1418c8021034e05bc0c686390cae17842f48033054e0ce42da842907b60b4c313834f0c160b3c00b814d187620720a6cc3b029a35d438489fe829b05344e7434f867216d421483db05a6189c2998017093e044405e86d1069e2104507881c869f1b440a6884b126a32744e742a789b2003435e83f9054e336439040338c4e1b0c00b8033029a25fc4d288fb04031b444f3882a829b1b4441f8a470e5e1be43708c988067270c49686d10dc212c2010c16d020636ac26c8319001a0a94075830500de01dc04283390b6a10a40cc83db05a6189c36185f3029a00640168029035a21b40888401006618e432b83c1079610845ce849f0a96056401086d1107e211c52387e10cc608044e18d671259080610085ff0e5e1b84472420191c225fc4d889a511f605ce0638aa08043225c4b3897b126226fc4d689cd134223dc46e826f1912368c0104033822210a41ed82d302da00343618501065e157c34f804102e618c4210849f0aa2152c38c83390b6a10a431386c3002e00cc4e0892d12ee1b8c4794033806617ec67d4033939e0d3c4d1893318061b84215826f006505ce359869f07be105423884a4829b17041ab86ca820701bc03a86b704fa09ec08180f30716042418c802d16ae0f1c2bb410384f609f435a806f00ee0f6c169816d001a0cbc08183190526195c084802d0b81040e00686b502da0cbc13e827b0be601bc03b842907b60b4c361838b17020cf41008c0d0206044401685c1077a195c21083f48207040c2a884a508420f7c426406f867216d421483db05a6189c0b6800d0d8607142d986b504fa09ec1c580ef01e6020c197856502e6168c00b833d059e17cc13681990da2212c4208a311522283c0a681110fe606b422a85330602127c40e87a311d62484037897c8f4720543d18819139d20764e0892d11e62b3422d48159aea23e432a89a288ab0fcc22a884d09491fce16787f5078e0ef40da87f31aea0bd440f414d8332053200bc3db05a61b0c00b45a387b60d1200bc97b102a1b4442089fb107e291c006816d0c4e0f6c49885a3135a005c26c81c5054a0c1418c805101d627340eb86e112ca1cbc31c826f065e157c0c9879506ae10ac01689a1093e360a00bc97b102a1b4442089fb0b460e3426589bf135a189c49883db02da283c548827d04f6005c02581d7033217cc0168029035a23dc168883b139620744d0884d08aa0a4c084481d93f610ac1af8c8908962374263895c8b4705b46d580f314d2207413d83cf1342005c4df85a3189e12645dc88dc903b34646d5481599ee1ff626584290d2e0cc41e784d9071a014411f80f88fef015c21447ef88720d523f4c4c70aa91f9624c855685f707fc17d466d8d7a19b21e1c3c30e311f7e21c837506a91f760b781bb04ed1f662ac8557083212a23ebc41f0b4d1f5616a88be8f93))) (q (q (ReplayFast.packedGroup 6 0x229c3ac85f5113e189c45280911172022c459804905ea118406381a102061efc5098bb9060716bc4564091914e1d6404586bb090e229c3ac808b1166186435d81150e360bdc3bb80490b9602441bb83e5082e140c25c84b70d72050c2c48c2704ca0e9c0ef40918b961d6435d86190606229413781150e360bdc44f82cf009232142ce86b50332140445a8265175a12ea045c6bd01160b6c29688a68117229c31388a5009222e418388c10dc2022c45680910b6606d21b0c2650eb20d120dac16d0b5e094426c88bd116a1ad42db8513065e18e42e74091811622b4453826300aa05b407381dc8117229c31388a5060e230437088b90b761b4441f8a47011622f4132816d04ea052415483bb1956076412389390369022e18388c10092229c31388a5117216ec368883f148e285442387e11092203c3f1844310d622a4519836108c2022c2fe85f106d202140484369880e18b448f87610f3e317446781848123095c17a85b30679022e20380910cd605b431c8765010a022c2d9839b09b20e1422b43618092101c43588a903fe17fc02e86630cd6227c31d8245030e233c3c6875518721d5a183c8b9114e0124372874f1566346c31c82f508c20d8445683690b7622f42ff8407060e2a4a1b0c8a71a3622e417a84610e9e1b9455986390632377445e85b70bfe1b4442387e102da199415080e704820eea159c74708c101261598048840316dc10042b387e6229a024c8a3114e012445e82b30d7622e42db86bd0f5217d416782f5113e118458285ff034214ea159c049117a229c1b088a30cb2120438c83e9117218943098d410aca230445286e10566124424b88ad0b7a1b4441f8a47079d0ace159852d8a5a1b0a2b2c51b0285124628c855687d301242b8836109021c64453878b05ea228c2fa889f0aca02f4582849107d218c42f085e302da003419743e9914e0d842408719114617d444f8ad907d11596453878b05ea11840d08049117a16dc1b084810e3217bc167853b82ee1b421f4c0bd160a124444083e90d5210e40b68a588903229c3c582f508c2228c2fa889f059e0d8402488bd0d5e045445c85b70bfe0684368884102ee2a4405e8b0518da0af21b0c8a706c21c5c3c5436189ee227c27988d5114e14ec046846105ba127458288b3098e0c0c452826f06c222d451d87fb14620a440cc81a107f622e21b0c8a304de012445e83610b7a16821b0cba7052206640d088b90ace166c1ac8a730da10ade35e85648093229c132847f11460d1429688a70ef224e423f877711460adc13285590aba0d142d98481007a05b40a48361009206d40ec42b784ca11fc15b478b8f52228a3bcc8a704ea14ea3b9c0830ba61dca399c5d30d0d1b661b488a28a77138c36c436986d21ab429d436986d2229a36cc4f31a81098613084608d1f183c30f88e88c3b187423042298cd608a433145cf8ef21b420d7c5cf035e313232ec2870d761ddc6b98486880724a4225865d08060c5c3f8428b851606940b4838d00f5194600a800b00260d4a2f2c16f06ad176e52687ec8baf06bc23045a184a222b22cbc59709e6237a2cbc81f09ee1fe223dc6010cc90f3e34b800d02da0f3c23d45158b7a2a4c5fc8c32895714546bb43178a26291c5c38b79062e1ccc348868f0bb611da12ec25d08c1123e117808f0e0d121e08a848e85b71d440b682da84bf097c230441589f21942173c2e708c10fbe695846087d313e442642358bb207dc11a807887af0bd42304399918a005c44f4375802e23021b7cabd0f090c5e2888c2e85771324225429b889610bc2168768841734cc21141c382de070c006824908a905de425884101a328c4548820a80bb05dc1be805d05ee24ec17b80d080bb05dc02e893b027322b4055c017120901761be84fd00ba02ac4f186e70dd2093400a80d51aa102ae1be80ab053603466f787b7114d02ae02e837d01a20f4c3cc80ab12960df402e8abd146e118431885e30bc2251c51b85ef11fe1b1c15d80d50272379a068c05d06fa13f42308759015603441268a370c620c5c3db88bc862f13f41268a370bc2178c2f783170d6e1aa415d89111172128469681c4857716dc36884fd10822a4415e8359189611ac451816d05750d561228b50862f093435e847108da0dd425088a3082e003435c42bd8b6e1692126c6bd0d5e1b9c374857908e1034605580d5114623543ac80d101b2035451b86310bc2170409cc27b03720af400689a88157121c1b983551aa206a42d0405d86fa017457488a680bb0dbc57486bd0f8a0f0402e88a3077e1af427e824d146e0fbc055831702c205740688138849b1ac435786a508e226a40dc8596815705842cb827b049a057202ec6eb11462e140558279061a0172134c75904d2242a0bbc17706f9071e37381c686fb250418fc8b305a3005c4854177882a0bdc0bb8aff0d7a13f41c9846107d2228c2fa8759117a230420385bd0da220fc425884110920f5c5238a3115221f8c21a86cd13e22294168826f142a0df4238831f017a06e414885d7033206840ec813f11710df657f88c10bea1d6445e86cd13e22294519847505ee0d641cc84ab09761ac420b8a3706fa17bc2d288b8895702143c643d7872612ac45a83d71aa217940b6800d0b0e10e452c43e985ee1af427e8b15106a035400b815b1196317c084804b00d6) (ReplayFast.packedGroup 6 0x8de11b847f0572104c1a9c26502921a2a17fc6a30d621c6215cc353009108de0248207802e337a0a1c49d093e1af41e6401d803a050c11b85230a3616a41ec8cde8287007410382ff08260ae42a384e3028625b217fc01d0db2081c23f84a505fe13cc1a9c01712d90bfe23f801d05fe190c29185a901061a1c39e8b808573007420f85ad0dca11fc5b782b90d36148c29b42ff84aa0bfa118c4e30aad007610382370a3608c430f80150016004c1ab835300390ae637287430e8a1a6c3378ad4846f1b9423f8430840f1b9423f86450c1e08dc39f869b15aa0ae42a582068573191423f82370e8a0ae43ba85ac857311fc32286e5046e1cfc36388fe846f11fc3228236840f1b9423f860f0d0e1cfc3a287030d4e1a6c38885ed15aa0ae410384f705f508de37285230c1e14045b7869f0d3617b43a082370ee51406307847f0a46151c3994483822204242418c70895f32f44a6404785b2011a230c639001a01c222cc4d30e010ebe3dd8a4308963754368437b847e0202147c1a10ae9086616e81a10432005c14887bf1426110c2b8828f05ae1c142638a3b12190a3e3f68a7506b208be1a5890c84330b740d08017120a16ec10c86911ba211641bd891684330d7c148882f0f7e1a4c5098cd083070dd44a5822f018e0b7414781a1027621f422188ff014a0ebc3f685130a0208643f8869104de06040c18a470c2a2c3a1d7c057094600340b6864f02221bf451e428f834224ec2dd88ff014a11d4230838d053508be1ba822f095e24ea0f1c49b00ae17441478169039a078c50183ae895f23fc1cc894b0ba2015c257800d02da1e241c78a170c962d5c65f44af80ae17442218571091a1f9c327429b8abe15b2117c35f0b7621f449b81a10da220fc4208a4713f62a445a085a5176a16042fb8607019215843468563053612bc50285cf045e18fa332c017122d198641b84f309c62af44af871a8cb3014405486608c6b095c1eb83468873157467580de8793131c26d846b01ab03541cc42f385e60e621b9c6bf06e60f2406784391811132e24d81e382d2078a02ec2dd00ba0e6216dc4cb071a11d416982da8c67128c02b8c9700a513c6278839884b3325c12c4375929e0dd448c4631818e2872316c5d10e6d05161ac88470fc221243f189550289168e1f98784842314ac10840f5886a03d20d7c257035d078e07380570b46078c2e1462b8daa18e439783050f6118a62f280708c43096c3674053908227ec41f8b8700a6020a1ccc3991191185e29582d68c2b08bc18543d5838206fc1ea46118826376a305c2650f61047608e8a7d0e0d180e6e885fd92ae007a2fac7630c061b5a2bac6050ad50f6e169890c870701d45d6857507b60e0a2e6c86b10ea005c43e44658b9a33e2217c465005e2fb2060c42f018211322f4ca1f0b0a2ed42c085fd0892158c14d44698bd211b2046c6e7011911861af887087cf1fbc237423587ce0fac23441af835e11820eac1d508c107fe0ff823480bb07fc02e458b83fe162a153c2a708c112c62588460849f093c23045f19b1e11820f7c1ef08c1179e3d68460826b04d4230425984b211822e3c5c708c105c60b88460811b02342304005800a11821dbc3b708c10abe15784608bb7378c23045d990de11822e5c1ff0ccd16866c984608987130c230459b9b1211822c4c95308c115be0ff88ee874b0e94230456794fe11822b2c1ff194114fe0ff8872832b07fc0ca451190721182281c89108c112ee49c846080bf017c23044b583fe176224bcb1908c112460ff8b24891f2b74230448183fe2a32030c06108c108361068460840f081c230424b84961182036c1ff00d907c60f8846088af07fc3194217842e11821f4c61708c10f9630a8460879f07fc31a406580ca11820f6c1ed08c10be617c846084af095c230406b83fe01aa0fbc1ff03ed07ee0ff81fa843b0874230421f843e1182033c06708c10ed63148460873718ac230421b84361182111c22308c10c060ff830087171844230436b8c421182109c21308c10bbe1778460835b06b423041a7834e118212dc25b08c10bce179846085db0bb423042fd83fe0bf20f9c1f311790da62f3846083e7245400b894a836f15bc0db81f3032d0c1e03e85dc85eb125417a41eb83d6118217ac435188228b43a483508433135428985da827b0864230411b82d2078c0e6805701ce168c3d585c2814b0b4c47f401b885a144436f83b50b9e1b4431e883f1082212452384b513f6203c28b848f143a0aec3cb808f0a7e0f443e88a7d003604f40528a0506d6046a159c6dd165909f6618895e8153043c054811084a71afc3598c2d04a5075e27088e8836b1a940454091801a0062045c8a30033012443588a9114e022c4598091117a189c45281d7060e1b4441f8841148e2a4415988c10dc228cc50a83cf1172006418285b31b1a02143ae870680331b4441f8a47079e22e44208a9113f621ac5d184d9036a09f4456881706be1c2400c838b17690ace04588b3012222f445383070da2212c51881d70c4e22943a785f5113e031c08141d7914e024445e808b1166189c452804903ae230468d831905ea1b0c15941d7860e1b840eb43078b7a16dc456852d1171075e0b681990da220fc4248a470fc60f3c45c81a108c2095c0ec81d701ce010c456835f1799024645387590c16)) (q (ReplayFast.packedGroup 6 0x4e40fd801d0eb2102c222c2f719f9102e06383d90d322eda0fdc90b03b7005c048419784ca150a040cd850102122c2054101929600744a64081831e0204327893a810336140dc80d7194e029423a80cf031e0e4c1c68101001a13642f28081032e15b443d85eb0cad040606a82dd1b0a06e406b8ca7031e02f42bb82a1156e0c8c1948101123636440ed894b0b6a1b8c4a6826703f6251c0d085ff02ee2a4a0fdc6bd0cda111422e87b903f5122e07781010bb505564a385bb15960d7c2fd85bb15220554146858488cf01a41b6446380c2057218ac5c5015a0c52225c49f01aa13c4236443181aa2dfa209c5ef0c02175c2ca42cb81aa13c423541ed85da07b409a812b05950ee62ec87ee81f710d407a857b01f605ec1cecc310a5d0cc631c850d06e90c8624582f182f614ba093c127100d0ab6215844a809b0134069811083cb01040d5837501020ac41c64113834e06b4403409f8836027a01ac0670445009e2da82d300ee0214351893710fa100420f85510a92152c4a5802702c205644a682cf05e2044c35d891b128e0d7c0d085ff09b2195455085b9060a206c06187c70fc60ab41ce81e500690bf606980cd100d0bee34d86a30b5608961948082804f0cc420f808308320e34209865b05f61bdc2ab88ff086215c435f87d90aea03bc17e802710ae290c36885b504490bf634e869b0656192a013c941099e0c8437b869b0d462d3462a84dd004e05d415140278d421a7449b84c511d217541dc82fd02ba056c013806a86430c84091817e88631bdc21886c08663118c4a388a7066223fa231c94b05f6100437b869d0d3615c42fd85b7180621044238a0f0fc2198c31c8375169a0b3c2ab82e10d820fc4231800f02c10bee263850712821afc23384f1128e0b8417d894b0bf61c0442b8a431b76229c3db893a85f7141c4a084f105c21afc4a384c708320bec49d86d50f25141e37b8443095d123e2728558849f0e2c12742fb85f61a7434d83750c2a23a4276848e85f7138424684310aad04ee09d82fa8a0b04ec283430182760c02070c13b01c10e6609d850480db04ec03640dd827603720abc157073105760ae839882b305641cc415f82be0e620adc15b07310be617c839889ef13dc1cc44f589ea0e62272c4e507310186030839880cb01941cc40d381a60e6206cc0d90731053e0a7839882a7054c1cc44fd89fa0e62178c2f107310ba6174839885ef0bdc1cc40cd819a0e62031c0630731019e033839889f713ec1cc412b82560e62092c1250731048e0918398824304841cc412982520e62093c1270731156e392855a8a671c9429943338e4a0cca297c7250a5d195e39286568a631c9429843758e7e0dd2325c74306e919163a083748c871d141ba45238a460dd21fac3f506e906ae0d583748a5314a41ba4325864a0dd2193c32706e90c7618e837486370c6c1ba432986520dd2195c32b06e914962928374836706cc1ba431386260dd218cc31906e918fe39d83748c431ce41ba46158c8a0dd2034c06906e9183e39a83748c0f1cf41ba432386460dd22fbc75306e917c63a583748b5b1d3c1ba416b82d60dd22d2c6ef06e9167e37683748b031b141ba45778d8e0dd21c1c6f106e9099e3728374848f09ec123419384ce0e0a0a6c14d0ab906360c9818c866f1aa44b541f5866e07d20e7c149039d15d652988b0828704540a1442d8b7a2f3215dc42d05750af62ff82bc8a9b1b543974535801a14d2287c6bb0a1d121e35d84868a6f045453c451f8dea282a20ac6bd0829146e133862c826b09fc09a426984d2250228cc2650d951406251872689d705243c444e9801a1e1a144c6bb051104de307813686e706c4481400f812e003a07fc0ff173225a2129c25306e5123628d837489131af427c85f088ff1afc1e0865e85db0bb41cc443984b605240ea43f78a9a0dd2158c51f06e9046e250811a845b099429583468037132400d414d87ee053208ec22d023a0ac21ecc8b9002e24421b7c8b91222005c4a3420b84161a0216bc437093e138423642b9894634b20b0c161073108ee0e0823b00f507d62d98335083e1a2a096c1f5025908de20e8d48846313ac1cc421989d20e620a1c7850c4a184c0a142118a321f92079c1c10d050076024801d01e60bdc10c40f3873203cc11b84e3003a12ec23f87770422005c6e889110306242a10cc3d90039084600e82eb0421060e063821881e711fc11b84e30eee012416b849f0aed007647f8231030603cc00e836b057212a41c6848c803b007423f823709c61ddc29b82318306127c0244183846e08c428e804901e6007423f84e30306106421c42b988fe08dc2718777077e0dbc2ba41838eee1ba432d838d0aee251c4a0818306d61c6434f856c846311fc118823681e708dc28c843b0d9a012407984990911079e0f281e70ed108de11b868f08fe0ae424e836f091f104c2ae8431893e229a15cc237128208dc15c801d08fe14044748413128e196c0a48431091d140600e823708fe0ae44a081a50cb614041db44f38a16167c0b4838c857308dc23f87770d76186401f803b09e612743b882b9184515d623f8621003a14de32d89410a0310c44a344a589321772218c183114d08de13a8236857311fc15c43ed89321a8434d852116e50f6623f8cfc86cb0d7c1b283670ebd0ae620c808907d9) (ReplayFast.packedGroup 6 0x340c2b0857c838b048c0c981d702c102262fb80890c5a05440e24289861a0b9c28140298052185a143c6b109b109fe132814903ff0fd40ff4275806211ba0c1c4f1093e03540c141ed84fe07b201ac39b00690836095846302ba169c10682c284ab0c4c322424989c6084211bc5a9068d03e607c855c842f1564012868684170e0c103c16b0c95019e27d806702c107fe034868902a2107c0e241fb84c6026a0fbc57706460a8a0f5c3290541048e1c183270245064e1c183250325048e1768123058d075e030808283a3029445341cf880214e46cf41c582d601a404d803b0361057e2918544827b009431740d980ca036435b86a3035a096c111813d11020e2c15f800b0432057a0dac0690c8906c603485f70c89066e18c83f50689034e03280d302c1064e0f582c4831f01442d3418382960b2a09cc6bd05de04e20bcc6bd01aa0be461885d882731bac24483ef02720fa447440fb8926046c07d414b963a058209bc01d0cc903e601280df0d0e12dc298860681eb0c0403685a7083e0852045c6af0b4a167c32882b10b02121424c8d4080b30ac42c08374804b009433885e10c72022c1f584c7003a016411687b1059e0c1403489170a9a2be462a40f380a2026a06dc22d003a0c4c04d8301083e085c10a409b863a0c6c041405b8ba210642958a5e8053128c07a4025803a0524012809b00b614ac33c867b09de229c07a80db01e6014401481de81eb015c3ad842f076503ce45384f301b6170402880a880b7026c1c580250292022c00e805b0cfa107c2a5841909e6036c1a383450b4e03cc2e088a306720c0439480cd17fe020a079ccab037e020c0bc840d1145036e27988a701b617040258111005a077a06dc0db021603a40768083071a06fc03d40db819e12ba02dc149003a1a2413285d3114e016c06f817b0a420254087838d039d016e02d88a281370074045891704d633ca02cc1d7095d00960a483eb003a18743068025036216440d4858f00b214ac1328347068a1a2420f85a7060213942788597002600044024059895e229c24f818f07cd00961f581490c1a1874045801d01e6077c0ec81bb00b214ac01286bf095d00962c5802506a2026c0094059829207640dd81bf03be00fc00e868901b6151c20f854b08320d14041817902ea03d403886ab0d36162c0128059119a0d3c1a840f58ca20e3425c85be81e7183404583eb04ca036e4b6801d0135022e1f5801d011613a4046825b0ce21a5c1e7409b89c212ba02cc68903be107c02c408d829205b40ec408b81161e9c109826507d6007427483cf001a14b40b687510621022e04583eb011a13842748d40811b0074257408b803a005c257801707d6138427488e880b7127c25740418aee0c64325403b82d61ab42d2859f0ca201c2003ccff029200240b5875904ce01a432283d7063a16a418d80830c5a00ec18c83750d12026c24081df000e00b424188a280131d64046808919fe0bac1eb80091556016c0208cdf14c10106044800d049201040058651002618a2020c04103fe04da02dc009011a02243ac805b0b5218b43448083011206fc03d83a309d5016e02d817906c1016e00480f30a7a33fc1eb808d01121d6402d86b30d5201c41b083350d120e841d18481081a022a02dc6e901e625441b04009811a0224004867500b60e8c0e881dc80b703cc0e0808d001210740418411034a016c00586e90cde1d6438c86a112a219d41a2405b81e61d64004866f05fe0704046841d010619d420881a50a7a33fc17b83d70112016c06d80f5002604bc374843f098a05ec05d40f58eb2023404480f3034a0024208866f01ea00542d7881081eb1ba41e38719037606d206ec013025e142206dc0dd01c2004419c8c4c80b71af438c86e9049a004c1e684a101b5002607c8cff01ea1c4c385861f01e60bdc175808d0112002402d84a11921016e614808c801316bc0d2865100b607440cd8437078a0e7c35c80ad01b6002414140f9811a16bc07c81d1078a228a07cc08d0b5e03d43388cff0e261c2c30f81c1034a03cc29e83d705d6022400e875903f6064c07c8c4d00ae352c24040f9894e03e40b487d281f3020c25381690876149c07c814a81eb1d641a940f399fe023404487590e2e03cc07a835281e7095407940f588020074046818309ce03d427c808919fe131c1eb82eb038a07dc09b8c111002002c32880130dc2154c40885e508c220220e2c18309ce13e413a801483070234044875919fe1c5c11b8183050e0ddc10388b31216105c0e24207803a023467f82cf05d60bdc0c1828903320a1c1ac80890eb21c5c11b80c714ea1fec5188291020609b46e881c51149060e67f808d05ee0f5c17585af0eb2242c48888fd04de060c4514195832a12d403c41fb87522f9c1d840f981f20b020dac69f0d3601ca07ac0f505e215ea09cc6bd184102363ac81fb0d7a04e425d83d7011a1d3209cc1fb040e06d409c403b803a045432e86190076143c0d2820a840f1d6413a865d07b106d620587590b7636ec0d0884b108228c4548820705d6029c08180bd04ea06d420a82a912da005c6a041b584ea1af43ac86af0dd21c340da870b08e2005c1a983dd12d90aa635e84e7078619fa103c6bd0eb209d410381b505521c72103c6bd0eb2005c339871f0e3a1ba4103440b8eb211120fdc759090e)))) (q (q (q (ReplayFast.packedGroup 6 0x15dc23a81d30b7601a40b681c312761bf42a7832f094217cc5c1415386de00c430281d111fe06cc02b838f02da0cac14f413d80620dbc4a685b70bfe15bc0d0855482271af433f884d10be11c202cc475065d014e4fd835f05762a443c184d103ad00c602c803103e60dac52282c28063044c02c800b06de074460188470fc211d445389410d7a16dc133816b11fe02040b680cb0dfa24ec2038053065e18e40d586690cc627cc12085ef0e32183c26c8ca700622132029c16d02d61ad40b7835700a632fc2b38082808b275c022411380160dbc2db887d114e1b4442089fb152223fc05285770172037e065893a81b70bf42458ab6819705b437e81130c9d02e62db835f174a2d0415680c9051a112202dc40718ba0cc4331405980160dbc453894d00b607cc53d805909b60b8447f80db1ade1b6c48d83230a85016602d8a7b03e6229c02c8941129a02e448d8d1d04de1b6c47f81d10196036e2dd8c36819711d44a088a7126e21f43688d6f107e212c42084d714622a4450785f5099a1e3c06d893b071a0a6c3ca8363069a10cc0ce80cb0521036e25080570ba21bfc3be83c901b32bd42f940b994f607cc1c182ed01b213ec10c88e90a220e2c30a821f0bda018435a80b881b30bb406a81c501b20c5202dc94d0bf616dc47f86d11082283c22d891b0646188a02cc94d058e16dc043402180d201240108374809305ac0da40278aee0062007c6b3086a1152005c00b003a099c00783f50092005c013849f0b4612742ae83e10aae148c158814d0cb21092013c00f00160fd4133802700b60d12013c00b06de003c18e83f5009203f406d82f70c6a005c00e81f304ce009c12485810562126402c82a90f021c540d587d2804f005c0a681ff1216009c48240db87ea307404d83f5068102d62a285230c95022e1fa81f702be07aa020c36f0b6e07ca00ac6770fa5002e00783f500160c640cd85450a460a1c020400b922e002c00780150c1607ca031c23517ad0056005800f002a0dba02dc5450a46081a00ac5b707ea0d1412082570a8a148c321863908f60d0441882cf1522283c05a400b80160054007809b06260fd41808c1c802b003c13f805b001e026c18c83f506de07cc2db85fb002a307416780630932228a031c5810aae1e0406f84c708021c0442c87e10cc618e40458374802b018c0a788a28017016c007809b063a151418d831906260fd41b780db02a607cc0f2841f042e15642478615098e13d409e84f1001612cc42180150026146436d82d90c8e1f3a0a9c24b183a228c07cc499094a054c2ab40db801e0fd404d82f31839016e007809b06260fd460e805b0602016c303848d001e026c1fa8c1d059e0c4c1b780db01f207ca0a7c49f0cb103e636480a681b70c742a2809b07ea107c3438261049e036c6a0406386d2242a02dc00f01360fd460e831d0a8a1884303863f05620c64189824b03e6107c02d868701f2018c24f88a280c70bcc2a286c109523034031814f079e317c2f180fe8497307417988a3029a228c112c0ab04171b8c47e41ff87b622d20fbc3f5041507ae174834283cb16d40ff419382d6167c0d5864482e713b4187410589e2127c06a82cb0aba04141ee83a71111055603481490d11053602b84a318a60252091c63305a503462db8c8e81730bb409181930105003e00788a680a715dc0f5400f801e127c47f8081006601dc03e832905f60f7c027ccb90221012e06a87b6801f250447f82d30856003c1b78053129a00740f985b7029a17fc53382670342012c16e80c7009e0b04169850d08f2039404a404f900603443ff404b91fe0b4c23a8577001e015c2518053129a299c27b804d0aae15740548c97194e1234207841b088223a417d83f8801f0dbc029894d003a07cc0a68941127623fc169800f004f06840b9400f85a611d42bb894112760d7c00e81f314ce099c27b81a109fe2a8440980bd01922e1c02583750c96155c2ac832b0652003c0b6808302b201441ff80b90212013c01382930d71012e169842b0aee143423c816d01ca1bf455b81090096201a029c941029a0dbc37b81e507ee07cc0aa893b11fe02942bb8c031082283c2e58279199a07dc077805283cb0dbc0a686050dee250447f82d303660a3c02b84a30aee1d6c64b84af05fa15745d1841b044906ce23a836f12760e342dd815506be252c14d85b0829b092c4a6826714ce23fc453814d12821e14040849f04f90536125894d14ce23fc2bb88a703a2099c1b781b312760afc125894d14ce229c1b788ff03a206cc49d84a304ea031c23a82670a4612344af81e50e320bec20d814c83cb143402b84a3098e151c60d875b070a10bc1d541b394ce09d42bb8267072632243f8816d170e1bf40f2877105420dd432581b30656020c02885670bb6201a150c42b0aee299c286848d08f2257c07282ff054909d600e8a6704ce0be427b86610e3e1a8c34d86a112be123426283750c96155c2ac812b02ea06cc251800f065a05840b6891c8497229c177849f11fe15dc040803300ee01f412581bd06520bec15083df04ea329a0f5c1bd03d508765cf821c85e305b423342ef9282096647f88a704b20b1e53d805e858701a41db425982aa24ec02f84a300ae0962160c577057f0dd4325850103660cac04142a994ce0ac42ab42a3809222fa0ebc35f0b76) (ReplayFast.packedGroup 6 0x1be441f88411092211c5238a91101e1f8467382bd143e0d54114835d080e173448f8c5d02ce1d9c4678760807300e4048808f1276028c482408f811e0254051c017054502564a68941093a1af41f888a70102043416b8033057211ac234846d0b0e15e435483df036e08fc0c6408f91fe245c48583f3093a0fc404788a2812300e41518091015624ea048c2a30122005c45380e7088600b432d8041014a193c25180570fce1b441c2810f18ee20fa048c36f005a196c02085ff11fe245c45183f3034203f43ad8491017a14ea01cc095007225f40ed89048073025401680050cb601041b785ff014600e407780fb012209444d740fb922e242c07d890c81df0b4c077403986de00b42ff80050342196c020851318061be441f8841108e173c5c38a4715221f8431e8b0f0afe0d543498477095600e2077c2d10342245c368805d02a5028e082836f005a196c02081a10bfe0014368884115220af41ac8ce7107e2e1c2e6801b0eba1f6c1c38c4505a608ba017c34b0936132c0178a82812b24ec1b7802d0bfe00140d0894d0cb6010407388ff001a05b404a89410d7a1b4445386f9107e1284040816f148e13f41238468812b00b4002865b00820dbc2ff86d10df220fc4208a910afe157c13882771285023e08d80950efe0532044c2390cad012e1138332805b00b40258089011e1bdc0f988a711461e9c3138300811f022401682a28113012c16e836f005a001404786f7158a21440f98a47011214ac116826502920c0431587b10fae1a22044c00506de0b74044408f805a040409b81f2805b0014025836f03420b7407786050daa136c3c981f30b9a0a3c09d85b5011e07440da81d105a202ac250802c811f1b54320885b101e136c4288a470a2e2e1c3e685130bf2023c01c83d106160ff43c880a3105100b61328a8300ae3134016848081df07cc0778105914603de04888be809700141b781810daa0b7c5628851148e07cc02580f7114e228c0068265029205b4123808d19560ce207bc36f000a0b7c5628857148603dc29581b3020a0b420d9c0010c2e36ec05540f7800a0dbc16f808991fe03dc044404b800a06041b782df158a215c5218dbb03e606cc02581b58606228a025c1b3000a0dbc16f8ac510ae290c6dd81a110a2181405586d1036a012c16841b5800a1b541b784d30b06062c2b98285088d06ce002836f05be2b1442b8a431b76229c47f8089811224ea0c0c18103e6002600288a7001222fa0c0c1f303020074033894c830307cc077c00501de057e00b8009122d03be002814911fe02940b6800d08ea285c110891b01120e342398535060a01ba068c42b0da2280441f4089801a0524327805702be0ce41c780ef0675019e00b8045922e0bdc00f4021843213040ad400b8b021694292864a800b0604022802100160dbc00284db00ce0b8412b80d103e617dc04486db014e0c4c173833e81130b8426d8793011222b2033c18106de002c010804509b60b8406881f305c2136c2fb825d014e1b6c3c98089015500160c086f7008a0084005836f000a04f42fb81f300ce095c0d988a50db61f545be41b385e60c4c19e406783e6019c36d808785aa2df2033c2f3010e0bcc0334087924e0c4c28140678a060354025809b00ce10840308214800b0dbc0c080450042002c002813d0bee021c0f940058302011401080050081066e0738c4c830300840c08665117d06060228021028316b431a408980d2097c044413d85e6095c1a3404f892a013a062c0690189016e0b585f700d2016c180813c818b0994044405b87060952022c04506de0684010805b114622fc18c860505be065c02081d280b701141b781a10042016c02081f30bfe1be433280bf85be2df202dc1a10bee01a402d826501120d1405583190b76245c30281d280b70b3c67e40458336008400382670b5a0b74020836f034205ac00581f30bfe1b442e6884b1082212442381770f5e2a4440787e1018e031405f8349057a15fc1aa856303fa01140c081410e0e090c102404580b601120cdc0490041009e01388a282ab0c4c1748340827b0d0418e823680f3005c32c405985be1162024c5ad05ee00c61a081fb068d0086005836f0062008449d8049114e05ac20385ff0b762a4c420884715221f843318639034215fc47f80a50abe05b402c4049914e07cc005802112760dbc2dd8079006204ec4a682670be201240b5814900d20dd40be85d302aa05442118051007a23fa010c0790062002c1b78021114e16dc2ff813d1282300c0b7c5b70bfe068416e815382ee02f43db413d89aa1b4442089fb0f060d641a587ed128504ee30282e309b630f2010c8a700ae07cc010894d02a623fc4a080810f6900860f980790062002c13385f102d601a40f180490a360dd4010817d01060c94113813b0e3901e6453836f027a00c40d080790d7a13f406a8431128605bc4a580410bfe300c47f883f1082211c2bb8b8715221f8415e857f02da0d642af832f08d611c431c84a1066e198c1ca893a80f30dbc01881a1128205bc4a580410bfe0804368893b1082211c02b8a910fc215fc0b580e70abe23fc0b681dd0e5601e20b7c8ff014a11d40b7838d05e105be09e85f104ce015c024832b071d057e0dc827b197e177a09ec8a7129a0dbc0188605027a07cc2b781a102a6250406a88ff014a)) (q (ReplayFast.packedGroup 6 0x4fc2eb825703be03cc1a2400f88ca000a004c31301150016523880f0fc2061a001c003126e001400b88a8800b2404001c003001e00141688940800b00cc007802310fa00a40028009005a003401a801912360294370816d019611d4289893b071a11cc36885cf107e21244238639148e203c3f0836d030e252a01ac00d000a0024014802d06de253456d86d509b61e4c06f40338046005c0074023804623fa00cc6bd005200b400c80048047003c0168033122e00e40f98005005200b401c80410da2211c3f08849101e1f8c41f8a4707ae1af443a82570012008c4828187121a10d424a804f01ae033c2cd881100ba07bc021867318f610b2019c029000a0024016836f0daa136c17087930156008e250804b1506033c2cd400f9146003c45340198bce156c09c400f81ee00a4002800906de1b5426d82e11bca1e4c18180408013000c0048941005200b40028023001200a401a8005129a1b5400c8003128200b4006816d007a035405280cb08ea144c49d838d08e61b442e788410c72283c197836d001e2d3434f894b059e00ca01ec009114d00d6004894d06de17ec4a58019005a002412d800d02da0524453843903b21bf40d3880680470be427e86bd106e0f4c2ad401991fe002601a800d0012005c00c4009806a003401682f300520014029801704ae05b42e38533007a02342748149032e008c0d38009077616cc40b82a50162118a029c003063d00d601a805311461af427e802d05e603540b080d300c22c7433f84710d5e0ee2030c0d50d7a13f4250824d02f211a2029c003121500d6002802d05e600a400f813d0cb614ca019c36f0bf600a400286d5080e293c263814b08e1002627d82191a81000e014844300660024002836f005216dc3688849101e000c26a807f108227ec59380c1152220fc5238631018e1fb46ca8bcf0a2e00d42e681471466029c31381d0806b0dbc2db800300521b4426a884113f6031c22983590fda2ee4451822f1209000e001836f005216dc3688841152227ec01685cd006a229c05280b9127600340654035800600cc07b8017000723fc002836f005216dc368883f0b9a00b402982f910822a444fd8a47031200d43708a33142a240400d8061033206744518503060a0acc398804b182a000a030c00506de00a42db86d10b9a00d44808061005a014c17c8841152227ec5da88a306b20d7c28180ab060a01bc117406180520dbc2db800500361b843688841152227ec41f80c301920a3450f897306ca17a201ac5cd005a014c17c806100c6066447e82570b1200d44b682310256140c23185a680c70dbc01485b70da221044fd8a1d1b2a2994548884b146200cc0168a1f176a113c3ab836704e61f2c172829080c31734016805305f20a34451836f005216dc368884115220d2406480c3017a27ec01685e906be140c48288fd0b4e01846c18c5f0ede055a029c0330cb600a40028533005a04f44a640158e3a08c400a4033800a1b54221802906de30ac029402980520df4016806304b20014031803306de00b4080894d09ee0be445388ff03a2019c23a842b1806246c41f86e1148e28042af816d001a036c19781610c720194030872f194e0c142d5406785f21bac0f682fd00f5018e033802d0146018a019c077006600a418f407780ee019c0194077854600cc033802d012200ca031c08f122d012e12b819a8067229c0148941000a00cc08086d509be029406382e1144500ce453802912820dbc01688ff014a031c601884b108228c44fd8ba51276015c091807d054e176c0cc81ad0206201c48d80eb0ef500a601480870066015c1f888ff01020442019c3f100ae02a400b802d04ae166c0cd40298052021c025836f00c6001436a86f7093e23fc0408033001a2df46668d1c80c723fc4a6849d005a127c03182af0d7a0204019846d118e00340b6807700fa0f7c3c28c69001d018e35e802d12be10dc031404b8052021c1b7804b012a001436a8c56812b00b4048c665011f0fcc31a408785460014014836f0daa00b445188a70512021c452407b82c2056c0328126809700b417981828053012c01488fe8097012c24f802d03e6096c03d85d100ae12c43be80d9076501ee025802903e60b4c23a838d093e020401981bd0292070403d404b914e00a60f9808f005214ac016825d093e05cc12d8345002e10e41c0802d012200140b9826b12da155c28e804b097d02461c581a5076d023e0f9802d11461e9c12d8149032e023410981f480cf00b41b44053801200b453d802d00bd00260f9802d0012268c4a083d704d101161908484801307cc1b7802d001236ec42089fb1772014c45382f3008a171c1e988be80a70dbc6dd884113f62ee41af81f3005a173402985ef00ce253405283d305f2326c1564009805a29ec0f98009000a057c49d88ff00ae00f2029c36f0b76014a001cb41000a1b84016836f000636545da81a30ed101760dd849680731d6431a402d86de00b400280390daa02fa01cc039011e0a8c047836f005a06841008091002e023c1b7802d0342080404882d1093e0e4c32d80410bfe245c1f9805d093a1af42ae8095029e36ec6718d1f02ed025662083dd0da502461c9894d128223fc04080a5093a127c01984750b0e230c0de838d001a0dec26c408f86de00b400281a10cb601042ff8dbb080e) (ReplayFast.packedGroup 6 0x4636a80ef0dea10ec0b483cb007e00b42a28023002204cc0b38195098a0b8c54f82cd0a1a064442840318dea0f2c1df8003007e02e402086a30ac900b637a843b12a203c4293813102fd008e07781030f7a023a010c8a3077e00660a580030031007e01f849b01ce0a5c0e680d303c208f4078865715d635ec041401981de095c09f810306fd003e01582228017053c07540038162000a002c0b701660564084809300d5000e47f8003005a00142d6800b093e02fc0a1400b800a002c00185ad02d6001c00c8115005a00cc01f815701de01f407e8049071a0364039806d00e2108411e82150356026c04187d30a52192a005c005005a125421a80a3000616b40b5800700320454019815701de03f402480d9084201b410a809b0016064c3e940058006001c0168005093a127c03283f30286157410882b70cb2338a002c00f0006001c00c802d02ae07cc00285ef00ce007c43a8901121a23f448285130dc2101c2de8a930b9e01bc41f8849108e18f41848a47101e1f842a08355030e1d9a00fc0ef000e0454019803f02d218dc00f828300c60082002c00703e603bc0168157006600fc07580db013a03242f9801f10ea240448689050b7a2a4c41f8849000a211a00fc02d019e12540b4801e8043142c0dd86570466076200fc79d060e0e72007c003022a0bac324800f000e0064016803f02ae03bc03e80fd071a007c02980670e1e1084010806d042a169c046803f01de01f400c8003022a14fc2e4811101120b12010c11501aa044c0108094803f00fc077807d05d60454016803301b61c8406484e708be0d4404a8079050204b2007c02d007e12540b4843501ba028c0074019828e000a007c02d007e12540b484050089000e05888ff00060064007801f005a0fd401183010061003e00f800300b6003a00cc01911fd003e1c1816b006600fc077807d00a2003c0d580630fde1ae42e48281012a0ef422b804280b70e0c0b580690292014601f8071005a00cc0ab807d0a1601441c64019922e007c00180d7003207cc01681570416241200cc16b005a00fc034814900e2055c1c6805b0031035e00f800302d60e0c18981b1005a055c0f980d7022e03a642b8a43152602aa06bc0ef005a055c01f82e900320cf41c680d700e2072400740e380ba01dc40f401f8006007c47f40dd806610dc28f813701460f1a05fc48d09c2155a028c6090c6d007e0b5802d006600fc077807d029e095c00f81df03b210dc2d28051037e06ec35c809b01060f1c05b80b30a5205fa058c0b10059000e01680030163057c0ab802c80072404001409d822a00cc27e82f70e4100b64518033005a229a042c0ef007e04aa032c49d0066027408d83f101e6019c1e6404f8a4a0dd2001c8ff0006245a007c0ef007e00cc07580650bc2013c22b4003801e228c01f803303e603bc0ab8003120a16f4025802305c230ec5a6404b8a662a4c28a88410482283c6338346803f00cc03280bf0129003e0a488a3007e00cc2e6807d0272003c03187ef003e112c24f8144803f003c05380cf007e052403e80630fde055c482803302720b7c13281610daa007c54f84db10a2216c523880f0a2e012c28283cb096e021448687cd0a2633c420485f906020aac1854085892a05a407681e88097136c36a803305ea11c4486804b0a26038c0e7858c803f029c0678157120a00cc09c82df007e052403e81610cb6180c00f801905d2243447e8097010a08644b680fb0516072c08f408580c61fbc019847102b2012c0424097814e05240588129021225b40e5828a810b144c13286d500d6021462f809701ca1a1431c872d0b9e21a44318867041e283c3f5880f053211f43d083970a8206141848162801f09940198139007e052403e8161001e043c03281d903be1ca421b81bb00a20d440358083019e03a442a80dd025e042c358845f12a205641808c74828b0994053822d0f6202a40c78300825703ac0a28064804310dc174812b0042223a0b3c2e90a7d04de37a81368007104c001416188fe000a0a1c1430005057e3fe8002828b0514001415b87aa000a0abc2530005054e3088002829f175c001414d8a5a000a0a5c1af0005051e2618002827f05c4001413b8d86000a09cc3a5000504de2b48002824f1144001409d813a000a091c1c70005045608a800282371dac00141118f82000a087c76d000504362148002820b19340014103972e000a080c653000503ee5b1800281ef1d4400140f38712000a077c13f000503ae1fd8002807f00fc00140df852a000a06dc20900050366287800281af0ad400140d383f2000a065c20300050326642800281870dcc00140c193fa000a05fc5a1000502e66118002814f361c00140a5919a000a051cb5d000502565b28002812314dc001408f8622000a046c2c90005022e6748002810f0a74001408196f6000a03fc22b000501f65ba800280f71834001407787ca000a033c613000501962cc800280c706a400140618c36000a02ec3b50005014e3128002809f0de4001404b8b22000a021c593000501062ce8002807b187400140398d76000a01ac371000500ce35f8002805b000c006852d05b500a630085bd1879008e0018253007e04fc5ba86bf0896006435487ef071a06ec15a4019800605a424a80d5060e042c2ee854501da06fc18840178006))) (q (q (ReplayFast.packedGroup 5 0x1a0c01d8010803701c40348019805207ca008c04f0031002e3008058800b23fc0028007022a00e400188a3028e07cc48588751202008c486800b01561ecc54984c70992135441f8849108e0bdc40787e10e4217bc010400b800a000c4518023121a2404485800701e6002c17582f711fa1fb43f88119003d002e00280070006228c48588751202008c48680f300220e4c0f980ef001600ac033896c802307cc368801b003e20fa005c057007200fc08280f31202000c48580ef028e001c256801f0fe21fb41188b39001601d466d8263014e004419e401f80ae0e4c289842b03e62e1c6228723070a007c0728a8909a2202c40689fb075e28ec58184268057144c215811500721c8406f84c706b2100a011c90110ea000c485800703e603bc0a3803902d200bc05585bd1526101c00d883f1096211c0428189148e28c403f8199014e090412280a1087a049c1368281092223f414886e1142a031c17b8a27023900865c38513188a1c8c544801f0b7a101c62e8355045205943b3401f862e0e1c31d87c28023059c199400b80d6020c092815c800b23fc001800b0066001400885ef1146245c017801903e6012c055401980c201ec4b6401182d2002c00188a3005e245c07780190156242c47e8001008e1b8c42e8857122a28c43dd826502b6040c010801f018e00445af401f81da03bc0668c5f003e020a010c8110376023a00fc003007e10f409080bb02b21a8c0158042803303bc48b88a3005e002c00180ab05be242c2698c551a1a215c2de87bb0bfa031c0c5801194ea06641ac80408017001400180110016242c48b88a3003200c448b82d511f90066173814b001d004602e807712d9002e45180050022002c009c00301de053c12b813f0032076401583c10439002e0b4849b039a002c3508044802300141738011001f000c0a78257001e04fa008c2e700161a7409a814f04ae04fc061821b006a0d440f88012800b000c1df83cb114600842f7802d08ae00cc0a484ad0796000c0b4843b003e245c132802302060284076801105be2d340558dd110a2215c4858875120223f40c487bb0002001418080c70ad631d4677819f060a0d6c0f38b44800b0efc0668129000a02ea008c0030502059c1cc801080470994011402d804217bc451803d122e052c0f9804b120900864518003004200b4019c90b122e0b7c018c037121900b61e583bf000600fc0b4843b003e00b448b80ef01721a8c055890b11fa1b8c269891504ca040c011837f01da01040cc8bc7017a031c04b80ba805b0f2c21d801f077e000c01f86f5122e03bc05c86a300220e6425e82e90062159434a8cc906fd) (ReplayFast.packedGroup 4 0x2f45418b04800f001429582650d9e009430b88a2800323fc002800100160fd4004827f03e6228c09e8225122d000647f800b000a001c45189170026000400781f280030054000801301de14ac1168265068a054c0818011071a08ec199807502fa05d4035855702b2033408380a703bd0056001890a802703bc001803f0026095c0a782f3027a140c1c881d50196029404581bf00e20ccc1f6838c802305a40ad833302fa03e2003c00500160ba400388a3045a07cc48b800f8daa0b7c30080e90df5001e174800304ae003c02e8077000e038c02f84b28017001445180ef0946015c054804d0b86018c379400785d21394106400591fe00140058007122a16b40488003121600e40b58011120a2a4c2de8407109621040428015146227ec0cc84d5018e328c2264011804e004400ac5ad022a00e40b582f70246055400a4011807205ac001803f020a00bc02b80110212038405680af024d00462d68115007203fc18e817b0c95002e001800502d600fc077890b122e134c451836905be0044486800b120a0e3400d400b88560da400084d301de015c06281f3001618044288857195e2e1c3dd856b055a28ec1ac80bd021203944658ad102b20e143cd83ad07c6109a008c0031216228c1b482df005e241400c80ef02d601a42fb826502a2)) (q (ReplayFast.packedGroup 3 0x299c08a82eb062602d41a14009801223fa005c063010100260028001000e0fcc001801d022a00e401f80ef03e6036445180fd001202e4033890b012224144b688fd018e16f43688249020203444864009800600fc08284a300ae1d6c05480e0800f0fcc08a803909ee0bdc38e4001800e000448b8003000a228c47f83f504fe242c00b81f3018e137c3d288570f76290c5e18a93121a00bc4824007922e23fc00082e101de000c0028007114602ac48584df06d2343400485bd03e50026295826502a608b43d8810301e9001e36a800105c2000c002800703e6228c0a5802f0946242c300890d0012137c62340098006) (q (ReplayFast.packedGroup 2 0x15c0864003914e000c000800d027603dc0b680ef0b66021c04c4003914e0534000c8ff000a000400480070282299c0b581150072000c01f80ef01b2003c008831d01361514009800b0172019c3e984e3091a03041e3843f150e049a009c10500da015404f401194ce05ac08a80390c96064c24687d2801f) (ReplayFast.packedGroup 0 0x800302be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368220 : (runProg 6 (evenMask 217) (s2368220,get4 s2368220 0) p2368220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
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
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h28 h44 h51 h58 h59 h60 h64 h80 h84 h90
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u28 (R u26 Z1398 26) 28) 60)
  have u32 := (R u60 (R u28 (R u26 Z1407 26) 28) 60)
  have u12 := (R u60 (R u28 (R u26 Z1410 26) 28) 60)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2368220 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1098,Z2011,Z2768⟩,⟨⟨(R u71 Z332 71),Z3914,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1280 121),Z2201,Z2906⟩,⟨⟨Z574,(R Z4036 u27 27),Z574,Z574⟩,(R Z1551 u90 90),Z2376,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z762,Z4114,Z762,Z762⟩,Z1761,(R Z2565 u58 58),Z3351⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3806,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1127,Z2058,Z2794⟩,⟨⟨Z387,(R Z3941 u12 12),Z387,Z387⟩,(R Z1389 u92 92),Z2264,(R u121 Z2933 121)⟩,⟨⟨Z626,Z4053,Z626,Z626⟩,Z1591,Z2415,Z3209⟩,⟨⟨(R u26 Z882 26),Z4136,(R u26 Z882 26),(R u26 Z882 26)⟩,Z1849,Z2627,Z3475⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1182,Z2112,(R Z2832 u51 51)⟩,⟨⟨Z447,(R Z3959 u12 12),Z447,Z447⟩,Z1493,(R u101 Z2317 101),(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z663,(R Z4070 u32 32),Z663,Z663⟩,(R (R Z1655 u80 80) u92 92),(R (R Z2460 u44 44) u64 64),Z3259⟩,⟨⟨(R u84 Z952 84),Z4156,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u101 Z1892 101),Z2676,Z3570⟩⟩,⟨⟨⟨Z287,Z3881,Z287,Z287⟩,Z1224,Z2156,Z2875⟩,⟨⟨(R Z491 u90 90),Z3979,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u26 Z1519 26),Z2356,(R u57 Z3118 57)⟩,⟨⟨(R Z704 u80 80),Z4092,(R Z704 u80 80),(R Z704 u80 80)⟩,Z1727,(R u57 Z2493 57),(R Z3312 u124 124)⟩,⟨Z1023,(R u101 Z1934 101),(R u101 Z2729 101),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1105,Z2029,Z2773⟩,⟨⟨(R u7 Z340 7),Z3920,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u28 (R u26 Z1299 26) 28),Z2219,Z2910⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z4040 u27 27),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,Z1569,Z2380,Z3192⟩,⟨⟨(R u1 Z817 1),Z4120,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1791 u51 51),Z2577,Z3386⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1139 7),Z2064,Z2798⟩,⟨⟨(R u65 Z415 65),(R Z3946 u12 12),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1393,(R Z2273 u124 124),(R u121 Z2937 121)⟩,⟨⟨Z632,Z4057,Z632,Z632⟩,Z1597,Z2424,Z3226⟩,⟨⟨(R u84 Z894 84),Z4141,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1865,Z2641,Z3524⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3863,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R Z1207 u20 20) u32 32),Z2135,Z2837⟩,⟨⟨(R u26 Z460 26),(R Z3965 u32 32),(R u26 Z460 26),(R u26 Z460 26)⟩,Z1497,Z2330,(R u121 Z3039 121)⟩,⟨⟨Z685,(R (R Z4074 u32 32) u51 51),Z685,Z685⟩,(R u37 (R u1 Z1666 1) 37),Z2466,Z3263⟩,⟨⟨(R u84 Z997 84),(R Z4161 u51 51),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u101 Z1899 101),(R u84 Z2683 84),Z3596⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3886,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1228,Z2164,(R Z2884 u64 64)⟩,⟨⟨Z520,Z4004,Z520,Z520⟩,Z1529,Z2362,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z714 7),Z4096,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1734,(R u121 Z2523 121),Z3318⟩,⟨(R Z1046 u5 5),(R u101 Z1938 101),(R u101 Z2740 101),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1119,Z2049,Z2783⟩,⟨⟨(R u7 Z344 7),Z3928,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R u26 Z1313 26) u58 58),Z2250,(R u57 Z2925 57)⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z4044 u27 27),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,Z1582,Z2385,Z3200⟩,⟨⟨(R u65 Z845 65),Z4124,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1817,Z2586,Z3425⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1163 71),(R u57 Z2076 57),Z2802⟩,⟨⟨(R u65 Z424 65),(R Z3950 u12 12),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1470,(R u37 Z2285 37),(R u121 Z2941 121)⟩,⟨⟨Z641,Z4061,Z641,Z641⟩,Z1604,Z2434,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u84 Z906 84),Z4146,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1869,Z2645,Z3545⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3873,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1213 84),(R Z2142 u58 58),Z2845⟩,⟨⟨Z473,Z3970,Z473,Z473⟩,(R u26 Z1505 26),Z2340,(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z696,Z4080,Z696,Z696⟩,(R u101 (R u65 Z1692 65) 101),Z2478,Z3298⟩,⟨(R u84 Z1003 84),(R u37 Z1906 37),(R u84 Z2692 84),Z3620⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3901,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 (R u26 Z1244 26) 57),Z2168,Z2889⟩,⟨⟨Z526,Z4010,Z526,Z526⟩,Z1536,Z2368,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z725 7),Z4104,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1750,Z2541,Z3325⟩,⟨Z1058,(R u37 (R u7 Z1962 7) 37),Z2754,Z3707⟩⟩⟩,⟨⟨⟨⟨Z35,Z3780,Z35,Z35⟩,Z1123,Z2054,Z2790⟩,⟨⟨(R u71 Z366 71),Z3932,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1385,Z2256,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z609,(R Z4049 u27 27),Z609,Z609⟩,Z1586,Z2409,Z3205⟩,⟨⟨Z864,Z4130,Z864,Z864⟩,(R Z1839 u44 44),Z2591,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1171 71),(R u121 Z2100 121),Z2806⟩,⟨⟨(R u65 Z431 65),(R Z3954 u12 12),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1475,(R u101 Z2307 101),(R u121 Z2945 121)⟩,⟨⟨(R Z651 u69 69),(R Z4066 u32 32),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1641,Z2444,Z3253⟩,⟨⟨(R u84 Z945 84),Z4151,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u37 (R Z1888 u5 5) 37),Z2659,Z3564⟩⟩,⟨⟨⟨Z189,Z3877,Z189,Z189⟩,(R u84 Z1220 84),Z2147,Z2858⟩,⟨⟨Z484,Z3974,Z484,Z484⟩,Z1509,Z2344,(R u57 Z3111 57)⟩,⟨⟨(R Z700 u80 80),Z4086,(R Z700 u80 80),(R Z700 u80 80)⟩,Z1712,(R Z2485 u80 80),Z3305⟩,⟨(R (R u84 Z1018 84) u92 92),(R u37 Z1912 37),(R u37 Z2710 37),Z3642⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3907,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1274 121),(R (R Z2193 u44 44) u59 59),Z2899⟩,⟨⟨Z538,Z4015,Z538,Z538⟩,Z1546,Z2372,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z748 71),(R Z4109 u51 51),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1755,Z2557,Z3333⟩,⟨(R Z1072 u69 69),(R u101 (R u71 Z1988 71) 101),Z2762,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3724,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1100,Z2025,Z2770⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3916,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1282 u90 90),Z2203,Z2907⟩,⟨⟨Z576,(R Z4037 u27 27),Z576,Z576⟩,(R Z1552 u90 90),Z2377,Z3186⟩,⟨⟨Z773,Z4115,Z773,Z773⟩,Z1763,(R Z2566 u58 58),Z3382⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1128,Z2059,Z2795⟩,⟨⟨(R u1 Z389 1),(R (R Z3943 u12 12) u27 27),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1390 u92 92),Z2267,(R u121 Z2934 121)⟩,⟨⟨Z628,Z4054,Z628,Z628⟩,Z1592,Z2418,Z3210⟩,⟨⟨(R u26 Z884 26),Z4138,(R u26 Z884 26),(R u26 Z884 26)⟩,Z1851,Z2632,Z3488⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,Z1186,Z2117,Z2833⟩,⟨⟨(R u26 Z450 26),Z3961,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1494,(R u101 Z2320 101),(R u121 Z3036 121)⟩,⟨⟨Z668,(R Z4071 u32 32),Z668,Z668⟩,(R Z1656 u80 80),(R (R Z2461 u44 44) u64 64),Z3260⟩,⟨⟨Z958,Z4157,Z958,Z958⟩,(R u101 Z1895 101),(R u84 Z2677 84),Z3589⟩⟩,⟨⟨⟨Z288,Z3882,Z288,Z288⟩,(R u84 Z1225 84),Z2159,(R Z2880 u64 64)⟩,⟨⟨(R Z492 u90 90),(R Z4000 u27 27),(R Z492 u90 90),(R Z492 u90 90)⟩,Z1520,Z2358,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z707 7),(R Z4093 u51 51),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1728,(R u57 Z2497 57),(R Z3313 u124 124)⟩,⟨Z1025,(R u101 Z1935 101),(R u101 Z2732 101),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1108,Z2031,Z2776⟩,⟨⟨(R u7 Z341 7),Z3922,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u28 (R u26 Z1300 26) 28),Z2220,Z2911⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z4041 u27 27),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,(R (R Z1574 u27 27) u32 32),Z2381,Z3193⟩,⟨⟨(R u1 Z830 1),Z4121,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1799,Z2579,Z3388⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1143 7),(R u57 Z2067 57),Z2799⟩,⟨⟨(R u65 Z418 65),(R Z3947 u12 12),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1447,(R Z2274 u124 124),(R u121 Z2938 121)⟩,⟨⟨Z635,Z4058,Z635,Z635⟩,Z1598,Z2427,Z3231⟩,⟨⟨Z897,(R Z4142 u51 51),Z897,Z897⟩,Z1866,Z2642,Z3525⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3864,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1209 84),(R (R Z2138 u44 44) u58 58),Z2839⟩,⟨⟨(R Z462 u12 12),Z3966,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1498,Z2332,(R u121 Z3040 121)⟩,⟨⟨Z687,(R Z4075 u32 32),Z687,Z687⟩,(R u37 (R u1 Z1672 1) 37),Z2472,Z3292⟩,⟨⟨(R u84 Z999 84),Z4163,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u101 Z1901 101),Z2685,Z3604⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3895 u12 12),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1232,Z2165,(R Z2885 u64 64)⟩,⟨⟨Z522,Z4005,Z522,Z522⟩,Z1530,Z2365,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z720 7),Z4100,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1735,(R u121 Z2525 121),Z3319⟩,⟨Z1051,(R u101 Z1939 101),(R u101 Z2742 101),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1120,Z2051,Z2784⟩,⟨⟨(R u71 Z361 71),(R Z3929 u51 51),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1379,Z2251,(R u57 Z2926 57)⟩,⟨⟨Z599,(R (R Z4045 u27 27) u51 51),Z599,Z599⟩,Z1583,Z2388,Z3202⟩,⟨⟨(R u65 Z847 65),Z4125,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1818,Z2588,Z3430⟩⟩,⟨⟨⟨Z87,Z3828,Z87,Z87⟩,(R u71 Z1165 71),(R u57 Z2080 57),Z2803⟩,⟨⟨(R u65 Z427 65),(R Z3951 u12 12),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1471,(R u37 Z2291 37),(R u121 Z2942 121)⟩,⟨⟨Z644,Z4063,Z644,Z644⟩,Z1605,Z2435,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z909,Z4147,Z909,Z909⟩,Z1870,Z2646,Z3550⟩⟩,⟨⟨⟨Z185,Z3874,Z185,Z185⟩,(R u84 Z1215 84),(R (R Z2143 u44 44) u58 58),Z2850⟩,⟨⟨Z477,Z3971,Z477,Z477⟩,(R u26 Z1506 26),Z2341,Z3105⟩,⟨⟨Z697,Z4082,Z697,Z697⟩,(R u101 (R u65 Z1698 65) 101),Z2482,Z3299⟩,⟨(R u84 Z1006 84),(R u37 Z1907 37),(R Z2694 u124 124),Z3632⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3902,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 (R u26 Z1245 26) 57),Z2169,Z2890⟩,⟨⟨Z529,Z4011,Z529,Z529⟩,Z1540,Z2369,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z742 71),Z4106,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1752,Z2544,Z3327⟩,⟨Z1062,(R u37 (R u7 Z1971 7) 37),Z2755,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3782,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1124,Z2055,Z2791⟩,⟨⟨(R u71 Z367 71),Z3936,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1386,Z2258,(R u121 Z2930 121)⟩,⟨⟨(R Z620 u5 5),(R Z4050 u32 32),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1588,Z2411,Z3206⟩,⟨⟨(R u26 Z869 26),Z4131,(R u26 Z869 26),(R u26 Z869 26)⟩,(R Z1843 u44 44),Z2592,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3835,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1172 71),(R u121 Z2102 121),Z2808⟩,⟨⟨Z436,(R (R Z3955 u12 12) u51 51),Z436,Z436⟩,Z1487,(R u101 Z2310 101),(R u121 Z2977 121)⟩,⟨⟨Z652,(R Z4067 u32 32),Z652,Z652⟩,Z1647,Z2450,Z3256⟩,⟨⟨(R u84 Z947 84),Z4152,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u101 Z1889 101),(R u60 Z2661 60),Z3566⟩⟩,⟨⟨⟨Z247,Z3878,Z247,Z247⟩,(R u84 Z1221 84),Z2150,Z2859⟩,⟨⟨(R Z487 u90 90),(R Z3975 u51 51),(R Z487 u90 90),(R Z487 u90 90)⟩,Z1510,Z2345,(R u57 Z3112 57)⟩,⟨⟨(R Z701 u80 80),Z4088,(R Z701 u80 80),(R Z701 u80 80)⟩,Z1723,(R Z2486 u80 80),Z3306⟩,⟨(R (R u84 Z1020 84) u92 92),(R u37 Z1913 37),(R u37 Z2712 37),Z3644⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3908,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1276 121),(R (R Z2194 u44 44) u59 59),Z2900⟩,⟨⟨Z540,Z4016,Z540,Z540⟩,(R Z1547 u90 90),Z2373,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u71 Z749 71),Z4110,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1756,Z2560,Z3337⟩,⟨(R Z1073 u69 69),(R u101 (R u71 Z1997 71) 101),Z2764,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1102,Z2026,Z2771⟩,⟨⟨Z334,Z3918,Z334,Z334⟩,(R u28 (R u26 Z1291 26) 28),Z2217,Z2908⟩,⟨⟨Z581,(R Z4038 u27 27),Z581,Z581⟩,Z1553,Z2378,Z3187⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z4117,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,Z1765,(R Z2567 u58 58),Z3384⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,Z2060,Z2796⟩,⟨⟨(R u1 Z392 1),(R Z3944 u12 12),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1391 u92 92),(R Z2270 u124 124),(R u121 Z2935 121)⟩,⟨⟨Z629,Z4055,Z629,Z629⟩,Z1594,Z2420,Z3211⟩,⟨⟨(R Z887 u20 20),Z4139,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1852,Z2637,Z3519⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3861,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1198,Z2124,Z2834⟩,⟨⟨(R u26 Z457 26),(R Z3963 u27 27),(R u26 Z457 26),(R u26 Z457 26)⟩,Z1495,Z2325,(R u121 Z3037 121)⟩,⟨⟨Z677,(R Z4072 u32 32),Z677,Z677⟩,(R (R Z1657 u80 80) u92 92),Z2462,Z3261⟩,⟨⟨Z961,(R Z4158 u51 51),Z961,Z961⟩,(R u101 Z1896 101),Z2679,Z3591⟩⟩,⟨⟨⟨Z290,Z3883,Z290,Z290⟩,(R u84 Z1226 84),Z2161,(R Z2881 u64 64)⟩,⟨⟨Z493,Z4001,Z493,Z493⟩,(R Z1524 u32 32),Z2359,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z710 7),(R Z4094 u51 51),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1729,(R u121 Z2516 121),(R Z3315 u124 124)⟩,⟨Z1028,(R u101 Z1936 101),(R u101 Z2736 101),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1112,Z2034,Z2780⟩,⟨⟨(R u7 Z342 7),Z3924,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u28 (R u26 Z1302 26) 28),Z2221,(R u57 Z2923 57)⟩,⟨⟨(R Z596 u92 92),(R Z4042 u27 27),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1580,Z2382,Z3194⟩,⟨⟨(R u65 Z840 65),(R Z4122 u51 51),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1813,Z2581,Z3390⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1145 7),(R u57 Z2070 57),Z2800⟩,⟨⟨(R u65 Z421 65),(R Z3948 u12 12),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1468,Z2276,(R u121 Z2939 121)⟩,⟨⟨Z637,Z4059,Z637,Z637⟩,Z1600,Z2430,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u84 Z902 84),Z4143,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1867,Z2643,Z3528⟩⟩,⟨⟨⟨Z182,Z3866,Z182,Z182⟩,Z1210,(R (R Z2140 u44 44) u58 58),Z2841⟩,⟨⟨Z467,Z3967,Z467,Z467⟩,Z1499,Z2333,(R u121 Z3041 121)⟩,⟨⟨Z688,(R Z4077 u32 32),Z688,Z688⟩,(R u37 (R u1 Z1677 1) 37),Z2473,Z3293⟩,⟨⟨(R u84 Z1000 84),Z4164,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u101 (R Z1904 u69 69) 101),(R u84 Z2686 84),Z3610⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z3896 u12 12),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1235,Z2166,Z2887⟩,⟨⟨Z523,Z4006,Z523,Z523⟩,Z1534,Z2366,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z722 7),Z4102,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1737,(R u121 Z2529 121),Z3321⟩,⟨Z1054,(R u101 Z1940 101),Z2748,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1121,Z2052,Z2786⟩,⟨⟨(R u71 Z363 71),(R Z3930 u51 51),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1381,Z2253,(R u57 Z2927 57)⟩,⟨⟨Z602,(R Z4046 u27 27),Z602,Z602⟩,Z1584,Z2389,Z3203⟩,⟨⟨(R u65 Z849 65),Z4128,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1819,Z2589,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3829,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1167 71),(R u121 Z2093 121),Z2804⟩,⟨⟨(R u65 Z428 65),(R Z3952 u12 12),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1472,Z2299,(R u121 Z2943 121)⟩,⟨⟨(R Z647 u69 69),Z4064,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1634,Z2437,Z3246⟩,⟨⟨(R Z915 u90 90),(R Z4148 u51 51),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u37 Z1875 37),Z2647,Z3551⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3875,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1217,Z2144,Z2855⟩,⟨⟨Z479,Z3972,Z479,Z479⟩,(R u26 Z1507 26),Z2342,(R u57 Z3106 57)⟩,⟨⟨Z698,Z4083,Z698,Z698⟩,(R u101 (R u65 Z1703 65) 101),(R Z2483 u80 80),Z3300⟩,⟨(R u84 Z1012 84),(R u37 Z1910 37),Z2700,Z3633⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3905 u27 27),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1253 57),Z2170,Z2895⟩,⟨⟨Z531,(R Z4012 u51 51),Z531,Z531⟩,Z1541,Z2370,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z745 71),Z4107,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1753,Z2545,Z3328⟩,⟨Z1064,(R u37 (R u7 Z1973 7) 37),Z2758,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3783,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1125,Z2056,Z2792⟩,⟨⟨(R u71 Z370 71),Z3938,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1387,Z2260,(R u121 Z2931 121)⟩,⟨⟨(R Z621 u5 5),Z4051,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1589,Z2412,Z3207⟩,⟨⟨(R u26 Z873 26),Z4133,(R u26 Z873 26),(R u26 Z873 26)⟩,(R Z1844 u44 44),Z2593,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1174 71),(R u121 Z2106 121),Z2815⟩,⟨⟨Z440,(R Z3956 u12 12),Z440,Z440⟩,Z1489,(R u101 Z2311 101),(R u121 Z2978 121)⟩,⟨⟨Z653,(R Z4068 u32 32),Z653,Z653⟩,(R (R Z1653 u80 80) u92 92),(R (R Z2456 u44 44) u64 64),Z3257⟩,⟨⟨(R u84 Z948 84),(R Z4153 u51 51),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u101 Z1890 101),(R u60 Z2664 60),Z3568⟩⟩,⟨⟨⟨Z284,Z3879,Z284,Z284⟩,Z1222,Z2152,Z2865⟩,⟨⟨(R Z489 u90 90),Z3976,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u26 Z1517 26),Z2346,(R u57 Z3116 57)⟩,⟨⟨(R Z702 u80 80),Z4090,(R Z702 u80 80),(R Z702 u80 80)⟩,Z1724,(R Z2487 u80 80),Z3310⟩,⟨(R (R u84 Z1021 84) u92 92),(R u101 Z1932 101),(R u37 Z2716 37),Z3645⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z3909 u32 32),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1277 121),(R (R Z2195 u44 44) u59 59),Z2901⟩,⟨⟨Z541,(R Z4034 u27 27),Z541,Z541⟩,(R Z1548 u90 90),Z2374,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u71 Z751 71),Z4112,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1758,(R Z2562 u58 58),Z3339⟩,⟨(R Z1075 u69 69),(R u101 (R u71 Z1999 71) 101),Z2765,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1104,Z2028,Z2772⟩,⟨⟨(R u7 Z339 7),Z3919,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u26 Z1296 26),Z2218,Z2909⟩,⟨⟨Z587,(R Z4039 u27 27),Z587,Z587⟩,Z1568,Z2379,Z3188⟩,⟨⟨Z811,Z4119,Z811,Z811⟩,(R Z1788 u51 51),Z2573,Z3385⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1137 7),Z2061,Z2797⟩,⟨⟨(R u1 Z398 1),(R (R Z3945 u12 12) u32 32),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1392 u92 92),(R Z2272 u124 124),(R u121 Z2936 121)⟩,⟨⟨Z631,Z4056,Z631,Z631⟩,Z1595,Z2421,Z3225⟩,⟨⟨(R u84 Z891 84),Z4140,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1857,Z2639,Z3521⟩⟩,⟨⟨⟨Z178,Z3862,Z178,Z178⟩,(R (R Z1203 u20 20) u32 32),Z2126,Z2836⟩,⟨⟨(R u26 Z459 26),Z3964,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1496,Z2329,(R u121 Z3038 121)⟩,⟨⟨Z683,(R Z4073 u32 32),Z683,Z683⟩,(R (R Z1658 u80 80) u92 92),Z2463,Z3262⟩,⟨⟨Z969,(R Z4160 u51 51),Z969,Z969⟩,(R u101 Z1898 101),(R u84 Z2680 84),Z3593⟩⟩,⟨⟨⟨Z293,Z3885,Z293,Z293⟩,(R u84 Z1227 84),Z2162,(R Z2883 u64 64)⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4002 u32 32),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,Z1528,Z2361,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z713 7),Z4095,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1732,(R u121 Z2519 121),Z3317⟩,⟨Z1032,(R u101 Z1937 101),(R u101 Z2738 101),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1116,Z2048,Z2781⟩,⟨⟨(R u7 Z343 7),Z3926,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u26 Z1305 26),Z2222,(R u57 Z2924 57)⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R Z4043 u27 27),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,Z1581,Z2383,Z3198⟩,⟨⟨(R u65 Z843 65),(R Z4123 u51 51),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1814,Z2585,Z3415⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1149 7),(R u57 Z2074 57),Z2801⟩,⟨⟨(R u65 Z422 65),(R Z3949 u12 12),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1469,(R u37 Z2278 37),(R u121 Z2940 121)⟩,⟨⟨Z638,(R Z4060 u51 51),Z638,Z638⟩,Z1603,Z2432,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u84 Z903 84),Z4145,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1868,Z2644,Z3534⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3868,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1212,(R (R Z2141 u44 44) u58 58),Z2843⟩,⟨⟨Z470,Z3969,Z470,Z470⟩,Z1500,Z2335,(R Z3050 u124 124)⟩,⟨⟨Z695,(R Z4078 u32 32),Z695,Z695⟩,(R u37 (R u1 Z1678 1) 37),Z2475,Z3294⟩,⟨⟨(R u84 Z1002 84),Z4167,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1905,(R u84 Z2689 84),Z3613⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3898,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u57 (R u26 Z1242 26) 57),Z2167,Z2888⟩,⟨⟨Z525,Z4007,Z525,Z525⟩,Z1535,Z2367,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z723 7),Z4103,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1749,(R u121 Z2532 121),Z3322⟩,⟨Z1056,(R u101 Z1941 101),Z2753,Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3778,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1122,Z2053,Z2788⟩,⟨⟨(R u71 Z364 71),Z3931,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1384,Z2254,(R u57 Z2928 57)⟩,⟨⟨Z605,(R Z4048 u27 27),Z605,Z605⟩,Z1585,Z2392,Z3204⟩,⟨⟨Z859,Z4129,Z859,Z859⟩,Z1824,Z2590,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1169 71),(R u121 Z2096 121),Z2805⟩,⟨⟨(R u65 Z430 65),(R Z3953 u12 12),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1473,(R u101 Z2304 101),(R u121 Z2944 121)⟩,⟨⟨(R Z649 u69 69),(R Z4065 u32 32),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1636,Z2439,Z3252⟩,⟨⟨(R u84 Z944 84),Z4149,(R u84 Z944 84),(R u84 Z944 84)⟩,(R u37 Z1876 37),(R u60 Z2658 60),Z3563⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3876,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1219 84),Z2145,Z2856⟩,⟨⟨Z481,Z3973,Z481,Z481⟩,Z1508,Z2343,(R u57 Z3110 57)⟩,⟨⟨(R Z699 u80 80),Z4084,(R Z699 u80 80),(R Z699 u80 80)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2484 u80 80),Z3304⟩,⟨(R (R u84 Z1017 84) u92 92),(R u37 Z1911 37),(R u37 Z2703 37),Z3635⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3906 u27 27),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1254 57),(R (R Z2191 u44 44) u59 59),Z2896⟩,⟨⟨Z535,Z4013,Z535,Z535⟩,Z1542,Z2371,Z3158⟩,⟨⟨(R u71 Z746 71),Z4108,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1754,Z2551,Z3331⟩,⟨(R Z1070 u69 69),(R u37 (R u7 Z1974 7) 37),Z2760,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3801,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1126,Z2057,Z2793⟩,⟨⟨(R Z386 u80 80),(R Z3939 u12 12),(R Z386 u80 80),(R Z386 u80 80)⟩,(R Z1388 u92 92),Z2262,(R u121 Z2932 121)⟩,⟨⟨(R Z625 u5 5),Z4052,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1590,Z2414,Z3208⟩,⟨⟨(R u26 Z881 26),(R Z4135 u51 51),(R u26 Z881 26),(R u26 Z881 26)⟩,Z1846,Z2621,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1175 71),(R u121 Z2109 121),(R Z2829 u51 51)⟩,⟨⟨(R u26 Z446 26),(R Z3958 u12 12),(R u26 Z446 26),(R u26 Z446 26)⟩,Z1490,(R u101 Z2313 101),(R u121 Z2980 121)⟩,⟨⟨Z656,(R Z4069 u32 32),Z656,Z656⟩,(R Z1654 u92 92),(R (R Z2458 u44 44) u64 64),Z3258⟩,⟨⟨(R u84 Z950 84),Z4154,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u101 Z1891 101),Z2674,Z3569⟩⟩,⟨⟨⟨Z285,Z3880,Z285,Z285⟩,Z1223,Z2154,Z2869⟩,⟨⟨(R Z490 u90 90),Z3978,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u26 Z1518 26),Z2348,(R u57 Z3117 57)⟩,⟨⟨Z703,Z4091,Z703,Z703⟩,Z1726,Z2488,(R Z3311 u124 124)⟩,⟨(R (R u84 Z1022 84) u92 92),(R u101 Z1933 101),Z2722,Z3651⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z3910 u32 32),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1279 121),Z2198,Z2902⟩,⟨⟨Z545,(R (R Z4035 u27 27) u32 32),Z545,Z545⟩,(R Z1549 u90 90),Z2375,(R Z3183 u58 58)⟩,⟨⟨(R Z754 u80 80),Z4113,(R Z754 u80 80),(R Z754 u80 80)⟩,Z1760,(R Z2563 u58 58),Z3341⟩,⟨Z1076,(R u101 (R u71 Z2000 71) 101),Z2766,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2368220 ok2368220)
