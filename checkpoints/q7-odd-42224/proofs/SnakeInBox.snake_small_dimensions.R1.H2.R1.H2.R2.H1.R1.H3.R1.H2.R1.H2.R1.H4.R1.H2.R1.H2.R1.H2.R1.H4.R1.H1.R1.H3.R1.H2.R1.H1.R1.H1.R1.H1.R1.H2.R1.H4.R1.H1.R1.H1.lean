import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2141039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131953878499386) (lf 57349) (lf 57349)) (lf 11068532859376786292772) (lf 123709622509721) (lf 3277083)) (node (node (lf 3288473609) (lf 15436021862) (lf 3288473609) (lf 3288473609)) (lf 103366442524836) (lf 140202699612319) (lf 3490139)) (node (lf 7969822190145161560200) (lf 9371810785588483047582) (lf 8389501005) (lf 1490951)) (node (lf 11476983971) (lf 6241755149) (lf 16980353213) (lf 102265856147496))) (node (node (node (lf 188423) (lf 14362001475) (lf 188423) (lf 188423)) (lf 7449468971) (lf 14832853147) (lf 3211569)) (node (lf 29138736029715) (lf 101716973658265) (lf 892965) (lf 3506533)) (node (lf 10478164980977407000588) (lf 5704851525) (lf 69826438324271) (lf 15033171975)) (node (lf 99517145063587) (lf 53331750395977) (lf 16980517057) (lf 102266124582956))) (node (node (node (lf 110512261243017) (lf 14227767375) (lf 110512261243017) (lf 110512261243017)) (lf 35737416572945) (lf 68725718556749) (lf 3326271)) (node (lf 117110136316053) (lf 103916399665309) (lf 8121016393) (lf 3342711)) (node (lf 4228112411) (lf 44535120453641) (lf 1007735) (lf 12215058456)) (node (lf 26940786647049) (lf 6107619411) (lf 3350935) (lf 12080242740))) (node (node (node (lf 647185) (lf 126458065109076) (lf 647185) (lf 647185)) (lf 8855301943827497320592) (lf 139103053717709) (lf 3260747)) (node (lf 1261021641035644936) (lf 35738356244527) (lf 7449960491) (lf 3359103)) (node (lf 88521223381137) (lf 745551) (lf 8389615723) (lf 12215091228)) (node (lf 10994736874783114616866) (lf 1761367) (lf 3293455) (lf 14362787926)))) (node (node (node (node (lf 9518817198302440767492) (lf 12885450816) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119232770189) (lf 119311307448473) (lf 3490077)) (node (node (lf 10805715081) (lf 138554572243056) (lf 10805715081) (lf 10805715081)) (lf 855785096552431766) (lf 1843297) (lf 3277151)) (node (lf 50031738724379) (lf 21475369022) (lf 132507057873069) (lf 12885426183)) (node (lf 29139809902627) (lf 15906480325) (lf 14093884496544902529118) (lf 11274936360))) (node (node (node (lf 1237127) (lf 983107) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 53332555817045) (lf 3309875)) (node (lf 15944596496389) (lf 1531963) (lf 1892455) (lf 3359083)) (node (lf 88521223397525) (lf 13691846853) (lf 140203907735787) (lf 16107044871)) (node (lf 98967590576290) (lf 62128917192721) (lf 139654084690112) (lf 116559775957036))) (node (node (node (lf 1155085) (lf 15435874383) (lf 1155085) (lf 1155085)) (lf 97318524526761) (lf 105180088500219139439820828) (lf 3440961)) (node (lf 116560313417877) (lf 139100906021021) (lf 925769) (lf 3449251)) (node (lf 6375858207) (lf 5436416009) (lf 1007667) (lf 109961363914776)) (node (lf 6789194545579406164104) (lf 51132995624981) (lf 3547567) (lf 123157382692916))) (node (node (node (lf 9961593105864873607174) (lf 139652204838996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187603) (lf 8265136760400524181660) (lf 3211601)) (node (lf 153933305790472) (lf 69823350956063) (lf 16040943787) (lf 3506559)) (node (lf 123705863905425) (lf 1925325) (lf 8523833435) (lf 10469629980)) (node (lf 102815948431523) (lf 12618104419007622332438) (lf 3211543) (lf 1491064)))) (node (node (node (node (lf 1409359877) (lf 123158187999296) (lf 1409359877) (lf 1409359877)) (lf 8707709976289488486540) (lf 1008925627771322520) (lf 3457315)) (node (node (lf 1543675923) (lf 139654889193596) (lf 1543675923) (lf 1543675923)) (lf 855785096552431766) (lf 193520556818512) (lf 3375457)) (node (lf 120407194837147) (lf 106115691421881) (lf 132507057627309) (lf 13422362631)) (node (lf 29140078370853) (lf 663631) (lf 14093884494345342271550) (lf 123156577386536))) (node (node (node (lf 22541666164741) (lf 116561655005256) (lf 22541666164741) (lf 22541666164741)) (lf 26941189365801) (lf 51133398294557) (lf 3506485)) (node (lf 46730922074117) (lf 11585104749883086422042) (lf 130857387475110) (lf 3408241)) (node (lf 121506572230805) (lf 98530627489893313900199942) (lf 9372022478413690945710) (lf 16912449543)) (node (lf 96218610196643) (lf 132506252353741) (lf 3195139) (lf 131952938975276))) (node (node (node (lf 9887797112474236461060) (lf 983119) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 97318390276241) (lf 139103053766869) (lf 3547567)) (node (lf 10256524826167014998022) (lf 106115557073053) (lf 598057) (lf 3187075)) (node (lf 10671579287) (lf 119310502125705) (lf 8121147495) (lf 123155503644696)) (node (lf 828759099802173576) (lf 1531270608053633044) (lf 3178765) (lf 138550545711156))) (node (node (node (lf 1302663) (lf 14362280022) (lf 1302663) (lf 1302663)) (lf 1482805) (lf 69825498701911) (lf 3391829)) (node (lf 119307817394327) (lf 106115691372703) (lf 68727060930667) (lf 10469212167)) (node (lf 8265006124671624741008) (lf 5436448837) (lf 2072701) (lf 126454307012636)) (node (lf 129205167022243) (lf 999917878962077846) (lf 3326231) (lf 12482797626)))) (node (node (node (node (lf 4630618117) (lf 138551351017536) (lf 4630618117) (lf 4630618117)) (lf 3288719403) (lf 6241869851) (lf 3326251)) (node (lf 3422740499) (lf 101717107974297) (lf 1892515) (lf 3514795)) (node (lf 119859250970779) (lf 581699) (lf 69826572574827) (lf 14227767303)) (node (lf 29140078338053) (lf 1695943) (lf 17114833089) (lf 138549740404776))) (node (node (node (lf 79791760605864921497911300) (lf 131954818023496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737416605737) (lf 53332555767837) (lf 3211583)) (node (lf 46732801122309) (lf 104466155389082) (lf 843817) (lf 3359091)) (node (lf 8117414155484147122316) (lf 1035941177416278150) (lf 7583965233) (lf 85772107743256)) (node (lf 127005875298467) (lf 132505178546321) (lf 3285391) (lf 12215287860))) (node (node (node (lf 112160656195725) (lf 17046683727) (lf 112160656195725) (lf 112160656195725)) (lf 106114751733905) (lf 139103322218709) (lf 3342663)) (node (lf 118209782210711) (lf 139100905906333) (lf 13282196226605658472488) (lf 3416479)) (node (lf 14966579351) (lf 972891882211803272) (lf 7986798679) (lf 138548666662936)) (node (lf 32438613270563) (lf 990910679573102740) (lf 3162383) (lf 1491011))) (node (node (node (lf 1187857) (lf 15033368672) (lf 1187857) (lf 1187857)) (lf 1387137825643986964) (lf 105785658223678075989245982) (lf 3359063)) (node (lf 6789122479188201341064) (lf 140200551866551) (lf 8389533805) (lf 11543085063)) (node (lf 10699336765825203077155) (lf 6241755205) (lf 208915598884956) (lf 139648446742556)) (node (lf 26941055131661) (lf 123709622509781) (lf 3490073) (lf 116560715481146))))) (node (node (node (node (node (lf 155655) (lf 12483231802) (lf 155655) (lf 155655)) (lf 11068532859376786292748) (lf 119311441666201) (lf 3326235)) (node (node (lf 5435957257) (lf 138553901154406) (lf 5435957257) (lf 5435957257)) (lf 103366442524820) (lf 8265145767599913156766) (lf 3244381)) (node (lf 1269787) (lf 1581121) (lf 8389500973) (lf 1491079)) (node (lf 1368227) (lf 7315496973) (lf 139104060407996) (lf 105564391079976))) (node (node (node (lf 319495) (lf 15033172035) (lf 319495) (lf 319495)) (lf 7449600047) (lf 14967070875) (lf 3244337)) (node (lf 46730922074131) (lf 106115288604825) (lf 565285) (lf 3359079)) (node (lf 1279072873654468628) (lf 5704884293) (lf 69826438291503) (lf 15033491552)) (node (lf 99517413499043) (lf 62128917192781) (lf 16175079617) (lf 105564659515436))) (node (node (node (lf 756688309946753158) (lf 14228774996) (lf 756688309946753158) (lf 756688309946753158)) (lf 62126769446953) (lf 51132995575837) (lf 3350935)) (node (lf 117110136348821) (lf 139100906021045) (lf 8121016361) (lf 3375481)) (node (lf 6375596059) (lf 5436416069) (lf 974931) (lf 102264782405656)) (node (lf 3288670217) (lf 5839151123) (lf 3416479) (lf 13893009460))) (node (node (node (lf 253959) (lf 131955623329876) (lf 253959) (lf 253959)) (lf 8855301943827363070096) (lf 121510330736797) (lf 3293515)) (node (lf 1261021641035644936) (lf 35738356244511) (lf 13355992209000642732074) (lf 3383707)) (node (lf 106113677893777) (lf 876623) (lf 8389615707) (lf 102265050841116)) (node (lf 10994736881380318609451) (lf 52232641470487) (lf 3326223) (lf 15033876576)))) (node (node (node (node (lf 1335431) (lf 109964048269376) (lf 1335431) (lf 1335431)) (lf 130303739076749) (lf 123709622395033) (lf 3522845)) (node (node (lf 11879456905) (lf 139654083887216) (lf 11879456905) (lf 11879456905)) (lf 104465954168998) (lf 1585320401457348688) (lf 3293535)) (node (lf 10404368998033204142098) (lf 175926223028272) (lf 139104127639725) (lf 12886007872)) (node (lf 29140078338083) (lf 13758931085) (lf 14093884496544902529086) (lf 13892911144))) (node (node (node (lf 1368199) (lf 16912449603) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 68725987057755) (lf 3375413)) (node (lf 29139004497941) (lf 11585104751532957909034) (lf 7449927751) (lf 3211631)) (node (lf 103914654638235) (lf 14228750533) (lf 140203907735783) (lf 16107233392)) (node (lf 1368103) (lf 101553310987325458780586000) (lf 138554573062336) (lf 117659287601196))) (node (node (node (lf 24740152582149) (lf 15436734566) (lf 24740152582149) (lf 24740152582149)) (lf 132503030849709) (lf 105181121531399715726917660) (lf 3473729)) (node (lf 1237015) (lf 106115557138605) (lf 925737) (lf 3473785)) (node (lf 10805829787) (lf 119310502125765) (lf 679987) (lf 10201194520)) (node (lf 828759099802173604) (lf 51132995510293) (lf 3178761) (lf 126455917625396))) (node (node (node (lf 1187975) (lf 123159664394326) (lf 1187975) (lf 1187975)) (lf 3959840803) (lf 1826911) (lf 3342673)) (node (lf 153933305774088) (lf 11732696719070832476190) (lf 1925291) (lf 3539327)) (node (lf 7084274890716363292816) (lf 1925339) (lf 8523833403) (lf 116558702215196)) (node (lf 129205167038635) (lf 12618104422856248573974) (lf 3227927) (lf 16912924796)))) (node (node (node (node (lf 2483101701) (lf 126456722931776) (lf 2483101701) (lf 2483101701)) (lf 8707709974640019669132) (lf 1794139) (lf 3227943)) (node (lf 1812111379) (lf 104465886920854) (lf 193520556802128) (lf 3408225)) (node (lf 120409073885339) (lf 106115691389089) (lf 139104127393965) (lf 13422878792)) (node (lf 3020234789) (lf 647239) (lf 140203706269886) (lf 126455112319016))) (node (node (node (lf 22541666230281) (lf 117661166649416) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622125) (lf 68725718605853) (lf 3522869)) (node (lf 46732801155093) (lf 104466222637226) (lf 925799) (lf 3441009)) (node (lf 121508719730843) (lf 98531217785703672605851654) (lf 1974385) (lf 16912539772)) (node (lf 100616656707747) (lf 123709085556881) (lf 3227907) (lf 11543707692))) (node (node (node (lf 9887797121270329483268) (lf 1695864) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030833321) (lf 121510733455517) (lf 3211591)) (node (lf 10256777031044682629126) (lf 103915996946589) (lf 8121098313) (lf 3219847)) (node (lf 12819095707) (lf 936859236700815496) (lf 8121147479) (lf 126454038577176)) (node (lf 828759099802157192) (lf 12544200348022960848916) (lf 3195149) (lf 139650057355316))) (node (node (node (lf 1433735) (lf 138552827412566) (lf 1433735) (lf 1433735)) (lf 169328347856932) (lf 53332690001951) (lf 3424597)) (node (lf 119307280507017) (lf 140200686117047) (lf 62129722712109) (lf 10470088732)) (node (lf 8265006124671490523280) (lf 6241787981) (lf 68727732019293) (lf 131951865233436)) (node (lf 1053937981860438178) (lf 122060287959190) (lf 3375385) (lf 109963645616186)))) (node (node (node (node (lf 4630814725) (lf 139650862661696) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 6376087579) (lf 3391789)) (node (lf 82814444134824463330082835) (lf 106115288719529) (lf 1925283) (lf 3539297)) (node (lf 1286173) (lf 680003) (lf 69826572574823) (lf 14228185172)) (node (lf 3557138469) (lf 1827023) (lf 17114734817) (lf 139649252048936))) (node (node (node (lf 92919001391241) (lf 13422755912) (lf 92919001391241) (lf 92919001391241)) (lf 26941055115281) (lf 68725987057741) (lf 3244351)) (node (lf 83418980732527781374738436) (lf 106115557187765) (lf 8121098343) (lf 3391859)) (node (lf 8117414157133615890572) (lf 1035945575865442438) (lf 13577312605488510795824) (lf 92369177608216)) (node (lf 8486285992611741450374) (lf 5839167571) (lf 3293443) (lf 102266661453876))) (node (node (node (lf 112161729937549) (lf 17047347326) (lf 112161729937549) (lf 112161729937549)) (lf 132504104607913) (lf 123709890928797) (lf 3162443)) (node (lf 819742003801809030) (lf 9298023808194401632412) (lf 1925227) (lf 3441021)) (node (lf 14966841503) (lf 647245) (lf 13798732086666477748310) (lf 92369446043676)) (node (lf 58827831877675) (lf 120960776315028) (lf 3211535) (lf 13423263816))) (node (node (node (lf 1140957193) (lf 138553498501216) (lf 1140957193) (lf 1140957193)) (lf 169328347742228) (lf 123710025195735) (lf 3424599)) (node (lf 7969822190145161576596) (lf 140200551833775) (lf 7584194605) (lf 11543830572)) (node (lf 11208532131) (lf 7315497029) (lf 1711436586065690716) (lf 94569274638376)) (node (lf 26941055082509) (lf 119311441764553) (lf 3522841) (lf 117660227125306))))) (node (node (node (node (node (lf 286727) (lf 138550948364346) (lf 286727) (lf 286727)) (lf 11068532857727317475340) (lf 123709622493385) (lf 3391773)) (node (node (lf 5436219409) (lf 139653412798566) (lf 5436219409) (lf 5436219409)) (lf 101167217803412) (lf 9371954918371161129118) (lf 3277149)) (node (lf 32437673631771) (lf 175926223028272) (lf 68726792233005) (lf 12482723847)) (node (lf 1400995) (lf 14027432133) (lf 2089087) (lf 11274838056))) (node (node (node (lf 581639) (lf 15435874371) (lf 581639) (lf 581639)) (lf 12819243183) (lf 122060556427418) (lf 3309873)) (node (lf 29139004465171) (lf 864792845495894168) (lf 7315431461) (lf 3424615)) (node (lf 1279072873654468620) (lf 5704818693) (lf 110620845065368920025317422) (lf 15435874311)) (node (lf 99517413531813) (lf 62128917192777) (lf 139654890127552) (lf 11543273516))) (node (node (node (lf 900803498022609030) (lf 14362001487) (lf 900803498022609030) (lf 900803498022609030)) (lf 62126769446929) (lf 68725718556701) (lf 3375425)) (node (lf 98966516727957) (lf 103916399599773) (lf 6912811049) (lf 3408249)) (node (lf 4228112407) (lf 44535120437257) (lf 974899) (lf 105563317338136)) (node (lf 101716168335525) (lf 102157552558725185994768402) (lf 3449251) (lf 116560312827956))) (node (node (node (lf 647199) (lf 14228062292) (lf 647199) (lf 647199)) (lf 3959857203) (lf 139103053717661) (lf 3342667)) (node (lf 153933305790484) (lf 69823350956091) (lf 1941739) (lf 3408255)) (node (lf 123705863938193) (lf 12175328519692063703106) (lf 8389615675) (lf 105563585773596)) (node (lf 96218878664867) (lf 12618104422856248672326) (lf 3358995) (lf 15436529766)))) (node (node (node (node (lf 1327238) (lf 116561118134336) (lf 1327238) (lf 1327238)) (lf 6936768500368374268044) (lf 1008925627905638600) (lf 3359011)) (node (node (lf 11879587985) (lf 16912449656) (lf 11879587985) (lf 11879587985)) (lf 104465954168982) (lf 193520556818524) (lf 3318163)) (node (lf 10404369013426501148690) (lf 175926223028272) (lf 139104396091597) (lf 548871)) (node (lf 3020202019) (lf 15906611405) (lf 14093884496544902398014) (lf 116559507521576))) (node (node (node (lf 1630343) (lf 17046683715) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 53332555816989) (lf 3391797)) (node (lf 46731190542357) (lf 11585104751532957909018) (lf 13208400242012120989734) (lf 3244399)) (node (lf 86322065875085) (lf 1630279) (lf 140203773485231) (lf 983047)) (node (lf 10846892702916925472774) (lf 101553901283135817486237712) (lf 3162371) (lf 123156845821996))) (node (node (node (lf 24740957921293) (lf 16107044943) (lf 24740957921293) (lf 24740957921293)) (lf 106114751783081) (lf 123709890978005) (lf 3506497)) (node (lf 47830433718291) (lf 106115557138589) (lf 991305) (lf 3506553)) (node (lf 10805829783) (lf 110514274869385) (lf 1666398940255895602) (lf 116558433779736)) (node (lf 792726454291169416) (lf 1531274456545771588) (lf 3211529) (lf 131953475846196))) (node (node (node (lf 1302673) (lf 126458199326806) (lf 1302673) (lf 1302673)) (lf 3959840787) (lf 53332690034775) (lf 3227987)) (node (lf 84122774184073) (lf 106115691405495) (lf 1941613) (lf 10200743943)) (node (lf 8265006124671624773784) (lf 128657491869900) (lf 8255266875) (lf 117658213859356)) (node (lf 102816082649251) (lf 119311441649815) (lf 3277079) (lf 17047142526)))) (node (node (node (node (lf 4630585349) (lf 131954281152576) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488437388) (lf 6376104027) (lf 3326247)) (node (lf 3422724115) (lf 106115288719541) (lf 8302034753247350751392) (lf 3440993)) (node (lf 102265185861787) (lf 7121298999747529801888) (lf 1080994218401956012) (lf 1105999)) (node (lf 29139809902597) (lf 778319) (lf 17114833137) (lf 131952670539816))) (node (node (node (lf 40133852274697) (lf 123158724870216) (lf 40133852274697) (lf 40133852274697)) (lf 35737416622121) (lf 53332555767885) (lf 3359035)) (node (lf 29139004465157) (lf 104466222637210) (lf 991335) (lf 3457393)) (node (lf 8117414157133615939732) (lf 127008023060679) (lf 62129856946225) (lf 17046683655)) (node (lf 100617059377319) (lf 132506252353737) (lf 3252619) (lf 138550008840236))) (node (node (node (lf 95118293082253) (lf 16912449615) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607917) (lf 139103053766813) (lf 3227975)) (node (lf 100615985504407) (lf 139100905971885) (lf 8121098281) (lf 3375485)) (node (lf 14966579355) (lf 972888033719779464) (lf 8523800679) (lf 131951596797976)) (node (lf 1400875) (lf 1531274456545656852) (lf 3244301) (lf 12483739706))) (node (node (node (lf 1433759) (lf 126458870415456) (lf 1433759) (lf 1433759)) (lf 169328347856916) (lf 69825498701855) (lf 3490133)) (node (lf 119309428007063) (lf 105015911309487) (lf 8389501035) (lf 11274616839)) (node (lf 1335331) (lf 7315529805) (lf 1711436586065690716) (lf 10469965852)) (node (lf 1053944579064422562) (lf 118761685827734) (lf 3408153) (lf 12482895930)))) (node (node (node (node (lf 1105927) (lf 13422362691) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 6107586587) (lf 3522861)) (node (lf 1220629) (lf 106115288719513) (lf 15705358498) (lf 3391845)) (node (lf 51129237069845) (lf 1613893) (lf 69826572574767) (lf 14362001415)) (node (lf 3557072901) (lf 1958095) (lf 17114734785) (lf 98967589650476))) (node (node (node (lf 110511187435657) (lf 138551887888456) (lf 110511187435657) (lf 110511187435657)) (lf 35737416605713) (lf 53332555702301) (lf 3277119)) (node (lf 99516339658901) (lf 106115557187741) (lf 7584145481) (lf 3228023)) (node (lf 1302559) (lf 1646665) (lf 16175177905) (lf 94568200896536)) (node (lf 1384489) (lf 6107603027) (lf 3318163) (lf 105565196386356))) (node (node (node (lf 253969) (lf 117661971955796) (lf 253969) (lf 253969)) (lf 132503030800529) (lf 123709890863261) (lf 3195211)) (node (lf 963857191877664902) (lf 9298023808193998979228) (lf 7449976939) (lf 3506557)) (node (lf 106113677910173) (lf 745549) (lf 25233924214) (lf 94568469331996)) (node (lf 58827831894059) (lf 118761551593620) (lf 3244303) (lf 1491023))) (node (node (node (lf 3288473613) (lf 139653010145376) (lf 3288473613) (lf 3288473613)) (lf 103915996881045) (lf 140202833862871) (lf 3490135)) (node (lf 7969822186296669536392) (lf 140200551833759) (lf 68727060930637) (lf 12080021511)) (node (lf 11476967587) (lf 5167947789) (lf 208915598770268) (lf 98967321215016)) (node (lf 59926672416805) (lf 119311441764505) (lf 3195163) (lf 123157785346106))))) (node (node (node (node (node (lf 286739) (lf 139650460008506) (lf 286739) (lf 286739)) (lf 11068532859376786243596) (lf 123709622493337) (lf 3440925)) (node (node (lf 10805715085) (lf 16107110512) (lf 10805715085) (lf 10805715085)) (lf 103366241058964) (lf 9371954918370892693662) (lf 3244383)) (node (lf 32437539397651) (lf 175926223028272) (lf 139104396091627) (lf 12483354682)) (node (lf 1351717) (lf 14832738501) (lf 69826975096895) (lf 109962437656616))) (node (node (node (lf 1122439) (lf 16107044931) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 1810525) (lf 3326257)) (node (lf 46732801122323) (lf 864792845361676440) (lf 195720318058532) (lf 3228009)) (node (lf 1279072873654419468) (lf 117111747322053) (lf 110621361578709332299202606) (lf 15436144742)) (node (lf 94569275629730) (lf 53331750363153) (lf 139654889996480) (lf 11543371820))) (node (node (node (lf 900812294115631238) (lf 15033172047) (lf 900812294115631238) (lf 900812294115631238)) (lf 91882494582086001678942224) (lf 68725718491165) (lf 3408193)) (node (lf 116558702772373) (lf 139100906021037) (lf 991345) (lf 3424633)) (node (lf 6375596055) (lf 4899512329) (lf 1007699) (lf 10201096216)) (node (lf 101716705222823) (lf 1744981) (lf 3514795) (lf 117659824472116))) (node (node (node (lf 647215) (lf 138552693194836) (lf 647215) (lf 647215)) (lf 3557187619) (lf 139103053652125) (lf 3178833)) (node (lf 1261021641035644936) (lf 69823350956079) (lf 15906726059) (lf 3441023)) (node (lf 106113677861009) (lf 1794253) (lf 8523833451) (lf 109961632350236)) (node (lf 102816082665643) (lf 12618104422856248672278) (lf 3178773) (lf 16107618416)))) (node (node (node (node (lf 872488965) (lf 117660629778496) (lf 872488965) (lf 872488965)) (lf 8707709976289488486564) (lf 1008925627905540248) (lf 3424547)) (node (node (lf 7674638256168252833928) (lf 17046683768) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101167352037526) (lf 1585320401457348688) (lf 3342687)) (node (lf 102815008792731) (lf 21475369008) (lf 139104396091565) (lf 1105987)) (node (lf 3557072931) (lf 8707854109071898083468) (lf 14093884496544365527102) (lf 117659019165736))) (node (node (node (lf 1122313) (lf 13422420040) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 68725718605909) (lf 3424565)) (node (lf 29138736029701) (lf 11585104751532957843482) (lf 131407143297191) (lf 3285391)) (node (lf 103914386186389) (lf 56630687899719) (lf 8855513644349823500462) (lf 1106040)) (node (lf 10847144907794660253702) (lf 123709085556937) (lf 3187075) (lf 126455380754476))) (node (node (node (lf 24740957888517) (lf 16107823216) (lf 24740957888517) (lf 24740957888517)) (lf 132503030849705) (lf 123709890977949) (lf 3522881)) (node (lf 47830836387863) (lf 139101174472885) (lf 991273) (lf 3539321)) (node (lf 12819112095) (lf 114912455614601) (lf 8523817079) (lf 117657945423896)) (node (lf 828755251310133384) (lf 1531274456545771540) (lf 3326217) (lf 12080578612))) (node (node (node (lf 1433745) (lf 131955757547606) (lf 1433745) (lf 1433745)) (lf 11289668610479358230546) (lf 69825498701915) (lf 3375445)) (node (lf 119307280507029) (lf 106115691372719) (lf 7584194667) (lf 10201653272)) (node (lf 8265006124671624773776) (lf 1679437) (lf 8255135803) (lf 123155772080156)) (node (lf 129205167055019) (lf 122060287959238) (lf 3293463) (lf 105565599039546)))) (node (node (node (node (lf 2483134469) (lf 12885884992) (lf 2483134469) (lf 2483134469)) (lf 1433647) (lf 6241869907) (lf 3309867)) (node (lf 1812127763) (lf 101717107974313) (lf 1925351) (lf 3490145)) (node (lf 119857371906203) (lf 565315) (lf 1957999) (lf 1695879)) (node (lf 3557105701) (lf 909391) (lf 17114833121) (lf 11275272232))) (node (node (node (lf 40134926082057) (lf 126457259802696) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446959) (lf 68725987057749) (lf 3522875)) (node (lf 46732801187861) (lf 103366643761306) (lf 843849) (lf 3482023)) (node (lf 8117414157133615939724) (lf 963883583378350214) (lf 62129856716849) (lf 17046757502)) (node (lf 127005875314855) (lf 123709085524113) (lf 3260675) (lf 139649520484396))) (node (node (node (lf 112711552966797) (lf 16913129596) (lf 112711552966797) (lf 112711552966797)) (lf 132503030833297) (lf 123709890928845) (lf 3260743)) (node (lf 118209782161559) (lf 139100905971869) (lf 8120770601) (lf 3391869)) (node (lf 12819095703) (lf 972891882211819656) (lf 8523800663) (lf 10201530392)) (node (lf 32438747504683) (lf 120960776315076) (lf 3326221) (lf 12886392896))) (node (node (node (lf 927837191354318982) (lf 131956428636256) (lf 927837191354318982) (lf 927837191354318982)) (lf 1387137825643986964) (lf 105785658228184424395685918) (lf 3539285)) (node (lf 119309428072601) (lf 105015911309471) (lf 68726792478765) (lf 11275395112)) (node (lf 2885984291) (lf 5436448781) (lf 208915598884972) (lf 138548935098396)) (node (lf 1417261) (lf 122060220711062) (lf 3424537) (lf 13893058618)))) (node (node (node (node (lf 73735) (lf 14227767363) (lf 73735) (lf 73735)) (lf 7449485359) (lf 104576584825608357357961242) (lf 3178801)) (node (lf 15944596496403) (lf 101717107875993) (lf 892997) (lf 3424613)) (node (lf 1279038238836817932) (lf 46734412161093) (lf 69826438324327) (lf 14362402902)) (node (lf 95119098552483) (lf 1712209) (lf 16980517089) (lf 12215222316))) (node (node (node (lf 110512261177481) (lf 139651399532616) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446957) (lf 68725987057693) (lf 3309887)) (node (lf 117108525703317) (lf 103916399665325) (lf 7584145449) (lf 3252619)) (node (lf 2080595991) (lf 5436416071) (lf 1085498367919390896) (lf 98966247473176)) (node (lf 26940786663433) (lf 5704933395) (lf 3326211) (lf 12080144436))) (node (node (node (lf 385041) (lf 123159530176596) (lf 385041) (lf 385041)) (lf 8855301943827497320616) (lf 139103322218653) (lf 3244363)) (node (lf 1253401) (lf 1564735) (lf 7315742763) (lf 3539325)) (node (lf 123705863954585) (lf 876621) (lf 8523849851) (lf 98966515908636)) (node (lf 58827831861283) (lf 120960574849172) (lf 3260687) (lf 14228570196))) (node (node (node (lf 5435957261) (lf 131956831289446) (lf 5435957261) (lf 5435957261)) (lf 846777897163456660) (lf 140202699612375) (lf 3359067)) (node (lf 7969822190145161576584) (lf 9371810785588751483038) (lf 68727060930605) (lf 12080701492)) (node (lf 1351843) (lf 7315628109) (lf 16980484285) (lf 12215189544)) (node (lf 11068262641749675245580) (lf 123709622509769) (lf 3244315) (lf 126456320278586))))))
set_option maxRecDepth 524288 in
private def p2141039 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x290e23583f2948313a40f94a3f833e07a41064a3d84ba28ee01f81d09473157c2c64a3780aa058409d45ad8da216b40044a35808207424a2c29b128928ce13a8a3191ae0f3a517c64f061128b62ae86c50db219c405b8a0f115928ae2b28a29887e15e2332c66506c9289e0598a20944b0afc1434a2381d222bc1874a21943a03aa50fc4cf0f3517e62fc86990d9a157250ec5f90d3218c413a495388a210924a4c28f051a08b44a446d792a61b5a50dc4e90a7d2866458855c869b0d341ee4a1785be0a4a50ac0b301d5284e21b83ce9423151c1e74a0f8a960f3a506c46b07ed26f64de83ce920306cc480494d929a17e22fdc4f90aed17de36485f68b9317242fd4a0b8c8e0c222edc5db00d1236e46d80ea9413030c1414a07875a01a433386d10bb128160db828a940702b44f84a01874a124a32fc65f06c927fe20883f491b3236433849fd81ae0fd24fdc243061d27e619083d493ef08fc18749f581ae0a324f9c2df051527c601b80ea93df154444249ed81ae0a7c14649eb81660f42456c8ad0ab927a60d9828a8cc31a142dcc3650b72198210ac0570429279e34c85f893cb0a3c14580cb05be0394182c305115f22bc2fb416982be05a24f1c0d7051d26fe4df857693c323e42bb49df816609ea33cc6e30cf12776210811693b70aec14045e780d20bac2ef86af0c7902ee00480bb0b5a1b442f349d98a9e157223dc47b07dd093e127807693ab275437989d7893200324eac4b50ee1274e283850d06d9196e19a83ee8b5f16bc32d836493a3035c4b849cf8a3611c42c749cd8da616c24e5c2b50846164a4e4c55f0aed05ce36486da82db05b40368172938f0204186448582aa108c242459187760f9a2c7c5910a82163a4e2c56b0555270e2a285490b1927060cb87ce937f22dc18549bd8db619ce3648672916722cc14349bb83d20aca4dcc5490af126de3048077136b043c17b82b48c13079c30449b3877a10bc1e949b189da160a4d7c33507ed26b632e83649357030c4c349a9857e0ad2304c2f50565171e2e386088b870c3c4af86470a86170c33883d0934f150c2ae4815898e20524d2c10f056d268e0f482b6934302fc4c3499f8a8a15724cec4710b19232e46582b29337092403b4999836a0bd414449978a0615f2474c6ef11d1265616f828c932707440bd81d293230bb4146498f91ae0f424c6c1e9041d262e16482b493130be4146498788ca0f6a4c2c49b06d9260e16a81a3050d26062a885530f260cd43c7497f83462462302c6d90c0925f648e827a92f7154c2ae4979834a094c0e94977836e073a4bac1a5123125b613d862d92da18b232bc5ed0d5e195a4b9c89f050925c619a83f4836306c4006496f898e218a4b6c5c311e525ae2af89698a0615da4b3c08112bd259630d86c492c712d43e54961896a21d24afc5bd061d2576222895b8aca15e24acc439024d255e2a38578895f12bc2c949558c5a254e2e186c50ab924160e8890503a506c60cf82490362073202cc38b00b125460d9800c928b06d44a2494f83660a224a6c6990db9252e1128949829e01da4a3c1b3051d251617782889287131c3e64941849a06d40e8460b8b92182a49fc24d00ed1a7636c869c927b131c3e7493b83a607440bd81a8927306841404937896a204a49ac4b310ed17be44385c5896622022dec649070b1714363855c86ab16f42f7432b86ae0d541c2832a9267131c3ca4931898e16843ca492f887e049a496c3bb07a124ae19a8356925317a42fec6d30bf9249e323861b8db2186a492c72b0019248e397800c91eb23d43384921884e0f6a48fc6ff0019247645186468df71bec006491b88720f5248cc2d5050122ee45d8604922f0ed41ab491588122192421c71b108601da489c70b00191a7e364869e92231c1c006490f8b8a1a7c253490d880621c2485c8eb0d2124260aa8116870f0e1c194490782fe0a02482c17b0019240e03483650bb61b4c32e490185160a3c0ab80dc91ff193c18748fd88b60f6a47dc45907b523e645b830e8d2f1a6434b48f7891a1b5c47ac6d90d2523ce323830e8dc30c3422ec45d0dc11a9636486a491e31d9c477c439091923b608182ac91d71b8c37048e9913e0a02473c6c90d8d23960a880da91c7044c21248e188e2123246fc6e70cf71b2433d445d8dc61912227c45d089e0db246ec5c90c65236e31688d98db217d246bc6750c612356222857882d305a403b46b98d721532469c02f01d1234603480390bb21b442e548cf81860a1a466c2c1050d232e0f4800c8bc7015410a45c180d217042f148c9887e1232463c19104e5231602a808e9187066c13948c184ca065c13948bf914a1b6a33ac5c70ce9115e1328274889b113422b836c917b22dc18448bb8db2191a45cc3090af222de32388b58db21b5a459c1a300191a8e37186a2893b05fc24e48b186121b1c457c6c90c91041e0938123009e041c08285d5801201a42d886d30bb516d6093812300a6041c2ea85b3801216d42d948ad8d8a170c316827491570994139464f8b92193a454c6d90ce1229e00483650b661afc32f48a58b8a18ba2dfc0090b8216fa451c6d90c59187e03482470bb21b4430f48a1896a133c41b81b70f0d227e0d0800c913b06dc0e8489b86420f3244cc3a3087a124a44bc7e509761f9a44ac4c7096a21fa449c23f060d) (ReplayFast.packedGroup 6 0x197a59bc29505012cd61338269032a16cc5684b3382f60a2a598c1a3042a0db2136c26d077e1532342cb130d092cbe17288d0965b10a42464b2b8a9e1574594c6cf164f193c56e401f8042007c074498393061eda592c187050d260e4c1868c96470a541414b21963e222c2cf887c963f165c2ca8876963b0dcc1b883d49637070c1874b1993ce19341844b1788f2124258ac391072a12421d1c3a3086a122a589c3cf06f20f42342c5b90d0a112a588c31b062e0f42587c28d0f712c361718308960709b45814b0b88e2034a584c3bb077e27364e680d2960f0e5c1ca8588960b0c6c35c4b03877e1ae2580caaf0f2d1e2e3c5836c95ff02cc56a4afd89661e4a57dc2e50b192ae61728ab895f30b945658af788ba0c2257ac1a30d6d2bce28d85550b112bc606580e495df0ef421483ce95db0c741c74aeb82fe248a557c92309722aba574c50f0b052b9e2ab887095cb12644914ae383aa080a570c59710f12b7e48e827295bb0b941844adb914609ea56cc91d060d039e010801f01cd2b5e316845695ab0b945534ad3832225b2568c2e705d216ea567c3ad0b5e199a501ca03015a10e42fa88a913f12b360bd81a6959715ac172899c8f871f0c1b64ac991522b0a563c0e507ce2b1633c85f2958702b421c83ce958315ac4ce4ab98ad62ae255fc99d0fc12af621484350cc92aee2b582e5060e117455c4a9183120654548499d8aae267255cc5550a36162a55bc5bb0ca20cca55ac46f08ea240a559c03301d52ac62658886955f12644404aad83b205e211dc23b009a081a555c3bf079d2aa60598aa79546115a552c0b304e92a8e4518a0a9543132c4444a418ea626b624c86b49283193c18648ed8746240a470c8ed0269234611c83068e3710e44704717915e03aa379c43f02451b8e11b84f11205178e16285e28db317043474399873219fc2ea46d3833e06cc147828b01aa0bd403b803b04a20722368c2f905710e3613382690b650e261c6838907bd1b2617c82b28d8313e43ca46bf8afa15dc21984470ac2197a35ec5b30a02197a35dc72300191ade399800c8d6b1bbc00646af8e060032354c71b00191a9e38f800c8d331bcc006468d8e6e0032345c6f700191a06389800c8cff1c54006467d803a0032336c02d00190e66387800c86770e6419d433787320cda19cc3990671190e38b800c86670e4c199433187260cc2199c31906650cc618c83308c83190c32046278c86189a30cc6430c31185632186148c07190c30145f18c8617c22ebc6430bad173e32185ce86cb1a341b240698d1a01a2004c68d0011198e346868a8b6f1abc2db455b8d7e156a1e2c6bf0789195635f86a68c271afc30945eb8d7e17aa328c6bf0ca918a636989ac8b631b4c2d845d38da6174a2ecc6d10bb11876328861c8bc31b242f0454d8db215322f2c6990bc9184634c867c8bbb1adc2ee460f8d6e1ad2271c6e309c5107e371841e82f31b8c0bc409b8dc6026a2adc6bd0ab51836360855a8a9b1aec2a644e38d52138a20fc67f083d1796340841e878b19b41e243658cc60d92137c62904dd05e630681788bc3183c0bc45dd8c2205e204dc5e5013501a62f080688bb3176403445bb8bba01a2004c5bb001116de2db80088cbb0e5c32e48a1803e2342227c78b089d14be14d89408a4f0e5c29341ad899a2282011c0230359034601080d0835f008c0d743c586360f121d6c391075914961cb852488f30e5423c4039803e00e2199c02506650cc6012833087570e441d54477872a11da069c02101a5120e17c8592808f009c0234043804e010a022c0270089037601480dc81b700a406d41bb805606ea1cec39d0a5d0e6e1cd8482890f0e6c2434531873a14c24eec22b148104c609889dc890b0e6c24248e58052239254fc7ff09821fca2efc5df00d1273600489cd0bd105ce22281728d8f157436386c90db62a7621b8578953709a413381950b652a6605984568b6316c400446d78dae15da54bc4cf0f0118de32886368c6b1b8c31a494b899e1e42046c08d12952a5624f83d0895f12bc149424b84ae092c03b4a938c561ae637186b89523029c2ea4a8f82fe0032462c03d1189294621b8a50876f0edc24a465d86ca149432e86d30d552a3647586c28ce3036414646338d9e1b1432886d90c6619c4507ca0f04e92a2e2bc8a89917e09ea543c02900560a4a542c4c7099a20e2541c47d0b25293e14f8a4e937b26f42bc43f181ae0fc2540c02900560a22522c7f7148929fe29584b0936f0b144db48cb85f2232a53ec4cd101529ee26687f294db133c536489b8a8e226a0b9c0b702e529e62af85788bbf1abc2ef425584aa058c4624a778a9e1fb253ac5530fc123161dc88c494e70b14538c1eb056529be267878294db13343c34a6b87760f3a534c99314cf1c9c00649ef8a9e27ba177c2f105de01da532c02b005a12c2531c47d07dd113e227875a94c3298426b84c10f2529863c384c3106d297e37b84d70e2524fe12c893e94bb25441454a5b85f60bf403b4a598cf21b0a495c0411255295e2bc854707990fa61dd83e894ab0a34529c0290019294636b895a949f0a2c0da807701aa0a32526c1b7051d292e2a28543146505ce0b982749493157c2a786d70af1291e2a585431159291638380768c5f291445682750a8205ce31781730af129162a286d71371)) (q (ReplayFast.packedGroup 6 0x3004006404581160112606c1a114cd302e1d3849298130e9c2484c0785222eba1fbc471133a151c1f24045808a073a0abc28f02ae0a2a0adc15b07ed30162af8588980725441474bed87c22fb252bc9390d6d0f7645488b514ad0e1e1c383dc980300a4015828e97ff0b7c4f442618396022c1304bfd836a0bec14549518056254206ec14d01b9148e2aa82e70a46162a5c4c43917112fee49c86ba97f3068435346fb83421bea5fbc2c105052fd616182b497e71d8416b8bf185022fbe0d086ae97db1ccc5c186b697cf2f9c1454beb859a2c8a5f4c813047e1eba5c4cb8909192f9e0d986b697cb22d44b54be386360c5c1e94bdf807e074a5edc53709c52f6616182cf10060b9440b415182a203720eec65f03ba16ea045c1cb0116073a5d8c43f174123d62af8a288aeb228c45a857504e5122e47a848a93a7214c4e94af1866a12c227ac2d3119d0a462b084f484b310b4237848c849b0a8c12c824d05de01dc06a829094c7035c1fe83f4811b298c402808d0fde200c26385a1100129ee21f80ab0c5d298e53d87fd087e200c04687ef098e200457886db11ce16745314af18af2157c2ce880694f702343f78803098e168c4004a6393b2201a516c43317611c1e0cd8503176609ca046c8031796200c54b87070ff202dc53d8803011a1d0c516899f0aba0c2436787d505be17240db8af1052528b605b88030aa6153c52587fb100e10e419a87fd07fe298a046ca7b100602342a987fb0faa0cd4064c40313f9023653d80410e0e1fe4401811b04e21fdc3fe840b019202323fbc43914591c1e53d8707030e065c3c087f70ffe2f643a180410faa25de14f897697b31c1c0cb87810fee1ffc0c388030156267c187822f17b62f644564bdb8a8a28843ea802f036e07324cfc6470c92228c473899f04e92f6638381970f02066c3fb87ff10060c24187821d045e0b7c055819d030e1c143f88269071a1f542ff8623036e0a4c0e680cb005e03842fa860517b6131c12347f7896a200a383cbdf11461b1445286490c62279c53d88030e0a1fd438387f70e860c2418789d901ca236c10e8145179302042f347f7900612d43ff87f711461b145e449d1853e035407f47f78812200c2a987fb13a21f52383c803098e200425a87ff099e1e0453d87f70e0e02740558743081201045ec87d497c314ac2c94bd9853e06dc0e8810101fa0534127408d8fee1c1c5ec87d5053e06dc0e8808d02012f7e53d88030fee1c1c13d80ab0faa1d0c26784b5098e1e043ff8801053e06dc020828f03a203541274bdd843a124c2468085029216ea53dca7b10052f6e02e807d023e049c20c810c942f0c240658a1697b31f545ebc1b7053e0a2a4f1c29f13c52f560c7819d071a16c45e9c0a504e92f3e0cb8bce97a3063c2d94bcf8336091a0b1c4670a1a160a0aec16302ba01da5e6c3ff12e12f2e25a87fe979315744014bc781061242088c11108492f162b084f70aed2e065c0828092af22d4454843712ae284a5e1c8dd031e09ca5e0c32f07d52efe33c83ea977b10dc2464bbb8b1a242c2464bb9814602c42d84bb7885e240a5dac0c311f92ece2a485769763158c2bc44fd89fa15f25d7c5790aee0dfc215865e88db11cc236890291b702ac46d827a975b09ec1398bab815e0e325d4c5db0b7616c41c680a104e92e9e27f857c974b10dc518c0b314621b7c36d88dd0ce6283a518c0b3137215e4552854714612e8e17382e9120513c62788ba28dc708dc3718903174715842bb451d848a08dc06785e68a33147428c8902953709ec54d8274974323dc2bc4b8997121a4a048c09101a12e7e1ed84270af115d62a48574973b11c423985e6966f0b2c59b4159874a124206dc3f507de056406d4b9b8bb217440284b99848a0c3a47ac8f507992e462b38b90972f0eec1f24b9585ce08dc1864b93813203425c8c56912052e3e22883da91db0ea44764b8d87ce151c4ce4b8b8156287650e80e4971322a41e74b87833609ea5c2c50b06d923661e788d901c92e0e14b8900970306844884387870e0f6a5bfc3670651235e50988d704e926fe11f84ff137d1c5e057896d061e004c38b4b7d844e2df24c7c0af131e03ac2fa88a3115209dc00d89ea931f004c00a898e96fb06040f9424f84ba093a5bdc1a5057e0a024c7c98f04ed2de609181270282014c2e985da815300c405480ea96ef0a6414745d5819e03342ea4b7591f215f25b9c55708e216225b8c4f9032e15dc45f827296d713e45b54b6f87aa2bbc18f89028c070aac15684df0216180c3324b6d813a0f4245cc43711712dae2b2824313c12da62228a4896cf08e44f04b6586e2197a152c2a504fd2d8e546858c96c3051c2464b5f843e19725aec239061d2d6e174830896b308d4173830696af06242d84b5581a603a227ac4f50aed1486290858a96a709041874b518ee60b4c3d84b4f8ede0b4c3d64661916a17ea224c66108912d3618d8317079905e60df8178968b039c588890292671e9c37c87a5120524c65808b450f021e6449989310f0524ce3cc89330b2a2cac3cd4b4b916227625a4c18504192d1e122895e968b133c580456f8a8e15b42b78b130cc90e3e02b838e9687028c4534b4185e60a2a42bc85706d92cfe0cb89de909f143c289884f06d92cf62a985909593191c2a18ac89677032c1464b39871a) (q (ReplayFast.packedGroup 6 0x12cc44344d995fa15da1a8cc47102e21e466081cd0fd212a41f0872d105221441f78c8d0a8215140db855b0c1a285c05780a1180e16fc1a6cbc30dbd0736414885107de06f42a288710ab222043f481b7199214cc29584b1066e0cf450b809d09b209cc46181870f66094c0e68351069913662a088a50db6301c32a84d8942f151413a8631114a279c3248a1701c9332666488709997132441d4cc9910e0fbc2ac88810fd206dc2b8882910a215042a28afd18fa278436f822f046e091446e85c904ea09cc0578187031e07342ea88d29983311c4468ae50b8a32c265bc4b7107523b623c88ed091d036e1fd80da810f04d409c814d010e05c2623cc8d111e326c4f74b7187f6311a1f7c3ef19812b7e24b89ee91af118c1b643ef899e0fba2ccc5430a8a166446b888c87df0fbc56f8c8d111e2dc42ce888696e32dc44464adf991a32dc44743ef8a86151466483ef0f1a2b7c65acaa50c62229433a86db13d632be24f8c4295bf332456f8caf0b2e1e621f7cadf195e33241f7859b0f290fbe65a8cc915be32bc2a9878f08fa0fe41f7898109a61e1a32dc3ff0cb533262678cb5996a22343cb8adf091232345b88c4098d311f46344cc790ca21c41fc8460998b132c3cb4cc393ee32c256fcadf19831e5c2a88cbd997a1e4a65fcbd1180d32f624c868a95bf133c56f4c138932304c0064c97819603a256fccb5102e21e4446872d1052214413885410a8a27045d5827315be191c4528241047208d436d87b30af228a4148843b08561dd44818b0d192d32ee268883a996b32bc65a8797098e16543ca4cb5996a32ba65cc4b9110132de2658cb0996b133c1388817138232c41218ade996730a46114cb18b2a221a657cc8d0f363234267888e9497206440680b3086e292a656c87d08be1de2655c2df061132a610e8ba885130b7c1444ca78a8a2a9445286490c62279c0598543144e03944c7830917320c3c652c145043a2282650c8a51941328e0a986ae99431b6c2fd4c5582a61a2a514c5411451190e3218c54927f190c49f444d8c861132112c6430449054e3218152849b190c126415d8c860572127c643049d19f6321867c8da7190c369436d8c860db2177c64305dd296e3218a5a949f190c527424b8c86092a4a4c643129105a63218168936f190c4db40778c8601da64fc64302a6003264ec64302a61ada64dc4990d1923f605980e488c3027405588fd0ee911462288461184518b611f862d15490cd624c86ae81b70cd406d4c998eea325e6498802992b155460d4c938c86054c4914929812e042c49480d2992306e44914c8f89321aea646c5550a9e306a56fc54515be0c3a5b8c5410a8a2dc2645c88110e221944b8883a991321943ba84651119321e2468373092132162f580d295d322343d98ae9110d25c624c83fb14a625c2641c32113d50c7e18f83cc99030b1c2c1485385ae214a63fc29b051531f627c8c4283c307841584c7b87c61ae263cc4710b2130e661c827a90a702f463b484b82fe069a321c8530c8612644254c7785320a0a63ac085120531ce0be828698e30b0c1414c6f95a231b611e830e98d722d43834c6987f20fba633c0c31199319621f8a4898c7030c5f54c619676039262fc0bd17d531760dd829296f70a5c5bd484b896a212a62dc23d1205316645b89c898af11544714c5582ae304403b4c53886e2dd2628c795099e221a625c77d170b133c3e74aa1828a03924d2c8630f9a1d545d28876934709ec05c838c9337065c3e549858f1a133c4324225930a07a44d182c51336312c112499b858a268c0f48985134a2e14550899a989b2d3405385b098972e1428449a583d22614162822493371e644d2899a947f133c3cc499b801628fc128899a95fb221c27c888c82a70b140a989ba844b05fc10941539896002c62681530496089403b825109322bf2627c55f133931360f482c5056d312e4c281e9058a05fc1064985934626125c2c5131709261602b89849893068c27a4abf957e1f8a57ecafd0972132c43f4afd95fa1e52623c32708c60f5a5d9cbb304e93116055896c988715042bb4c41911e21e461fc59b110d30f645188b5187726e413a4c39816a0e324d1c2c50226268a555c0a3155530de02b8210986b229436d896897cb27645f286c4986706641c64c31899e1fa209bc113026d30be281819b04f6229436d89c8985b16341118588985700cc0744c27984e1e7a614c1130569139e27382b2984f068c3574bf78bbe17b40694bab914622d413d82731756301a5f1cc0113ad2f7605e8bf6973b06540c485b28a131444284885697070a8c01d80f891b302b446c4b0980162e0a47bc31b16111b4e00586d284c710dc2af857908e223da12fc25f00de098a371c2450dc52dbe5f18b6e8aaf2c545ee43f78aae0fda598c395173914661cb851891db0e44476446d872a11b22eac0210ba919f61698b30873319f41cc4ab5872a2ad2584c02116111b4e14f86d2929330044a4490180162402556c26b1559309605e86b4909f142c4274c2390a60db254fca9f10050cee016833a867300b419c4c21830206ea46cc44511b12d5e13a8273016a2d5a60fc8bf0af9216e42d836c983b27a44914c1b95ca220260cc2b303d2248a60bc1b3124530560e5819f1245304e014802d07e90cde0168336982306d417a828a981f) (ReplayFast.packedGroup 6 0x228c34b88c70922270c1c683a715a1311e2af8bb096bf1f3c4328b5587762b625a0c4650b5226d42c1848711c6274a593cb270eea02dc21c8ad5100605cc44682c70f662b4e11c8ad282e702dc2af81730a9626f2593cb2715cf223416c82c90f66200c0c88ae6964f1cb44148851086e157c2bc86df0dba193c34b8b59181602540c887b3164e0b1440140958abe10dc2bc86df11ba1b54475827304f6025413380b90b6216cc2ed8ad108ea28e2593c55f086e15e459386de95cf22ac48e8b2e94c7274c2c140f781ee278e0b089489253068449145878a8210dc45c858717410cde49c892281932b9c44740079252154406481e1000e1d4c3f28337135b0a7c06b894714cd0cde494855101920cd6267879281930cd406481b7066e278c06481b7066e2d544948007098e1d542958af112ef13343a440c981920cde5af8b551252154c003874f0f1e0a7c0db8b411252154c5af878f036e001c3a78b55101e26b416f82f90ff625dc19b49ad800e24a42a98c470e9d26063368a62819326b45af8929099a1e1c4c080c895b302dc5c44977836e0a7c020897703a2061c1178ad91155311e494855316be2f5c3c74c139732240a5e1c51306d92e7e087807696e3125c1b64b5f899e24a25aac9290a9e326a58bc8c5136d29fe4c9892294ef292c3d94a7588fe164a525cc930ee9264606b8990925324a43f449ad800e26b251bc06b0019289e2a08a9c9253001c3ab8b01053e24a406b8a17982e0a3a4ffc24f1139263e14f828e91af0a7c46b497199721e5a462c25702c223124b7c49b184524a657281e087df0b141f7467180ee296c33848d79802296c527482f80820caa40ec4dd16bd1666213843f07b602fc3ba4467867227f21f7ca37136d0d4611286b481b7144c2338582800f036c0038c8d06a2166c06d889501b622040038c8d06a2166c2ad40db991a0fbc06d800715ca12c626384618b361f9a1f7c81d0b320fbc2308007096211f432d859b150912c62a985430a8a21cc65a885c88c30fbc2cc800708c2001c1fc8c12866f0cdc2638a7f10dd11862a984c70b3621ba1f7c599103a22341f788650a8a2a9445286db000e323441743ef911a0fbc1f083c7000e15146638275114a1b6c63e8c3e87df0fbc0db888d08c220ec19b84b088c3001c646854508c209d445286db105f31f42448c4088c31014230481d8b32165c00344b1899212c429588868e23142c6114599991a326a1a8c9ef111d036e53b888e800f0fbc62383510aa2001c06d87e505e60a6c2acc9e914cd036e06d800786a215440038c8f10e9001e1a88551000e156443085991025156638883510aa6001c62383ef036e1564525859910ba20742668830903b2bc4295896e8e23001c3eb85990fbd1566623859506a2156440a85998a86151455286310cea27ac45286490d2e279c1f781bd144e23f4187898f162a0c241a3808119491566623859506a2001c4b743ed8292179a1a5c25106950d460038c4710f2219405983510b32205a1a8c879000e21942a28c4715ca2a9431889e711fa032c0f080df06a20ce44ff435187de2e944468851037a0cf46538cb08697144c2f141cd88aa119c6114007988e001c0e6834b0aa2131c2ce887e8697311c00383ef0fd20a6c1798c1c83c307842a8855310d9078643885591101073600380db988e0cd41f781b705e631fa003cc47039a15440038813102a14ac53289d6800f0d440e6855101b621d431384c70aa615444368849104a1c9464685410a8a001c04e80af014207844528273031e128400485b70b66310c4f086250d121b7c36e864f0d2e0c2410e8557179e10ac02e8085162d036e0e680df06960fb406d860d899a1f6a1f6cc470c1a14ac1f7834b06a207340db897109620fb4266883487db285c04e8541099a1c4440e882f070e0fb414982df0612191c45a8bab094215da306c1cd0c1a0d2e1a881cd0aa6311c1f78a75108a208443581b714f61db4263886f000e14ac04e849709620cdc1a5861988a6235a1a5c3db06960f7a1a8c1cd0aa2311c1a886190cab16544414627899a20da30ccc470c3216543f5461987de311c30c852b036e2bc42ca84cd107918662a9859510e50d460e68351112a18364b88a848bdf044c1b6452985f20a4a1a8c1cd0aa6131c43741cd988e0fbc0de85410a8a2144414872d102e21e466081cd07c20d442998529107617bc05780a10c3209cc461818f001216dc2d986250bda301c36f864f0b920c3c184821d0c19186642888290e5a21e462381cd07c220ec2f780a107de06f42a08631114a279c32486db061e0c242bb8579043a0dfc2158c070522140c2f586650c4e1836123805d006a2d522f7cc8d0a82151413a8a210c5618c445280350c6a279c32486db01ca0c3c18485770af228a40a2821d06fe10ac2f389031252137c15845298a6607341f0872d105221441f781bd0a821514003809d015e02ac050877503c2229413988c3031e00242d98625180e1b7c36e864f0d2e0c3c18482df043a091c04283fb16e20f6c2138453091e308c23585290b2507861fd85410db62e7a003c3ef037a32342a0854504ea18ac31888a50c6a279c32486db061e0c242bb85791452301c148821d06fe140c21585eb0cca18643138641048e017404082eb01c2034c494800703c10d461a885ee8ab7)))) (q (q (ReplayFast.packedGroup 6 0x2ee0e88091150a194c08d80df182602ea18cc3190636208423883e48f8b11c43e240bb8aba1b1445a86cf0c9e1b0c475867910c2219c42e8841103e157c53c847101762d6c5b9843b08560f9c28f86290bd20262329ca5f0aba1b0c33c8cd7078e23ac06f8ca710aa2e644f98b57193902460e8809107ef1e0c26188128123074404880d18f22130c43a409183a2234432980d101ae032c0e880910f261df43c78b5508e210244ec87870d860cbc5df409183a22a440e880d101ae194c4d180d50052032c06f89d90d8619e460987c707ee11c41638609004a01dc03c89d90d9e193c36186790f8e11c41f58b3d06320e4c3b58b5b0121268e06f8c1318f1194e0e8865311a3297c3cd465381a2035406b80cb099e1e3c54684710592276466086c30cf22cf2068c1d101a21f2443e884710461c843c889d90d9e193c46e86530ede029432c89a28ca721f44ec86cf0c9e2b743fe86530f5a1e4443e8b2f11a21ff416f82c913ff1eac4ff40d181a21e6c0e88a5f898622120c0c18113fd0fde2ae86cf0c9e297a068ca8503a20fdc068877d18262d52068c3f7150a074406f8c1301a11f1619780bb07c90096010802507d50346206855d067a1b3c32787c708e203443e2876b10821c6440f830f16b6090404840d198f21f1c2ae86c30d9e193c52f8679156e32e406887ca99730b1c32e82df18ff26ec4ff465d863211c436188eb139e26742c785670ad2197263cc55d0d9e193c63c8b5d0f5131e63e384710aba1b0c33c8cd7156e2cf41c98a910fee2d5c3ae47c78f8e1db43fb885c87ef07441fb8c1388122982567c2d9196919761c986cd0d2e1b3c327830d190e2b3c11a832f0cb90fde54283f718262a363c0878f15962a344ec4c13881a0cf40e88c1305be0b9414981831221304e2ae86cd0d2e1b3c32786c311d633646098471159626742c787ff0fea159c2b4851b159d304e2ae86cf0c9e303e56e87fa87ef2a14206833d01be303c0a987ab05be0fdc3be87890dea1e343c7877b08e20eec5ab89d914b20f9a1fbc55d0d861b3c366864f0d2e0fda3d5c2c903010fde33c88eb19b21eac4ce83f708e2159c2b4839309aa2b3a607c4cf0d152d5e4ec86cf0c9e2d6c04c85eb18de0c22567c30d190e12441208ace8f5723443d54a9189861f2a542c1d114df100c5304181852606041594a5f86120b943dd8ccf0ff127fe14982b3044e06ea4f9c87318f2219a40ac299181d07460e8833385322f8a0e8c1d115ca0ccc14f81b7051e30040ab80f30caf27fc40a43e993e60c220e8cae506661574367864f036e074414f828f1802055c07989ff1509074614f81b70082074411789f3060d02462ae86cf11ba029432c86c311d6024461685ba812302942ae86cf11ba1b0c33c85490a8e22b45ab83e70bd20242199cae5066629ba05dc55d0d9e23742a583c3115a09cc0ca818901750cce572833307d2217c20486569347257c184886b84822b4232ccb9d1871029613480a51159195e41a84d70f210fa643e87c90aba1b3c327879116b20f1c36186790e42211c25480df0cae1034435833d12be0c2412082e915a2268c2f5809907d1195e3c8840309ae20d2329c1530d750cce57284a901be297c19e84030812195c3df87c10fa61f1c3e284710776157436186cd0cf21a5c55b8b3d0666194c32c85f115222e4e2468c87085218a2548c8eb0ace26741748b930d71195e52f840908060cf457284a901be195c54887790fee21a2548c55d0d9a1a5c367864f16b62d545ac80d110ba210438c847112be135464384910482281a068c55d0d9e193c5ad86c30cf21fdc068876c918f10ac21d84dd1826197232bcae50aba1b3c46e864f14be102432b8735105a216439b879b10d2257c26a8309048208d411c888b0f6e23144db88071156115c1718a908caf2b942ae86cf0c9e102432b878d198e32e4666465795ca1574367864f16b61b0c33c8403067a12a406f88c70f1e03462388ab7167a0ccc32b80998122034404c88ac918f100c572855d0d8619e466b86cf0c9e0cf42548b59118e257c1848add04820ba43fd89a3156d231e572855d0d9e193c5ac84030d8619e466b88dd067a12a44af830904820b7c17489a318fe231c55bc471172d231e41088c693470e4c55b48c7908a1eac2dd81911346231a666cccd0f5131fe3618679080631fc2388b3d01960a4c0158c9e99b323ac33c831907ee208266bc021004a0fa438e4cd58ace197a669c7d30fa231943af4cd18fee329c3bb4c39987209ca667c7f70ef22b743b14b9990e62b2c40249e389ba240c5cc89e2999b054c3544cc98f562b2c3d04cc795ba1fe2660c78d07fa119424385830b52141c286878b0226254a65cc23912bd32d62c1850f0b51297e572849914be003235bc6b7194f157c3634c9192520a12370cbd905aa0b0c3d9880304721b845654ac181ae32445bb404780da053c02380f891bf11c456088df0b2106e60dc81a6874f11c41d34b558f1e1e343ad847116a932963c782630f19278e616865d0b11247648e88aa81e303c44f14c9d993a1ed2646c3070c8a191c47588a31386231a63fc1530d4d2b9e3e7886504c62b9a22ec45d159531f663e864d0d2e12340ac842715d131f63d9888d06120c3c16f824314e2114457443a784720644187896d0c8a191c32680b511d6) (ReplayFast.packedGroup 6 0xa140d086a881ef2fe414240f1853e25ca04ac047098a03cc02381d1012a03c42048041096a2184436847103121ffc07b8acb01f21dc20c4c47110c20a7c5ee867b031103e648588ee81ef0a7c05e80f701f119ee14f82c318ee24e404e86990d520eec5c440f183a212d43134095808e0a7c0e883fd08060a3419c80f1141a0b7c04a859190c2130441840958b221dc421c8bbb0abe15ac44180950ffd16462c886e90d2e130447845918b1a15ac2c88095153d164651c84c1107903c605e80f081e703cc0e884ab8956204a29ec4c1101512ae25a881682b70a7c4a3891281e7056c07981d11102245465b421b843612b2079c0f30b4d0e8e2ae86c30d9e1b1433c88eb0c9e22d418c83a30e4a2124441855f149230144e48b5b185a231a1d1c55d0d8619e418c86cd0d2e1b3c32788eb07460f9c1f58547095616221d1c84510e61c74419855f149230142918b5b087610ac28f8c09120503ce0ad8047053e07442c880cb0052035c06a80f30746102442e886108e21574361867911d60f9c2a38af310c6093c4c986a8874710340ca853d0cf60cfe1d1883710da157436186cd0cf21a5c1f5833f09210e8e2ae86c30d9e1b3433c88eb0c9e1a5c18c83a3004a0f9c1f5854707820e4c2c685890a460ba428f895f0922321c63a43a3906630245ad830905ce0e8a0cac1950cf711c432e4195832a1574361867911d619ec2c682e50fe62f043fd467b8a8e15ac1f387fa8a7b119416485830b52143c29e893a8cbb21b426088328b230c7c02343a3990e2c5438e876d1722170412c85890a3e199218fc29f0aba0a26367864f051106ee01d816101f1056e02381d10376056c414872d110222342af843704c629e4438890d0daa1b6c36e80d7067220ec47586730d2e302c17a8a3901760c7c26142f585be27b2116cca710e506ee1e38047053e074411681bb019600a406a815b110224342388b5f0b221dd433c867b0d221b9c565880305920e8c03b82f5056607b449143a388e21cb4414885100f21b8444389cf15e60e8c32e46e18082093c53f415b808e08b40dd802901aa074420180cb02b621b4329c471167a146e52c855c82b715740ad8471053e194c25d886e82b71b0c4758679053e146c03b8b3d1822056c3fd451b80f21b0c366867911d61a5c18c8cd7167a2114329886f0a362bcc1d1858f0cbb159c2b48ba28ca7010412789930d4d131614f8a16837706ec02340bb8a8e02ea261c58b0a46147c55a43f788722eec2a38ad8845b08b402343a78f961fdc3b8422d878e103406b81bb853e300a0cac8810ffe15ac1728b630ab9056e2b58afa81e3035c14f8c01051a0a3c078822d01f200ec0ad8076808f074402388850f36130c4474047808e205c0e8804707ed02462af8a9c808f011c3c881d110ea130c43c4047808e1e5c0e880470122304c3c64091808e0f1c0488799150a3292048c0470122214c3ad8439150a1e3c23883bb091a2e24348809d11d631dc56582c30f01011e0e880470376220448a81948377304c2618860808f02440e8804703760e9c131888c874f11c414c89d90d8619e455b8b3d0196265436188eb189e197444141bb808e024414c81d1074e21443968881111a21c4486855f086e035c41d8b77051a08b416f8a7903761b5436d86dd02f623ac33986970a4628e42c58c0b050a11d428f809d16dd0e9e048829913b21b3c3278ca710e6035c144ccab0519011e048829903a2214c14487750872011c23883bb0dc20a0c04e8b88808f214c3ba88810e5a20a4428829910e2243406b883b012a2ddc1468803045a0b7c2b582ff0376011c0ba897f013a1ecc11c830b0c8a191c32688eb0c0a1a5c2918c0b020d0a262ae86c30d9e19e4475864f074e0f842388ab7167a0a2416a82c316ba3322144c0cb077611c4429829905060a0404e8b890ee21a6432e817b05110e9e2ae86cf0c9e02545378c0e812b0a641618283050203bc5bb817b1029024604888170122025443c4173888a05ca068ca931155025604887cf01220744068888f012a24544408797032b131441d418984c6220a04ac85110521cb44408797111a157c1318437121a29e441d86d50dbe1b6c36e88eb0c9e19cc34b852316b6302c04a85db0b7606240ca8b9d189a0efc50940d18122223c04887970122074406887830eea245442888290e5a219441d83fd10e211c41d386530ae21ecc1638c7c8f071dd421c80b715aa200c07a86470d260c3c184848d04720b7c3d9878308e224323c1c3c7081a20ec06b8b2718fd03d645188a9141d034604880d101ea21c4329891505922d0420640f581a202441e38783121a2b9c07a865395f2200a07ac90d08e207443c287b30f7a0b7c4ff80f50ca51ef611c8c8c8f0b1cbc4db88c515611e0e1e3840c8ca70acc1458227844e3082068c09103a2100c41d84c5110102ee506858c8123074406f809101761ef4404870910361e0c4088813103231942ae86c30cf2329c40683fd0812203c3e2880a81770744068809103a202ec66988d119a2304c1f2c76b18ca219a05dc1d101761f2c261877c817702440e880df0aba1b0c36786c50cf223ac32788b501761e6c3c987890f0a1e645ad855f194e1e341fe84090f1e1e1c2388b73065e147c1f58baf0bd6026205dc1d114be2a142ae86c30cf202ec38e84710049)) (q (ReplayFast.packedGroup 6 0x1a4c48d89f909260c8c1d6422581e61fa43eb85710fee0f0c4ec8761044a1e7a1fbc0f30fd2056c1fb879f087a1ee41508974887b1f5c2b887f713b21d84112cb290faa089435743f781e61fa43eb815b07861ee41508bf308720fa407b87d50ad62eec23887e1080618321f4c2a105862fc21e1c7e90fae1f743ec870113b21b3c32788dd16b622c4173819b04e609ec1338269017216c463685da874f0e340c58272874b141c1b643a381e61f8a199c3330f450d5e3f587e10f72157c23880c10aba2ec436186c50ec223ac45a8c4f01ee0b04143896b184d03ee24b8880817f1d8405f80fa867f03cc3eb43339376244a195ca2f0d350c7e4bf8a668633054c49242f585ae0b643ce428982a6247a13cc3bf146501fe249807f024108b60d1898c8433263435441bb93a616a20cac083092506264dd86ae82df2d2c3cb416198aa1dea0a7c14f0601056e079877f01e630c208ecca30f3d04060d1892281fb064c3d940f98fd21f7c65387ea81ef0b943ea40f3804a223c64d84b5110903462b280d081db08fc4af4047853e009e07b80fc804b009440b8523053e1c2c0ad84ab004b0094291804701e6009c07b89d701d903de02087c481db011c29180f300820ce44fe802501da258443c40ed808200ec013829f01da03dc4408189124606cc32140f78b22293c16f829f01ee299c0d989470c86032c46f87fe81ef0eec238829f09821a040808947019603e2076c29f0d4e251c07680f681e70094291829f008e03f419980f281fb030407e82850052227a079c0f3008e148c3f9833b06550416263887e8203027405e8b890ecd03ce08080f310f104060238523053e0ce44fe8c01004a04040828471023a218441b887f07760c841d2848b087210dc3b888531105047608e84b31071047625e84c1110d041643884b510d9040614f808d03a6264c49480d5896a299a046c29f049e097406a894913a100960128c8f011903ce0798874811b00943e4887510f220443918523053e011c4ec86cf0c9e23742608835011a03540828934811b010414f80fd013a1aec22b808c81df0a7c06b89471301023607787fc804b148c0128817126e29f40208218804b02342918047004a1fcc438888d04c62194238855f0b322e82012c523023a009207dc921149100960468523008e09e407d816108e20094020831f01960e8a012c16108e206ec4ec86c30cf2009445882e705d21b3434b86cf11ba23ac14f81950196035419f83e707d60cf42a58547072609d45b9809d020205bc4af8491190e01e429b8a06832b0a7c0ca41bb8ebe311c3e84195851227620b0c87318ca1db207dc08d04f2148c14f8047180208b407d80cb01aa058401d804100ee30440ca416181f6035406580bf053e04040b0807718220654082889481f702fc14f80fb03762522116c22d08e21e144ec86c30cf20c6401282f5019627cc1f5839308190bd614f89470d6e1aa2116c22d10b909e6291829f008e1fba046c523053e023440b870b126e056e53e804102b50866385829f02b7056c06a865683bf056441d411d836e0a7c4ec86cf0c9e0fa2046c523011a0a7c5f1410580820e9a046c7c7008e148c14f865d00821fec17a833b18020fdc44088710eea131406a84710e5a20a44288357011a15ac172826515962eec37586e50dd210f4216864f11ba18dc2a6869706160ab44e283c30922041408e8219010a240c13c85db03be06742d84357982201dc1ab855a87ef0a7c25a85ed0d9e193c18482df14b90e9e127890485eb1f1c291829f0ff6035c023894713020e9c3ba829f01ae251c4c0886505ea290c1fb43a7896a0e9a3fdc5230cba011c3f989a1067620ba32ec523008e0ce44fe865d10161fea32ec523053e011c19c89fd180219723e3c9630f9d197640789d90d8619e4475865d0f8e2b2c54f465d853e304416489b500ee00ec0b080ff019600344f482df0cba11c45c6480b853e202c407ccb71101202e238833f12f6032c14447fb8cba21c23f9c29f0fdf035c4fe866d928e19b23e3c87116561fea0c4c83b10ca062440140d184ca03423e2c0c1070d0ee618486450c8e23ac45189c304e50d5e1dc83568f7b252c43c478d828a0f9a369c64f11ba1b4a291cb01099e148c65e478590c2329c44145ed92f621b21d3c3a710c102662f680988f0709044af471d857e1ed2373c7af0dc3054c53346d38da6196632c826917a51b4e184886b061d060e0c1828e8d2322f447a467b85860a02329c2250d51184664987b28113035c07e80fb0112252229ec4570fdd148e25a846f89721e5a206c55f08e225ec52486c30d9e1b3421d842b11d6193c34b8523180a2d6c28f8903061e0e160428490865f09042dd41d188de2cb204ac91d15b9011e04a888f03a2221402388690812130441f4047812a223c2ae86cf0c9e011c19783c7070a1032124c19f039209241288076870b206c020829f0d1a27a416f8307045e264a197c29f01ae251c346418995960cbc3748611156d025604a88790312011a0e7cadd0ff90626408855d0d9e193c14f86bb17fe0c22079c4c1106903be14f89990e4606cc4a786d305be0bdc3d68077112628f443b4095812a074440980f3008e0a7c0778041122606cc0d081ce81e30e1434a40ef8a7a205a04ac0f3008e025401480ef01e103e614f80f70ca6) (q (ReplayFast.packedGroup 6 0x9dc184864911ce2764246847110e211ac249848b0c8a23ac2fb84d1107620a40e88b150a0e14cc2cc85211856032c25c89af110116661b88375121d14861d686690cce18a42ec85670a41141e39685f9003d12ae2cc827701721f243e789d90d9e1b1436685c90c1622a434b84ab1696257c17287bb05920b1c3af879d015a10e448d8127047e00642c844ab81721f3c255894287530ba44ec86cf0c9e2e5436686970d8a22a42e4848d09262aac269847107522b442f580d301d2039400888a0895702e43e482770f9e276436686970d8a22a436785c90b3214cc255875f015a10e448d80eb002a1642255c0b90f921f3c4ec86cd0d2e16643be84ab05be0b943dc87bb0566262c24285ed084e17a428385828bdb1bfc4da824f09260e7c2f48507143517a662b81630f8516fe05685f50bee18144548649024e0f54187830916b22d4c00c837d04722de22ccc0b917090cce16f8b0e85eb2d7417a4277804e02e439f87510eae0ccc39d859904ee0b943a08743052e0b0c47442778e7609dc04e855d0d8a22a436188eb079e151c1dd858b0e9e133425a85170e921d4c57881b70e811666013873b0e7e2d2c17287410e860a5c638453d85860acc0c286b484ef10e439c8c25096a09da199c027064b133c3ab427789321d4a05cc0b9101a09dc01388110e8a2e9440c4277804e02e440687450166166436788dd0a7a02e4408880d004e1664192827705be1d142df84390eca0b240cd83328b7f02cc31945998aba205a192c0b9101a009c3a288170aba1b3c46e89de84ef02e4013881104ee20343a280b30e12202440b855d0d9e1b1436685c911521a5c4568197064916461ea849301d6020c58e8345075a00e42e7866a864b039419280ea84ef02e40138745102209dc406431b8b160c6c2c6427781661c2440488170aba1b0c36786c511d623742e488a904ee15242a5826704d2270c4ce89eb08ea285407280151399147e5e28c5a8a3322d45e28408897b157c322864711d630f42c584410a3e0674204440d936e095c2f14031806203aa204c8a3187a09d42178b3887cb066c62243a589d60aca1d1caa51866277a19fc50b03d6083a09bc455026d0c6e23a851883e713ac0f9427982c60e9210cc69b092502e601380b904f21d3442f8719103e2104432886713b2257c1f286cf0d8a1b34594822f0c9e23742e488b50d2e1fe45ad830913920cfc27681fd030e1ea4162821884f302e401382790ea221e443d80b3115a15742a586cf0d8a237445488b504f627ac25289c884f309e45d2882b0e620c6c44642798eae329c3ac40b9804e02e43ab887910ca2bfc4018279084e10e43ba83a303360d443d943a395fe200c3ba80b304f618c445289e70c92039418480cb05be1fa43d5892286a30b2465a4279804e02e43ab887910ca02cc39680f50c8e17d43498b5b06120c3c072848d0aae11c42f580d301e709a413c40b9804e02e43a8884710461c8442f80b30aba1b3c362864f11ba172445488ad04f6152c4f5801b071a0c244af80eb01022b4205cc0270aba1b3c36286cd0c9e23742e488a90d2e03cc1128b5b01721d3442083091652257c17387f9067e0d443b580ab115a03ac13383578102004c5d44351833612f43d4433f84e609ec5d6826704d202bc56885b101020e142f48b0b01d102e601387f7063602e439c431b8aba1b3434b86c511521b3c2e488dd142a2a944ef88fd12be070419240b98aba009c59487430172066c18d40b9804e15743a58b290e861b3c46e827304f6099c13480b90b660cfc18dc31b0e790cfe2ae88b115a20cbe11e895e864b152c1338269190627ac19285b10b9a17a401c805d16162f1a18dc57106a1089618d8317103e27ac3a340f380421c6447e86ec817f17fc08640a59186140c60f402781e6009c3f640998c9e23741878659065d009e1d1833f044a056c07980a50132009c13883570fd1009e1fe80268133089407980a501321fac3f48c65017d02663dc83fd01be1c043ec87dd0fd61fa43f0855f1492157404c8471081a10ec21586c30d9e1b1417482e711d6193c45a8b7313c62722052c0a5044a056c20480278542009a2c7c9d50ee9029607980a50f71131612280b48773066c1dc40a5844a03cc3f48409014a26843b087dd0fb21c042ae8a1912be1b3c17482e701ee2374163879f047a02d2052c0f3044a10244d080a50ec102d62ed85bb17aa30e2052c7e90fba1f64380855d014a28644af86cf0d9a2ca417482e711ba182c34b8259016a109c1ed8cb5013a2e1c3cf40b58926155c0428c390bbe176430085d1021a048c09280b506ee07ec029440981e61fa411284090c190f9e0c585b081331574367864f16b61b3434b86c311d619e43f084710fba1c0455f858f060e151c10f838507ce177c04c4225844a03cc3ef4225844a03cc262453796962232262c7eb194e1fa2260c665002616fa25ec5710ca512ce4d884a689572d2c3e7448b88ea123213cc0a704f110f618683f7810a124a1f4c64906110f0e1cb83950b1d089607987d70fbe056c3f483f7044a1ee415083c312ea1e7a1e1c3e901ee0a845f984390faa15ac5dd84710fc211d41e1830b0c9a1a5c24984cd096a0e7c3ed892b0fc90f0e5f7843905421f743ec8701046608fc11e85d90cce1abc1428175013a041c30386050ce6) (ReplayFast.packedGroup 6 0x8d63668697162908a60c3888d01f2027405688cd0eed03e62ae86cf0b9203e4075421f8606009c29e8758839f0b9416f8187043e073c4018781100a03dc2ae805b0d9e0a1414087a10c9e182c04e82d7061e06fc0fd8958839f19ec0e78798843f0b9416f8187043e200c402855d0d9e24643278b5d0f41087e0c3867b0eb2223410f8b3b0fd5087e2ae86cf0b92070607480f98382257a048c3030b0a0f1c05c8091086e29243e740918abe22e410f8091006e0ba417384370ae20f1c52480f910a20a5c3cb843704c629e436f86db0c9e17243398b53061e2aac0e0821b01d1024601b8187043e157c048421f886e0c0c2c2802714921d5a048c8b9086e157c17382e901220a1458a8bbd092602742388957137a191c2fa83bf061e0394042821b80422fda01bc58506060f1c01b421983461a2a048c693116a0242018c0b10061081e144875e83c70a5c60e41cf8fd60a5c5f340378b4e00dc255887913b21b3c32781e30586073a0f7c1db0fc5078e01b84ab0fc61ef40edc29717f502a63428a10809710e405682e5015100de255804b04ee0b5c16181bf087202b416a803703760b7c1728bd901ee15744af86cf047217243c080e5039b0a5c59d40378a0e1ecc01b8b4a837f1dd45958762837702b421c80a98612053c041c64d0d2e02a4041419595660904182416182c21d6a0a7c6490c9a17dc34b819501d502a623a848b17761a4c4548a108107124c0e886450c8e192447588a90bee007c1e180eb07aa284458e8317010501a61e587968097012c17282df04ee12ac28380690152109c21c814f10061dd45fa8583022606ea0a7c4350872109c17382e905ca0b7c2ae86cf0d9a172430e8697162a257c11e82390bb217440ed80eb029e07340df41db85ca0b7c04e80b100a2073407b878103b30a5c14141cd8566160c0ea84ed040906fe07b8781052e2e020a7c00f173502a603482770a0e012c17382e905ca0b7c25580a90fd2200c5fa810307961e5c11c814f00f206fc3ba80ad02dd06fe159872f136a044c2d4807702c607bc611414f85662fd4081814f02de1dd408985a902c6308c0f8892282df0c3c45d8122829f21442ed8829177204de0ba89228153141c197855d0d9a1a5c246847109262c5436288a915561b3c2e482e705d22b442f580d301ca03a4058895f04720d24450406980960b940348427087202a440187b306a21dd2054c04b00d2109c2d4853304ee141c17382e90aba1b3c36286cd0b921a7434b8b15099e02a44af8081055e03aa054c61f12bd01fe0e180e880d309dc283804b05ce0ba417282df095600dc42887e910061ecc5388bf5196a040c21081cd08d21dd41b780ad0b5214cc02d8797015201a455985f50bee181434a807e80d317042ec866b0ba20eb40348218815302b442885bf13e101a62e4860b0152014c090405b852e25d201bc55d0d9a1a5c2498037010a257a01bc55d0d9a1a5c246847109262c5436288a915562d3436785c90d960b9c17482e515a201a42ed85eb0c2e034c07280e912be2ee402d861f006e06fc1af837103c60f342a585dc80b713541d440378b8219ac30f80370759012e0258b4b0eea10e413b80ad0e5a20a4428805b0612191432386490c9a23ac30288a90bee1a5c09383d5142203ac0e8848b09260df40268083868a0c6c290405b8b52012c5a58775087209dc056872d10a214cc02d86eb0dca1ba432785c911521a5c18680eb07aa122c249843d002a2c741a283ad0b22199c11a85d880b714cc0258b4b0eea10e413b80ad0e5a20a442881370c8e192432688a90bee1a5c1ea80eb03a2122c2498083163a016a09bc5331696012c3ba843904ee02b4396885109560c3409b869b0d26172445480eb138e28445dd858b08ea087c0e1861e826f1dd456e830d087202b4396885103a223bc38d848b092610f42358871026e0e841bb8b1d107619bc33b86a30b92182c07281210196025c08689af0bfe180444086510bbe0cc410f821a826f10e4249843d091607443d985330e5a20a44288521140603ee3cb8975010f0a5c3f4405b868a1482025c5a915ee12ac0b780fb084e2d2c65a805b0f6620a44288429086a09dc283811b004e021c2c6899d0b1611ac23a83090c8a191c324864d0c6a186c2fb8697044208f421288030096137455e865f0be209b4301826b01a616cc05880e48097081c100804b00f6076c0ec8b4301d5016e2b581630b06200c4e98113066e2fd415b829704520c040a7806d00b604da043c427067a0c84208832b0b1a2674235887107e6021c1f4442598ae298a043c0cb084e17dc072809d010e23941e5c297066d0cae2a3858309da129c35089290cea2db414340fb95ee09dc0b784ab01f60cac29981d10916124c18486470c9222a42fb88e713b210941e58b1c884b20a41e185070a42020c07583cb813a24a414340fb86560f0c13b850702360744245848d0926302c1d08b4b10520c2432286470c9218d445480fb100615ac5558321079a243c2a5860281f720a42358c5702c6308c44d84c301f505be0b7832b04ee141c18486450c8e192431a88eb0d3a17dc47389d909a21664213843504422acc157c3cb0965088641485330bd211ac2c18cb513a61ecc62b84251006040c2b582af0b16076c1108ab48bd32c54248858d075a159c5c986688b33))))) (q (q (q (ReplayFast.packedGroup 6 0x50e13282e5000e157c32286470c6a23ac45188b5055a28e422b89c912b6050c20d80a109090d2e32788dd16a62b44157cbad173a028454d421598520abc1a5821489870ba41738ba8896725ac11e86df0b7623745d6448b831e067424544ab93d21aea254c18f033a02ac18486470917228c45a827513920a4451682690d7911d662286d304821b7c5168ba288df02ac4be8308889b0b0450443b189f231644fd438f876214441c743c98a062d9a192c49b089906ee4eb888082bf057c4e841b98792221a0c4c83b096e306a0b4c40b053e01044f68a050375056e0c588a6804b306c3f4846f0952104444380250f9e001c2c283030eae009c14f815b196e010448b833b01ae05a20adc757004a1f3c00385850606009c2058cb6811b06243b0404793d22492012c0250eae0a643f440258fd209c404685850606056c3ab88650f2e011c1fe8407019200920adc271011a161418181bd03721d5c432888d018212e4440815b1582032447d802682b716141fe84070192056a0dcc271011a12e4192886501820a1423a87b3047222040de81b912d60a2c36f82df128112161bf860288eb0304080828482df153c0b78792856f12d4046c585011a15543e782b70ead11a62cf8886811b1fa457288810eae1f3c14c8411001225c425b808c889f06dc149413f827e025c10d443d834a0a1a214c2e501ee1d8c14b82d71701109614b8a04883b0a5c5264411898e0f22204c2c307e30a5c49c8a54851b0a5c14643e985ae160a1e4cae50b890f0e0d28a24866f0b5c19b43a185ca0e8440142b78fd20324560888083ff00dc13f404d858601341e1809d050e061c11d81ff09da07542c182b7084e040c09243c3824e047c21381030b060adc2768ae286570ef42f240d1800e0342054c55f015106261628188862f0c5c19543a9800e286205dc5430175012e14c804a87430b0c1e5438b800e22b2124c00b0491036e16c80da867f0b1c19f422d857e08b21bbc29d13210d7e0b38b8286a3001c3fb434b8a1e14221a2c38b06510cce01d81c8814f029c197c26904e90cae61c826f04e90c8605680e48097012c131431b8b0a0c0c2d24305853e2a0452740a98ace15a42a380a884db2d4c5db8a788047184c0114197832e277c4528aa30c921b6c17382e904da2d4c1488441176d0c06056822111a90bd63ec8628840f081c3ce42af9852215a13bc0b3085e09dc5454289861e191c38b821e84ef02cc21785790dbe1b6c46e8673154a26cc137c01b071909b6059855f0af230f436f864711ba2d4c5528b3513bd098e01b828084432534072421f916a13c42044219916e23520fdc24f03de06d40e541ef849e2f7c03b41d39252074649181b30395073e4808922838322d446a41bb8676245a0b4c72f131e03fc0da816882df00240e0816f106e0cec0dd41c197c622020dfca8f050905be06b866d02dd06ee2058041032b245c44a416f880227f2046c72f1076221c2058041125202340e9412188020fc207ec42f0af103e6538844e817324a43cb4087883a0efc086404b85861c7201bc037034a1bea01bc2190ef50026004804b0b0a0c0c1e380b90f92009c3a88037010e0c2432488e70aba21e2048c2330a3d021e3c882df05ca1ff43f182c305820a5c43d876f0abe111405685790dbe1724630404b801200dc3c8858506060f1c05c81ef0f9100de00484cf10f100262c28303078e02e401380370122012c3e8873f0f9e1574367860b16960b9400487bb058e0b244af879d0ebe07ec05689588013012c2c28303078e02e407c877d004e1cfc3e7855d0d9a1a5c36288a90d9e182c2e487c10dfa02443e88037030e0b7c17282e90f761ee415a810302421d7c07e879d001203940758013031a23dc04340098096161418183c7017200dc0c380910fa203e43be82df05ca1eec3dc80270e7e1bf43e087cf0aba1b3c2e4860b0d8a22a43668697056a040c090875f01fa1e7424281d10d861efc05180b102de10d41e4818d0b6600241378cd50d7105be3be82df05ca1eec3dc82b30f821bf41d485ed0f9903f615a8a7101f9048605684390242246c00c826281fb1bfc08989b706961f0a07cc3030b0a0f1c05c804b0f9e1574458858506060f1c05c804b004e1cfc3e7855d0d9e06f415385c9006e0ccc06581c0810f128c1e84083815a10e40b7404b812203e40e785371696020c07e82d71006012c0df408381061e5c49180871271020e0e780f9012214dc04180fd05ae06ec0df4083806e03e40e783030b0a061c0488537050e027404184350872109c0ca85070b520c2432286490c9a18d447585f711ce1a5c4f889d904421dd2041c19501060c220e7c3030b0a009c07c8b4b0ead03f616182c103761dda07cc091006e061c2c28303078e02e401382e5039e03f43a18803100a03dc2ae82970d9e1e0432780f9013a02b414382f50ec503f61818585004e00dc04881cf05be061c10f850701fa08a41618bf5050e027413682970fba1fa42ae86cf0d8a1b342e488a90d2e03ac0098263084e10e42c187610b52143427385ee84db141c16f80370b0a0c0c3cb87890aba1b3c36286cd0b9222a434b80eb0026098c21384390b061d6c2d4850d09ce044c3c5426387521642114c7eb052e1e6207ec585006e024416f821f030e08a41618287013a03e407e82c31831) (ReplayFast.packedGroup 6 0x2252064c59f0f9902562cf8800811b010c02784110b3e1d5202cca4707a1010e021804f804a153c2c28303004e00243a6404b899e0092021c04b004a032402182df009e1f7c263898502d2218a027c02505be013c3dc80f70fd62f94046404f804a0c6c16f8059009e0b9401280950f4212d426787ff0f0206dc14f82531469025616f802502d2312c0b984cf0dee1dec58b875a80b3009418d82df17ca013e0b48a3e8097013c01280c900860b7c02587df096a2614212886080970cf4012831b00962f943cf84cf0efe0a840208978809709c417282df004a016414c82b7099e05bc02580948087010c520408d8f3e05cc04640c985be00944bb84cd0fb6031625a84cf099a20dc5eb8786809f09c416f802510ce1fac15b84cf009d02fe3ff8095884a1e02025c299004a012c1318b6909d5016601282df0a9e010c267855d0d8a22d44b5804f910610943cc404d853227d2021c4b5004b1fa40218059078e15c42c28303004a1dd4644804d009e2b3c3d9404f809a010c2b88059078e009464487750b0a0c0c02780bf0f9e066c04a88030b0616a44e988e3185211ac16f83b8817f00943ba804d009e21e4021857100b20f1c64481890b0a0c0c05f880315f221c41fd89aa817f030c4da81430b52274c5c788e307f6121a027c04305ae0b243e7880303360252026c1b90085009602c80430ae21cbc01280bf009a1f3c0558ad510060314299804f01921ecc574845114e20b7c17b846f0496061c19f40c9809e02fc02687cf004a02ac56a880303ee066c23782df0309013e05f804d0f9e21e401280ab15aa200c02c804301be0b1c3d9819b009e16042c883da809f0094055896d047a1cb4119885108de0ba42ed85fd04f618c434b85c713ce2b4c56a805903120cf41fd88db04b2039443888a1019a013c2b440c58b0a0c0c2d4404d808601643978585060601343d982d5196a14f4228404d818a21e408d804d01920f2c58040c990f2010c02c83c703120cf45ec82c30612200c322856b15f223ac4388c8b0aaa163423583f301b204544a980c908a206ee24d892281931cbc1eb800d064e25ba026c53300860164428882903120cf42c283fb10e203242388af910060b0c1e587970472064c18786450c8e193447586050c361a5c026849104b2321c24683ad084e19a40a1862909da159c10084e10b110316443814b10f2221c021819700b20f1c0c4833d058603144018abb191503160218bd905860c2c22e8802817f010c2348189008601642028459004a046c06f80bf0f9e02ac1f28ad50f66200c640850b0a26308c0628b8e817f010c05f8197848608fc3cb805b0f6502fe0218197017e200a0cbc2c302970f2c66240bf817e0c3432288eb0e5e2ae40dd41438586160a05fc04305be0b941088bd90742200c3d98797047e13ec0c989fb0566191c0ea861b040101664328411110e010c2cf8c950011010e012804310f22234428872d105212e43e780590f6602fc18486910286326205fc02510521cb4428888d09721f3c02c87b3008621e417284c31931010e3f4802510521cb4428888d00861f3c02c87b3017e12a43ba8c931006050c18440bf804a20a43968851111a010c3e780590f6606240cb840505be0b9417482e71006324c3ba80ab03a202fc1878c450916191a05fc797004a20a4396885100b21ecc3ba84c5110e094c0c483b50156200c003855f01be1614181861f00f201f405f86df0dd629e44e4842709da14fc28b858908d612540b5814d029601d4227853103d60ae205fc8dd0c1609ec13a8127023e06741348433071a02fa0e8c7cf10a21cb4414802513820d2c36f847480b3121426840438fd2074c3d9888d0086200c5578797052e069456e852103a1010e0cb81d30f6608444468189080a009406f82bf14ee0f2c08d83090f2e191c1d888b5110e27241da84ed124608b40d181e904ae084c021805906b1084616f82e509f2200a0e9c7e9111a25ac36f864f16ba1e5c14b81d3061d07460e8888683a708bc0e9419790ca22340cb88790b0e00220cbc865111a12e43e78411110e06241da8ae51102065c18480250166001c428872d1052191c25e8ada832f20a4428872d004a065c3cb8411110e02cc61787b304a6157c2c282df05ca0ba417388030b4a1dd425982c514e6015c28882110a7e079c29845a58166235422286df0c9e2374305830f0b4a02d2259c2df05ca12cc40144b9911a1fa42ee8411110e2b9444084b90f2e0a5c26887b3034a074612981d08bbb0b7c3f48ae5110212e42dfc1e30f2d169e1878927040114f624d800c898723d421f80ab0a7a30f436f818f033a191c46e860b09860c3c2d2c07d024d166606f80c48b230b240624569821a047a29ec8f501562a2229bc01d0df2327c378447593920a4423a44c58abe17ec36f88dd0c9e12a41878b9505d2131223ac50108e914862b586610c8d147e275875f058a1e72275c2c1057e1d720c2c2b3030a13ac5be851e8373167c0dc43e5847e0f9228fca530525143e4e48a7906fe105440e450d87f22ed2284c50509ee199227cc2bf1831139e21783bd1379137614b80c31921113614b844c839f037c14b81ce89a322f44b544b3858a29cc65944a9895211ba242c2e705d225ac0cd86df096623fa0a1c48504ca001c2af8645160a050a242c0ab15a9)) (q (ReplayFast.packedGroup 6 0xc3c02b8646810f0c042a388d880c7111405682eb0c7a015c2fa801f01d602042ef400185be000410e8a77061e191c45a80df12be15045138c430af2109c031809d093e170a031c303021a0592019c9570d262ef2002c563085e0caa000c00114ed000e23c835d075900060198001028a03942fa89e7115222d4366855d0a862a54621400180660aa40258001000614dc2f34003956622bc5a9400180660aa416f804b05d618f403185df0002000c00286f90de2054c1cc406382c2018c4af830f0b86191c45a8cae80c713ac117808101d617d44f388a9116a015c3668b1101ee11042ae89d50b7215446218c2909b603f4276867d016d00ce0198a7680af22d407b88a90af215f41ee8b4d0ac20dec2dc4033813a0b7c18180df0066018c02e81450292021c2a0810d00ae0c3c32388b5144e15e4213816480af0274043810d0a8213ac18180df02de15e45d086df0b9203a40e1877b0f2203e402b416f813a0c0c06f8427086e05962678056821b1544275843d01f9021e05880a30096037c4af855d0d861b3c36286cd0b921a5c0748bbd02de021c45a80f7115213ac08683dd0af226e45a6857d0ac20d9432f82b30c4a16cc0ea81650a66090c3604165848e12940bc410d813a0c0c21381c300af13ac3ad810d0f22059402b4087916a021c0b7c44106460f72043c09d01ee131c0de84eb048e188404381a504fe0a4414b82f480670aa416f804b006605bc2a885e70e021c9421284cf0de905be01982a90096157436785c9003e179a054c44109f900ce051809d0552012c18180df00f202a408680330482257c511855305d6034c1aa863e821b13ac3ad877b0dee26dc01b82a48153027416f80a90aa20f0c07ec79f084a1eba054c04b0aba1b1445a80a901ef158c07e40a981ee22d4454810d07ba2d342be837b0151043607b809d088202a41e187a481ef22d414840a9855218a431c82ea812b1de43b7859b0ee5021e3db87ad0b361ec2025c0250a9e1574367864f0612012c012854f0aba1b0c4758095021a0b944028b69010e1eec05980a8810f012c1728025012a201407b8a4908821fc438282e705d20b7c2a7855d0d8623ac08686c5116a1b3c327829104da1e042128bca809700942a7855d0d9e193c184802505d20b9c025816f16d20ba4173804b010e05be012854f0aba1b0c4758095021a1b1445486cf0b92237432787310fa220ac05989df154a0164133801b17520c3c0408a14810f012c1748087004a2924220842f0a9e157436288b513921b0c4758095021a1b3c2e488dd0c9e0c3c00f81fd0122277c3df411584de277a043c0250a9e157402586c311d6025408680a90166081a025c2df012a012c0de80870fd603261148be6810f021c5f28024816f2dec357408784e20aa4043851f004a153c2ae86c311d60254086804b037a0b9c17482df06361b1445a86cf0b92193c208830f003e0324117861f013a01e405b89c909da04543cf829703fd04560d2827f041e0a5c4d481e70ec21c0c5cf410d960e157c42a404b809600942a7855d0d8a22d44b58025012a28fa02bc75b0ef630a4539813b00ae1e2a025c0250a9e1574367864f0552021c16f810d012a0c6c36188eb061e08bc05b855f160e012a086c07916a61bdc3ad877f136e1dea025c0250a9e1574367864f061e172400f82e705d21044025861e819300942a7855d0d9e193c187822f05be0aa4043809506361b0c47580b70152157c58340a9804a2924220854f0aba1b1445a86cf0c9e0c3c2e480eb010222a458882e705d2002424480a909ce0a445a240b784e2147c3bb87b514e62bd410a4087812a00942a7855d0d9e17243278b6906420c2406582df0fd6021c1468798810f00942a7855d0d9e182c36288a9015a193c18482e90b92007c04a8b6910aa0b9c18780eb0102177c300808706422d7401880b6810f110c5898087024502de2ec85d10bbe18045bc80530862047c04b810c812b00942a7855d0d9e23740048411016e0254012854f0aba1b3c32780b702de03242148308819302dc0b780250a9e157436785c90c9e0c8418480cb05be0a3407b40b7804a153c2ae86cf0c9e0c2405b8115004a153c004859f004a153c2ae86cf11ba193c20888270e5221343e687b1074631ba05bc11502de06f42b880250a9e157436288a90d9e172446e8009091210441e380df03ee02dc06480b3044a167c4ef8aa501ea0164073801b071a0de4341844b0826213c0db40b7804a153c2ae86c511521b3c2e488dd0c9e10440568309061e007c07582e905ce0204123861f0c4602dc3e0411582de00942a7855d0d9e193c004841106120b7c204811482df00942a7855d0d9e193c004841102de074a04ac0c9153202520e9cadd012905be0e980250a9e157436788dd001210440648b3f02dd074e0e980250a9e1574367864f001210442cf87b116ba1e520e9c0250a9e1574367860b0b92193c004841103ee167c394884d06321e543b98b5316b202b4184803105be0ba45fa85db0206174c08f81230702014a0e8c29703f506e60178c96836f1dcc22f8c80816f02dc18b805883131c34314418589360db20b9c3a70b6505be2cf8794811b2d2c0124043804a153c0218a18809f131c01240438086013c208808d022b167c3f3408d809e010c046841105be167c0128c5117ae) (q (ReplayFast.packedGroup 6 0x252011c04b0bce021c4528a98800b30fc66282df091200cc28b887108fa1cbc428872d105230fc05b81bd099220ec1ff8ae5110203c41b5852d09d203dc002813d05c6200c15986d10046045a07bc72f017e02cc05b82df043a0b8440182b30da2008c3ba8445061e019e61e8646804704ac0878133076e01da002c0bf000a019c54c4005817e122405b804b1006179c17586d1048a18ec31f8103061e1944331864d066211dc002802281e311f461f84c910760ffc05b8ae501e222040de85170e5e21443968533017e00042b882df0606037c611839d082611ec10b806f00ea08ac196802305c6200c15986d1022610840b582dd092a0d3c0d84023800e012c04388a50d4a2a9454c826705d612b4011863a810f192436d808681e330fc29980b705be0d9c1b483af073a085c0378075045603c4171880305661b4408b813302561252078c36f06ce21443968c3f017e02cc05b80f7022e1b440788803048a2b5a07bc36f0e5e214439680b3009603c4122830f15ae191c40182eb114626dc31d83a30f6503c6059804b0b76179c2b28a9915ae09dc45280e38db61b8a05fc0010b361f3426380010f9d02de00080b70fd200043dc87dd0fb21c0400380b30c5e157422086cf0d8a237445489df00b2006c10f8460816f1ee45d287e281631f3c5d28878814728c422080b3051102560a28ac680ff28c422080b3048a0a22033c8a50c921b6c04a40478dbe193c2e4807f061d00c63c7877b0aa6140c36b40198a22092c1698c3680030b7c025803100021fb402584cf0f360a5c4f4868c800300c42b882df0606019c00082e105c6011c2d585330aca006436288b50af210dc2678791052e12aa00cc55d0032150c513843701621b7c36d86dd174217243398697072a007c1e6849306e20d0c0428a06808f166c26384cf008e1e5204dc4cf0f29011e14b8046800300c400087050fea026c3fe8057809602c410e805700ba05240518bbd144e03c2058c30f12be191c45a8a2680af10dc02585e705d618f402b86470d260fdc187409b8002019c16f80310b36200426a84bb017d019e018857105be0c0c04d80670aca1f8c52884370aa22e843f2846b0b2614ac2d5409181220c3a04dc4b10061025607b808781521b8c187406780021f52032c04b111d00c6000880305c60b8416f87e910a21cb441488030aca019443c84370af21b7c36d864f0b9219cc55581e30f2e2d4c01885bb026e16ca032c7e9009612246208061899616fa000c00110a2000416f8061108e2c543498695116a239c513855c80c3012c42c836306c20d6c033806500c20e5c1c8859b109a021c499809513521da408180ad088a048c30385c70ce61b7407c4095858226ec33f4087847e13fc29d86b10d66018e45a88e71886157202fc5530a362e5a028c423121100862ae89ef084a287a00cc55d0aa221d4212894a802b13a45be401187a20044175805d028a038c00a80b68023017c111853b06860eaa000c001088a02b407e80010552012c10e8087028a018a000c001002200641878647116a03dc5e280b1004213fc025830f0c8e186c16f8095056607541018201002e0aa441486650bae190404d8050806721e454188708043000400c8021006502c6220850516e9026e02f805d05d500ce008804b188100862818c528033000411c821d047a08fc11780110552012c00c809b014603dc2be8021028a05245de80330d361a4c05885c911520f740748b4d0a12173c05bc3470071028e36f86dd0b921a5c00f83ed1779026e04a82a905be0f1c06f872d10f20ad415985e7014604f40a2809d0262248c00581ed03e2031c03b8113025a04a41b683b3011e00bc07085f5115222d42bc857d0a8e13b457683d28033025410e82a905be10dc21784410e5a05e42f38145014602dc15a809d0566075408180e50be617d430d88a90a062f1404e85770a92151c04d83d102ca006400d820482cb04dc45340b78146027411040a3812a0acc6398922804303dc01085050af902561608774804320a4396809080230004008821d061e257c3238541116a25a2008c00100960044187895f0c8e19242a088b50bee15dc2bc8a2709fe03dc15482df02f2142432082eb00ba051404a80e48023000415482df009608fc11e823900421b5436f86db0dba172430e867311ce1a5c00f89d50aba179c16085450a82150c2a88141028a052400280e901ca2ef4008809d014605e40b284410a0a0f341be80b682cb0acc0ea816509ee07f428488a70bc218540d74165856607540b784e30a4e1aac2e981648043265c5e280f705520b7c2208021028a025407289e70d9a15742818c42812b110421b80f7013a02c45e2809502f225a42a085730aba25940b74179904620b42cd882682df16bc2e8816580a202da04ac2c1012902de15981d5164a0812010c2eb0bce062431c400185be000415480b702ca191c010821d061d0596056810c804300840004161828201f42f3410d888a1814091810313521eca010c445015a008407ec30f0c8e22a445a80f994222352010c0870042111405680f90dbe1b6c2e4860b0ce603ac09383d50102003c1be8b7881f3021c0108445015a23542be8a110cee172430580eb024e0204007838316f102de05b821d061e257c3238541038102de0438145088a012c17580630c7a) (ReplayFast.packedGroup 6 0x191c45188b513be2a640548803043e0664308405d80020c2202cc2f90515008e02e8059111a133c02e802300b21e6411480df00021ddc44682c1100a0b4c3da8bed00c6131c44440638e662ff4439867100da01e412788550612191432486350bee239c2ae85450a82154415582ad1106075c09f88d31139016603489d505a60b04034807b00b2131c5a8405980020164031407b80d2006c03d859b169e01662b2805912d101ee160801b0b361ff2034c0010eea0b044018565117221e416987b30b3626fc44340238fd61fa44ea806905a6166c011406980361f8a011c0010f3e008c3f340638f42008c400405d80ba2234267822914ae1e6202ec02100ba006c03181db1295006e000801a80c7166c26784c700c31e5414b89391249017e60082970ded0176010805d000221e445c83090aca191c326880300221a5c364809d177a0a1c235810102fa2774241405d804201a4000804b091231042cd8243060e191c45a805d1006159426c405d85f20182010c02100021fa42a98a1880b3000445e40218fd600840008565117201643f087e308fa166c3f384d3112e196c3ed4059800200842b288b910f2166c45e84d880431f543f58059000200843f440598b1e166c00087e90fce0474011c23f09fe0c1c32380630c9100863f1801b91720c242a085bc802b1ecc11f8c40802322344ab887880030044025801b00420054008804b111e154c1dd80011122008c2ae84cf0d8a1e6c454805b15861edc0768b2080430044025888f000222443bc82d700410056008804b00360044025888f0002224400a857f00430b7c3f683f1143d0056008804b002a006e3e9888f0096004442c873501f90056008804b0002224442c82df111e008c01080590ef202b421c805d0b020fc43cd80bf0192040c5fa880705c2006c00a85430cee2b0a02ec011009601643bc80ad0046223c000889105be050c4038931003610944f740598606004401084890b52008c025888f0002224416f82d702c60fc42c1879b08aa216c02c809d130608e456f895e80b3012c00882df0002224416b83a5100e2b7c00d402180460044025888f0002224416f8b2100421b3c32785c900b227ec19081cd0f3501663bc8cad07d1008e008804b0fd9006e17182e10022012c41688590e6a15744af86c30d9e1b142e488a901ca03ac04085c1043615bc5814015815a172407580ad0b92182c1908123024e01ec09f40118036026c00880070166008c07e8393072a017a008c8290136006c05980070776021c011804b002217d42fb88a3115219245528a99125a0c3c08a821d0c760baa008c82910a2026c059801b000e0eec043802301d6004440182e11532099456b862b0c62020433a85c10ade1ae2008c01b013602cc07280cd01961fa44148851000e008c1dd83e100b209c416f804b0606037c1548989054e06f400a82c9058e1dd43d98595110e18b411f82670e2e0c3c2db85ad0c8e192c31e85cb0cce22a407a860f16262b0c218801109e6229a00ac30301be26241538529036a025415a81030b2a221c00a877500ba29c41ce859313960554053405d8f6608fc0418ae0802b1b244c482a70a5206d44da8c2900ba00542c980a78b2e0e6a02ec2b303d60ad40878095131214a40c08a87038a071c03b8bc30bc5006e094809b000e141c00d855d046a03f200dc09b000e141c02580590166214441487e901e617cc2fa85f7114622a407a86490d2a029c4ef8aa515322bbc21a8439061e15242a5826710061dd410e89eb0592006c08a86c9114e188c31d81d505d601740a48491179e13bc5ed40f39052214404d80070a0e02cc0258aa101ca03ac08b821d0102170410d85e7014e09a41df80f30c562af42b686b8822f1c5c18786471146029c08b8aa4825301642cb8879108e1c8404d80fd8166001c02580fc816f165c3f1403582b200d405b411784ce273202cc09b0166000444680070aba1b3c36288dd1152277c251805881fb15741c5895f0d9e099410e85c915422f2450a40b78db211e204dc0b7013603de49e85950f99026e16f80f7098e0b7c07b80f901fa165404d40fd950e0a5c52e40f98b2a1f9a07bccb10fd2065c18786490bee3314146829701960cdc1908774816f00043e880f700021fac16f80b681ef000444640f190f213543c840e7934e2b0a064c439024502fe30386050bee191c58d80ea816f133c0648798800b12441a483ac8003012c00080050fa602dc1328057111d02de025800500021f4c16f8807111e012c5d2887d0166001c41688590e6a18bc02b855d084e10bc220844504ce09a436786c50ef2237445489df00b2006c18e821f0a32229c44587b709b60e3c1628c2910b5015e059838a800b001402b80b7000202c4051cba50e42208c39188470166001c1e380df071618bc2ae854904ca110422286cf0d8a1ff43b788dd115222d44ef80590aee061c00d84ed0a32087c3d6840d1349015e0008005078e037c3e78057098e269202bc001000a1f2421b82df00ae15945288ba10aa211ac5f087ca80af000400287c90dfa1f0402b4005817e02cc003800500ff0e2c2ae85490d9e1b1446e88a9116a277c02c84a50aed008e1f08cd7158a039a002c0bf000e02cc00283bb010e28c42178c3f10521cb4428807f004608740514095889e0a9c4c440878292)))) (q (q (ReplayFast.packedGroup 6 0x16141fc847d07e6032c030406588ae0b8c0338ad7114a111c21980e280c300543e781f70552223439688511052014c36f80ab0bf6152450e40538156193c46e85c90c160c3c13d827501c208dc122826704d2004c2f385ad02821744091811f088e014a019c88d002a1f3c000882910a21cb43ba8065015e028401988711926200c2b282e105c6136413280070daa1b7c31a864f11ba0c3c13982450bb62ea42fe81770d720ac41e0810a80671dd424482df111a20a4428872d07c200cc6498afd0a2e200c03d856504ca0b84171824500c101966498065100501a60558a4a801f02ac21f800e80cb1594650845680c716e44538601002e15a2030c5db0b620d342fd404984ca159418486450c8e18d445188b505560ab422b88ab12b615dc0bb84df0126106405786bc805f0b8c1708265005d00e617182e104ca14cc428872d000a07dc017cad70c3e02045104015852e0694142809d124606cc4a389e902ae032c16f8249005e2c6407040058fd200143cb87b30eea018c00a8595110e073c030401580c621c400287750f661e5c41488510e5a1fa42c2830301be223403287cf0072310400a804880cb0f2c14b8b0905b630444c4815103e61b42024c4ff061e31143238199114622d402586be807302ac21f8039187a01244794063800a1dd43d987970fd2018c2ca888700c21654443800110ca0c0c1e5858100ca0a5c5fe83cb0e5e0f6c006827d03660982031c7750f660c0c4468069047e13fc1878647114622d403187cf01562eca034c88d0eea1ecc428872d0b0a0c0c620843f00c61f3c0558c3d001e191c187823d0466019c2f381410de6181c2e388a50dba30ea033c95b117e115a031c3cb052e0b6c4c482f913d2294a030c3e50f9d012603f80608073020c01c40058fd21e5c3d98005009213ec658404980921f3c0cd80631006019c455406385921654364888703aa08fc2d3404985ae0f2a002c7b30f2e1fa42c2888d00d21f3c002819b0a060004432882910a21cb4213845b08c6114c2ba88791846191c349808309b60c3c18480a50afa08f411985e7028205242a4854b0daa1b7c36d841f091e237434f8bad16ca129a002c7e90f2e1ecc44680690f9e140c41488510e5a16140248063010600e443880870c6222944f386970c921b6c18783090aee2f142be823d0466179c0a48563087605143148669000a03a2043c19b0a060004432882910a21cb4461870704f6023c13386df0db61b7404e80af047a08cc32785c90d3e1a5c5d48309094e05140a4831d07b20fec0748491069220ea024c88d0f6601a43e780870091023e47c8706810f161400a407f8a0a13dc2b2823d046607f423688ab174222942158649161a240a025c38d0095018628284f700fe001c11e823303fa11b402e862b0c62229433c89e70d2e1924248848d061210ac2f38629028a19a41f580e906820eb202ec273175a152432f842b174100e601c8061061d00e6003823d0466017401c862b114a19e432486db061215dc59885e70a8e1e3202ec0070a92152c2bb86d50dbe19e4327830916621e342f34039800e09d413980af0142062c2ea8ba90b5a11cc2e5803900ba15da01cc6d50dbe1b7433c85c90d2e0fac0748491068200e2041c5650aee278436f823d0466193c46e8b0d08ae22ac2ed80af01420f9a03fc4ff047e01844fb407b96ea0c3c323864b116a183c2bb84f10a76158c1b9844880d3000426e886480cf22943248cc280cb0fec665405d8ac62f142bb857d0a9210ec02e40638a0627dc11f864713c2228c2a488c280c3191c5ba89e10e2e228c21d842b0a92158402ec65f009709d4050817280930c3c32388a318d5008e0ce8bd080431204088401b836a0bec149401196c2086a000c0010096004439b801b13ae27ba00dc02300230004032400f80ce0c22000c01b015a000400780210752008c18485430aa2154c323864900d222a42fb83d1064203ac06583470022012403188750f922c7c20e80f08093165c4418873179a20f2008c0b70fd5003e00d87e910522144397872d015a046c000830301be0c2432286470c92193431a8605115200442fb8697110e01ec0b6887900c20c8407588ef113210e40a780c90196025c0a3802f08d603d40938a0109260f5450887cf0092003c41d839f063a01fc20e808305f2296c401808f04be07dc2da826b14d601741554083895e0d4a03fc8870612191c3028127001e191444084bf10521cb43cb8039052e016c2e68989051e1ecc2d8880303560634556407b815a000418486470022221c45a87e90b2e2234222895d0afa30f440184ff0f9e0be408640118b2a166c00840698c92239c32388a901cd018e010800110f60c24564802280c302b400080111415008600080230a82008202ec3cf15560ef464281dc8047000450c402184320c2200dc0010606037c00d802304e202cc010805d00c20be41848649133e17dc47e80cb012a1712030c0b300020c244cf87e880431654010888680bb02cc00083091552267c4014023803603dc2c7801b00460174263859505ae133c030405d8036131c07c402380360b5c3f485950296221a00dc0010046006c3e880b3111a00864cf83088037008c010805d0162006c05187c880bb008c2cd805d12861f3a02ec007016601fc3ba88870e5a20a442880b300ba) (ReplayFast.packedGroup 6 0xe540a485c90d2e007c24980850a72187c2ef85d909ae1a24333800280230064187821d087e2924008823d003615744bd85450a8228a45d886d50dbe0e540a486350b92182c00f85df0bce1a2423c841b056207e4092401b80320c3c008823d043a10fc52486cf0d8a1b342e488b50d2e007c51588c9162a0fb2008c019061e087421f82df0df21e943d380110d8a1b3445a8697145a15f42bc88c909260dd42b0814918e9004653d879d0f4e0064187843f0aba25ec2a88a290f5e1e7c36f86dd0b921a5c21284930ef602140e180470022027c07540198c8e192445a88e71452157200bc0171802003400b80c302fe0a1200bc03901860f7c00c80170042006c14b87970072030c1ed84051975005e0178021003622346318817052e1e5c02488030aca005c1e487b2805f008400d888d18c6205c14b87970072030c1ed804907f6200c1a2856502760f2416987b28033008400d8299111a1cbc6318817052e1e5c01c80c3005e14341ed804907f6200c5b58565110e0f243d98c49006a0ca40b8801906d201bc0fa402f8042006c14c888d18c6205c14b879701ba00c463384f5100600bc3d940318e5e0404006817b0a5200ca010c29900720b5c2c1803109ca00841b6403180720b5c2c180c30711008601c859705ae160c467859518c6030c1b3851502fe082c010813a8037012401b803118920b4c025803901860f7c5bf8345006a006a018c037052e28fc14b8a970a1a0a5c2b284cf0061012e2028bb4806f00dc01c80c307b60fec14b8a6c80930be46338a87151d00de14b8017006e212c63340378092005e01c80c318c6312427a82d3002e00d409a813b04121b240fb811906d6127457a8037001a244c4888a6516d614ac4924049852e133c3c087990aca00c201cc46308a600e40dd836c8073114c2318b71030a0352019c8170172200c3d9888d005f15941e4401b823204e200bc0170066006c14c8c63005e01d417e814d18b900d6038800c8067005c00d8299018600cc20783868067125c00b801b0532030c6318619092e0f7c193802186da0084017ca3702e1006e0618283050a0b4c0d34017818606f414b805f12e5005602581991759003e003855d12be1b3c36286cd047a08cc32788dd0b9222d434b8309178a003c2dd85e7009602bc22b400f82922a84643848d00ba02bc050842b02b5001600280010606037c3978797001e15c42cb802f0f9e0054019809d01561dd464482d90b06005c01087e9003601541288923033e2d2200dc17100ee04d40a8801a8067003c0028797005e00543e785950002219418180df0fd200d40198aa7100500ce17c8032806b00140078595005e1e5c00a87e90002219418180df05be00cc40187cf0fd21e5c39784570c62279c07280cb001a06cc1494033858e182453882b508a205446408095002e0e744e540158f9e00044328571002a027405587751912036c4c383df07f60ca200ac7cf0fd200cc4018aa70f9e000443287e90066200c1f0859710f21654443882910a21cb42c282e105c6005401a842708a2136c56b8457048a18c42e085c70d2e1a3c091810911d900d62ca85970fd2000443c87cf10ca00cc401801505c60b841f0888710a21cb42c2803907b60fec01a883a8073000443c87cf0066200c00a811b0b3100d61328457144218c434b8a01085a00d200ac2e305c20b7c43283e1110e15c4428872d0b0a1dd464482d90b06142c00b8413002a29d456b8457045e091431885c10d2e1a3c23c803907b60fec0ef4039924604b40cf8499041a07941ce40338e5e0b1c465402f800a03ec00740178a261c4200ac47f12a5003e3cb882910a21cb4002888d0fd200543e78017005e21e402488031926003c3ba402f8b36005c44680050f2e1fa400a87cf1052214439680490612200c32388a3116a01a444682750a92136200bc88d000a1e5c3f480150f9e20a4428872d0b0a00cc43c802f015610fc61e80670c8e0c3c10e80170dbe26e413a86310b8e24bc0b086f2802f087405588dd0c1609ec13a892f0de6099c00b807d02822ea2017c303006616ac2998879111a00143cb87e9002a1f3c428872d03ee1dd464988030aca099417082e3005e21c401c80af0142018403182730c6222944f386970c920c3c30f8385010203a41f180d080c721e441488510e5a32fa030c533000a1e5c3f480150f9e001c428872d03ee1b5436f86dd0c9e172434b830f0c3e02041c28c7b01d100be00287970fd20c0c01985ab0eea324c40182e305c222342b28879002a1f3c000882910a21cb42c283e1005e02bc050806112b610ac60385b3078a063c0684061814214cc428872d03ee1b7c36e864f0b921a5c187861f010203a4029c08501a60e1424985eb082a1a1c23c402f860616ac29980050f2e1fa400a87cf10a21cb40fb802e8067223400287970fd200543e7882910a21cb40fb85850912166c62080330156018443880530dbe13c4516806300ca0c3c62286470c92228c61e85f704ea111c070826704d21302032c72d10a220a444681f700a61b7c2788a2d00c602ac032800700f605245c5854b158d018e0558065019a033c03d830f188a191c30288a3187a09d4223826700c5014e05580650c9e014c28e830e80f708dc12285e680c31cb44288829111a00543e7803301560194401800110ca)) (q (ReplayFast.packedGroup 6 0x209439282bd05a21ffc3d78565002a006a009c59d1109003e44080030f960c0c24480070066003c2c280270ea60124184400f806a1b3434b86c50d9e172446e803300061f2c299800710922094392888500421d4c02380130612257c055821d0ee200dc3ff8265161a16544418565001e00f41c2808101d2014c1f1854c807b187c15785ba806f1d4c44280030f96212441287250dce003c32a4021804200d436288b50d9e23743f28037007a195400187cb008a09cc39389b9084e0fbc38387ae808b0be400187cb0dce064402e8792807b00cc18780030f9600d436788dd0ffe22ac0c387e5045e266c03387928047008c2dd4037806a1b1445a8771006e1ffc5158654806f00cc00187cb061e0c2410e80350d9a1a5c36788dd104a1c9401b87930cb2155c21f8654806f1f94154872511ae26b403c886d1662232432a4021806a1b3c2e488dd0d8619e401987e500061f2c0038849104a1c9404e827508ae09ec2a587ff030e004c3a9802110da00dc3b8830f061208bc10e8a6700ca1e4c3c1809916621e3201bc0030f96299c0a9819b0f5d008639288251092000c3e5809d00261d4c22b87ff05f200dc06b89ed004204bc0c0401384ea099c13d800701ca03ac184895f028a02040098ca8806f000c3e5809d08ae1ffc13a826704f6212441287250ee20d44187830910c2087401b875301d62a841ab403781ae26b41fe83f300a2008201ac0030f96001c2ae403380061f2c00385bc801b21d42cb859f110a013c43f4009898e2202001c7e50006002401987fe80130024001829511060b3c03d40098aca220400481e1006a157436288b500062cdc0068576806b159400481e11102157436288b50aee0cd40d2800d8a061eba004c881001a2184001800916462fac16787711106111401a82f31492221201ac00300120a5403a400994ce2204004800d00060a5406382cd12720cd2019c29505da01bc4ed400d801a0fec00fc837099a2202006c003052a299c00f800d0305007e5338003052a241a006c0d9001a299c04e800318c61dc414a82bb059e0b2c13e87ff11061ebc01983d7003e0c9443a401f82ea212441287270e4a007c3c981b3127e072a00fc193003d00ce4408033064e189a019c00d04fa036444087270652225426781d10f25003600182950e4e06fa004c003052a002443083fd01820222004c009080221d42018881000600dc44283770ffe1c9c14a89f505de0b7c06b828f18be1dc40068883059e0a0418f8c0d1599003621b833914561b5436d88eb0ce6298405d83cf013a0d7a004c0030e4e0a544fa82ef02ce035c07f803d08cd000e00188750012165c409800d10c200043a98299110200cc05e80548067204c4408883001a218400087530532002400188750ee2111401a803305f20afc02687af10da0114535809d00ab01dc14240458ce61b6c5d3859b10fd00ce01a803305b500d6409800d00fa2182019c881066a204c006886100021d4c14c800911ae01b401d80118022299a006c00911021c9c00b800d099e1e4c14b8bfd181a0a0414280c114ce2c240d9867100b2055c022803f00220b6a006c0090b0a000c01a887480132214409800910c20004021400991021c9c00480c114ce01fc14b81a10366011444a815703f5002640988850012220c01986cf0c9e0032019c9d91101003656e87ff05860a1c0ec80610f262d743d74009902622044428849104a1c944ec86cf0d8a00cc32788b50ffe00243b88a49061228b44e4837f05d2024402a87ae8013020c4404003902622044128489001a16142a78009004e21843a9805b1106157400180330ee21ffc041c44d0669016e44083351026003414b8a67034219ec3ff82e5011900364428881066a020c43080170ee2204c4408297001a220c606828501821d4c001c00300330064184400d852e204c04188610e4e016c2ca887f17d225cc14b8727013a0304006875303662792041c8810106220c2ca8104810701fc40980010ea6235c01d806d05322ff444084890ae216ac12e8c0d0e4e07bc0d681c880ff0cd4440407d80021d4c14c807b91020a0403bcc0d066901d6142806f9666299a034ca5b0ab1019e5338065853e06cc19988d680c7133c06281690f2501860d18a6680bb0a7c2ac4055857e1c9c459404b8a662252024c2e705d2276436788dd008e1b1445a85c90d8623ac000800710922094392804910fe015402e88750b3e220c2af89c914920a442808449082a1624292804b0d59017639288251092276436788dd0b920ba417380550ee2001c024887f05ca1ffc16f80470d8a0004430805d1106262c1648465022609e42c1405d916a157c60380231755015600380ab016a259c075404991ba193c5a380470092012e0118bac80932b44184404781420cba01cc6c5116a1b0c2b28265000e256c148857706fe112420b86b8806f0bcc026403589122c842cb84c7111d00ce17280318abe00942a786c30d9e1b14475864f116a28e42c58307139214d4287402f84ca230a010c6d1044e14a200fc43f0a0615942bd86df0c16187411d810703ae08c4100401b978a2eba008c1b30491000e21f801914920c3c10e80030d9e1b1436685c9116a1a5c00f8a2b1192124c58a8149010a179a001c01103ee0064187821d087e29242ae897b0a8228a45d886df0dba) (q (ReplayFast.packedGroup 5 0x205c012888f053e0032000c9230012004441d800102f6003c2ad400992a20a7c00481c90076001c1824011896e0002007c25b054628d2006c08b11ad000e25a80018002000a005c001127d0026000824c800f0004177400393ae000a000c0090002003c37f87030e5e300414d801280030024154870300e601c401580290002161400640018e0600ac014828f0e5e0004005868d12260024381870f0e2a00742ca872b00221bdc02f829f0dfe1ad4003826507162d1c2ae80a112be1b3c11b864f11ba2c3401188aa80271bdc003855d0d9e23744604011899e1cba000c0090e660004385800f0dfe099400385650e0600ac00580290526300416f831306220bcc14e87370d6a1cbc2ae838b14921b0c04e80ab084e18d44708698801f1c0c14a8c008003000438f8703005600a439785530aba1b3c3278cab0525003617f82928003002439985650e0600b4005800d0dfe001c00786a90022244c00086ef00861a3439786c70e4611f409040118e0600ac01480110dde0a7414740118016003c3548009001a1bfc13280570e5d003e016802907ea0fec38984cd0e5d003600482a90e0601cc038806b005a00ac005802916ee0a4c60086b505be0a54397891305fe00044218c69002e1aec00c869880131c0c039807100d62914014802b0a521cdc005829305da244c16f808c8007220400488750006204c02585a310fd000e4408627001e002443a8003080e01fc02088810fca03bc19d81948007000c3d7800f01be002443a8043110a22043f284cd106e102c19a800910ea003c14f801302be0042001c00d110600543ff856500061f2c61a802e802b22043f28015001e002443a80631129005616f8015110a0be43f24015804a0034441882500622762007c0150ffe220400187cb0ea6001c00785490aba0e2c36780ab11ba1dc446186e6801f00543ff8881001e220c00187cb0ea6001c00d85030f5e1b843b889550156128413d401b9102003c44180030f96001c36b4015801e220c00187cb002a00241328881078e1d4c0038849104a15741c580ab0071003e0078813001b0024006401590c21d4c0008813001f220400488750b462252004c00f001221fa009c29f0e4e00ec034400f80fe1f9400f800f1026004c00d8753001e204c14d825b0042005400d875300061f2c00788130e4e1684440888313b229ec36787710b9205744a281b90a5d005600187cb001e204c18a85a11102220c4ec8a7b0d9e1b143b888dd116a0052010c00f10260a6c39382ef007e006c3a9825b00061f2c49d8255110216843b88a7b1105006e00f800f10260a6c12d804114d1005600187cb1092) (ReplayFast.packedGroup 2 0x2918003037a1fa43cb8c1700121e5c00080051836001c3d9829b1829001e0fb829b096e20ec0e58007166606a2004c0b900021e5c002829b039500163cb80010016305c3cb829b02ad000640b8001000a1d5a003c29b05e2001c0058a3a800b0094002888e80032bac3cb8c170002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2141039 : (runProg 6 (evenMask 217) (s2141039,get4 s2141039 0) p2141039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h16 h27 h28 h30 h44 h50 h52 h58 h64 h66 h73 h113 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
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
  have good : Claims4 f s2141039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4061,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1098 u30 30),Z2256,Z3446⟩,⟨⟨(R u7 Z340 7),(R Z4159 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1336 u89 89) u122 122),Z2424,Z3739⟩,⟨Z598,Z1604,(R u50 Z2770 50),(R Z3905 u27 27)⟩,⟨(R u65 Z849 65),(R u37 Z1914 37),(R u128 Z3200 128),Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4087,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1145 7),(R u101 Z2311 101),Z3546⟩,⟨Z443,Z1434,(R u52 (R u50 Z2554 50) 52),Z3782⟩,⟨(R Z674 u16 16),(R u50 Z1726 50),Z2821,Z3925⟩,⟨Z892,Z2022,(R u128 Z3305 128),Z4001⟩⟩,⟨⟨⟨Z187,Z4114,Z187,Z187⟩,Z1199,Z2346,Z3612⟩,⟨Z482,Z1532,(R u52 Z2655 52),Z3857⟩,⟨(R u7 Z719 7),Z1825,(R u57 Z2919 57),(R Z3943 u27 27)⟩,⟨Z982,(R u57 Z2076 57),Z3328,Z4023⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4135,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1232,Z2372,Z3666⟩,⟨(R (R Z567 u16 16) u28 28),Z1555,(R u37 Z2716 37),Z3880⟩,⟨Z795,(R u37 Z1879 37),(R u57 Z3110 57),(R Z3963 u27 27)⟩,⟨(R Z1046 u5 5),Z2170,Z3388,(R Z4042 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4065,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1108,Z2264,Z3456⟩,⟨⟨(R u71 Z365 71),Z4163,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1388 u89 89),Z2435,Z3754⟩,⟨Z609,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z2783,Z3909⟩,⟨Z866,(R u101 Z1937 101),(R Z3232 u64 64),Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4097 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1169 71),Z2330,Z3560⟩,⟨Z451,Z1447,Z2594,Z3801⟩,⟨Z679,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2834,Z3931⟩,⟨(R (R Z915 u66 66) u114 114),Z2031,(R u128 (R Z3315 u124 124) 128),Z4008⟩⟩,⟨⟨⟨Z247,Z4122,Z247,Z247⟩,Z1209,Z2351,Z3616⟩,⟨(R (R Z491 u66 66) u73 73),Z1536,(R u52 (R u50 Z2659 50) 52),Z3861⟩,⟨(R u7 Z725 7),(R u52 Z1837 52),(R u57 Z2925 57),Z3948⟩,⟨Z1017,Z2124,Z3339,Z4027⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4139,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1245 57),Z2377,Z3690⟩,⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z1563,(R u101 Z2742 101),Z3885⟩,⟨Z802,(R u101 Z1892 101),(R u57 Z3117 57),Z3969⟩,⟨Z1054,(R Z2194 u44 44),Z3424,(R (R Z4047 u27 27) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4072,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1126,(R Z2275 u124 124),Z3483⟩,⟨⟨(R u1 Z389 1),Z4167,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1392 u123 123),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3758⟩,⟨Z629,Z1633,Z2795,Z3915⟩,⟨Z875,(R u37 (R u7 Z1962 7) 37),(R Z3236 u64 64),Z3992⟩⟩,⟨⟨⟨Z155,Z4105,Z155,Z155⟩,Z1183,Z2336,Z3569⟩,⟨Z455,(R Z1472 u30 30),(R (R Z2645 u116 116) u123 123),Z3827⟩,⟨Z685,Z1787,Z2858,Z3935⟩,⟨Z944,Z2051,Z3319,Z4013⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4126 u124 124),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1220,Z2361,Z3620⟩,⟨(R Z514 u27 27),Z1540,(R u52 (R u50 Z2663 50) 52),Z3866⟩,⟨(R u71 Z742 71),Z1853,(R u57 Z3001 57),Z3953⟩,⟨(R Z1021 u116 116),(R (R Z2141 u44 44) u58 58),Z3372,Z4032⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4144 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1288,Z2388,Z3708⟩,⟨Z579,Z1585,Z2755,Z3897⟩,⟨Z809,(R u37 Z1906 37),Z3158,Z3975⟩,⟨Z1067,(R Z2218 u105 105),Z3430,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4077,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1132 7),(R u37 Z2285 37),Z3525⟩,⟨(R u1 Z401 1),Z1423,(R u121 (R u113 Z2529 113) 121),Z3763⟩,⟨(R (R Z651 u69 69) u73 73),(R u37 (R u1 Z1672 1) 37),Z2808,Z3921⟩,⟨Z881,(R u101 (R u71 Z1997 71) 101),(R u128 Z3294 128),Z3997⟩⟩,⟨⟨⟨Z164,Z4110,Z164,Z164⟩,Z1193,Z2342,Z3608⟩,⟨Z460,(R (R Z1499 u89 89) u125 125),(R u52 (R u50 Z2651 50) 52),Z3833⟩,⟨Z703,(R Z1814 u97 97),(R u52 Z2878 52),Z3939⟩,⟨Z958,Z2056,Z3324,(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4130,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1225,Z2367,Z3651⟩,⟨Z538,Z1546,(R u52 Z2672 52),Z3875⟩,⟨(R u71 Z749 71),(R Z1870 u116 116),(R u57 Z3013 57),Z3958⟩,⟨Z1028,(R Z2165 u105 105),Z3382,(R Z4036 u27 27)⟩⟩,⟨⟨⟨Z334,(R Z4150 u124 124),Z334,Z334⟩,(R (R Z1313 u30 30) u58 58),Z2408,Z3716⟩,⟨Z593,Z1592,(R u50 Z2764 50),Z3901⟩,⟨(R Z833 u49 49),(R u37 Z1910 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3979⟩,⟨Z1079,Z2250,Z3437,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4062 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1100 u30 30),Z2258,Z3449⟩,⟨⟨(R u7 Z341 7),Z4160,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1337 u89 89) u122 122),Z2430,Z3745⟩,⟨Z599,Z1606,(R u50 Z2771 50),(R Z3906 u27 27)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1915 37),(R (R Z3209 u122 122) u125 125),Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4089,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1149 7),(R u101 Z2317 101),Z3547⟩,⟨Z444,Z1437,(R u52 (R u50 Z2557 50) 52),Z3784⟩,⟨(R (R Z675 u16 16) u30 30),(R u50 Z1729 50),Z2824,Z3926⟩,⟨Z895,Z2025,(R u128 Z3310 128),Z4002⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4115,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1200,Z2347,Z3613⟩,⟨Z485,Z1533,(R u52 Z2656 52),Z3858⟩,⟨(R u7 Z720 7),(R u52 Z1830 52),(R u57 Z2921 57),Z3944⟩,⟨(R u52 Z989 52),(R u57 Z2080 57),Z3331,Z4024⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4136,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1234,Z2373,Z3668⟩,⟨(R (R Z568 u16 16) u44 44),Z1556,(R Z2722 u49 49),Z3881⟩,⟨Z798,(R u37 Z1880 37),(R u57 Z3111 57),Z3964⟩,⟨(R Z1047 u5 5),Z2183,Z3390,(R Z4043 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4067,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1121,Z2267,Z3458⟩,⟨⟨(R u71 Z366 71),Z4164,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1389 u89 89) u123 123),(R (R Z2456 u44 44) u64 64),Z3755⟩,⟨(R Z621 u5 5),(R (R (R Z1630 u16 16) u30 30) u64 64),Z2788,Z3910⟩,⟨Z869,(R u101 Z1938 101),(R Z3233 u64 64),Z3989⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4099,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1171 71),Z2332,Z3563⟩,⟨Z452,(R Z1469 u30 30),(R u52 Z2600 52),Z3820⟩,⟨Z681,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2837,Z3932⟩,⟨Z917,Z2033,(R u128 (R Z3316 u124 124) 128),Z4009⟩⟩,⟨⟨⟨Z259,Z4123,Z259,Z259⟩,Z1212,Z2353,Z3617⟩,⟨Z493,Z1537,(R u52 (R u50 Z2660 50) 52),Z3862⟩,⟨(R u71 Z733 71),Z1846,(R u57 Z2928 57),Z3949⟩,⟨(R Z1018 u116 116),Z2135,Z3351,Z4029⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4140,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1253 57),Z2382,Z3696⟩,⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z1579 u27 27),(R u113 (R u101 Z2745 101) 113),Z3886⟩,⟨Z805,(R u101 Z1901 101),(R u57 Z3118 57),Z3971⟩,⟨Z1058,(R Z2195 u44 44),Z3425,(R Z4048 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4074,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1127,Z2276,Z3501⟩,⟨(R u1 Z392 1),(R (R Z1393 u89 89) u123 123),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3759⟩,⟨Z635,Z1638,Z2799,Z3916⟩,⟨(R u50 Z877 50),(R u37 (R u7 Z1971 7) 37),(R (R Z3263 u123 123) u125 125),Z3994⟩⟩,⟨⟨⟨Z158,Z4106,Z158,Z158⟩,Z1184,Z2339,Z3570⟩,⟨Z456,(R (R Z1495 u89 89) u125 125),(R u52 (R u50 Z2648 50) 52),Z3828⟩,⟨Z688,Z1788,Z2859,Z3936⟩,⟨Z945,Z2052,Z3321,(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4127 u124 124),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1221,Z2362,Z3644⟩,⟨(R Z519 u27 27),Z1543,(R u52 Z2664 52),Z3868⟩,⟨(R u71 Z745 71),(R Z1867 u116 116),(R u57 Z3002 57),Z3955⟩,⟨(R Z1022 u116 116),(R Z2142 u58 58),Z3373,Z4033⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4145,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2389,Z3710⟩,⟨Z581,Z1586,Z2757,Z3898⟩,⟨Z810,(R u37 Z1907 37),Z3166,Z3976⟩,⟨(R Z1072 u69 69),(R (R Z2219 u105 105) u123 123),Z3432,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4078,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1135 7),(R u37 Z2291 37),Z3528⟩,⟨Z410,Z1425,(R u121 (R u113 Z2532 113) 121),Z3764⟩,⟨Z652,(R u37 (R u1 Z1677 1) 37),Z2811,Z3922⟩,⟨(R u50 Z882 50),(R u101 (R u71 Z1999 71) 101),(R u128 Z3298 128),Z3998⟩⟩,⟨⟨⟨Z184,(R Z4111 u124 124),Z184,Z184⟩,Z1194,Z2343,Z3609⟩,⟨Z462,Z1527,(R u52 Z2652 52),Z3835⟩,⟨Z704,(R Z1817 u97 97),(R Z2883 u64 64),Z3940⟩,⟨Z966,(R u57 Z2067 57),Z3325,Z4018⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4131,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1226,Z2368,Z3661⟩,⟨(R Z540 u73 73),Z1550,Z2700,Z3876⟩,⟨(R u71 Z751 71),(R u37 Z1873 37),(R Z3024 u27 27),Z3960⟩,⟨Z1032,(R (R Z2166 u105 105) u122 122),Z3384,(R Z4038 u27 27)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4151,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2409,Z3719⟩,⟨Z595,Z1597,(R u50 Z2766 50),Z3902⟩,⟨(R u65 Z840 65),(R u37 Z1911 37),(R (R Z3183 u30 30) u58 58),Z3980⟩,⟨Z1088,Z2251,Z3439,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4063,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1101 u30 30),Z2260,Z3452⟩,⟨⟨(R u7 Z344 7),Z4161,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1338 u89 89) u122 122),Z2432,Z3746⟩,⟨Z602,(R (R (R Z1627 u16 16) u28 28) u30 30),Z2773,Z3907⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 Z1932 101),Z3211,Z3985⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4093,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1163 71),(R (R Z2325 u105 105) u125 125),Z3550⟩,⟨Z446,(R Z1445 u124 124),(R u50 Z2560 50),Z3787⟩,⟨(R (R Z676 u16 16) u30 30),(R u50 Z1732 50),Z2829,Z3929⟩,⟨Z901,Z2028,(R u128 (R Z3312 u124 124) 128),Z4003⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4116,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1202,Z2348,Z3614⟩,⟨(R (R Z487 u66 66) u73 73),Z1534,(R u52 Z2657 52),Z3859⟩,⟨(R u7 Z722 7),Z1831,(R u57 Z2922 57),Z3945⟩,⟨Z998,Z2086,Z3333,Z4025⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4137 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1242 57),Z2374,Z3670⟩,⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z1557,(R u113 (R u101 Z2732 101) 113),Z3882⟩,⟨Z799,(R u37 (R Z1888 u5 5) 37),(R u57 Z3112 57),Z3965⟩,⟨Z1050,(R Z2191 u44 44),Z3401,(R Z4045 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4070,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1123,(R Z2270 u124 124),Z3477⟩,⟨⟨(R u71 Z368 71),(R Z4165 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1390 u89 89) u123 123),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3756⟩,⟨(R Z625 u5 5),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2793,Z3911⟩,⟨(R u50 Z871 50),(R u101 Z1939 101),(R Z3234 u64 64),Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4101,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1172 71),Z2333,Z3564⟩,⟨Z453,(R Z1470 u30 30),(R Z2620 u49 49),Z3821⟩,⟨Z683,Z1765,Z2847,(R Z3933 u124 124)⟩,⟨(R Z938 u27 27),Z2034,Z3317,Z4010⟩⟩,⟨⟨⟨Z261,Z4124,Z261,Z261⟩,Z1213,Z2356,Z3618⟩,⟨Z497,Z1538,(R u52 (R u50 Z2661 50) 52),Z3863⟩,⟨(R u71 Z736 71),Z1848,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3951⟩,⟨(R Z1019 u116 116),(R (R Z2138 u44 44) u58 58),Z3352,Z4030⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4142,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1254 57),Z2383,Z3701⟩,⟨Z574,Z1580,Z2753,Z3895⟩,⟨Z807,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3123 57),Z3972⟩,⟨Z1060,Z2205,Z3427,(R Z4049 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4075,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1128,(R u37 Z2278 37),Z3506⟩,⟨(R u1 Z395 1),Z1421,Z2483,Z3760⟩,⟨(R (R Z646 u69 69) u73 73),Z1653,(R Z2802 u114 114),Z3919⟩,⟨Z878,(R u37 (R u7 Z1973 7) 37),(R u128 Z3292 128),Z3995⟩⟩,⟨⟨⟨Z159,Z4107,Z159,Z159⟩,Z1187,Z2340,Z3589⟩,⟨Z457,(R (R Z1496 u89 89) u125 125),(R u52 (R u50 Z2649 50) 52),Z3829⟩,⟨Z701,Z1799,Z2863,Z3937⟩,⟨Z948,Z2054,Z3322,Z4015⟩⟩,⟨⟨⟨Z287,Z4128,Z287,Z287⟩,Z1223,Z2365,Z3645⟩,⟨Z525,Z1544,(R u52 Z2665 52),Z3873⟩,⟨(R u71 Z746 71),(R Z1868 u116 116),(R u57 Z3010 57),Z3956⟩,⟨Z1023,(R (R Z2143 u44 44) u58 58),Z3375,(R Z4034 u27 27)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4148,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2392,Z3713⟩,⟨Z582,Z1590,(R u50 Z2758 50),Z3899⟩,⟨Z811,(R u37 Z1908 37),(R (R Z3179 u58 58) u64 64),(R Z3977 u124 124)⟩,⟨(R Z1075 u69 69),(R (R Z2220 u105 105) u123 123),Z3433,Z4054⟩⟩⟩,⟨⟨⟨⟨Z88,Z4079,Z88,Z88⟩,(R u7 Z1137 7),(R u37 Z2294 37),Z3534⟩,⟨Z440,Z1426,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3776⟩,⟨Z659,Z1712,Z2815,Z3923⟩,⟨(R u50 Z884 50),(R u101 (R u71 Z2000 71) 101),(R u128 Z3299 128),Z3999⟩⟩,⟨⟨⟨Z185,Z4112,Z185,Z185⟩,Z1196,Z2344,Z3610⟩,⟨Z478,Z1529,(R u52 Z2653 52),Z3853⟩,⟨Z705,Z1818,(R u128 Z2900 128),Z3941⟩,⟨Z970,(R u57 Z2070 57),Z3326,Z4019⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4132,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1227,Z2370,Z3663⟩,⟨(R Z541 u73 73),Z1552,(R u37 Z2703 37),Z3878⟩,⟨Z787,(R u37 Z1875 37),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3961⟩,⟨Z1038,(R (R Z2167 u105 105) u122 122),Z3385,(R Z4039 u27 27)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4152,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1331,Z2414,Z3722⟩,⟨Z596,Z1598,Z2767,Z3903⟩,⟨(R u65 Z843 65),(R u37 Z1912 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3981⟩,⟨Z1089,Z2253,Z3443,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4064,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1102 u30 30),Z2262,Z3454⟩,⟨⟨(R u71 Z362 71),(R Z4162 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1339 u89 89) u122 122),Z2433,Z3753⟩,⟨Z605,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2781,Z3908⟩,⟨Z864,(R u101 Z1936 101),Z3230,Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4095,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1167 71),Z2329,Z3551⟩,⟨Z450,(R Z1446 u124 124),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3795⟩,⟨(R (R Z678 u16 16) u30 30),Z1749,Z2831,Z3930⟩,⟨(R (R Z913 u66 66) u114 114),Z2029,(R u128 (R Z3313 u124 124) 128),Z4006⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4118,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1205,Z2349,Z3615⟩,⟨(R (R Z488 u66 66) u73 73),Z1535,(R u52 (R u50 Z2658 50) 52),Z3860⟩,⟨(R u7 Z723 7),(R u52 Z1834 52),(R u57 Z2924 57),Z3946⟩,⟨Z1001,Z2117,Z3337,Z4026⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4138,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1244 57),Z2375,Z3689⟩,⟨(R (R Z570 u28 28) u44 44),Z1562,(R u101 Z2736 101),Z3883⟩,⟨Z801,(R u101 Z1891 101),(R u57 Z3116 57),Z3968⟩,⟨Z1051,(R Z2193 u44 44),Z3412,(R Z4046 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4071,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1124,(R Z2274 u124 124),Z3481⟩,⟨⟨Z386,(R Z4166 u124 124),Z386,Z386⟩,(R (R Z1391 u89 89) u123 123),(R (R Z2459 u16 16) u64 64),Z3757⟩,⟨Z628,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z2794,Z3913⟩,⟨(R u50 Z873 50),Z1957,(R Z3235 u64 64),Z3991⟩⟩,⟨⟨⟨Z141,Z4103,Z141,Z141⟩,Z1182,Z2335,Z3566⟩,⟨Z454,(R Z1471 u30 30),Z2639,Z3823⟩,⟨Z684,Z1773,Z2855,(R Z3934 u124 124)⟩,⟨(R Z942 u27 27),Z2048,Z3318,Z4012⟩⟩,⟨⟨⟨Z264,Z4125,Z264,Z264⟩,Z1215,Z2359,Z3619⟩,⟨Z500,Z1539,(R u52 (R u50 Z2662 50) 52),Z3864⟩,⟨(R u71 Z739 71),Z1851,(R u57 Z3000 57),Z3952⟩,⟨(R Z1020 u116 116),(R (R Z2140 u44 44) u58 58),Z3359,(R Z4031 u124 124)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4143,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1256 u27 27),Z2385,Z3707⟩,⟨Z576,Z1584,(R u50 Z2754 50),Z3896⟩,⟨Z808,Z1905,(R u57 Z3124 57),Z3973⟩,⟨Z1064,(R (R Z2217 u105 105) u123 123),Z3428,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4076 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1129,(R u37 Z2281 37),Z3524⟩,⟨(R u1 Z398 1),Z1422,(R u121 (R u113 Z2525 113) 121),Z3762⟩,⟨(R (R Z647 u69 69) u73 73),(R u37 (R u1 Z1666 1) 37),Z2806,Z3920⟩,⟨(R u50 Z879 50),(R u37 (R u7 Z1974 7) 37),(R u128 Z3293 128),(R Z3996 u124 124)⟩⟩,⟨⟨⟨Z161,Z4109,Z161,Z161⟩,Z1191,Z2341,Z3596⟩,⟨Z459,(R (R Z1498 u89 89) u125 125),(R u52 (R u50 Z2650 50) 52),Z3830⟩,⟨Z702,(R Z1813 u97 97),Z2869,Z3938⟩,⟨Z952,Z2055,Z3323,Z4016⟩⟩,⟨⟨⟨Z293,Z4129,Z293,Z293⟩,Z1224,Z2366,Z3647⟩,⟨Z529,Z1545,(R u52 Z2667 52),Z3874⟩,⟨(R u71 Z748 71),(R Z1869 u116 116),(R u57 Z3011 57),(R Z3957 u124 124)⟩,⟨Z1025,(R (R Z2164 u105 105) u122 122),Z3380,(R Z4035 u27 27)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4149,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1312 u28 28) u58 58),Z2407,Z3715⟩,⟨Z591,Z1591,Z2762,Z3900⟩,⟨(R u1 Z817 1),(R u37 Z1909 37),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3978⟩,⟨Z1076,(R (R Z2222 u105 105) u123 123),Z3434,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4085,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1139 7),Z2299,Z3545⟩,⟨Z441,Z1428,(R u52 (R u50 Z2553 50) 52),Z3778⟩,⟨(R (R Z673 u16 16) u30 30),Z1723,Z2817,Z3924⟩,⟨Z891,Z2011,(R u128 Z3304 128),(R Z4000 u27 27)⟩⟩,⟨⟨⟨Z186,Z4113,Z186,Z186⟩,Z1197,Z2345,Z3611⟩,⟨Z479,Z1531,(R u52 Z2654 52),Z3854⟩,⟨(R u7 Z716 7),(R u52 Z1824 52),(R Z2908 u116 116),Z3942⟩,⟨Z976,(R u57 Z2074 57),Z3327,Z4020⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4133,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1230,Z2371,Z3665⟩,⟨Z546,Z1553,(R u37 Z2710 37),Z3879⟩,⟨Z791,(R u37 Z1876 37),(R u57 Z3106 57),Z3962⟩,⟨Z1041,(R (R Z2168 u105 105) u122 122),Z3386,(R Z4041 u27 27)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4158,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1335 u89 89),Z2420,Z3733⟩,⟨Z597,Z1603,Z2768,Z3904⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1913 37),(R u128 Z3199 128),(R Z3982 u27 27)⟩,⟨(R Z1097 u30 30),Z2254,Z3445,Z4060⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2141039 ok2141039)
