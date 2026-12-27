import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2296198 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424627) (lf 57349) (lf 57349)) (lf 1333088032240467976) (lf 1695823) (lf 69826572574827)) (node (node (lf 3288473609) (lf 117657945423896) (lf 3288473609) (lf 3288473609)) (lf 35737416605737) (lf 122060287959190) (lf 1711436586065690716)) (node (node (lf 7969822190145161560200) (lf 139650460008506) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104466155389082) (lf 139103322218709) (lf 3522847)) (node (node (lf 87046201075363972919820304) (lf 16644833376) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 46734143692805) (lf 23891312676) (lf 3342667))) (node (node (node (lf 73735) (lf 3408255) (lf 73735) (lf 73735)) (lf 102816082665643) (lf 53331750363153) (lf 140203907735727)) (node (node (lf 1812111379) (lf 117658213859356) (lf 1812111379) (lf 1812111379)) (lf 106114751766697) (lf 123709622493337) (lf 17114579134)) (node (node (lf 85837127537679366701088780) (lf 14362001475) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1423205656265441324) (lf 53332690034719) (lf 3195179)) (node (lf 8264866511433774596240) (lf 1035945575865442438) (lf 136904835915977) (lf 3424599))) (node (node (node (lf 79791760533807327459983364) (lf 12886007872) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 130304007577771) (lf 8855446076609906966672) (lf 132507192107217)) (node (node (lf 1237015) (lf 123156577386536) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 6241869851) (lf 3482023)) (node (node (lf 6375612447) (lf 139651399532616) (lf 6375612447) (lf 6375612447)) (lf 8523341855) (lf 140202699579551) (lf 3522875)) (node (lf 2751766563) (lf 8560262138234951729288) (lf 1941739) (lf 3490145))) (node (node (node (lf 139271) (lf 16107233392) (lf 139271) (lf 139271)) (lf 7449468967) (lf 1531274456545656852) (lf 16712007896)) (node (node (lf 18143619751945) (lf 131952938975276) (lf 18143619751945) (lf 18143619751945)) (lf 170428463366166) (lf 53332555767837) (lf 3358995)) (node (node (lf 18144022470681) (lf 17047347326) (lf 18144022470681) (lf 18144022470681)) (lf 1441187619047604256) (lf 123709890896033) (lf 3227973)) (node (lf 6912548903) (lf 6241787981) (lf 7315497005) (lf 3506539)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (lf 6789194545579406164104) (lf 909391) (lf 69826572574767)) (node (node (lf 5436219409) (lf 16644243480) (lf 5436219409) (lf 5436219409)) (lf 62126769446957) (lf 123709622509781) (lf 16980476124)) (node (node (lf 10404224882845128286226) (lf 13893107776) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550750362) (lf 139103322218653) (lf 3359011)) (node (node (lf 123705863954585) (lf 16644882534) (lf 123705863954585) (lf 123705863954585)) (lf 97926090784102505085681668) (lf 61029808136231) (lf 3211601))) (node (node (node (lf 1122439) (lf 3539327) (lf 1122439) (lf 1122439)) (lf 102816082649251) (lf 101553901283135817486237712) (lf 9372022478413690945710)) (node (node (lf 15944596496403) (lf 16644276252) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607917) (lf 136904298930377) (lf 3187075)) (node (node (lf 121506572230797) (lf 2031683) (lf 121506572230797) (lf 121506572230797)) (lf 69823350956091) (lf 69825364451415) (lf 3391789)) (node (lf 8265006124671490523280) (lf 44535120437257) (lf 136905372803241) (lf 3359067))) (node (node (node (lf 110512261177481) (lf 1695751) (lf 110512261177481) (lf 110512261177481)) (lf 97318390243469) (lf 6107619411) (lf 132507057660081)) (node (node (lf 2080579607) (lf 138549740404776) (lf 2080579607) (lf 2080579607)) (lf 1507492) (lf 14832853147) (lf 3383707)) (node (node (lf 6375596055) (lf 14362992726) (lf 6375596055) (lf 6375596055)) (lf 140200686117051) (lf 1843297) (lf 3326269)) (node (lf 2751766533) (lf 876621) (lf 1941613) (lf 3391845))) (node (node (node (lf 1187975) (lf 16912539772) (lf 1187975) (lf 1187975)) (lf 12819243183) (lf 120960776315028) (lf 136904768684216)) (node (node (lf 1261021641035644936) (lf 105565599039546) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16711688377) (lf 51132995575837) (lf 3211543)) (node (node (lf 53330676293663) (lf 131955623329876) (lf 53330676293663) (lf 53330676293663)) (lf 106115624272048) (lf 1013431976714764448) (lf 3342663)) (node (lf 127004935774371) (lf 7315497029) (lf 139104127639725) (lf 3285391)))) (node (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (lf 25841543503907) (lf 1958095) (lf 110620845065368920025317422)) (node (node (lf 10805715081) (lf 94568469331996) (lf 10805715081) (lf 10805715081)) (lf 62126769446929) (lf 123709622509769) (lf 1720444884832075870)) (node (node (lf 102815008792731) (lf 126456722931776) (lf 102815008792731) (lf 102815008792731)) (lf 3959791645) (lf 139103053652125) (lf 3211559)) (node (node (lf 106113677893777) (lf 138554572243056) (lf 106113677893777) (lf 106113677893777)) (lf 1630279) (lf 1612349146650951718) (lf 3375445))) (node (node (node (lf 1122313) (lf 10470088732) (lf 1122313) (lf 1122313)) (lf 1053944579064422562) (lf 132506252353741) (lf 62129722499121)) (node (node (lf 46731190542357) (lf 102265856147496) (lf 46731190542357) (lf 46731190542357)) (lf 132503030800529) (lf 9150593986187843240136) (lf 3252619)) (node (node (lf 720662262378037388) (lf 13893173320) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823350956079) (lf 105785658223678075989245982) (lf 3359031)) (node (lf 2886000675) (lf 1477224663142137864) (lf 1117020816129196200) (lf 3244383))) (node (node (node (lf 900812294652502150) (lf 14228185172) (lf 900812294652502150) (lf 900812294652502150)) (lf 8707655931444491223180) (lf 1744981) (lf 1085498367919390896)) (node (node (lf 5838725143) (lf 11543273516) (lf 5838725143) (lf 5838725143)) (lf 4228276263) (lf 53332555817045) (lf 3326221)) (node (node (lf 14966595743) (lf 15436734566) (lf 14966595743) (lf 14966595743)) (lf 140200551866527) (lf 1585320401457348688) (lf 3375425)) (node (lf 11342749859) (lf 1794253) (lf 7315742765) (lf 3539301))) (node (node (node (lf 1302663) (lf 94568200896536) (lf 1302663) (lf 1302663)) (lf 12819226791) (lf 1540282755446358086) (lf 8389615707)) (node (node (lf 119307817394325) (lf 13893058618) (lf 119307817394325) (lf 119307817394325)) (lf 106115288604825) (lf 105181121531399715726917660) (lf 3473689)) (node (node (lf 35736342732817) (lf 123159664394326) (lf 35736342732817) (lf 35736342732817)) (lf 106115221553312) (lf 1925351) (lf 3457353)) (node (lf 1384489) (lf 14832771277) (lf 139104127393965) (lf 3408241)))) (node (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (lf 10994520702001000833058) (lf 62128917192781) (lf 140203907735787)) (node (node (lf 14027071633) (lf 109961632350236) (lf 14027071633) (lf 14027071633)) (lf 106114751783085) (lf 119311441666201) (lf 14093884496544365527102)) (node (node (lf 119859250970779) (lf 139650862661696) (lf 119859250970779) (lf 119859250970779)) (lf 8389140525) (lf 9298154428528259072156) (lf 3424553)) (node (node (lf 123705863905425) (lf 139654889193596) (lf 123705863905425) (lf 123705863905425)) (lf 98531217821735768159698950) (lf 16040911047) (lf 3490133))) (node (node (node (lf 22541666230281) (lf 11543830572) (lf 22541666230281) (lf 22541666230281)) (lf 7315267629) (lf 132506252353681) (lf 13577312605488510795824)) (node (node (lf 117108525703317) (lf 11274936360) (lf 117108525703317) (lf 117108525703317)) (lf 8855301943827497287824) (lf 9150593986187843141784) (lf 3326211)) (node (node (lf 990879889489035404) (lf 126457259802696) (lf 990879889489035404) (lf 990879889489035404)) (lf 8523341883) (lf 123710025162911) (lf 3506487)) (node (lf 1351843) (lf 128107668906121) (lf 7315742763) (lf 3375457))) (node (node (node (lf 95118293082253) (lf 15033491552) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 51132995510293) (lf 1007667)) (node (node (lf 1253401) (lf 116559775957036) (lf 1253401) (lf 1253401)) (lf 1396149972701069334) (lf 51133398294557) (lf 3260687)) (node (node (lf 12819095703) (lf 2031823) (lf 12819095703) (lf 12819095703)) (lf 1581121) (lf 123710025212121) (lf 3506497)) (node (lf 1368103) (lf 1925339) (lf 68727060930637) (lf 3457383))) (node (node (node (lf 1695919) (lf 109961363914776) (lf 1695919) (lf 1695919)) (lf 35737416622125) (lf 12617996332616565440534) (lf 8523833403)) (node (node (lf 7969714099905612644488) (lf 126456320278586) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1116998273120665752) (lf 139103053766869) (lf 3244315)) (node (node (lf 53328528744465) (lf 138552827412566) (lf 53328528744465) (lf 53328528744465)) (lf 1613893) (lf 7315431461) (lf 3195211)) (node (lf 26940786647049) (lf 13758931085) (lf 1135037413930401964) (lf 3506545))))) (node (node (node (node (node (lf 155655) (lf 3506547) (lf 155655) (lf 155655)) (lf 1333091880732508168) (lf 663631) (lf 62129856929839)) (node (node (lf 5435957257) (lf 123155503644696) (lf 5435957257) (lf 5435957257)) (lf 26941055115281) (lf 118761685827734) (lf 16980476124)) (node (node (lf 1269787) (lf 12885450816) (lf 1269787) (lf 1269787)) (lf 12752216234) (lf 123709890928797) (lf 3178785)) (node (node (lf 106113677910173) (lf 138553498501216) (lf 106113677910173) (lf 106113677910173)) (lf 4899512325) (lf 195720318058532) (lf 3391821))) (node (node (node (lf 188423) (lf 3441023) (lf 188423) (lf 188423)) (lf 102815948431523) (lf 62127843385361) (lf 140203773452463)) (node (node (lf 1812127763) (lf 123155772080156) (lf 1812127763) (lf 1812127763)) (lf 97318390276241) (lf 136903762026697) (lf 140203706269886)) (node (node (lf 88521223397525) (lf 15033172035) (lf 88521223397525) (lf 88521223397525)) (lf 1423205655862673436) (lf 69825498701911) (lf 3244331)) (node (lf 8265006124671624773784) (lf 1646665) (lf 136904835915945) (lf 3473751))) (node (node (node (lf 79791760605864921497911300) (lf 1105987) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 95119232770189) (lf 5839167571) (lf 132507192107185)) (node (node (lf 17044108140563) (lf 126455112319016) (lf 17044108140563) (lf 17044108140563)) (lf 3959840787) (lf 6376087579) (lf 3514795)) (node (node (lf 2080595991) (lf 14227767375) (lf 2080595991) (lf 2080595991)) (lf 96114251527134608856825886) (lf 8265145767599913156766) (lf 3195197)) (node (lf 3020202019) (lf 8560262142083443769480) (lf 15906726059) (lf 3514795))) (node (node (node (lf 385041) (lf 2031623) (lf 385041) (lf 385041)) (lf 7449600047) (lf 121510599237781) (lf 16712007864)) (node (node (lf 10330320810210796666888) (lf 16644407340) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1396149972701069334) (lf 68725987057741) (lf 3424531)) (node (node (lf 53328528793629) (lf 117661971955796) (lf 53328528793629) (lf 53328528793629)) (lf 106115691389105) (lf 123709622460577) (lf 3162439)) (node (lf 6912532515) (lf 7315529805) (lf 110016824881924623630434348) (lf 3539307)))) (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 1712335) (lf 69826438324327)) (node (node (lf 82209907429036952849055752) (lf 138548666662936) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416572945) (lf 119311441764553) (lf 16980476124)) (node (node (lf 10404368998033204142098) (lf 116561118134336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362559533) (lf 139103053717709) (lf 3391779)) (node (node (lf 123708011454623) (lf 138553901154406) (lf 123708011454623) (lf 123708011454623)) (lf 117111747322053) (lf 196819964190790) (lf 3244369))) (node (node (node (lf 1237127) (lf 10200743943) (lf 1237127) (lf 1237127)) (lf 129205167055019) (lf 101553901350691461298487312) (lf 1974385)) (node (node (lf 46730922074131) (lf 138548935098396) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833297) (lf 123709622395033) (lf 3195139)) (node (node (lf 88521223348365) (lf 16912449603) (lf 88521223348365) (lf 88521223348365)) (lf 4362592303) (lf 69825364451359) (lf 3359023)) (node (lf 1335331) (lf 1477224663142154308) (lf 132506789159081) (lf 3195229))) (node (node (node (lf 110512261243017) (lf 1105999) (lf 110512261243017) (lf 110512261243017)) (lf 130304007577765) (lf 5839151123) (lf 1085498367919587536)) (node (node (lf 47830836387863) (lf 139649252048936) (lf 47830836387863) (lf 47830836387863)) (lf 1507476) (lf 14967070875) (lf 3178761)) (node (node (lf 86441664369572614550798358) (lf 15033172047) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200686117039) (lf 53332690051153) (lf 3244351)) (node (lf 3020201989) (lf 876611) (lf 7584194667) (lf 3424613))) (node (node (node (lf 1302673) (lf 17046757502) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 118761551593620) (lf 136904768684216)) (node (node (lf 1261025489527685128) (lf 12482797626) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12416524441) (lf 68725718556701) (lf 3375385)) (node (node (lf 18143888220177) (lf 16644735060) (lf 18143888220177) (lf 18143888220177)) (lf 106115624272032) (lf 1013431976714698912) (lf 3375433)) (node (lf 127005338443943) (lf 7315628109) (lf 139104396091597) (lf 3309935)))) (node (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (lf 32438613270563) (lf 1712209) (lf 110621361578709332567638062)) (node (node (lf 11879456905) (lf 102265050841116) (lf 11879456905) (lf 11879456905)) (lf 91882494582086001678942224) (lf 136904298930391) (lf 1720444884832075838)) (node (node (lf 120409073885339) (lf 131954281152576) (lf 120409073885339) (lf 120409073885339)) (lf 8389091373) (lf 9298167940976811344076) (lf 3227943)) (node (node (lf 123705863938193) (lf 139654083887216) (lf 123705863938193) (lf 123705863938193)) (lf 56630687899719) (lf 1612349146650951718) (lf 3391829))) (node (node (node (lf 22541666164741) (lf 11274616839) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 132506252353737) (lf 1657386792662171728)) (node (node (lf 46730922074117) (lf 105564391079976) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607889) (lf 8265118743802991411352) (lf 3260675)) (node (node (lf 990879889489084564) (lf 116561655005256) (lf 990879889489084564) (lf 990879889489084564)) (lf 69823350956063) (lf 123710025195735) (lf 3408183)) (node (lf 10699336765825203077155) (lf 128106595147973) (lf 1117024664621220008) (lf 3277151))) (node (node (node (lf 1155085) (lf 14362001415) (lf 1155085) (lf 1155085)) (lf 1062946280693907596) (lf 51132995625029) (lf 1085498367650955440)) (node (node (lf 84023517438318590189256710) (lf 109962706092076) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4228276247) (lf 68725987057755) (lf 3162383)) (node (node (lf 10671579287) (lf 16107044943) (lf 10671579287) (lf 10671579287)) (lf 864796144299262110) (lf 1585320401457348640) (lf 3408193)) (node (lf 11611185315) (lf 1925325) (lf 8389533805) (lf 3359079))) (node (node (node (lf 1433735) (lf 102264782405656) (lf 1433735) (lf 1433735)) (lf 16040583343) (lf 1540282755446358038) (lf 8389615675)) (node (node (lf 119309428007061) (lf 116560715481146) (lf 119309428007061) (lf 119309428007061)) (lf 136902151184553) (lf 123709890978005) (lf 3490073)) (node (node (lf 53328528777233) (lf 126458199326806) (lf 53328528777233) (lf 53328528777233)) (lf 565315) (lf 1892515) (lf 3490121)) (node (lf 26940786663461) (lf 15906513101) (lf 1135039063399416012) (lf 3441009)))) (node (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (lf 10994736874783114616866) (lf 53331750395921) (lf 132507192090799)) (node (node (lf 14027202705) (lf 10469629980) (lf 14027202705) (lf 14027202705)) (lf 132503030849709) (lf 136903762043033) (lf 140203773386943)) (node (node (lf 1286173) (lf 13422362691) (lf 1286173) (lf 1286173)) (lf 8389140509) (lf 1826911) (lf 3457321)) (node (lf 123708011454617) (lf 127008023060679) (lf 1071984270166769830) (lf 3539285))) (node (node (node (lf 40133852274697) (lf 12482723847) (lf 40133852274697) (lf 40133852274697)) (lf 7315234853) (lf 8855446076609906966728) (lf 1657386792661942320)) (node (node (lf 14295441557) (lf 13892911144) (lf 14295441557) (lf 14295441557)) (lf 483379) (lf 9150593986187708924056) (lf 3350935)) (node (node (lf 1302559) (lf 131954818023496) (lf 1302559) (lf 1302559)) (lf 69823216705583) (lf 140202833862815) (lf 3522871)) (node (lf 1400995) (lf 8560262142083443769540) (lf 7449960491) (lf 3408225))) (node (node (node (lf 112711552966797) (lf 15435874311) (lf 112711552966797) (lf 112711552966797)) (lf 3288719399) (lf 1531274456545771588) (lf 679987)) (node (node (lf 18143619768341) (lf 117659287601196) (lf 18143619768341) (lf 18143619768341)) (lf 170428463464486) (lf 68725718605853) (lf 3293455)) (node (node (lf 14966579351) (lf 16912449615) (lf 14966579351) (lf 14966579351)) (lf 4362592289) (lf 123710025212065) (lf 3522881)) (node (lf 2751782947) (lf 128657491869900) (lf 68727060930605) (lf 3506535))) (node (node (node (lf 927837191354318982) (lf 10201194520) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416622121) (lf 122610110881991) (lf 2072701)) (node (node (lf 7969822190145161576596) (lf 131953878499386) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1531963) (lf 121510733455517) (lf 3277083)) (node (node (lf 53330676293657) (lf 139652339056726) (lf 53330676293657) (lf 53330676293657)) (lf 46734412161093) (lf 23891640388) (lf 3244363)) (node (lf 10920688686960707141640) (lf 15906611405) (lf 1135039063399170220) (lf 3539313))))) (node (node (node (node (node (lf 286727) (lf 3539315) (lf 286727) (lf 286727)) (lf 1333091880732491784) (lf 647239) (lf 69826572574823)) (node (node (lf 3288604689) (lf 126454038577176) (lf 3288604689) (lf 3288604689)) (lf 62125695672361) (lf 999917878962077846) (lf 2072812)) (node (node (lf 32437673631771) (lf 109964048269376) (lf 32437673631771) (lf 32437673631771)) (lf 12752216218) (lf 139103322218701) (lf 3244321)) (node (node (lf 123705863954589) (lf 139653010145376) (lf 123705863954589) (lf 123705863954589)) (lf 5704884293) (lf 195720318058532) (lf 3457357))) (node (node (node (lf 319495) (lf 3473791) (lf 319495) (lf 319495)) (lf 129204227498147) (lf 62128917192721) (lf 8855513644349823500462)) (node (node (lf 82814444134824463330082835) (lf 126454307012636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030833321) (lf 119311307448473) (lf 140203706269886)) (node (node (lf 86322065875085) (lf 15435874371) (lf 86322065875085) (lf 86322065875085)) (lf 1564735) (lf 53332690001951) (lf 3309867)) (node (lf 8265006124671624773776) (lf 44535120453701) (lf 128108608430249) (lf 3490135))) (node (node (node (lf 92919001391241) (lf 13422362631) (lf 92919001391241) (lf 92919001391241)) (lf 130303739125925) (lf 6107603027) (lf 132507192074417)) (node (node (lf 1677910035) (lf 131952670539816) (lf 1677910035) (lf 1677910035)) (lf 12416491669) (lf 104576584825608357357961242) (lf 3522821)) (node (node (lf 6375596059) (lf 14228774996) (lf 6375596059) (lf 6375596059)) (lf 106115691405487) (lf 9371954918371161129118) (lf 3244349)) (node (lf 24741763391493) (lf 8560262142083443753096) (lf 16040943787) (lf 3539297))) (node (node (node (lf 647185) (lf 2031751) (lf 647185) (lf 647185)) (lf 91277957943850287122169894) (lf 120960776315076) (lf 16711876792)) (node (node (lf 10330320810210796666888) (lf 138550008840236) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12953526441) (lf 68725987057693) (lf 3490067)) (node (node (lf 35736342749209) (lf 123159530176596) (lf 35736342749209) (lf 35736342749209)) (lf 106115691389089) (lf 1013431976714764496) (lf 3211591)) (node (lf 6912598055) (lf 5436448781) (lf 139104396091627) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 1695943) (lf 69826438324271)) (node (node (lf 10805715085) (lf 139648178307096) (lf 10805715085) (lf 10805715085)) (lf 62126769446953) (lf 136903762043093) (lf 2089087)) (node (node (lf 10404369013426501156891) (lf 117660629778496) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4362559517) (lf 121510330736797) (lf 3309861)) (node (node (lf 106113677893785) (lf 139653412798566) (lf 106113677893785) (lf 106113677893785)) (lf 13691846853) (lf 196819964190758) (lf 3342673))) (node (node (node (lf 1368199) (lf 10201653272) (lf 1368199) (lf 1368199)) (lf 129205167022243) (lf 123709085556937) (lf 62129856946257)) (node (node (lf 46731190509587) (lf 139648446742556) (lf 46731190509587) (lf 46731190509587)) (lf 106114751733905) (lf 136904298930329) (lf 3219847)) (node (node (lf 121506840682645) (lf 17046683715) (lf 121506840682645) (lf 121506840682645)) (lf 4362592287) (lf 69825364418591) (lf 3178801)) (node (lf 2617548835) (lf 1477220814650114056) (lf 136904835670185) (lf 3277149))) (node (node (node (lf 756688309946753158) (lf 1695879) (lf 756688309946753158) (lf 756688309946753158)) (lf 792728653582860428) (lf 6107586579) (lf 1085498367919587504)) (node (node (lf 5838675991) (lf 102266124582956) (lf 5838675991) (lf 5838675991)) (lf 12349374612) (lf 122060556427418) (lf 3227913)) (node (node (lf 10805829787) (lf 15034081376) (lf 10805829787) (lf 10805829787)) (lf 140200686117023) (lf 53332689952801) (lf 3277119)) (node (lf 10773096719422698307588) (lf 12175328519692063703106) (lf 68727060930667) (lf 3457381))) (node (node (node (lf 1433745) (lf 85772107743256) (lf 1433745) (lf 1433745)) (lf 12819226795) (lf 120960574849172) (lf 8523849851)) (node (node (lf 1261025489527668744) (lf 109963645616186) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16711622825) (lf 68725718491165) (lf 3408153)) (node (node (lf 35736342732825) (lf 138552693194836) (lf 35736342732825) (lf 35736342732825)) (lf 106115624206496) (lf 1013431976446263456) (lf 3408201)) (node (lf 783718705347707014) (lf 100344827939109294114897932) (lf 139104396091565) (lf 3342703)))) (node (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (lf 32438747488291) (lf 53331750395977) (lf 110621361574202983892762670)) (node (node (lf 14026940553) (lf 105563585773596) (lf 14026940553) (lf 14026940553)) (lf 91882494649641645491191824) (lf 123709622509721) (lf 1720444884831944766)) (node (node (lf 102265185861787) (lf 16644571200) (lf 102265185861787) (lf 102265185861787)) (lf 8389091357) (lf 8265136760400524181660) (lf 3375401)) (node (node (lf 123708011454621) (lf 16913465468) (lf 123708011454621) (lf 123708011454621)) (lf 98530627489893313900199942) (lf 16040927463) (lf 3424597))) (node (node (node (lf 40133852209157) (lf 11275395112) (lf 40133852209157) (lf 40133852209157)) (lf 3288703013) (lf 123709085524113) (lf 1657386792662171696)) (node (node (lf 46731190509573) (lf 11274838056) (lf 46731190509573) (lf 46731190509573)) (lf 7084346957107568115856) (lf 9150593986187843240088) (lf 3285391)) (node (node (lf 990879889489084556) (lf 117661166649416) (lf 990879889489084556) (lf 990879889489084556)) (lf 4228341807) (lf 140202833862875) (lf 3424567)) (node (lf 11208532131) (lf 119311039013063) (lf 1925227) (lf 3318163))) (node (node (node (lf 24740957888517) (lf 14362402902) (lf 24740957888517) (lf 24740957888517)) (lf 1062944631225090188) (lf 51132995624981) (lf 1085497268139327664)) (node (node (lf 86871620378758) (lf 11543371820) (lf 86871620378758) (lf 86871620378758)) (lf 3422871575) (lf 53332555816989) (lf 3211535)) (node (node (lf 12819095707) (lf 16107823216) (lf 12819095707) (lf 12819095707)) (lf 1144019871287591070) (lf 1585320401457250336) (lf 3440961)) (node (lf 11611218085) (lf 1794255) (lf 7584194637) (lf 3408231))) (node (node (node (lf 1433759) (lf 105563317338136) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 1540278906820018198) (lf 8523833451)) (node (node (lf 119309428072601) (lf 117660227125306) (lf 119309428072601) (lf 119309428072601)) (lf 136902151184537) (lf 139103322218715) (lf 3522841)) (node (node (lf 53330676293661) (lf 131955757547606) (lf 53330676293661) (lf 53330676293661)) (lf 581699) (lf 1925283) (lf 3539273)) (node (lf 22542605918217) (lf 14832738501) (lf 1135039063399415980) (lf 3457393)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3359103) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10994736881380318609451) (lf 62127843418129) (lf 140203907735783)) (node (node (lf 7674638256168252833928) (lf 13892812828) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 123709622493385) (lf 17114710238)) (node (node (lf 2214830101) (lf 1695811) (lf 2214830101) (lf 2214830101)) (lf 8388976669) (lf 53332690034775) (lf 3506473)) (node (lf 123708011454609) (lf 963883583378350214) (lf 136905372803303) (lf 3359063))) (node (node (node (lf 40134926016521) (lf 12483354682) (lf 40134926016521) (lf 40134926016521)) (lf 90673421184014633310388236) (lf 8265082710607389065360) (lf 1657386792527724592)) (node (node (lf 14295474325) (lf 116559507521576) (lf 14295474325) (lf 14295474325)) (lf 417827) (lf 1794139) (lf 3416479)) (node (node (lf 2214846487) (lf 16644636744) (lf 2214846487) (lf 2214846487)) (lf 69823216705567) (lf 140202699612375) (lf 3359035)) (node (lf 1351717) (lf 7969930299079227113608) (lf 13355992209000642732074) (lf 3440993))) (node (node (node (lf 112160656195725) (lf 15436144742) (lf 112160656195725) (lf 112160656195725)) (lf 7449485359) (lf 1531274456545771540) (lf 203417839091762)) (node (node (lf 13745439023113) (lf 123156845821996) (lf 13745439023113) (lf 13745439023113)) (lf 170428463464470) (lf 53332555767885) (lf 3326223)) (node (node (lf 14966841503) (lf 16913129596) (lf 14966841503) (lf 14966841503)) (lf 35738356162593) (lf 123709890961617) (lf 3547567)) (node (lf 56627600613411) (lf 1679437) (lf 8389501005) (lf 3539303))) (node (node (node (lf 1187857) (lf 13892780056) (lf 1187857) (lf 1187857)) (lf 62125695688745) (lf 122060287959238) (lf 8389615709)) (node (node (lf 7969822186296669536392) (lf 16644522042) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228341803) (lf 139103053766813) (lf 3522845)) (node (node (lf 53330676293649) (lf 126458870415456) (lf 53330676293649) (lf 53330676293649)) (lf 5167980613) (lf 23891640356) (lf 3260747)) (node (lf 1333091880732508196) (lf 14832738445) (lf 1957999) (lf 3359091))))) (node (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (lf 101716168319113) (lf 778319) (lf 62129856897071)) (node (node (lf 5436088337) (lf 131951596797976) (lf 5436088337) (lf 5436088337)) (lf 35737416605713) (lf 122060220711062) (lf 2072796)) (node (node (lf 32437539397651) (lf 12885549120) (lf 32437539397651) (lf 32437539397651)) (lf 104466155389082) (lf 123709890863261) (lf 3326241)) (node (node (lf 106113677910169) (lf 131956831289446) (lf 106113677910169) (lf 106113677910169)) (lf 5704818693) (lf 1892455) (lf 3178833))) (node (node (node (lf 581639) (lf 3506559) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 101553310987325458780586000) (lf 9372026984762365821102)) (node (node (lf 1220629) (lf 131951865233436) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 136903762026649) (lf 3162371)) (node (node (lf 121506572230805) (lf 16107044931) (lf 121506572230805) (lf 121506572230805)) (lf 4362592315) (lf 69825498701855) (lf 3326251)) (node (lf 8265006124671624741008) (lf 44535120453641) (lf 136905372803273) (lf 3539287))) (node (node (node (lf 110511187435657) (lf 13422878792) (lf 110511187435657) (lf 110511187435657)) (lf 130303739125901) (lf 5704933395) (lf 132507057856689)) (node (node (lf 47830433718291) (lf 16644374568) (lf 47830433718291) (lf 47830433718291)) (lf 12349374612) (lf 14967087323) (lf 3547567)) (node (node (lf 4228112407) (lf 14362001487) (lf 4228112407) (lf 4228112407)) (lf 106115691405471) (lf 9371950412022486253726) (lf 3277117)) (node (lf 3020234789) (lf 630851) (lf 1925291) (lf 3375461))) (node (node (node (lf 9961593105864873607174) (lf 16912449543) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702699) (lf 990910679573102740) (lf 136904768684216)) (node (node (lf 1261025489527685140) (lf 139649520484396) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12953526425) (lf 68725718556749) (lf 3522835)) (node (node (lf 53328528793625) (lf 126458065109076) (lf 53328528793625) (lf 53328528793625)) (lf 106115288670369) (lf 8302034753247350751392) (lf 3227975)) (node (lf 88859811084653856798556166) (lf 6241755205) (lf 132507057873069) (lf 3211631)))) (node (node (node (node (lf 1327238) (lf 3375485) (lf 1327238) (lf 1327238)) (lf 1400875) (lf 1827023) (lf 69826438291503)) (node (node (lf 11879456909) (lf 92369446043676) (lf 11879456909) (lf 11879456909)) (lf 62125695639569) (lf 119311441764505) (lf 69827243663455)) (node (node (lf 10404369013426501148690) (lf 123158187999296) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8389140539) (lf 139103053717661) (lf 3326245)) (node (node (lf 123705863938201) (lf 16644964464) (lf 123705863938201) (lf 123705863938201)) (lf 14228750533) (lf 196819494158374) (lf 3277139))) (node (node (node (lf 1630343) (lf 10469212167) (lf 1630343) (lf 1630343)) (lf 1053937981860438178) (lf 132505178579145) (lf 62129856716849)) (node (node (lf 15944596496389) (lf 94569274638376) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607913) (lf 136903761928345) (lf 3227907)) (node (node (lf 121506572181645) (lf 13422420040) (lf 121506572181645) (lf 121506572181645)) (lf 8523358271) (lf 105784551419033653416149022) (lf 3309873)) (node (lf 2885984291) (lf 1477224663142154248) (lf 1080992019110232232) (lf 3211615))) (node (node (node (lf 900812294115631238) (lf 14227767303) (lf 900812294115631238) (lf 900812294115631238)) (lf 1062946280693907620) (lf 102157552558725185994768402) (lf 8892402629997261095088)) (node (node (lf 5838659603) (lf 105564659515436) (lf 5838659603) (lf 5838659603)) (lf 1343636) (lf 1810525) (lf 3326217)) (node (node (lf 12819112095) (lf 15435874383) (lf 12819112095) (lf 12819112095)) (lf 140200551866543) (lf 53332555735073) (lf 3350935)) (node (lf 95119098552483) (lf 1695949) (lf 8389501035) (lf 3506533))) (node (node (node (lf 1695889) (lf 92369177608216) (lf 1695889) (lf 1695889)) (lf 16040452267) (lf 1761367) (lf 8389615723)) (node (node (lf 119309428007063) (lf 12482895930) (lf 119309428007063) (lf 119309428007063)) (lf 16711622809) (lf 105180088500219139439820828) (lf 3424537)) (node (node (lf 53328528777241) (lf 139652204838996) (lf 53328528777241) (lf 53328528777241)) (lf 869299194036617376) (lf 1013430876934635680) (lf 3424585)) (node (lf 1035923583015338118) (lf 14027432133) (lf 132507057627309) (lf 3375473)))) (node (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (lf 58827831861283) (lf 62127843418185) (lf 132507192090855)) (node (node (lf 11879587985) (lf 10469531676) (lf 11879587985) (lf 11879587985)) (lf 97318524526761) (lf 136903762043081) (lf 1720444884026638398)) (node (node (lf 119857371906203) (lf 138551351017536) (lf 119857371906203) (lf 119857371906203)) (lf 4362444829) (lf 9298167940976811278492) (lf 3408169)) (node (node (lf 106113677861009) (lf 17047683198) (lf 106113677861009) (lf 106113677861009)) (lf 98531217785703672605851654) (lf 131407277777095) (lf 3473749))) (node (node (node (lf 40134925950981) (lf 11543085063) (lf 40134925950981) (lf 40134925950981)) (lf 3288702989) (lf 132505178546321) (lf 13577312605488510795824)) (node (node (lf 10537345173) (lf 109962437656616) (lf 10537345173) (lf 10537345173)) (lf 8855234388183685070992) (lf 9150562459341049888920) (lf 3293443)) (node (node (lf 990878240020267148) (lf 123158724870216) (lf 990878240020267148) (lf 990878240020267148)) (lf 4228341791) (lf 140202833862871) (lf 3473719)) (node (lf 11476967587) (lf 128107668906181) (lf 7449976939) (lf 3342687))) (node (node (node (lf 9887797112474236461060) (lf 15033171975) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1062946280693858444) (lf 46734814781461) (lf 1007699)) (node (node (lf 117658348609670) (lf 13892943916) (lf 117658348609670) (lf 117658348609670)) (lf 4228177943) (lf 68725718605909) (lf 3244303)) (node (node (lf 14966579355) (lf 2031695) (lf 14966579355) (lf 14966579355)) (lf 1144019321196232862) (lf 1585320401323032608) (lf 3473729)) (node (lf 94569275629730) (lf 1925327) (lf 7584194605) (lf 3424615))) (node (node (node (lf 1695903) (lf 10201096216) (lf 1695903) (lf 1695903)) (lf 26941189365801) (lf 1540282755446259734) (lf 8523833435)) (node (node (lf 6789122479188201341064) (lf 123157785346106) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614182553) (lf 123709890977949) (lf 3195163)) (node (node (lf 35736342700049) (lf 16644751446) (lf 35736342700049) (lf 35736342700049)) (lf 680003) (lf 15705358498) (lf 3162443)) (node (lf 26940786663433) (lf 15906480325) (lf 1080994218401956012) (lf 3482023)))) (node (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (lf 96218878664867) (lf 62128917192777) (lf 132507192058031)) (node (node (lf 1543675923) (lf 116558702215196) (lf 1543675923) (lf 1543675923)) (lf 132504104607919) (lf 136904298930389) (lf 17114710206)) (node (node (lf 51129237020685) (lf 14227767363) (lf 51129237020685) (lf 51129237020685)) (lf 1423172670513840156) (lf 69825498701915) (lf 3522857)) (node (lf 7084274890716363292816) (lf 1035941177416278150) (lf 132506789404873) (lf 3408215))) (node (node (node (lf 40134926082057) (lf 12885426183) (lf 40134926082057) (lf 40134926082057)) (lf 97318390292645) (lf 8855378520966094717072) (lf 132507192107241)) (node (node (lf 116558702772373) (lf 117659019165736) (lf 116558702772373) (lf 116558702772373)) (lf 417811) (lf 6376104027) (lf 3449251)) (node (node (lf 4228128799) (lf 138551887888456) (lf 4228128799) (lf 4228128799)) (lf 8523341871) (lf 140202699612319) (lf 3391803)) (node (lf 24741763391523) (lf 8560226109437932765320) (lf 16040960235) (lf 3473761))) (node (node (node (lf 112161729937549) (lf 16107044871) (lf 112161729937549) (lf 112161729937549)) (lf 7449468971) (lf 1531270608053633044) (lf 136904835801273)) (node (node (lf 18143619768329) (lf 126455380754476) (lf 18143619768329) (lf 18143619768329)) (lf 170427658059798) (lf 68725987057749) (lf 3490065)) (node (node (lf 1318945) (lf 17046683727) (lf 1318945) (lf 1318945)) (lf 4362477601) (lf 123709890961569) (lf 3178821)) (node (lf 3154452519) (lf 5436448837) (lf 8389500973) (lf 3391851))) (node (node (node (lf 2214731785) (lf 116558433779736) (lf 2214731785) (lf 2214731785)) (lf 62126769446959) (lf 999917878962077846) (lf 8389501021)) (node (node (lf 7969822190145161576584) (lf 138550948364346) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 94905178124557991190806554) (lf 123709890928845) (lf 3440927)) (node (node (lf 87046200935750735069642768) (lf 131956428636256) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 5704851525) (lf 195720318058532) (lf 3293515)) (node (lf 10920688686960707141640) (lf 15906480269) (lf 62129856929895) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p2296198 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d5e50c855696ab0aec19381e1163e28e41014b53840a27261b089c90e312d4620f817b07620d844e4876e969f107c2ab477b8ef60f32530ca6116792d36146803f040a03b45a5c71b0fee1bc24fbc0ed0f2727dc3c94b4994fa1c5a5a3c37f0b092d160bd80e69687138459e4b418bae15f259fc37f14d52cf61bf846096770bd459cc49b0cc92cde0b78b35807e03b2599c4ad0cc92cc602d8138965f0714102477d8f5a1ad61e686b50ef92cb60608a949657016c12b4b2983be0cd416d4b2783c2163a0a9c15302311bce3e186f2964b27243774b23844e0952590c41f075d2c7e0f082da8f931f242be4b1d83c207f258dc1e104011e7640f879c9633132408b474d8db21fa43a64b1782a2025c03d4b1590622c4e2b9800e9623187434e4b0f85660a7c03d4b0d86961a7a585c5e5160d2c2621b807a960f17ac1ed4b05873611f23bbc09704d601ea354c6a90eee0f32581c291084a18f2580c30509961a9257fc5bf0c4e09cc1378302835318144d241a3834601ac0d44afd810201fc1b04afb888611ca57cc6590d292bde40a879590121e5257ac33905b92bce18d888e95e3088c1814aef8a7a1332576c6050c652bae2dc858295d317243454ae78736121a572c0bf05952b8e17985ad0cc52b8635e87c90b012b7e0ea80bf059d2b763bc83cc956702f45594adb861623fa56cc9830632237256bc2eb0595297652e879695ab0d3c1a8807a95a714dc3504ad182220c22567c223061102e605c8ab295170d145454acd8a461a52136c14d060a0c240a7826c852f0a5c03d4acb85d62b2605b82ca958f133c3434ac5869e0c0a538c2f714e12b0e18c88c881f302e407c4ac18b4e198255fc5090d0d26b642889ac957b2a741c749ab8b5a26aa106c34b069a01ea0dac20b036a083255dc4df0aad28b651687d2956f129c55b4ab98946198255bc0b901f92ad6111824e9567143c2344ab18aea0f6a557c325060909b6136807a955b14dc2424aab895e2aa617a8664954f074c1674aa5862e22ba551c1d305912a862e48a9f899e1a0a54ec3f707ea1a0a54dc4a90cc12a6630e869e952f17b43414a958736120a549c9d50b1d0f061e08a6c942320b45084a918fee205a547c4a30ccd0f061e183c107161102546c19b095a03fa545c34700f52a263e687f70f2d2a1e43289ac950b09a40a7807a9507102c20683c28dfb1b1c37e4a81853a01ea53fc7f114fb204c3e44a7b83a20b2253cc58514ef1f2435e87f10c7929d61a4830494af0c7418888fe935b26b452b4a7386921a82538c4af14df16b43334a6d87860f041f7838e8d7f1afc3de4a6b8886117a534c5ed0d091bde40686f68e53204c3944a6790c2003a532c8411359298e432800e94c3155c50bca170f25297e15081d505ca082252ec6c10f9a160252dc839001d1c86406872094b30a841044a5785d60b2252ac7970d821f342c14a53895e19aa528c4af094a25aa527c851128a01ea526c841001d1f2e40487ca949720f40074a498d7e1e542304a47855e082a522c0bb094a03f2521c2ef05d6231a520c4af093225da51fc2af0ca528f61778664947720743dc4a39939e1c5251bc157022d28d61fa838c946712343324a31801e28be0dc82c8945b207c3f74a2b86721a52398c731103e1baa514c6070bfe289e03383cd0daa2896406877894470de42354a218a0611a250fc50f0d0d287628d86a0943714042344a198eb21f063e187c09023204450bc8130f75280640e87ee8eb71d6c50086948faf20243eb4a1581760b2a39dc6c70e75284e27081750aa5207640f881c942326b41644a0f8fae20244114a0d8606282e0dd800e94131f4c2c64a0782a60352502c1130999280e291855294031b1c41449ff90461cd6404873493fb208c4fdc8090f4127e62e4868493ef204c37647fd8ffa1972364c6c9127927d603380430da6202c36549f3817a0b3a4f8c4cf0d011b763b486bb80ce1aec36e49ef89ca154a4f6c2a906d9276e0c5819d00f51b264ed893f0d3a187449c884712620e7c31085fd0d921a824f5c8b7137f0bcc4e546c98d9221e44f388b703c227ac19289bf05c11b2636482ef0cc527ae39b89df8d821f642c646c9864a211c49885a9116e07842c687d30fb21b2436087910e6e0b6c32d82bb11da0bbc1a889e100f624cc4ef89e988ba1e6605382ca8d871b0c3cc49e78b5227624f2c25704a606dc11849e3902620424efc4cf108e24c426f84eb126e22644d889de93c3129c33249df887215aa4eec2e506d1276e34e86a10d0e186449889a111321a142f688d3062e0c44482834911d92766176866293af071c0f0857d0b1a27563e389d3903e1f4a4e8c751139f207c39849cd837215da4e5c5a90cc527264048754938f002c03386ab101a1b52358c00b0d5f1ac435749c58fee1f324dfc0c1019a26fa4e1c6c70eb5270627c850b07b526fe2438934937b204c3c949bb814e0b3a4dcc00b079a1abc403877a936f0f6428c42b188720ac432946b980161aec35c49b58e620b72396c06705261b4c405872c9367075416449b18326061403d49af8c421a7a4d6c1d1001d26ae1768666935323b447989a786fe116a356c6d50d5a1aac0ed800a934b07842c649a3819a11d24d0c4fd0a220f6a4cfc1e50c0e1632068c0d10a4a0cb44cec4730cb60b724cdc30b11c5) (ReplayFast.packedGroup 6 0x1bbc5c84c2f850a18f2616c63d0e321fca615c2e9122530a60ed81bf0401309e20286dd07312d060e38b40984b0a2431e4b5d96ba2244185889296bb0c3418b88cc95bb084c37048518b3a1982426c5d70c7920c603582b6903f03046114813838e0812406c2e90595202e45c88b5138d1ede35d87b690131e143d489c6900f0fec1fb846c86030a641538300889f147c29186b5089e1ff2402c5d311890c06545830100f5200e26483089003088c3f147ff838e2d72136c07104d91fde42c800e8feb21a400747e9905a003a3f1c851001d1f8642a800e8fbf20c400747d990d6003a3e1c835001d1ed6423800e8f5721341ed47a99096003a3d2c01f001d1e3e017800e8f0b210c00743a1881a0e821cec40d07390e7e206839e8e9f21340074399880a0e621cbc405072d0e56202839487330dd41cc439786ea0e5a1cac37507291d263a787488e4f1d3c393470f8e9e1c3a383c74f0e0d1b463a786d08d9f1d3c36743cd8f6a0f32033c7b500cd002e3da800a8d671fa43594713900e1c4a3b3c8070ecd1e0e4068adc8d5720343554763901a1eaa3a1c80d0e851b1640586c48ebb202c3b1414b8eba052a052c75d014900763ae801c8e3f1d7438f470190121c0236bc8090dad1dbe404876e8dff204c37f46e590261b92371c8130dc51b8640986e08e7f204c39f46d38f861b4a045c7c301151dfe3e187a48ee71f0c3b943ed8fee0fb23b8c7f70fe91cae3fb87d88e171fdc3b844c5903e1312132c81f04c906ce40f81b28db7207c36d465d90061972384c8050cb91c06400865c8dff1ffc32e45bd8fc216f2373c7e30b791b963ef85bc898b1ea4262444f8f1e113a1f6c78507d91b8e3c183ec879b1dfc1e642658e5609920d9c70903651b8638581b282971c040a546df8dfe052a052c6e701491b6e37080a48daf1b8c05246d38dca0292045c6df0115019e36d80668d8b1b4c03346b78dae019a00ec6c50039002e35b800a8d671acc0054bf5851a2fd25eccbc517b12e060118b808ef310243bc4aff88222bfa136c07704d927d601089f49847125c54a4b238bd22c8a57ac2bb15e92a3617a8a8c83cf00940f3444f86ee113a309c4090c2510a620184288c231024308461588121852298c4070a6114be203852e87130dcc1c440438042010a020c02100810e660138398872f009c1cb4395804e0e52213c403084d10ae201842a81a7008c069477788221dda58bc40f162d013e014804e809b00a4026443f881610fa21ec40b0879110620584408877102c21d40d78056035a06ac02b01a91896208862483db00b40f641ef805a07ba2a2c40f0a89189e20886268a8f103c2a34543881e150a314c4110c5101460148050977309bc5dc4c21824e2c62503c02b140d307e29b8568944b110c06684728db31b6403346ad83be1ab23d7c3cd144a1eba355c6ab001530761bf83ac983717f42c64c198a361a923a0c75d0e81305e1e883d90be52a162bc84608e7b207c39e42ab812e2a1214dc2ab053601ea3fec81f0ff9305642081b9001d1abe085800b0d5e1be23bcc3cd0c221de440687e69827146c23e4c11898e1a82607c3fb07fa094a3e9c81f0fa6162a5dec8f11779303630c869e981709342e48c09837a15f2603c34906051ab63568066980b2f8422d4c038a3617f435247038e06019a600c551074a11c2381c6d310161c0a4d3c657134d2ffe036806b06ad2ff619289b5903e26d25fdc5fd0c752fe6302858c890b0e6c2424bf7881e102c2b64bf584fa0a3c3a6c3430e9a019a36cc7e90db12fce3498bf183b217f42cd4bef89920c125f6c8f71202148c47a4beb85520dc25f4c32506d92f9e2cf861d0ca5282640f8a0893bf1cdc2fe89de8a33046c28c4be58c32179c3284be384ea19425f0c4570b012f7e221845c97bb1044206859a97b721740074bd98ca619541fd85bf07b52f5e0ac807a97ab131c23e4bd387ea0fc41dd4bd1864a2c7a5e7c02d005e166a5e6c349060a0db40888b0e979714dc23e4bc9898e0f6a540c2ad15012f1e21a856c936f0f4c4db4bc58822102c3294bc3888611d25e0c41f0c792efe015802f090d2ef641e807a9777030428d8480977317141174bb7839e088c126451d889214742384bb5902a1a025d9c66d0d291a9e40586a700151d864038760976303340744baf818a03a2366c8070d99012e25785ad00960f125d6c3ab08e21e743b54bab819a05bc23987a18aa61afe35f87a0975317ac3414ba78e6203aa5d2c58f1747274c38a466b8b5219aa5d0c31b12311e063c083cc973f169c54d4b9d963a2e6e5a4857c97330bcc3354b9788420eba5cac5c50c9d2e4e05380ec97231ef42ab4b8f88860dfc22f8b8d951215ea5c5c5ff13712e2626f845c970f169c5c2c4a90cd12e0e32b845c9703032406289c696ff0dfc2bd4b7d81822dee28d848696f3124c3324b7783ba163a5bac7cb0af52dce06682dc860304441804b718726163a5b7c2a7053201ea37ac6f50af52a460b785568f9b1a0437aca910f991bbe40486ee8d8f1b1c37a46d58daa019a5b6c3930b152dae17a89e096d30bdc4f04b67817a0b2a5b2c15702312d8e2d0866096c3016c12a4b5f895219925aec5d70d7a1d4a38dc4af0cc91b06360871a8f93019c3c3880b0da51af635e87c896b70ba4331471990121c625acc0b1166d)) (q (ReplayFast.packedGroup 6 0x6b41014d4186721a4a69fc0c905760cdc16e4d3d8baa172c2bc87810d72111c055845e9a7718d431e82611a731f242134d3792ba0f6a69ac94507b534ce141820482d700e40b580ec9a6317b42f88d2f92aa0f6a696c039040934ae13a836c9a530c9434f4d278a361a72692c285051a233a691c341067e1b52690c1db057a0b7c06e82029a3f07042be4d1d807205dc0764d1b823602fa68ccae91929345e0de81fc9a2b121c240839b0975325631e8c95084a1b52689c2c3088e1bfa688ccef08ba1eb61f387ac9a1f07f400982028c071aac35886d50c061dea3fec2bb0ff9343615d8cf09a1713442a94d09804600840754d07837a0b3a682c403081218ea1f0c3e107be1182681c7810d720b043fe4d018806101c2aa4cff883213742a843e788ba0f9c22f47ad8d6a1eb42784cfd963e06ba67dccef0a5d33e61bb837308bd33de145817706c133d60b2814901cd33be22284bf08b91abe0bc8cee898b1114268851f0989130e26186ae867b19e40a4833c8e0704fc0a0869483031c0c0c046af81461aba679c409080e1a42678c3770ff933be01c828f084a022a676c6790a4e0cf264ac63d0c6a106464a433b8cf20cec304869299d7117c1c386aa99d333342c083850f05028605086871191339e45d83da99cb2a9c3e14ce3904a1cac2c54ce195ea1cc45a24cdf8e02208a66ec5d50ef50ca61948c9a99b72d240ff4cd9883e2982649c4a91925335e47281d30fe9335653e8c8699a718143484cd188261552667c5550c5e1a5a666c5cb0af9332e22284d108b9332630085cb0c690cf619e8694998f1f0438e4cc580ea01ac15c4cc3940218d2660c57314c532fe48483da997b008c01080e8997713445134cb98de61f0424b8c45988a039a199c33106661ada354c4290d521e1a570cae10e2d32de05884e119662d6265aca7d0ed932ce37689bd167932c633c8329159932be2df862498e331c44694cad86fe0ec2655c17b02da228a630c28d02f631841b04ca988e6329e3ce86ea994b26f42304c65883e18ec3fd87f30ff21b1c6324ca394fe18d2650c7c10ff1327e05884e108b9327633c8acc993719e46484c618eb21f043aa876f0dde318264cc771193129e614285d7083e29e264cc5fd0c69325e2108415190532563008782992716843334c918c0a1a4a642c1d30fd102860508687190a2652647c6b70ece0e5a646c5a70eb5322e3b787f2991309745c04c8786fe1602642c91705d228bc3fa47258de21dc431e421b80ce1b6439286fb0436042c17f4c838a3e149c5134c81807205e40764c7f807e081263ecaa714c531ee07680e700722e020d9c213036531e6019820098eb17f44eb46db888e031436d4c1f8926307a583c8d7160e2382626c44708b9266e0ef860905b627fc34940a1814223f44cd80a106b23132639c4930cc1028634388ff01420c2c4724c438bae2d1a5a8c03114d902860508c789623262c49f87b38b421d6e24b8660814325b419382bb0eb6028458f898b0b7715cc3fa4531807e0a345a840a1864e0aec445895b10ce25b439987390e6a1cfc379877f104602844c18493095225e449f8443019a289401f847501d2146c0758393014e15ac0b28177131604cc09c810300b2016c21f862b035e2c444cc41af8cf21a4c17f825f0b76019c3f586108143273c3a887390efe1bcc08d83271116256c495886712da05ec1b0828b04f60a3405081af019a28945a28525015602cc35b8c730d6106be3e086f312b624ac4338979092e24fc01f8b3501d602ac0598c730a61028639a88230e721bcc39b86c10e661cfc15d895b1256219c33c86950d26148c293851f12f2019c36c84970fd61bec49f80a1007e2cd417f80eb016616ec5c08611035e2c6a3adc233064e0aec445895b1256219c63a8b73163e25e4621898b007e19842ce899106fe0a345a889830ad2146c3ad853713311d6e19382bb163e2dcc33c8af505b6077c3d9875b06c131d6193888b0e6e1ce44e786c10e561bcc3bf87c10ea231d44cc866118f6260c2b4851b0a6e28944bc4c7b92b624ac433817b06c209ec14689910b3a169c4c5893f03c200fc59a858f01d6080405580b3072607042984c758e6a208c193867918ea1a544c1851b0ad131e618688aa8f6700fc0648679064e1eca63bc70b0de131d639a8823064e19e434a8693139e1d4439c86f30e661cfc08d82bb1116256c433817b0a4e147c1b0828b04f6019c36c87250df6028417f85bb043631ce0d587f498e32a8c3da4c6f9546299a636caa30fed31ae55187e28143042c05080c501cd1ece0bb80db188e1b6461383810f660eb43b5876d103a26f434a8461097e14ba634c419144d319e0058725043531963b787c118b9318e2ce866298c305ec62e4c5f837a0b2240fcb7305ba207c47a4c5d807e107c59a83b108b2155a62dc39f0ae61e3a62cc1bd1375311e19c82bb188e2bd262bcaa30fd13156455830d11fd314e4bc8497127d31465518a4a989f2a8c3ef4c4d85f2312e5518a6298930e6c1de4c47987a0b6a622cbbb0aa5310e33086871883262c2d0893e964300fc5904c3f862221b261ec1df18791ec619286a08a6303245c086b108421ec42ab855509a214c261ec1db170130ee1748664987318142eb89d6986f071c2be4c35838e2e72619c38108c130c634388fe9723) (ReplayFast.packedGroup 6 0x29f4385872b0b020eb40fa858e9c6717f434e4e318b161f6c3eb877f104611c4717c6571b35298620f80b102de13845304e2d83220ab41b84e2b85d21994519849711e623b471282e91c530b2434381bd099e389e34285c91ba1389617487989c470b7c39880e89c4326f43cf4e1185e6198a707c4fd07b530c670786631c4223347078b7911ea30c44798e23095223b44fc8e1111f2168c45881c70afa1f3c34386c3099e380a711ce0f0cc9388647886870a0a13d470686849c1f0ba47074c318a0219ec6184e1f893e198270ec6c30e71386e350869d1c3309cc3124e17850230d2708c4431c220dfc2678e158af6384e544845a9c230e4c221837f171e15ec3e387cf0f3a1dcc23a847107560eb428d841301ba159425688729c1f1a1c34288e911e2141428484f507b617a45ae4e0d8bd20f6a705c5c10bed38263e8871f18fd381e22e8e058f26039a701c44308a226a2700c49f0cc937fe24188f49bfb377431a4ca189c2107c0ba8ca09bf71a1434385e9138137e634285e513821a1a653c473194e039a6fbc99f1701270647889c09beb05bc0734db1872636c24e8cb1f13a20d82274c28d0c0a13a26f9c77f0fb537c61778b329bdf16fc3424ded807e37ae1028b4b01d537a60e88a4a9943155c650863c9bcf1c2c3df4de5851a31fa51aca3508d1378e54e838c9b3f367c34e4de193a6163a6efc5010d0d31461878c509bbb1dc43ab4ddb939e0b6a6ecc48d08f9375e17689b29bab110c223858f0d56374e3b283949ba30dfc52a8b3c9b9f2bc43fa4d8d96e6314e6c68a24971719842ce85a7073d13660588b8b18a6264426c88c90b5a168c49f898b1afe25e46e6c2ed16f1372e249847c9b8f124c5e54dc38c0a2f2c4cc4d7f86fe0e4c5c78a6b0f221e5c4e9870b0b1618b41d54cad994615ea274c1e1065e0d842c6872b0ead13666298991171602c44ad892b10ce13a44c585a1127e0dfc6bf87cf09b21e6c3638d8f122e32b44bc803f176113661bf80b108c2321c26c81c91b85370669e857a9aff02c437986c31b1e29ac6e044e983e2314c4c88b8b0b0e16bc25484e91876245a274c4a9074613a41c283870a9202c44ad892b10ce05b41468d7f038215e46e38dc9851a078437586f1139e274c360899f040600e45c082df05c236cc19686d49b8f31ec0b580e7133e181c06289d30d721fbc3c684270c6d35fe14681e1163a1c5438e871913a61bcc3aa858d1afe25e406680e69aff17f4302899906c214dc6bf44e992b624ac4338c3b122e05b414680b103c21b742308a6b09d213646e3858d0b1e17fc1ca87670ef5371e3ee87d50e3e29f46b181fd1b8715ec0e08d3c98a72e2c058859d0b52169c4c588c9127e00fc1bf81e118a603a46c780cd1b83245c4bc8cad85d22de2629c6eb0dda1bc44e98a7d0d821c2c2c6857b040632b42fe85c917c52e2e4c184e102de02c45c58dc311912e2e4c18c53196e24fc2d389910b42262c0b784e101622e2c64f87950f7a154c28d879b0d8e039c060855701da1e5c4e2879113a621a46e04dc5890225e26e0c413006237041bc83bd09020e826e0c5810af607d4316858c9717256c4958867088a111c2218979188a1f6c3e78b8b0b0215ec0e481c10baa172c4dc4b8b870e0e145c583950eca1aac0e08ce89717163c2c581dd1715311637987c118891b760f087910f36274c363899f0b1e039c0b580cd01921b741ca4c53930613840588dc118a5370e2d485ad1322336449f4dc18f361b1c0b780e70f2a1ef427080cd12f2125c49f8b37119216a45a7899098a72f7c59e8c529b7f10cc1e24591963e16446dec72b0e6d36ee1c684649b7300cc05780ec9b6f196434944498892112c4dc40c78196031c4e34db5838e0a142eb8b9c9b670af415f86aa9b6307842c787dd0fb61cec3bf8b1f0cb611c26d7c0bb059d36b6340866f0ce21e023d0c7a1144936ae20f803f0ba60dfc2bd8cb5076136a63488da7940218ca6bac2e91ae9369628d879d103a289447a8537120219b419786949b47107c5c88b349b431bbc3de4c51863231444664d9f8bfa162a6cec1d30fc5366e29186909b33177c61b4d978f322f7a6cac45f0f2603a26c9c4331b2312a42b74d8f816205b459a4d8d8efe1ce26c5ca010c75362646d8b7911b9292626f8a490d01361e38587969b0b10940bc8aba945318f431a8425083228a26c1c339057632744ff8b729b03074c5264c9b83a6299a19bc2bb06722c7c4ff8c9a866b0cdc19a86b69493292440a4d7f864a1a8a6bec937073625c26bdc17b09be155c22d83df085135e653e8c369aef0e641d7461b8c3619426bac36b06e20a9c1064149827a05242a94d73827a03a26b8c25d0ef12ca615d8b289adf186434e4d6d905e225c5134d6b9a0e16026b4c0c10722121a6b3c2d7040535963bd8767144e14b41ca4d6394fa35861c38d5f839216023f2c1e104050a563978294879b0f343f24d5d888a116a6adc60d0d2535660b380c901d51df6300869289df1df427745d989ce17643404d578806101c2a84d5586ee0dcc22d4c0998120b3a6a9ccbd19f2289a6a8c30b115d353e0dd824c9a9b2ba45814b2f9a9a1ac40198b2e9a9b06fc0ed81fc9a970b6c61e82dc9a93077c16d4d4782ee1ada6a2c3950b1d32b62098433127e00fc6564d438066072410241ad840a))) (q (q (ReplayFast.packedGroup 6 0x16041d885c9039207042098cd117c6080a668c7150e32273c3aa82e119ee2e022a0ce030d3a23c429e85410bce17bc1ed4c1b9c0600fc0f0883b11d623bc192832f120237243ee8c1a8a83146c478883d0a6e150447b829b02f633443284dc9865a0cac39d871f0402080c0e481c105162e0436a8ba59b660b7a556ce03051a07845d288ed007e080c38a89cf13a606a448087190eaa161c41e839f09d223fc2c6858f0bfa0e4c47a869f064a0b845e480c118a223dc32f8aac974b0a340f08e0309d223fc41d88eb11de0e8c2e98b9d037a07240e08dc91cea0cac1968e9b0e6e2e9416f8db30daa0d6c01c82cf014e038a5d2c1e1018a03345c086ab00721d941018395174939d627488ff0ba60a340f08e031d3a196458f89d10e661cdc0bd8a7d0d821cac3b888f70406163c73a863c9d3b13a447f85d3051a07847018e8b12023a6c3ab8737102e0d845e482e10d02057c47b80cd099e307c47a4e9b89d223fc2e9828d03c21b044e2872b0ee2080c2bd858f0c7a00c41bc839108260ef432f8c509d1732443028cc29cfb324430285d31985380e70188e909d223fc43982ef18a1380e4398e03155623b2701c8731c0639f44584cb58af632d41d54e7d85ee0e8c4f388fb13c239f44798e8b1d332a245bf4e9785ee1992745c2f70cca13a447f849b095a129c47a88f71d1623ca701c87305de380a74ac7d51d0f26f422d4e0390e6380c59c88f49c07380c47c866509d223fc25684a711ee23cc2218e8718c623ea749c4e918a223fa748c37f1759380e33284ad11ee129c47984e911fe0e8c0f0839309be380a747c72b0b1d380e701858f1d1b1cac3cb4d9f8a36367a745c4df1c053a262518ac097232e440764e8786fe0e8c2e9845109be2e344d44e8589d223fc535846111ea137c24988f69d070de42364e818c1218045134e7f82de27ba73ec4e90ba623fa73dc5a30b35361e6c383b09bf337e43dd4a6f892e29ba73cc393075d30063e08c0108b5204634088110aa12db63028b6c9cef110c2e984df03c2033473b8799171139de3c88795139e205416f86590d01147601f8393107623ac477817b01d61bac37686f10f3a274c4f1870b0a3a11d423b83af0cae14942a58415084223f42c58a2709d216dc34088fe9ceb0e440188413074e23b425483bd06f215ea739c573149539c61bc837f11e6127c05e850308cd39be6f984769b8311146e04e6d883e1552733c4831cce11f2735c5f10d1539a634b8a011bf5399e0ad80d49ccb18142c54c958c5e31a433a869287d71d543de87f310460d8434b8acd02d205f430486010cee289c64a8c6907d615424e0c7390e6a1dfc41189c087430e8424b839e8c730d846ee86389b170cc4304827f1b161a5a67fc4dd06f633fc731ca1708b5396633a8e589cc3110c2384e5f8756162c4e9876a9cbb0cc413f836099bb379c1d545cb8b96337272dc60519221a5c33a8c829cb319dc5134e578a46320c613837d0755394e36a87430645393e13a820898d310946344e4b819a38665b9865b08e509ae32a864b04d618a24e0c4730cae2b32274c4e911f6270447488f10d0a1a1c2f285eb0bda0f6c27e8b5c9863196c6a54c1b98361a7a274c4e9116238644e088e918620a244d988cc9c3313a417688b09863392c47684e911620bb47288c3111ee107c4e088e90c56393c439817b1ca618ec3f887f914fa1f042aa85570a36133c70c868d17da28cc4798e5593f22dfa70cc9010d3a1a8434185bf1c31394e4e088e9186223dc727887302f613a445882ed1c9623b472888f9083e17f430289010d3a146c2aa87bf0ee227e431e4e4f89d222c41768e5111f2199472588ed186223dc20f89e1093623cc47a837f0726110c7278bad0bfa146c34e8bec9ca3168c3314e4f9c7618ea726c69d0d3e146c1928555143328641b04e4b89d222c4722c5ad13b1390655c88f29bf7107c31d4d798bae18d2274c9c111d230c447b84e911e637ec34285c91af1386e27c86869af323341468db511f2383c476841f0c7a35e43f84e0f89462d8a274c9c111d230c447b862b11e21a1472088ed1c1e224c0ba8e450d0e17a42f883db098e392c2d088f909d2386c4804e4b8eb623d42218e4710e603340588c9f1c931e4c5a24e47895e1982722c9c111d22d74707c6850b82391447886870be2383a722c6850b8218ac2fb8e4387f61a1a720c6850b922704474828d186223dc20f8e3f8c7a38d63f88a7d16fd37e64de845c979305ec1b049c196b638d44398df911f62f246fd8685119a17244e088f90b46168445888ed050a071c71ec03f1c572e6c10249c1979237ec4668df911f627046da88b0938338ac47a8bc90d0a17246fc88fb16b630c447b85ad11da107c1c98e3d12021a1c27c89c10b7e1a7434f834d0a8538f63028aed1c7728b42c54bc99c5630c471a8b5b179222c42d682f3096619926cbcac717bd2f265ad8c311c5638d46fc8e3911da168447c88f511e623ec17481e11b6a233434384cf179216343ea89bd1b2d2f2634388f10bfa181448086850d3a17a42f88bc89c730e8c2598c3a9bf338ac47a8e3510e62d6c2d485a70b3a22c447688f9007e0e4c6fc88f308860dfc1d6876b0f3a268a71bc34b0c4938d617a8e350f2e271462f89f90af938d655484a711e612bc71588f5158e380a0fac79f0f46) (ReplayFast.packedGroup 6 0xc94330849711ea28743d047c9821a23b42a08e0309d223fc41d88eb11de1f241c88ab911e61f9441e89010cda2a6c47b8bed02f6137c47a8da50736149c47c8d9319ee0d8413d86d50d761e344fb881f0e661ce44f187c10d02155c1f1842893ef196c15e8db3155a00cc4fb8b889b2707846c9483d8fca23ec55c88f3107a1f241c8810d11da15047018a9b11ee198424b83a1076a23d45f380cd04ea37fc5e147e5957223cc3e48391021a23b42a08e03051a2a6c47b8bc90fca1d4424b879d11ea39c622189a29c333244622ca0f0351207e40f8e028fcb0a3455c88f30f920e4408688ed0a82380c27488ff11d623bc0bd84df17921d443a987550eb2273c3ce89bd0e321f046c28abb082631140598c311346116c47a837907360f1447c80310fc9311655c88f31c0613a447f817b09be2f243a98759137a31145ef88f49573043447685411571207e58f881f11f137fe5e489c30f4d364e6f087509af7174c2bd4bd982f62f623e4c7c911ea1504086875b11d92f6626f85528f93043447685411c0613a447f883b11de2f643998739139e26f43bf87c10ea233dc54d88f717920a3413d88fb1d1223cc2218a251af614943e44bd997b2240470180cd0a8213a447f883b11d623bc5b982e103b207840ef88f90b3617f430e88fb0ba60a3431a87fb13861c7c67b83611a860594645cdb30da92f660f88e0301b213a447f866d0a8204344768bed012223ec0668c5d05a307841688c90812312a421983c3009a02440498d930ada131c5ec4bed89d223fc336868d1c06033423788f717da14765668829104e1cec3bf8e1886bb05ec56680eb0d8e20a2086ce030a820e8c086828d11f6322c13d88f5107a0e741ae86610a3a23e427488ff1bfe240433680cd007e39cc2cd85fd0d2620a441088270d8e1cec53e877f01d60b844ce816d03e62fb44498e710b0139ce0ec82e10e721bcc1af80ea9bff07c4330851d11f209c630e8a990b3615cc13881ec8a3b380c06681e10a3a0b8447b8739093e1dfc60d88f286bb380c066828d11f600fc192832f06ba240407586eb1532273c3ce88f903c20e4c16f8cad8cb611d2645c541191632b26d2c6951476154a668c48d1ccd32b6086828b04f615047018cad11f231cc47b817b135200fc376871701da316458d4cad9c0623cc237803f1076161c1bf8c7311ee05ec4d486ed0eda03ac1d680c9184d26a627488ff11e6137c70183a3107623ac47789bd14fa2cf44d48b7f016602ac2228be10bba17362e781c113710b464ff82e0821b0b4408685cd11f52df65be8552983703341c98bc28b9b0cbc480832518362a6447c42d1821a23ec701803f0746150427488ff107a0b4447a839d019a0cac0ec81e111f2166c2fe861d120219b434988290d8e1c7c0748c5904090b46701803f0a8213a447f88eb11de17344798c7311ee05ec26f8bc90ea61d543ac89bd0dde1c643b787c105a203ac1018557084230f22e6c5411915043670184e911fe043447985cd19a2127c6564cd18a821982656c8f70ba636922e6c10d11e615042e68c8b891a19822e6ce030a8200fc1d184e911fe20f447a839d019a0cac2e681d903c21fec47c859b0bfa174c31a4c5d9ce623e22e6c03f0d8e1c7c0748c591bc904367018541021a31842e688f694d7330c34947e79042185653e857a8b9b380c01f83a309d223fc41e8661092623d41ce80cd065607640f088f90b3617f41bf85d319590cae1018a3905c10436701803f09d223fc41d88eb11de0c94195832f065a240464587750f8a1fec08687e70daa108c6c2863d0c760ebc47b85cd0bfa18541c986a30a6e23d2086c8ef11d620ec701803f19161f143cd87750a82043410187150e3a273c37982d11b66334416f8e03019a036c47a8c5d14d53346701803f01d22cd4066817b11ea29ae63988f685a3380c059838101d20eb47428a6b01820e446ff410d8dee23bc475883b1c0600fc645879b065a13a447f81db05ae0b4455680e90dd61bc43608de5021a0724355410d888e1b6c22e84c109d60432645c32d06561b1c38f8d67040606b40bb82d70daa03a4556c0ab01661aaa2a0ce0309d223fc41d88eb11de150447c85a10b3a23b447d803f0ba60a34556832b065a0c6c4498da511ee3344479837f1916108c36a8e750d8e1c7c10181ad1a860b5c35580ab01d139d63e88b7e991718f464583b09b4b0a3401f817b083e18f43fd8d678d8e1c7c6b380ea99a3127c5104aad8a8223e42ce88fb051a13a447f85d30b4223b455687530eae29f43b8863d083e23dc66888f3093e288418d889299a313a447f88fb17c7174c5bf4aad9c06150447c85a111da00fc2ce88fb051a2ab410181df1a8606b427488ff107623ac4778cf706c22f2461e8c510636059447b865f11261b5473886ab144223cc05584471b29288605e8a20955b150447c859d11f60a3427488ff0ba6380c38a87190eaa1fcc1b08bc90c7a314418d815f11ee104c32f88930ade15b42818da511e51506701883b11d623bc0f08aad11f6169c476803f183615044e1873b0e3e33dc16d82e10402080c15e82bf0192072413d89c68a832ab447d85a711da306c701803f0b0e20f41cf81e109d223fc47588ef0eea1f143e887dd105236642c6858f119a17f41c988f50a8224045d9860f0a363764479837f16fe)) (q (ReplayFast.packedGroup 6 0x1dac10183b103be108c5c080e901d602ac0b286ac9b870e8c25485a70b4216b44c8898b11920a340f08f291e4e1c543c88f0d1a8606f40e381c111ca3cac47f83271b853cae254886912ba0b3c79587f504460c24181815518422b5408b84350a6a1592795c2cf10d225743fa8dcf04460d441a78ad5061226c421a8c210add370e0f0854910ce0aec58f87370e721cac3bf858d0b1e17fc1c88dc312f20c344558a2112da28941bb8d109e53169c4c885a1131607842548f270e2a31647864f27939e274c2c6858f0bfa0e446e18979019a34a41704f2593322e7c4bc88c9127e0e7477e854113153c8e0f0858f0fba1f5c39d88231e432be458f4f1f81d61cc417049c99392080a78ec6610b4e16741cf866505de399a6e4c1e1007e372478dc1e1007e1cec38f8b1f05c22c6c10182bd1e330724145827b17013c5e3cd87d108be31642c04dd590a20e7a6b2c5ef0bce34da678c4ad05ee19aa227ccf1089d32562018c949a77009469d49b780da26da392c0390e49344667c8d1086ef0ddc6ea4a7986ea359236dc1c714f1112601d84488bf702ac36d45f58bea0f4c2fd444f880e113a1f5c52307d534ee6828d3a936f00bc4db4725884a1c92514cd05145134462038d109acb101c6b246038812180a785c0211e153b5e1b98ed6992f101c64b4e0387b2380a740c4091d0131a62018c688d5b00943564c3186ee30c2063c023018d20263d288089907101c64143c195060f023afc3730ebd35b644d8d6c971707c4050480b9066202a048c5a701210b060178b8a83670b040d946db857e1b6a262c6770989309e0138c26960f34c4583426d80d609b278ac0bd0fc53c4e05b87e89a6317a46984f1191ae0f6a787c95907b50e8601783a0873f00bc1cf4f0d851a07f2785c0391e1534760748d1d1e1700cc6454f0996e63c1e39d87089d1b110c1c9837f0b1e3a3422f4f058726110c1bf85810f8e1f3c3ce87730d8611d41d6845f018200c405380fc9e070eac2a5845a9ddb1c7c0fe4e878f8e160263bce870ed911262108179075e31dc075441787261f1c3e7879d1dda1dcc23a85ff0756105c2244f018bd21a126fac0cd1be92c9659280e69dff074c3ec4efd83c220ea77dc037138d0116035804501ae03fa77cc96107b5387670e8b729c0f110c0668e069def1d541b04ef585da3bce53d87d8936f18941cf84350ada15940c989b69de30d1418481b7045d3bbe2918d8c9ddb0e4c3e94eeb998226226d3cda70d2d3ba64f186809caf107c33685d30d02204440a88171032149c3b787710f8218cc2ab86010c1205e472b4ee78cda174c27184d31d0236a2772c02b005e120a1cec02f0739361e6c3845a9dc70da41b5829d1ce53b863028e309dbf02c45a14edd884205f42ab4edb8842155235fc6bf08ed3b6632b8da49daf0df41c189b89dab0dfc60d881f0b013b4e2918acd0cae11c2768c66d0d21084e15d81e30426070c2c786e10fa93b3e1b88369069639ca766c6a11d971a741398def0c49207e3bf87ce85c7207c1714ec994f61fd2693c5fd1a4d39be1c980cd1cde162a763c5970d393b1623d869c91eb2fb41b488f506e138ee71d86329d871a7c34e815d0a8528d651a846a9cfb0c5444a42cd814e06f41664df39be611d2516ca2d0c690cc6198860f0d2537e60ba84e11bf1366e3368e7c8c5b137c291866d102a1ef441186810aa218b46cd4ec1814e0b32532ca6505913aee2d68eba9d7f0c7444f4ebd94f61fda5d5c44317553aee2548b9894ff29fc2be4eb98592074452d4eb783a21f6268dc4511a35337e33c8cb10576337a75ac8151d671f2c2c14eb18b9e17743c04eaf83a21fd2756c34b135d3aae2e9857c9d53348c36a85270d2937e66fc85529413174c3368a090d012eae2708baa94131814504880e9c5f148c302858d0fb61f5c3bf88231c5e11ca753c2bb06720b8a752c3cf081610341c783ba9d4705ec59a4ea1809e03fa74fc4eb17bd227644e83da9d3b398c2a84e318726148c7184e9b891214046dd4b0b92b22c2a749c07700f20d5a747c00f0fc21e3c01584869d0b1044207869c9cef2e0c34044d589aa147c2a94b0d883e15423afc6a70ebe0e22311c623161939d62888ba89ce7064473944b5873612d23aec75d0f0d39ce0c1807a9c83122c23e4b0997ce37fc5844e378bca1a1247ec10d11f9380e2638c111c6e1a726ffc61d0d3a057434f4de98cb22dca6c9ca7d1b3133de0af80ec98bb168c4ec49db891a11a2086c10d116231744ed4ca98926371c33085a30b5a0e7a62ec10d11620bcc6f482c897db0ab414e82f3041a0dac58b86a09573057c1b84a1d832a0dc2507ca0f16d927de192836893b723a41768e929353059c2928ca901d523de064813f01d523b606687150e3a273c37988ec91eb0d2c4ed48ed81d604fc5b9472582f20a3c39280ea89d31dc4378410d98ba043447484e911fe380c4d488ed095223dc25188f3092e23d417486630b4e39dc47d49a9821a30ec47448ed821a23a461d8e0303c223b441d88f5091a124c47b810d11d2380c01f82e913521c5c62f820091d70ba4164483d81b2399a41dc0cd07261f2423a865b05be207e6de858e8f933a3c3d145418b3a09c2086c541021a23b43e48e408fcb38845ef47c99c0613a447f8541021a23b43e4832f12022a6c47b84df02f6) (ReplayFast.packedGroup 6 0xae403e809b037209541fd8139014e02dc164886f05f2030c3a987d50fe20d844cf863d02f6059435d88c10f1a307c2138b8f117d030e45a88b914fa278c2be857b16fe006c45b81cd1b221c3c46084df1b5901067a68af113920034111805b055601040e9825507f602dc09c4041801a01044e4824b1e8a088c02d8f51055609d419281f10b920fec2f783f3027225a44898987198a221c0538f43131e030c4bf8c1f1b2225d477e893a808307c44e483dd07a6092c7a2800d0446016c0d5811b0c56074c126825504ea33142e483fb07e60b3c16483030612029c09180b7064a09a47a18ad502060be4312807d008221d44858907120624440f08b9d039205fc48784df1cee1ccc3ea8df705c105fe60f8d91121a3bf44824041864a01042be87d10f96270c38f87f306c207f42268bc902fd11365ce888482ff37940b28d3a8187137c2fd4041808222144b380c314fa15ec1bf89391b2225f426f8e7681870c943a9879f179225f460f869d12e6146c512404183920c940f080410ea21d4c3aa8757139e29f44f187190ee22c7c170857b0406341431e82bf00460ea43af404183c2366c1b080410e661f5438b8b1f05c226942c7899f057e008c09e85ff06ea184a020c36103c229f42bd83730082273c4e98b1f05c226944cf82bf004604f420489c6808329f42bd837313c60d840f08d9b0e2a1fbc1018d050c6a18f401083a90bfe181c55887390e762b3c3af80410a9e05fc33e84ef089a1c22020c0210d0236b432b86cf0d761b4c06180408ebf0dcc3af86b902fe36b2567c3730cb20afc340817f0ebd2ac60f08b1f05c20afc7ac49c9959e2ac2383ca3916391c1626f8a088d4f273c1704603816e0b1a2fdcbc91cee1d4a16cc6c30e3905fe26f84e70ba60a340bf87c70fa21f2c4e7871f0fe6080c687863d05b2109a0bfc4df09ae139c2e9828d0dae1a9c4e482030e2a1c644e787f305c218f431a8023027a109c301878d0bf61c1c0bf46d783920e1c2c246a780421a9c3fd863d084e1e2c3c482d90d9a1ac46d987390082111c06286d28d4f00844e1873b06c215ec22982d9084e18f43f787f30dae1a9c365804101be0b8236bc2bf0bf61b5c020813d0d9a1c140bf42d980421e2c3c486cd0d6236cc02080c505b1185630a871695a3270c5e448ed84c209740ff424b80b6088c567824b1eba3d42125c22300b63d240068acf0446016c7a28f5b1c1a26542e48301049623b456848f587f604d2476c96d0466046c16780a7016e222c7b085731316078448b88f51ba6264413a820300722edc0e4892b12b60bec0d58f630e6e1ce439586f30ae6262c2c68df70c0a2d144cc88ed13053d8e495886705b60afc35887450645374e13a8bb703920e8c49588670e2a273c4e985731316078458f858f05c236cc0668dd2976f2e745db4f61864a2bc27afcbbb0d29312624b8c489ebb38346b24f5b8446016c7a84ad191922b4414b4bb78ae6262a14bc00d176e0a8c14b4c0b9816094a7acc13d0c253d5e4c785d313293d5646288cb1b36230a7a9c8c1051a25fa7a8c1b904a93d3e3368acc9e9b016c7a5c2231e9306e41264f47851a18e202dcacf00b538362f88e0c80b7016c5584f4583a627ca7a1c26906020d522c2c5d30b09390e24d84af07391fae72186848c27102436a80670d561fac687828d0c252e5e01e8b969e830ce416d4acf82262b3a626c0ab1899328e3028ca28db70dfc36d4f3f87de119a79ec65307e61932028c05101393cee26f84608d1317943444f398d2a098c3484f3782f200e4075422b868a08aa79ac37106d60acc1064f3385e63cba798cb8705ea02426eac48d19a23a246ea422b84560c0a73bc9bd13c639da797c2af06e13c9e08983049e4b170c1814eaf89fa1a1a5ebc02906e20dac134809317ad35de560896898cb13940ba85231b492a3e2d38a8e91eb24fc47a898313220a3401f895b10ce24ac4768999065e30640b2817702da31946bb81df0d761b543b48eaf0702078449f803f039231fc38f871d0eea1bcc1d680e9019a0e62757cc3d1b6603a46e1c73105b935de10187150e2e273c40e89bd05b6196432d8af919531a4c3008d1098cb02ac05980db1e5d3066146803f06c227243aa81e103be076c377876f01da03ac0598aad019a2e043b284231aed23d64c8828d007e05ec6308c65064a17f41978d6713321f1460c8e6c91db21a44ad886712ba1524654891705d230ec4758b790cc612a40de897909b224fc455819506e20dac47a8275064a08341a488c9019a01f447f803f065637ac15d820503be23b40c04ca990d2370c49f8eaf18e632a429b84931e3a23244c8803f051a1ec47928bcb9d8e2f2a792c98b073e078423f80c10655370e2548dc30cc13abe7928eaf11c93c962288f2711fa25e4066893f08861a344ad892b1bae2324792803f13220a341bf8d95014e02ac05982cf037a37ac6e7816502ee0c94797c6ad06553abe1ac8f311d5e3cba798cdf1111623ac79782ed13b23cac3324f2f922e24fc34688c91e4a00fc1408991038e204c2eb8f2d96922d1a795c65f05913ca626c88aa9e4f0aec4b689791be2222c49f83271e4e2dcc464873913b2168c3bf8c1b13153c9e4bc80cd12da24fc346895b125607c401f8f2513222dcc1468737139e0cac36081db1a860dfc01f86eb0e2a)))) (q (q (q (ReplayFast.packedGroup 6 0x299a48ec5fd1bf9242655f889e91772a7474d487d8ae61fda424c9951306124c4bc474f9e3a264238dc5711e1d1c364b588a90a1e265236ec497090919f62db857c8c5b25b4455850d09f634da301c50f09f2142c44e4471932a238c54b898e809b01344ac441d8a462702208ca9f0aa5103e24d847c881b107c205ce350c65100633e8360809b1d3c0bf804c87af2a842ab43d58baa320a1e7c01513e90b661bc83be839b004c4fa400b80161c340e64125824a0952026c04d11750a961c98470852f126c23f41ed883a18f20c7c6ad05bd0136026895881ab3bc4182407985ce285203bc4430a4637e2037c1b903ad013603c8909052e0cbc026828d00de25340c789490a4608c443e82ef03da1992037c07912120a5c197804d079e0f541eb80d5113a2474424840100ee01bc6f8887d033e05b45fb84a9093e24c460c894481ab0a9406a894d031e2524026807912120a3414b8523065e08c451e887c854b03544a6818f1292013403c8909051a0a5c291832f03da21f4118cbc90ea2273c3ce8e4a83db01e4484832f031e2524291804d051a24744248401095e129c4988945083e39a42218d8b07d6180439a876f13f603441bf83b11d3a33fc01e8cba831f013403c8909081a103c2088dd9128a2a0c24b849b126221f453b8c6081ab103420780d51b96252206ac0d505de21f403c8297121207c40c784a90cbe24c40f68efd12a1063e066804d065e0a3448e84010816103c2b6856502be140c1b089450ea21d544e7879d0dde0b845b98a2501d6077c2968f0a81ab01e448480d5031e21f41188b5f126108c6026815f05920b2c0de80a7169903565bc894900f22424205840f17ee15ac254849f095a24c44a2887d009a133c16482cb037a029c6f282d917bd01e60f8804d0c560f5403c806f07ae0f3c17480d50462227450e82b7054a23aa118c23110fa0ba406a8b791292180c4a280cd016218b401f80e90dda26f459f462d846221f4301894501620ba406a8b791292013442484010816103c49884a9192615b42b2895102be133c36e8bde8c070ba470080d5846221f417481f1009a18ac03c807700de253414b80d51292180c4a282c916ce0a940d082b706e1035611880d48c0707c4026862b07aa01e403783d7079e148c5d58a25113a27ec164862d05960a944ae82b70d0e04b41b8423185d208c44a686030e3624c2301c60316d62512301cb3b1292180c14b495586fe174c22d88d795ee1a02301c443009a107c1ea83d7079e148c36d837f11ae3a74270889d054a180a33ecddd0c7501364ac8961009a0bbc43e404d92b201344aa840b0822192c2d4859d0b4e22ec4a889310cfa25644b0865f150525864ac89c9121225844a68a0510fa08c62568230940b25544ac84110816013432585a7126216744a88961129a2de4502894892c325544ac8411081601344e489090c9616a445d86510552235c0e3859d12a2169c4988275081a103c4b0887d007e2b3c4a48dd9128a0dfc2c087d10e3e07840ff4acf92c221f44aa840b009a10444ac864b0b4e24c42ce8951140b16a477e88ba92c325644aa841108160134325859d12a23a144b085a7126216a445d89e1159e19924e4c9c914092b3e24d894512922ac61bf84430a460e4c0fa847093930c644e488d6952702dc1674a83881a103c23e4a77864a0cbc3518960940b2574026868493932a8c3a749c782fa1aea1dbc46d08d20edc1c64243848604c247ac1e105c120160f186aa8fcb0aec7a040d5881a01dc20780d5090d1c3e0e381fc854b074c3a7404d809a2562118c19b17ed013615282310b9225541eb83cf009a17e438786470b3a254440288d70fca0a0448488f185d20da2402ce8500f201dc1aa8e930d0e0c24610880c8fcb30d446b470f91ae071c0f885c908161044329827503da2e744a841ed80f22f742b981ec809b0a944aa83d51a62359438785c900991d7e1c98a9316fd013614b81f10ebe24243f289310b4e391c5cf887d129a05ec02689451d4a137c24b89490a461e82026c06f0946013454147e5852e1d7c484866d081a103c3f289451bb225241c98805129a148c1978f22900b01dc037840b081e37c424f856517ee140c0cf47e58816103c5bf837f0fca1f3c3e5894d0ee620546f8868110fa133c01f8565075a124c1c989488ebf0a5c1ea83d708160f3c20882a905d2194c33285a712621d7c4a68a1d1be22de424f889d10fa25244a280b1171d1d7e33687e5128a2dac3af887c8fcb137c3e6c7cd16fd1d7e206840f1bb219f677e8948854b255445d867d12b20a942d48bc48e1f25442b9874e8cfb22ec46b867d07ae0f3c2fc467d846219f4478870f06162422387c4ef0e9d19f6184867d03a21d3a33ec077059e3084343454f838e0a0458e423180f20f5c11881bb045d08c62a782308bf70afc06282de8a9f088c3a7423180f20f5c0dd823089df0b9453d444d8fca2892213c4fd14090c0620f8a76852f1044207869d12c1073e2548493073905fe1768a7a828f15cc02040c3828e039a02dcca30af90106006822300b601041808f4880832724006822300b62bc47a582ab0082073c14b8255022223d2020c00d15e2016c111824b139201047a582ab1e8a22f406185ef1ea1030e46188b3106622e47a5826904ea0c941ee8223046606ac46288051eaa) (ReplayFast.packedGroup 6 0x6f44768e58938f0c9419c88e905de0b242dcc303036e293224cc44309c21174053841185de0b2a1d2c7910f2a1ef440e89cf0d2a3c8457c86970aa22c3433a867705b6105420840f381de03cc45e888f118e126c45f852308860bbc7ae40f381de03cc24d84af074a126419785b91ec2258a2dcc17509c20c6c4958979127e148c2218a131b6236943dc87c50f7619d433b881d138626f434b83610b72116a24ccf7f1156228444c832f19bd0e96257849b09320cbc0ba89c7123e250c4b189330a462dd43a887530eb2273c3ce881d14fa1f040688ed315f205cc2aa8a41074a357a5bac17506c20a0414688d914d225a24e3c2ef0596029c03b8f828b730a341bd8d70893312bc24d8f7f105e226c44b88a111320cbc29184431b6222941bf82ef18c6229c146841f07d63a745508b7484cb05a44e340f381de0cbc4ab892912d622a4270817501e625dc2918443142636943dc87c50cb2273c3ce89c31bf203441b080b505162902079c0ef1152126449e817512d61384431892912ae0cbc07987510ea61d6453e87c109aa284c2ab8edd0a4e10545a18b7f0d6e1dec2db85b904f6077c13240f382ea0d8414088e318fa03cc6254fc38046009417040ef81de129c48a80ef1f86129c4ca831911c60c3c47e84a712893f0e50f80ee8cff19fc22d4fc1978a22ba077c0ef15913a6e74d86869f7f19b42ec8e809f7b053c1aa40ef85de260417780ee9b031a1c3f5868509fa17946734bed8d0a17c45f64cdf8a46137c6008f4e81df03bc48a4a518d16245a258c8cf01eb360416740ef918e03d423784b101de03cc5288fbd128a23f42218cde9f7b3eec1674a4185b60b7406786ac8227071c66a40f581de03d40798a41127a25ac0898c7d11c51c6e0e98a6282270c6436d830b132a263c47e8e9b026639d4089871a806f00dc0fb8db305b53eee2b981d69f730dfc4694f7d9a0e3352077c0ef131110460ef877881df245407788c708de12c4197852301e629442218f210e2a1e443dc87c7101e10444ca866d09be1a042a9845b06be15e458e4411859e06f458e857d06be17242084f21939e207479040ef931203bc520893c81df03bc07983a31efa12c27dbc32f007b341c01e4f7d9f6e245201ec9571252218c4b5837f0b021f1c3e889cf13a6207438f8b1f134a2c6c15e82bf15f2183c01b803d1ef93ede46383a3073e0cbc4b5837f1f6e1f1c6b54fb7939e207458f8b7b15f1345e0f083610eaa1c6468b82ce9f6b1db41d64fb3834a03fa7d5cafb1f553ec634285f10bd21a1c27c83da9f5f1a1c3428f251b953eb601480fc9f5711dc1c989329f5331b446e4fa7914a229c77088989f4b1b0c4134fa391b6234c77088e097af13e45eb4fa191be3e7e0208bda9f3b180c44f4d0b8a3e342a7cdc3870b013e6630287d29f2f07443f14f95861a22827c9c31b12f13e4612d85929f1f1a4c198860b19051a3e347858c9f1b0c3447e4f8b863622b2709c37f1c2616027c4c7f715463e1e18b88dc9f0b0c5c46c4f8391421f8418b8aa311b52f762f28bdc9f030dfc0fa4de38bca378a7bfc8a9094e227a7bec6ab0a4e1b527bdc35b0aa538360148e0c93f327e40aa81309db71f7c18d87f482e705cc76d4f7991ba3dde0a387f69eeb148c7304c8f880a323a5a1c4e1137a2d0c7b680ad016a3dce0e086b086671adc199827b06c13d0627c8f409ee3051c3f14f6f8a8a121a7b6c37f14fa26f46028b3c9ed705a42a94a15942a25aa7b4c06b029e013c07b4f678d0a26527b2c31b13313d8e18d896c9ec325b4632c66d18c93d763cc8df89803110c4108827137a1dfc6004f5b94ee23927acc1470fc13cfe27e85111e7d3d56585868a9ea307445314f4d94f6298a7a5c6db10e13d2661383aa9e87092c3fb4f418a163cfe2b883da9e6b238c4a288a89de3065c0c3807a9dc7238c2f785e71e1d3b3e29e869c9d4b372c4544e9b8ae2372a749ce7311b93a165a48c868137192c04d864c9ce717a41ed4bcb892614dc5e58c729cd30c946014e0d808e01ea6fdc28d1bf5378e27e8ef89bbb24442b98a4c940b1a1c3f58685115a28144734dd98bd23c3a6e9c87d12f9372e27e85111e1d36b629e83da9b372f3c589420f85fe083c1264d918a160f6a6c5c3bb07160f6a6bac50b1acb13e477c4d379e7e15ba67fc4290aa1324e4548c9311c532ee30e859f0c95328e61383ac99273d14531496189be258260fc39f08f926de4db807a983325042d688ca97ef2594284889e97db1a1c2f484fd1a692f7627e83da97af142c65f49c98a0227225e6c51b1cd92f160a387c29343051c3ec404d809a26820a3c04d028d01060268040976f01345eb4a81809a2a025d5c04d1c192dbe0268ece96bf013479a424b809a092a5a6c04d1dc52d160268bec961301345844b0f809a39ca57bc04d1ae92b560268b6e87b701341ed42ab809a0aaa567c04d15a90836026820c953f01345e6429b809a0a6a54ec04d161d2a2e0268a8a80f7013403d49b1809a26c2541c04d028e003a53bc04d028e1fd2502c4fd0bd23be24fcc1310272132408c49f589f2142c78749c99bc611924e0c37f0f2e27144fc857a92c3235c5c4495d812a026c10549598736399a4a8c94511f922ee28088bb08c925362d386689293238c343850509ea3c047874945809a051c53149318ae6)) (q (ReplayFast.packedGroup 6 0xb3a7f4cf6d0ea61eec3f888211ebe3dac7bd8e811bf53eee7dd8aa70fd13eee0f8868f1f7622127f3c82b10ee21ec1c8839b11023dd44fd83ea9fcb103c4444fe38b5a1d6a67fc6bb19061e3467f4fe1806600727efc5f1197d1b3e230855701da020c1f083a90852010c367878c8a23144427e8cbe9fa31a4c7e886949fab13747ea4fdd8636228a7edc60d0ef529fe01980ec87ab18146488e5b083219d434b83d514fe18ca7eccf7711453f5e57887de9fab0e142304fd389ba10642ab4c959d02337c64a827f0a9618e2667ce5d06c2337c2938cce9fa3149c7404bdd9cea1a1c5ee86849f9f19d44e7881d05b61a4c30581e69f9b372c34345bd8de616f2688c6570cea34427b0cf6b1aae3d827e4c6770a3e1a527bdc6770a3e3dec34a4eff9dfe0b227e3cfc711cd26864d088e6881f103c48c8fc905de1ba445687d915460c5c4734fcb85d63bca7e4c40f132d3f1e57887d89e1b078478647078e0e2c7a75ec17f0fed2c8e343804d1c6e25fa207c40f00320bac75e4ad7861a228a151c5e9044e2c8c12782a300b9103e2078ad700313e9e7d388a095af02ec56b46038d0e3c043014fc58e1a1a1a7dbc17f0fbd3e4e0bf87e09f1305fc3fa4f4986360c5c4724c25932a0c644714a6591560c64448440f881e26b400c440f881e3d2400c82f714c92b2e2eb841f1849103e1978f4900320bdc0bf878f15961f7c6af851b0a46103c3f04f6186c23d842ab4f6b8a4e3daa7c1c3610aae09740694f6184b6034a7afc17d06c202242ab4f5d94f61f8a7a4ca8700313d0618b88a89e431f7c18b8a5a9db308ec2bd4ed38812101c34b43018bae0a241808c4298030bac4d9468f865e1a3a00ccc01003125462e48b468d1f1a3c4a840198032260274dc82501731cac5b840198032104405c4b0d8a462c32634c573122102e605c8914988b0c3c0864bbb8606311418440b981720064208c0bb08211fb64e78f21177623d2308cc690c221de43f6841b0d7502e605c8e469cc7273c40e82dd17762eca723c99502270c6c08988a895b70c6456d4df991ca0c3c46640ef857e1ab205cc8c7003203bc05c80bb08d227d46fc8e198ae226226fcc8a902ea02ec1978d1711c602ec63e4d178502345a079c3e301e528c6177884114613646518800d0f85357e27081751b4a195c7ae4c7786fe31dc1d54cdf9d0239643494c958d2e1a5433b8e8082e336942a986571cc500de0ba836102e209ec35b86d5184e00da645c8df15462f6a1d2c37f074a3b6422d4c6598de2382622c155022d1a3e3478e190cb22c7a609cc4f1121006600c8c0181de28f2582c6790fca27fc34a4ab58d0e1fac34284fd14f3179469a468f8e6a208c39b872b03c21a3c6484a4191c228660a38a66933b16847234951865e181462286968e5f008c010802506551ba605b84108033006448a454d899e137c3438916866307843f240198032231a149c25b04ba0a1e6db82da81a702240338c950e5e0a4a00cc01902ea0cbc494896b01a6027e291803d013e2862069c01901de0364069416983a62ad2069c97712d613841978863125205a43a887530eb2273c4de87c11426146c29380d31312121449e8f6d18b22cf20b4c97712d60cbc0ba88631252255c0b8836104f6027c28d852706661b540b48989184e0cc401bcb4306fe1ccc3b68037075905a63b381e101a61ccc39b8b430e56351204fc28d04f613841978175142636943dc87bb0cae19d433b881d1e4226f434b845b070a1de201ec5231425006645488c7007a0a1c4b5832f12ae24a44bb89950a46110c33684df1e9e36944148821104e05a40be835f0e761c7c4de89e30efe2e2422d8681133a027c00c85790d5a07f2143c96b007a25dc14388290e76209c3bf80d1104a1cac4108a7d0e3e02dc431892912ae0b3c0de8a41065e2c7c4d2860f163a35841458c8a850f02dc65888fd059e2514037403d807a231a132c17d050e0d8201ec03d132a044e18c88e3061e254201ec96b016e03bc06c82650a3600f42c3811306632c1449e411388de0b3c0de8c7d11c60dfc293832f0502044c3a987170eda0d840fe817d0a9a077c7a4403d8a4e147c28d896b10c624a4197898903c200f406987330e6e1cd453e86c10e56208c347858d0b1e0cc43058d070afa16040fe83e9051629e2069c1e108de2c7c47a82bf0182034c23f86e9072236cc2c789d51ac109964b588631252255c23780b7148219ec19781e11e423c8c3e38fb7072a1d943b487431ac236cc58f87370e6a1cac411858d0d2a183c33c82651a2e0a041914b75861e3dc44794b2d8cf23d7c57a4485903a273c1cd84850182178a566c8df154e2f6a520ce9b1311271e1cd8b2d0bc70b746098af8879b020c2ab40f3879a178a077c0f3094e03bc4c048ed89f23642077c0f3094e03bc48a447183c22dc2077c0f3094e231c07780f308a2123c2538f7f065e11c47c98c65132911c607984a7091e129407784511efe24f419789770a4636c44c48175065e148c0b9867b062e3d042384173851a286473640f381de03cc48788a302e60bbc7c444999546003a0b9c0f3130105c6145817106c103ce07780f31166242c44a8915093612bc4868905138e0bbc29184e1107e240c4838c0109322b3434b87910f361e543ce871f0f7a3dd457d855102e60b240a48415074e) (ReplayFast.packedGroup 6 0x2ac0598ed303f6076c16a86b10ef619d434987090b6e115c2c1410f8aae342c6848ed3013e029c059810f05960b3c6aa830305da06dc3e1805701461b5211eced30daa337c11c409f9a123b4c076846117060f841b9809e821f342c76980a7016202cc16582cf05da355408786d504723f4c66f423980ae05564578a691189043e053825906aa3ef40aa8309014622bc121888e8147077c0fd80dd05c1015e6d98d4a807b0cbc02b88a9062e00f204fc3a91fa21e2201ec0571152138401b80b112ae05ec01e898f013e20a4410882713861b1c4de87c106c2397407684611ed63d7c5a7828d079d027e01e898f11c6015c45484e1006e02c4431892902f6103c04f87530eaa1d644de86ef0f822e0c0768d0b1ed6155c7e9869301063a0204fc687115202c4431892912ae05ec1b0830d1cba0a4447e87eb0a2a01dc1ea84c717de13244bb8989061208841aa81591a2900f602b88a909c200dc058886312ae05ec315803d1052208441389c30d8e26f43e0836101da11847b585571ebe00541f083a908521b3c3c3827b0d8900f631580571152138401b80b110c624a44ab817b007a1d4c3aa8759137a1bbc3e0846101da342c7b5855701060f8404f403d80ae22a42708037016205ec1b0803d0f8a1eec36389bd14fa03b42308afd170636941c2851f0d2618ac43189291f1e19f46b8403d91520c340bd836109c202c443189571a16284c01e8f6b0aae3d7c28d8977047210541f283e1127a1e443cd89d30d8e1bf407381210182028c0878ae70df21bec4c487670db20e5412e8f90847305ec27085571ebe3dac685862b10c624a44ab8789196e3e0c7b086930cb2269c11bcddb0f21027e1d4878880af00dc04f89571252218c4c7817100ae238a108cf4d118d015e144811b02f60d84563817b0eb21f047e98d0b0ea626f43948751103a0a247b58557084a337c7e886570cea3134342845d0f02172405986d10d72015c108823c82e31a1c7808dca824f109c7aa409f958e00dc0bd8863079218ac04f88291042209c4e189bd0f820d847af8d011ed6154c2ab827502e2345c47182790d8a1e1c093842882e324a428d8d2d192e238a04fc03702f60f241f6809f0f8a1eec4e186c7137a0d8413a893d0b56345c4718265061608dc11c827911fa39d464181710a36109c5858e270d2617f43278413070a1b8a713c657070a116a641c9291da605ec4318e271b4a146c64185b5084e3c3a713c92903e2195c33a86771cb211743bd80b30d9a010c6ac4d1783aa17b412b82cf025e1a1a04fc17b0c56342c7b58557013e1d4c3aa89bd0dde345c093c12707c1345e4948ed302f6218c3c4808301da049e0538d5a813f05ec2ab84130aa6146c7b58d0b1da6218c31583611ebe09d4494893d0f1216ac1ee8d17061623f42138b0b1e1e1a2c04f8309024e356e7a882ce9a2f0d8413a85570826238c0ea85ed049e027c7e643ed806e05ec43183c91a2e1f143dd87bf138626f41b08d2d11c608dc11c8265061623f44d38da51ab610541bd83ec9a2f00dc0bd8863079207c468585530aae3b7420a8d170ea626f469688e31056356e494851b084e39d478789a71f1e3862696c1d513762cf268bc17b0aa624a42ab84150a363b4c08d867b06c22e5464bc30b04f223f464b84270b6a39d478743c98792231a667c3df07c6160a5cacf6b1f062ddc34943c9806e05ec1e487b90f8a1eec40e89c3137a29f41b0828104f60a2c563803702f6218c5ca8385180a11820b8c38502e12e5647185ed12523b4c08d867b16ee3694641868b0b6a372a5bbc6790cea19dc19187490f010f2656383c890570c2c47e43c9806e0f244e18751103a1d54377882b125205ec6858d0110c618ac7b5855716ee0a2c43b878896ef00dc1e4875502f6155c7b589c30ea220743778719105624a46858d0110c618ac43b8d2d0f1121de1ef83e31d651e2621487890f0e1e0c36286751ab520ae0bd840f074600fc75184bb01d60304415855308aa116478b482b8a36148c24089768eb70a0440943c9806e2b1c0bd8361051609ec1408d0b1a02218c315811b0cf63dac2a985570d6e1b6436286d50a461d9c3a38787064619e43ad8429072a0f1c1e483df07c620ac30886931d66208a415c57f0f8e1f3c4e986c308c22ddc556475b82f60d84145803f0eb620a4363873b01da02cc4948c468eb724a433c8415007e218c145827b0a463e3c613837f1eda3ed21f5c17b06c239741448e52874b0d841488cce813f17945ca4037881e0fac4438fe5006e279c437403791062f7443684e1006e029c2708077110232347138878806f0cbc441887717ba21b40ba8d17110a21442ce80370eb6027c4404037910605d4415887710f621e42598f6d074a11bc3a98527006d345e5ee886d02ea0cbc68b8a6910e13f9e7f38fea9f773c4c6afc68f0ae622121f5c32f158e0faa537c86f0d1e256444243eb9fca103c441882b10ee21ec7dd80a707d621bc1768fe710da05d46af851f0a4e148c4408a6f10f22d3c3dc87c50f7620744e189bd06c23974230829106f6337a7f3c17f1e250fae7dd80a71fca103c441882b10ee3fa443c887b10ee20ac053828d07d6220424b868f110a3f9c7334c85990a21c27f4cdd10baa3fa21f5c44307d61e5422e4fbb9fca103c7dd886f1fd70bb41654fbb9f76))) (q (q (ReplayFast.packedGroup 6 0x228c46e8a6912fe230442b8923129619ec13286930c121b643a3832305f63cfc050437b9246252c41488210e761c7c6b1833383fa08146a581df1e15099632c86570cf22ddc19183e70e8e1e4436c89cf1a91036e05980ab01c2036c35682e1147207ea130c8571246252c1b087510ea61d544e7881d14fa1bbc38c8d6303fa081466681df03b600e463d8aad1a9602ac36a8af90d6214ac2be858107d21dea12ec7b70a5d096600a898080c71eb45c1403d8976307a00ac03d006e0054197831700c508e60aa80d283630c2c086406380c6029c0d88259041e06bc0bd8281047106c6031817b05120d843ab87710362020c2678d4c84b722fc45b8c23118506c60bd80a7036109660bf89e714cd034e3ac87c102f60f1c1aa406382f60b2c17680d300c6083c14081af04730d843aa87590dde1f0407380c9158e0d52031c17b00460b2c176828906c21d443aa87570eb2207437787710f823b4c0738d0b0192085c0318083035e133c45a8d18842f05ec0d8c7550dde039c06487590f823f4c6858751103a3b4c3a989bd00460d54267868b0b9233e464a40d385960bb40d8820f158e034a104ced31a96015c32c8ea881a705ec14083610eb21f0468587550e321bbc3a98a7d0ea220744e18023041200e479b81fb0aae3b7406080cd03c2106c0698242841f23146c0888e841309e40bd802301660a041b087510ea61d544e7881d137a1c6476980a30daa355402b41b185960bb41448ac7001305ec1b087590f823f4c68587550dde34243a8881d1da61c644e780831ed6154c5a7851b0a46002445a88bf116e3f4466f84970cb2121416d81e51185002640e8ed3139e028c3478cdf1242246c0048924802b0cbc00a41af82f6320414580658dde3bda030c67900ca01840bd829106c21d443aa881d0dde327434983290d2a180428d81af01da039c640803b018206c445b88c30dba22fa0d7c4d109ba02cc05584551a1a340a004c4970909001e33c800700121d443a98755103a26f43778ed319da1a4c19d86011aa5002633c817b0cf60d8472e8275051a00240bf82ed00461e147e888290d8e1cec07687e50062076410481d514b5002633c82fb014220cc44788af116a22e409582bb19c203240628fd10db21f0c41486fb03a61d04085820e800f19e40bd8feb035e1d443aa873d103a1bbc7698ced0d260cec6848cdf0c02001c00482bb043506be0bd8361051a0992069c9251242308c48d4015806e00f4563801481033f04447401582f6020408686791b4a147c00a80d302aa2bf41e78f5e82ab1d543ac86ef0f820f3407640d382f6020c03080a71fd6055401c828b06c21d443a987550eb2270c40e8a7d0dde1c643e080eb0aae106c11c824281070a442128b5706c100560bd8023010204340bd808306c219e46d285270a3e101c06981af0f721f143dd89cf103a1b1c4de869301da118412e801506e61adc3668043188e1cb2021c373002a0a34740837b008506be04080d3021a05ec04183610cf236942918527080e146c2ab81af03e2338406081b1083e085a0d8c2ed02fe1e3c63887e1092e11fa0d7c17b0aae0204069810d01060d8433c8da50a4e101c33d81b1035e085e396825d04b61a4c4ff87e4835f05ec04186791b4a149c203817b06c209ec36c86fb061a147c15d8ce1018a042c0d7803301da1bac4e7873d103a33f20d8c30d02f60d8433c8da50a3e101c1468fd3116a2e5467088291042031436389bd042e03b400a846081a704340bd8083061a0d8433c8da50a4e147c20380a7016602ac7f582590f72273c39e881d0d26097406986d9051a1bec405810b05761f940d882fe84b305ec2ab80ab01660434041830d0cf2369433d8217035f055411c817b06c20c34293851f080e09ec19986d90daa1bec08581ae847323445348926835f1d9c15d85230a4e101c33c82390d5a1ccc39b87350e7e1cac41181af1f1e10546a242178aae0d8433c8da50a4e147c203827f051a3f4c31786310d76202c45a8b950f02208410b86e4810719e46d285270a3e101c3a887530eaa1d644e7873d103a26f437787c10d2634241aa80a7016202cc05580831fd6034e33c82bb0fca098436a823900120f2c10d40838cf2369428f8fd31aaa3f42040c17b010609641e383c901a602240408b90879f368407643c9906e375c5348833051a217a1e3c5271ed636943dd89bd1705034e041825905f6034c11ec17f1bae296a069c17b01a61ee43e287bb139e207436389bd1da603b42308b8306e608f2069c17b1a02342c2ab83c7115e22d453488c504fe2d3c069882910421b1c4de80ed079e11821e3c67b04f60a3436c86d50e8e0c8c1e483c707c20f7c1f287910f363f844e7805687931aec3c68cb7085108f600a8da50d26147c12e823d0d6e1b541bd86cd00ae010a1aac5571a161d443a98755103a26f4377809e84b305ec05382cb05da09e4011825905160a440aa4023804600840128f1e84f305ec2938f6b019236943dc86591369096605382cb05da02c417d867b04f21ee43e2881d13863b4c1f5825902a909e605382cb05da0bec0bd8d0104b2099667288ae84b302c433d810f84f6394a041c17b06c21d443a987550eb2270c4e7881d137a29f437787190f8234246858f6b0aae043c212841b010603b407580a70596355417681550487) (ReplayFast.packedGroup 6 0x31400986ab0d621c443bd86750d2a1a4c28d86010c1a263c7e78127057623f203bc17b0471010e0bd823506c1008e1ac868d081e346a00dc001065e001c00481bd0146265416780a7158e06bc0bd886302160f1c06980ed17921bac37686ef051a20744de87bd1da63dec230855706e60f841bf878880130d64346840f1112001e00081bd059e006c00482ed00ee008c086830d084e19e445c88b51066028c464832f00020d64346840f08a2029c10780430616001a011c00900ee0cbc176801b08aa028c464817b000206f416780a70046083c040828906f60d840608755042e1bbc0aa842501da133c01d868b04b617243028638804722e445a8833062e1384457827914d2231402186771706285c011404382f6020c0698e5d0d8a1b2c1b08da50a3e008c3dc87c50f76207436389bd0d2603b40218460804705ec04180d31cba2d3c7e983a510521b1c0e680ec803707cc03b832f000206f416780a7158e05ec011810b003603b41b98ca50dd907ce03b832f014600040de88671256256c11b810d137605ec1f58d0b035e006c26e8243179207e40f980ed0e621f9211bc0a300ee0cbc0bd892b10ce0fac685895b000206f416780a7035e006c27084dd1156090c53b8bc9046a239200dc1af02f6042c06980ed17921bac37689cf103a26f41f4801b08c101de1ac868d081e0024176886f014600040de807710da0b3c4458bdd1f76221a112c12f09fa01345d5822504a901de1ac868d081e0024176886f0146222c00081bd059e08dc44380a709c205d41ac868d081e336403b88791102125c537423794d208da030ca3b1cd9001e267806109a213740034237838e21c2051c001001208dc089817b09be06f4176832f06360c64187810d059e029c040810b014603b211bc68d06b2103c444867b06b21a341e7410b835e07e40698bc881471bb44de8a851ced002662f80018d1a0d6422882370002028c176832f0011028e346835908a2005400080a31d922322051c68d06b2114400a8001046e028c08688690616126447240a38d1a0d6422880150002103c445832f02f6256c49588670146138426884dd11560b2c05387f5035e092c472828104862f22051c68d06b2114400a8001081e222c197817b01461f144e183610502042666b82c881471a341ac8451002a08dc000840f111605ec2a9852312f2001449f82cb1eda029c3768b34813f0c6418d8c5100060202000c32f0001001624b866480031a341ac845107aa0c6c26f866d02f60c646d2830f080e149c47e80a305960b24053810b000602040d7800101a61f145e486c704f60a3465e8108800726cc75c400189be05ec2ab83190cda0b2c08580a71b4a147c2938407035e027c5e4827b051a09940008003000a20dc0e98808821723440e9878481471a341ac8451046e0c3c47e831906360bb4040817b0046137c05187bb07d626f46aa40a389be042c05189271aaa0a34568879a8147137c0bd8023061e23f418c831b01460a3452088a682170c3c47e83190636042c4688897021f051c3c2410b8c56137c0bd80230cda3694293840701460a2c13d8264801308dc00a83d5119211544bc800902162644630868f1621042e27088ab08aa25e40bd892b10ce23241f58d0b191a043c140828b11ca29dc085810c821f232449f803f02f62d4a004c92b10ce23241f5817b04f2043c4c8828d0012020c1aa8360821f24ac43383eb08aa25e44ad8c8d127e0fb465b810e88ab148c7778a2508a727f457c43eb82f61ee43e289cf103a270c3638bc907ca0fa2085c427061a137415d867912b6219c495817b07d6090c5e4827b0215109e69f89ff19d9042e53e873f0db2289c37d8d130dfe042c2298aeb05fd090e3a8875504861bbc1f243ed82f618ac4ad88671256155c13c80a3051609ec1f58a7d0d8a1e1c7b68ccf08510fae39986ed07ca311a1f4c28b04f608221f2c0b314fd090e40e89cf1a96082432c82bf057a1a4c3588fda821f09e405182810516043a051c27902f6155c68583610ea21d4c3aa89c3139e207453e86ef0e32027c05980a3041200e479b841b0485027e3aa86ef0ea626f43a8881d02f606bc04f43d5802a08dc1e7c40f11160c6c436888b06320c3c43883cd821a051c3f443c991620c6c040410989be19b436a86f704ca1ee43dd89bd13c6313434081090bba173c2628a2684cb1aec3c684df0cda342c2ab8265144e10a42e7837f1d6a1a02132c5dd10ee2ed211bc0151c8d07ee18c8994806f0c3c47e4015806e005412c81fb065e08dc18b82ed1366237211bcf87118202c40b6823704c329a47a9423786c21d543778b35126e0dec13080cd12fe32344b841fb84b200541978ebd002a096401b840f04ca252c49188c10502228c1e4817702ca036c33d8b23079a077c304823710521cec38f82e101be07ea11bc6930d2e196411b8d10879b2c8c46088571246252c35b86d50bae0f2c63f8d4303fa2cbc02b84470e661cdc4de877107ce34ea1e5c7150e2e273c6b180568793248c4a583610ea21d544e7881d0e32081401c80331a960f2432c86930c122c8a1e4c7550e321d4440e89cf10ae248c4a58d4b00ae2be415e86d5170214b447a897118fe25f449b8d7d092e178a1bdcb2506c1099646088dd14d225fc347897d1ea6248c4a5826102be05dc0b280db06f6)) (q (ReplayFast.packedGroup 6 0x299a1afc35f00410f3e2218f0880070bb4001435f85da3b24001c31900050086000802106460d7a1e6ca0f19210d7e0108001079a0d7c08643cd957e1a1c34287eb079713d473983a58bee170c5dd435f861a2afc1af4397861a2afc44c435f96ba079e199868703ce1a12199c5051cd50c8e34286870fd6179427a83da84b30a040e38ae11639079e2f484f5113900ce77e898a804300040108033042e110c0f3888b12b624ac43388c9012224fc01f832f019a0dfc6ca80ab0166010407586c71e2d01060b281770d5a0cac13d82591ee6010212cc6ad0daa0f2c10042178a92212478e897883cf37c4000410f90a2262a019c03304b1036e35b89cf0e262dcc17082bd03cd010e4ff8af48067008402180db0b3a161c33680010c562e7c639839d065e043c48d8845126a110c0668f09057a085c5e183970eca36cc5568033070e365210bc7a713f61cec4118bf305c1043e197803f06fe043c4a388531242085c06283331e2e1cec38f8323057a0b541008f1904050c8e336865d05b61b0c19184d708b50cce2c3866d0cb6111419182db0e661cdc39a8a7d0d82208c2bd82030d2617742e78d70864719b40ec81db0b3617f4349882114fa358c2bd86b91d61085e10b82e105ba077c0ed865b057e3c5c6ca86c7016603ac3588040842f1ccc39c8a7d0de6160462c80e8821f0dfc01f8443019a365405382cf037a3c5c363871f01d60d7c10240db80860364000802101b6024625482c10121036e021832f01b60004249839f1079042639d80c111e9036e18d866d08a20c64187810d01be036c497891b108a24d40f080cd08860b8439987370e721cec6b186ff0e561dfc78b82bd057e26947d58385042d036e01f802301b5037e7d088a481b70dfc01f8973128e214c4908f1b0eea1f4478b83b116fe35842c08445088e0f8c2e6402386fe110c1c983ad0eda26f453e8022808700046f883a4808305946a340218042000402088c902120cbc4c8828d0a92036c1b087510086273c40e810d0cf20aec57a869516e6030428d88491b89036e010899111920424197828d12b624ac433816d02ca05dc19187330e6e1ce439a89bd14fa1b044118d4301b60704087810d0cf20cec36a8d130d55036e1468d430de605dc0b280db040a07f406f81df0d5a347436a8447189a1b4c2608ce88647256c4958867064604345948c470daa0f2c6a1432392b624ac43382fb021e0ccc38a8717103a29f42be85d50bae2ddc19186930e8e182436c43339a860cca12dc37f15c23792087c8ab038e3d6a021c04311561ffc7ad40438eae1dc41468cc90eaa1c646a186ef0ea2273c4ad892b10ce00040b680b11b1e24fc25480430baa043c32c867705ba0b6c3bd80c503b61ac2087c7550dde1d4440e89cf12b624ac43386930d2a182428d848512f203345b9852d1a39010e3aa87191a861d5c3b886ef0ea629f44ad892b1a3e010a084c0211116008417786e911560c5c0844021808224c412c866d051a096c1e6832f06320c3c08685d30cda0c6c1468a6b0c0218241ea80210bb21a0426b83cf06c205940bb8d6d021e1cbc7df43cf8ea21d4c4e78a7d07c23f0c146866d14d61824010868109ae176430083cf0ef5008614680010a92206c40a881713861c7c3ca87cb0ee20d8431e81650042080c012826107c30dcc2bd43d5851a234441b82610bb21a0426b877b0f020f3c1b0816502ee1aea1e7c7510ea6273c53e86d71a3e1ac406282bf05b90986407881b139e270c38f83611a8605940bb80570da903867968de48043008407083e104c10f361d2831906361ba41e3c89105de313a1d2c319061e0c6c43883cd10d90106020824a86ab00fc10140418082096618d8319061e0204086404184b20102132c25704aa088415c4261807200fc69c425b99e6280468242598d1e0c6c4528319061e237c7cf810c849723244c8868f1315010618d88a706322384622804114cd034e44386e901a5090e7ac88a08473326c47042378ca619542f28628842f1ae430585290f0107ce2828682839b049c2eb8e3482ab26cc46d4127851235e2085c31b1149034e18d88a681471a1c34284f5161501de22182a4804719fc5bf40138e36238a000c00113020004009801b9d7a230200ac1770da9004e1ac868d0002114400980150632260c0e38258802b0d64346840f0002004c0f888dd05f231b2009c013038e004c0de82cf000200544c188dd0d1a0d64009832f081e220c0f889231296029c0118f43003629a46558261099e25fc1b0868b0eaa1d5c2e486ef0ee207240e080438c6a182463d4023814e000400a898311ba1a341ac8451002606f4197840f110607c408682bb15ae29a43fb897f1ea61a3c4be82251716057c1b087510eaa273c3778af516e62cd40608971184624da00dc001002a260c46e81f114d225fc7a9868f12fa3d0c05380010d1a0d64197840f1106228c65583610ea61d544de86ef17be363c4b889371afa125c733401580021fdc0008fdd11ba051c622401380021a341ac8451002a260c62283590d1a0004228801513060c64346835908a2000400a89831ef23f72004c8a3000f3ddc56c4001800e341c00040078046029c00080a3065e001c004801b132a05ec431892912ae22a453181ab02e2238c02187510eaa01dc40e86ef099e134426e80e701da) (q (ReplayFast.packedGroup 6 0x16ee1cf8cd08a3b127c4e444f1940e1332260c9f31151001e0038e4688eb176423644278a461472207c93712e23bf44be409f819a273c3ce809e8653316c6684261880610142784007803203641f38261000e33442dd839e854b20744e78b2c84c3001c13082799f122322130c007127e00644bc83e7007e0cbc066826113060bac20e8de884c324fc4bc8efd13160334197803f093e103c4c8828d00ca057c0b688ab017a140c09c85d908cd019603280ea84a31e74152409f995a2dca003c30f11fa001c02bc31b0632027c1768080800f0c3c47e831b06320f9c00c8007091a0984332847501b233441c8848d1dca226465588a3105e225c448889b007e109c13a8057099e276c232800f058a088c1284057807e109c145827b065e19b413c8da50daa146c24080c101d61bac37889cf0e160ca402b4427865e2f243a887551cc61bbc38c80eb05aa080a130c0d919a2123433681cf1442109c197882f112e224444d85d3051a29ac30482610d02133c23285d9071a1f7c1fb81d304460952003c31b063219b426082430cfe001c291832f019a0bac20e823103ee0b8233fc899114600fc17542438486236a260c31b0632127c33b84c11dfa037c5108b148cef288445044f18aaa379c1d744c19442226223ac0bd1469117e49082eb1245109e51088a6881f127c42843e7804225b41d4c31911b20d7618d8b75113d0ca61c183ac85d70cbc066835c850f03344e786d317e20b8213fc1471e2909462ec838d07ee094212ecf71113d006612e827f06522224175896b06b20064143435f9e0e2c7a143c68d06b2103c05d828706320c6c649432985de21fc177832911160bb443787e91abe221c19dc6870a1613e471b83da86530bbc18c831b10e221b47a287e8850f286c4ca427f850e09fc12e8a148523175c0e387530eaa1d5c53e87190ee215fc10283a90c790a1e13f868d06b22ccc207427f84ba21fc444827f142221ba13fc665050e22146318887065e127c24684a31106220443c852302e605d413f42878cca127c441832f091a128c44088790a4636c200cc4a1003109fe5b3886c804f0c3c4494025804e00942c7425d804207a621389950042000402180a3131d036e2ee857a80b7171c0dd85768087010c0108cc080870d7c0108043000226242a4832f0d9a255c49488630cf6016c47e82bb0cf20ca4414882113861cec4de817715ea34fc3f281e303ca2e0436a80b30ec60e1c37f84c108c211142ea84f080b70d7c0108001008622a428489890c0a1524197868b0b923cd41448cc30b92255c494805b1921018e0ea82ce80b7181431a805b0fe206f44de845f059d010e010804308de1b34058816d131218144ab892910c6018c148827f01b620a441286c70e5614bc07680c9018a1b5435d876903d20e5473241e9931224a44318035100a163206dc6050002152419786cd19221a5c32c867701b6032412e40db9b8614ba031c6cd016205b430280010a920cbc1f1836101921d443a9881d137a324434b86570cea19dc67d83e70f5d010e01080010a920cbc3668287118e255c494886306be25dc06680430b0e036c454850900c623f415d8af51b1a1ccc39c89cf0e6a14a42968a7d0efe1d444118bc302ee0cec33f85e30baa2dfa031c67b0c561a3434585c915fe356c4bb80cd0886255c49480a714c607a436c85a50b360e4423a879f13f626f4411806319521a5236cc977171e24f206dc6cd019a110c197816d01620f8c2978ca7052209fc375852d01b5010e01086cd12ee03344c486d9008623f236cc35f0042000436680cd065e262430286d30dd614bc45485090f8e1a2c2e48c0906be008400086cd019a0cbc4c486050da61bac29788a90a121a2c2e487910a92255c49480a71e6a018c1448e8a8da7273c40e8db716e51b465568014850f008414340e1838e038222fc0a700c5096e058837f1b1e096c37681c1039226f453e8dc108bd1b3e18d886c827b04f4381865905b91b36010817d050f1a3c7754145903a273c30481df050d050e40e89cf028a050c57c82dc8d9736cc37f417d918e2a1c444408382fa020a362cd5719fd19fe7698cde80c719b403146118812184233ec32f1309032e06589a88c9f0cfc4cd40f3880603ca151c3d3054518e619c8b048c6305647b4462f943e2ad2306c4ff1a6d178e0138c8e85833aec79841cf839e0b022ecc3f90719160e1138bba8a5f05b405880e68a5733d46778d5282ef05dc148836089bb0c6c79a44c18fce324222cc57b0192116407344bb85d62b244d98890890b0c3c43940638cea19dc32b806286bf109c1af43c986320c3c1e4447f81be23e2213c02102250fb65c982ce86bf00844ca41558632238418d88a7061e286447d404380860ca2010c35f02aa00821f4c0b11c0a2cfa1f1c16d01620dea010c0010042317455f8dd7114a0c5c46f415580420f8c4f3800100423734010800102aa0fa417681cd12760cbc30284270cb22dcc39b8dd707d911562e08576884f0cbc349882513660fb63b8812711a50fa61f58934839b16b45c24155804205541768c5f1da905564ba860505da07340aa43e380020d7c01082ed16f20c8c000802106be0fac7c983e900020e4c1f18f990f8e39521f5c5ad05da2e121f4c87905ee2cca1f1cdf1110d05962548b62802b059400a43d582fe) (ReplayFast.packedGroup 6 0x92e19282a515e21fdc192835b04960a9418c831b064a0c0c1138af1019a090c79a87b10d3e146c51287a70d8e03ac2bb803f0b2a003c54d884684970c64000824a85470a8c35242b99dfa1ed2125cfc704962bc43f08af115a61fda152c69f06060a8e0dd8bb884cf24a44f388b484cb25dc4f388be8497237456988da8487020411e8f3483a30744167423185f20b2a045c08b0b0217342bd420995b637e20fbc15f166907b6395859283d315d41ed417398022392045c4d71ab9005e18d888a8003000400b808b02e627d40f48f0111c507a60458001002e05cc228867b062e1c320bbc2db05ba07940f18b8082e71a1c00b410991c6028e3438f0113e9022e00081e912d500660ea82f8802f00044ca81130003005c00c8fe300010186066808a8033006400084a31356005a00cc0210032258c19780cd00c21b94045c52308a5018600083eb002f000400c80d90146005c0b98c8d19a20e441cd806111820cbc0bd88c5118622d441988b91cca3e643eb87510fde208c0bb8e5d1cb610642ea8aec80c300640518061002e00042518173156632ac64680d919a20e6c0458391065e042414681ed179223f41528750821304244c341ed86b20a345e487510eaa1d5c3ac89cf103a3e6438c8771124a216c6a18145041201f401c86af1606170c5a980530b92237c0de82648117022c4bf41b983722f6a0b9c001002e128c051801903da05cc428832f046207dc121897483ef148c06681f684870a3436c828d17921d5c3b887550e321d440a2881d139e1d644298921051a05ec1ac8d43041201f401c86af1606170c5a980530b92236c0de825504ae099c15c42318032028c0f6887d02e507b646088bf0a4618ba0b9c01700023a240008017094601845598019014632ac0b9832f03da25d44c380cd083a23d20f6c28d0d1e2f244a78973124a216c0f641738d1a25c442b8923129619f44bf8f5303da0d82045c68f12f9005e051800102e6323424b80190116008400b89651aee0cbc1468bc90ea2273c40e89c682e70064030808b01461b9401089630a460cbc118828d050205cc36e40a380c2000400c80d9095202445b18ddf002e022a030c01900c2232400080a3092e0364197802112da33441c8839b0212262a030c0a300c20c3c18c831b11fa0204000801901b233441cd8391092e090c05e89f308d606f41bc832f1f421fb47434243914a0cbc084cf23164e146c3ee81090901028e00c80a30486260c4648979019a148c19781f7883a0b8416e81f70cb20baa121c0190cda0c3c18c831b11fa090c19780cd084e00220fbc1f70461028e05183c91191028e00080a30032036400383e70946092c4ad892b10ce25e44c8828d065e07b41b0816d144222aa125c01901b20004003866d02aa0a3419785d314d617f42d08d9a83db1d443aa8757139e207436981450e321dc45b986011a860af457c82bf0d6214a429686b70ef617540f640a380320364000800707ce128c125866d00320c3c18c831b11fa11fc33b832f019a0554168808080c300841d4401780420182003cb8705da0242000c0170146000400388fd0546238c0ea830d09810a8e41580078002028c0038017072e046c18b88e303aa1a1c15189f4872f0f3445440a38002114400b80070cf63f1400c8007002e028c000898102f6231c49e803f072e238c7c6868709f227d42878582872f170c1858317064a23f47d788a88003005c051800112d5028e00b80070146263c021896b072e122445d4397802e25dc1cb89810a460064317c32f019a114e20e8b7308a6392a1cbc007002e24f400c89770146263c19780cd072e3baa1e6cf5113e50e5e1e68657072d170e14081c716a514c62368807071914762d18660872f0e4c6f98b6c802f005c1cb82ed1bae05fc5b38f20872f0e5c00b445f82fe1f8a1cbc2ed1bae05fc165802111b23c541bec317113d047e2e1830880c3259c3478968802f018400c801701b2008408f88bc8117008445e406180c2005c00c80d901160ca624688510b75022e030808b000d05ce53488d881171a142f2868714d2008431788d9062e3e72030c019002e0cbc03080d90116047e2468ee50651022e04586dd007e010c146884f123e25945e4817b083e14c43ab8b5302e610041be85790ee2149c28f8b031d01018600b800700c223f424988bb0d99022e49980431275018655f8ddf0d0e1fac342802109ea34d42f483a4802f0cbc00380190d2e23f400b8935072e360c49b40178dc619e428e801700c222fc460817b0a4636942678a971aa1018650f86791f2a0c3433f40178a3a005c45f88c51182148c658817b00c1005e28e86e3007e005c4f981bd01162d4c102817b0e2a25c44e782bb16e5022e1468f531b0625d200bc03f0cf232ac37d8b5306c201943a887550eb2207437787190f823b4c0768203002e117c37c8c3d019a108c04589711142047c2ab46fb851a0c3445346f9918a25d4453803f019a05b45d38af48a3b147437146f791423bf445246e38d9a1b8a372c02112c91b8e01089631b06259236ec02112d11b36010830d12111a5e34b833b0d991b6629182308d9b1a5c50f87eb0d0a1a1c27c83a50bd223b234bc0d9004222f44b189331dfa033401f89670d2e12cc4b2885102f6148c0b989688d2f22f455f8323113e25a40b6828d00c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10444c40f3810203cc1468243028e3d643d287850f521ed4020c443019a0102087c37f1b2903ce146824311b620dc46888d311aa110c066803f065601940ef81db1f7200545568d9480670c6418d84510a5a015c0198fd901e6090c4538c61113103ce23781470515032e7b687ba8067090c56c88e118c2234a011c3d90aed00260198009130605ec4ca86af119224ac4ad8243004623f415d85cd191a25e40668b731b1a1cdc39c851b0a4a1cac37983e501ce3cdc05586ad03ba1a72011c983119211440118979019a032c07980b109c20e02079c86911560a8c1a78351159e3d6c4bc80cd130621a412182810d9a029c079898b0c3a2c2434e82ab011e150c265813081e723d451c854e819725e406c893f09663bf4087402390ce2324495895b0c5632342c6893f131600fc1bf8dc904b21dd43e887dd1e2e0ec45bf89a5088a16dc07940098d5e044c18788fd06320c6c01981eb0046169c33080810012032c30e8bcf0a8237fc34e83b50a86194c65d83d107b20a6c2fc40cb89be0c3c47e8319063605ec12181af04f6229406588a084f705ec7ac80cd0f420e0428d80a71ade273416741af91b6032c46f402381b2044c18788fd06320c6c22884b310a2020420784df02f6090c0118939126a032e0f087a1019a146c47a89df0d39008e26f817b048600fc0d7837f04f602ac05984430f4203340118d870196101c78f892508421ab20f5c6af02260c3c47e8319063600cc646858d010207ac237831b0572228c13d8898857311bc0a38f7705171ed413dc4df02f6090c01f81af06fe029c16781bd1eda2d4c37687170eda0a2c13d8d591636328a0f5c31904862b6446888d31f72235446f81af1e36029c3e88d6a80671abc0f58033132907ae1ac831b06320c3c47e811301b2001c0e782eb03d6371c06f86d3028e3d6415c80808da7236c4698efd115d1b4605884e107511b36066817b04860dea1c0ce4917bd06be26f817b048606bc59a86eb0dda1bbc4e789bd0f7a2e242308d01070230c2357c9e71c8d1a5e77f88e68d1f03bc4c6897b092e2562199c687066617a427a8ef88a5303342218243144a363465387a70f3e0afc15e873b137a14a417081e5002919fe03d8acf135d19f634281bd12a119de29089748c7725c4290898287530ea46fa45b58dda26f4297c0b11d3d148605880cd0a5e1484376425b90a6251c4908975126a096c45f45a58a6e3b2c56945918b823c3a295cabd077d14864de8d96837f06fc29b8d6f07b613d434344d183c2196c2c844b5801a3a3a22cc02f1b8d0f5e28d8d8c878b0f6c2f2897e824f17041ed40e18b9211444e9898f10c624a44ab898101b208cc07089890b4a382c1f983f7078a12d41df40e1851205ec7e9845907ae049c62685530bfe0382103c031040e0fb222cc4d108b228a20f3c17b1fa6274c4e7892912ae090c2678dcb010631342a985b503ce3cd447e82bb1c32090c0bb899f016614aa0f3c5b513a6218c49489571c3203862eb857d133e072c0e186b11372148435b400b957e073431d88a70486002c44780e11b6a22640b288a4839b079c448400b905e225c0f882ed18ba2de40e688a5114222641c98ed5107635fc04f81e3015602cc3e3800b0bae2dfa31dcabf05d7279c44781cf1b8e0baa158c53f0d4107ae0e785410b5218745e78a991cf60ac40f58acf1bfe0d4a01dc03b006a05da317c5a70cc503862eb80e081df03345b980d105c23cdc07745cd91fe07c44c1817b08a203642e6893f007e0aec495895b10ce090c4c581e1163e3c7c5aa87370e720324062828b04f61b0437986d516360f940e086aa8b9b21442c684b2835b0a34121803f065606b407481df0da117164648c730a6e371c1c885831d8e262a2e1cf890066264446484510a5a25e410b8a9b0b42262c6da8f5a842f033422188c9051a24ac4ad8867048624fc020c03f06fe365405380ab01660b3c02081bd1bd900ce46480d9042e073c0038541006624fa2c9c7d10afd0bae0f880d9039e001c2a082ea8b1b21442ce861d1d8a09c22c1cb1f1b7a2c9a260c67308861302296cad318e6124c29b8dc706a20d3c34e802f0b2e26da294caad19d5135e04789f889830aec78442438002090c4358325064e283448042d980620b6223fc30b061a2812229c8a913020c5c4a44243864a0fac12144278d0e1a1427e8b0a883b18ec6018554883331f453181d3044a1a2c0508bab02462bba00cc2cf00320b2a1ebc42507ae2c0a151c303060a3c9c6e781110a860a8a121c243064a0c9c47f830310d2282a1f5c69f0d0e30441f3c7eb0d0a16fc1ed41f38b8a09bc31241dd8bfa18742c6898a837f17ac0f941b3837e07740d9435b880e0d6a061c13f01850f2659f8e2100ed0ea63c98bde872f36640e38eed0fa10d6e2028e61128d090e121803685d71bdc44c42d1860a1a84125c4cb146d090e18c832500023f1c121832506360b42121c0d9064a0c14503830305d608841138af102223c9c125831906360d6c12182cf037a1c6c3c784df0a920c94228800f00521ec434f851b0a862f641cb87bb1eda1ed2121c24301b2281c26f80a7128a003c014869f0752381c3f043a98f1e029c22883970f6a32cc7514397892e308c53685a70c490bae1928303063206ec52d424b86320c94000824b1f8d0b4618c8fd71121) (ReplayFast.packedGroup 6 0x59646781c71165028e1048917119e0c4c47440238046150a01bc02702ca00dc05188bd0fd61a1434385e903bb13e467340378146232401b80a3119205945e28af2801314f427880088147028c6eb816483ab12347f1851d0b7506fe2f88dd8814705947238027014625aa0b2c165037e2a9444741139bbe1a1c1f584f906a2044a0e6c41f17f639320dfc1cd00ae06fa0e6c1651e9229920dfc1651e82238a0d7c5c10bf103ce34f80f30d4105c60f687a282cb009c0b281710d0e143c22f88bc82e3009c46383cd12d50596612802702ca020c4574165863209e2079c51b0bfa39ba041c2ed05922d9c7cb40418b52387a013c0010006009c480830f08fe2662013c0270002000c4cb40278006000401388ad01062614270831711ce0c6c4cc80b102da090c5348dd71326232c630828d12820d841f187530eaa1d644de86ef0f8211841f280ed0aae0de4018841304860a341b087550e321d444e989cf0002000c496895f019a01044bd8c491319020e0018001004e22b418b88e7063626641998684804f00040018997004e3bd455f80330002000c4c2817b1196264c146824306c21d5437783e50e321d444e9879d139e31844a0892d12be0364020868e806739d43438de30d09009e001800113320c644d0400b98aa0c6c01340078a0e13dc3d54003800e03cc00186850b921a1c3f58033048623f45ae830b061a29a42f481cd111e229c44e8cab051a131c1b0891d0d39001e079800301061a142e48687099e1fac019867b0486114406c83eb069e002c0b28007195614541ec84c709921a7418485fd037608bc5348245195e0b3c2d08599014e05c40d78677037e0a347a3836108261d4c3aa89bd0dde118416c80ec837f148445f41af81e600cc44788a711420a3436641718c76228a003c6850d0e1fac00383ca82cb1ecc0b28c8d0a2a131c766400b8006020c1f580f30d0a1a1c3f5803308a20d6406c81710016145425984c70cc21a7431f81ad8b2a16ba005c0d906b211440018033010603cc1f5817100160c8c290825a82e30d3c34286870fd611bc0b281a30a2a0f6426384c9061212d40dd8acf045e29a41238241087601420b2c1bf179616920aacd31160e179447041138a860f9c34e40f380061a1c077c4fd01c31a143f58126810700cc0018243118e0384454816d01620c5c4718a6908a6263c270828d01060d843a887530eaa273c4de86ef07ca231c4ab8c3108b9038601988c71252255c0018243157e109c4c0898f02f60a341b087510eaa273c3ce86ef07ca0384077897681c3000c33d803308a2036407088fd0616106447140e182363cd40018abf130205ec01988c7084e263c121828d06c21d5437783e50ea629f44de8751139e0d6407084cf0106231c4ab80d905f230c44f440e195d230da019c00300ae00ca040c0b10751015e342817f18ba115201ec1bd060100ce01988a9062e238c22880d915bd00ce001803302e2238a019c003157e2604213898f02f607c4108811b0066090c14483610ea21d4c3aa87570eb226f453e86ef0ee21f0410380e103ce1a2a019c93d0006090c22880d9006623f4185830d11c622a40ea8abf05760b3c01e80a712ee387459f403d90ca0b3c00782250d162eac29e8573007900ce001893d006622a4229831711c629a4530898e8067000c49e824302362afc5ee8f351302263c144817b06c21d5c3b88aca801314f4240400380062654004899110ce24ac4ad8243006623f415d8f8911920a3402b8979019a2dcc6c687370e72273c28d86c10e561bcc3a88081127e03cc5e4898281e705944c580df9c662692040c03f035a03aa02bc99111920a3412184510b8a260c0bd8c6113a224fc4c584970b422a541cd80c116a20192019c9911256256c1218033130605ec7c488c9051a31845e4893f0ea21d544e7879d13a61bbc38c83e5008203bc4c587b312f1010614681e113a223d410182bd007237da019c99108a2170c29688ab12f213644ec8a9b042d000e18788fd0012010400180330636090c04088a3114e225c44d8057114102060408243028e037c0bd84df01e60a345e487510ea61d543ac89cf0f3a26f437787c11aaa0f9468080ef0fc103ce50c808081bf3ddc040c31904862b6446d88e111a2235402bc17b09be033414680830f420e045e48525015603ca019c30f11fa015c08940038082002418788fd0226000c18c831b010200cc18d824301be228c4538897113632ac26f828d01062f243a88755139e274c37787b307ca22946a588f5057a37da06fc03301be3ddc26f817b028e090c3d98a6717b60a342e98bc913a21d4c32c8ee881bf0c641218ad911c2234446a817b09be0a340418bc90ea21d4c3aa89cf13a626f437787190f660f9446f8c3111ea2e246908df68083002418788fd022600cc00183190636090c22881550a5a02040b2828d01be174c5ce81bd059e029c0208897105e226c4508529019a146c47a869d19321cda020c30f11fa0c6418d8113000602040b280df173a06f416780a70952090c02081471eb21e143d487a5019a14a447a837b0a361ccc0af8569099e39da020c30f11fa0c6446d883711a20a9446a8a5b0a520d3c1a8800d0a3626c45e3807a806700cc02040f381661d4435686a68083000c18c831b04860554040828d01e6225c417889b1142)) (q (ReplayFast.packedGroup 6 0x11c44168cf11069116622c88648b8b13d428287aa8b8718fc34e452d89f214b22ddc0a71811153e358854e8b730634014802b016e0b9c07b45b781ee2b240d2450d89f614343d545b588ba2e2456388688b4b00fc58d45998d0621a21a1cf150fbd0046421884b003e1d341a181790e96039c07580110d6116360bc855685bb1ec416e454f8e8a0c7a2a6c5d30c6514b628587aa8a532eb46938e5e8a4b0c6c3ef452185e2033c1b582ad1515147613986288a231094278c28f0c7904fe3e7857c827b04fc09e448f86e20dac1538a8a88a70e040c88b0f1516114a1c0c36b06e20acc545433385ea10ea0dcc2f1019d049e2478468821726240dc89110216259c013888505de1ba41c0410b824e042c4c541278d0e1fac34284f9024d042e0dc891109e20ccc08544f18372244418c8acc899719c42698680896b176c6174145867e0512240c679145506e60dc82e9131111fe13e820282c303240b080e688f7128c61d41eb83d6310a22fc4a30cc9035616582c9068e308408f80d488ab28f433184af0b5d114e14f836887f3138454841cf8f2a073a1c0c381114906e60dc82c887c720543e58d7a87030c5c6454333817a02dc4b38027110907fe2578ac083b319cc53e89bd0af2344c045408982f200e42ab8089040906be020891482b3132c5b2413b87f20e3a067c37106d2065c54540b983b20e045b582f5087624cc45e845312de318c4b380b9147a37c424d896512c6033c4b68f4f03c23a6a067c2f5087624cc63189670936258c1b483710d0e061c0cb80f107c6293c1638273037a19440f085c9066502e6159829f149e061c09d80710552236413a88bd08a625bc17a843b12660dac545815911e63a8433c81e1038e213c48f8943095a126c4b289630172148c1c984711d4e06bc10987dd0fb6033c307871f0ee607fc5cb8efa88a70bd4331845306e20acc14f8645149e0d3434f4453830e065c7568a4e8877169c5294427832e0dc21f1c3f108790e065b58968817302e439b41d996d207644b4433396e227542be41d985ea272a0d7cce30d310596232838b03d103d61478202814719e46a0408583c20e02020c913035e22cc518887501462414020890b065224344598efd1bb901065188875035e22cc0518905007e244c020890f01ea07640b2859d079a2442020c1af116628c443a80a3120a00fc02080851222341c1e64085922606bc4598a3110ea028c482837f007e010448389030b3a31cc4868443019a0ccc05980ab1a0e160478b87c70d8e1c7c3ce80eb0402081457d8141010a1ab20d7c2ed1226272c0d7890507c624444598a3110ea109c519890b083203d40b24427920a28c443a83e3122222cc77e890c820b1494082847713f61b7a0d7c3e3122222cc48985a7035d0f8e6318912879717a47ef43a988f60e72051c91303e2169c33081af092e128c2548911121a242c48783e30f4e1e8c363872b0486244c2d38661092e128c48584a9035e24442b883cb121a243c07a81af1222244c41f89071206245c17589190752028c6ff869d013607b42a14419807e0f367428b1a81eb010407a418f857634fc0c741d9946221d40ec80411ef907660d7891103e21984489879f0dda1c5c3b68821083224641f1890d092e241401f8b59035e24443308041122607642fe86170796245c3368693064a0ce447485b9059d076624b8905084e166c0ec83cc884f0e4460e4419835e24443cf81f10cc2244c30e8541072239c4762890c87c703345e18a250722148c1388918879b341c10043cb912a144434343b5816630ca135c42f04d506be02080f5035d0e06384873b05bd06be2c3804112260b3c0d786850bca27320d7c8cf03c2244c48b85df072e275c13a85fd1e7a06bc32640a3922621041c088cf122623a405183110d0a1a1c44a85e50a210ea62fe861d134a24421c0cacf0cfe1a840ab8304839f1ef450140419226010448285a70cc201044828497121a12bc43a8913019a128c48584430952243c05389071206073c3c8879b139e1e744e986c7144a268c07485230a4a246472288b304c60e442a0891084c7078447a89a505be098c78541cf88862e245ef8ac7122d027e52e8b3e8083244c020890d013e279c459409f949a28c443a8efd18d1010651883a312260ca4485891313ce22cc51888750082243c0538a4d013e153459e409f835600fc483890318d207843c8879b0f2e274c363871f138a269464080e9040635846444091819a1e7404f87d31cd211da020ca311226073c020890d0926399a020c0411216029c19940419226127c0e78cd1121a0104048437b8952169c6df4333946221d41bf8443019a2cfc6ca8791007e1e744598c1b18ba2442195c5b504850c8e26f83018bbe1a0440a87cb186d0bae26f866d0a46110c03087a1144a0d0419f81790f3e1b544de8b8901661b2a16cc17f14990ae63a1831e812322cc43a809110a2241477e8910854b34a447a42a38dea1a02145c66f0b9e1a0213dc30303e61a7a0e6c17b039909e63a88755139e274c38c88f505b6267c4d280c9018a0af42ff861284b727cc436424795163c92121c0b11be90906000896f004e223210bc48d0739084638f8b1c84130f441ec85f6840f123423241ed87a20f642fc41eb95122cfa0f3c2850e1d032e0ba84e101962d3a0efc02b1f59) (ReplayFast.packedGroup 6 0x28cc3f1837f082e1fdc20f884310961f1c3e789cf0ee60ec4694803a8b2b105c1e88071005e00ac7b7441781fe20d4432841708b221ac000884105e62de220bc0ff106a02d44308865001a215420b841d149a2da401b87e8883b219424f82f30cc9105e432800d0fc609ac25484ad0fd2070e0138841019a211c432802d0052210c425801f18ba297c08588391daa0dfc2eb81cb0386105c5bf426b801a1f8c43280290056092442082f3151a3aec5cc87e9108e168c0858d7f059a3b52124c00d0fc605b643280270bfd03fe05a8865001a092452680ff02da20b46f88865001a29340b6882d095e0f4c0398069005e00a401583c10b42189424183d104d50d0e34e87d882db2194039807100d200bc0148027149e0e2c25183bd07e2119207fc00d0492293405a8861051a211c07f803f02da01a40398071004e293c432800d093e12343fb81a510a905b6432806900e601c40068249149a03fc0138a4f108e00fc05a8861051a00bc015848310aa3bf4066885d034a216470f841d00ca057c0b683430c191076000800d0fb20c942ca869e834b0334000800d0fb2107c0bd80eb00ca1bc437783250ee21ef420e40ff801a092405a886500e201a4014802b105a032c6f882ef01fe077c78981a481972184065884684d7003452680011d861f62065c00d10ca12b43fb84a70fc62194177800d149a1ba416487df037a032a124c86504d6092441683dd095e126c4238865005600a454683d100e2150c42a800d0fee2dac3f180b510c21a841a48a4b066615163f588688667110c26f867312a90b7631282b789363b0a124c249108e219415b84a918750ade1e980b504d6092442382b710ca0f4403982e90cc616843128ec2856f2194017802b092e120a124c0d910ca09ac05a8861005e00341248dc719a21fdc3f18dab06650926160803f074603640f88865001a215406682b70fc612cc1bf84431b2a029c05882e90fbe141c0ca82c7143a04e412481d6856f2154160826b016a0f44432807300e201a4006849f0fee150c2a2865f056e0aec5398bbc856f033401f82b70a1a1bac4e782dc8a1b0f4c00680eb01d2057c0b780a70fbe143459842b7819a00fc43081f100e601a441c82b7038e0a146f6820502be1c545fe836e8a8b2d6c43243f586921a7a160cc3b10c909ae05a886107a221941608c3b10ca09ac42e85a1108e00341fa87e9007e197c2a28b791c0221543f180cd06fe110c2ccc7991b29151600683f50fd221ac03888431096007c3fb8545083e2efc42a80cd0a4601841a0868510d2174c72b87251dcd0fd6432886b00e200a4006802b151a1fdc2a2841f177e215429183dd094e1f8c1bf84431d3a133c26f859887bb2aa4432426b84d621aa199c68510d10a5e435886500e200bc014800d00562a343fb85451dc20a5c42a42c180e602d41e98627005e00b42cd810b10d62184135c1e117f21f5453e88650d0a21a475581d9837a23aa08bca4d000221aa05ac86500e601c403480b5022e293c13581d9108e21ac000884110ca2dac435800110820b0441a85cd021509ae43280b510d600041358840822f02d443580011082219408b83f484d70ba46314117816a219443580010b0e0764423811710820ba4160883503c20f44038802f00563a3442a8b791edd07661e985a704d5045e053886510d6000442082e9058220d400681170fd20b1c0de8418822f21ac0008841058220d40f08865001a00a40158a8d03be1fdc24d885507261f247ba40b587ba0f444328071005e210c425801f001a082c3fb837b106a150408581e10b6e0ccc423863b16d61f8c2dc8c3b0d0a1f7c08b849b10d213ac53a88551496110c74684710ebe384c05a81d90fa918ee006820b0fee16dc199884706f620d401788650a82042c3f48efd10aa37543f1800d196e10643ef81bd038e296c1548b2a86670dec41a802f10ca150408581e1001a169c1998e89085e0f0c3f487e30caa125c13a82a910aa20e436883970fbe39d443445b790ca003452685b7108e3a2421783c30fc612bc01387e88b6f16dc017886506f615040858835001a2934432863b0fc6009c177882c8c77219417785cd90ca00bc00687e919a23bf442a45b7801a2934017886506f615040858835041601cc03880690b9a169c42385b70fd23bf401388551baa293a2dbc00d03c221940388069005200ac4f087e3147a126c42a8e8d014e16da2e6c66310c90dee4f38864858321942d4802d00520bcc523420b90ca116442a820b10a2042c16084310786211c3098835001a29341bd851b0b9a00dc17b882c8787219401780290b4e0f0a309c8651dfa17fe6f8882c8b9b219410588510216116442a800d1c022e1c33587e3108e20d403b83931f010b06432802f005200340158a8d05821fa44238efd106a0fa6179866a8417116442a8865005a00a4006849f095a12a43f187e9108e009c42083e902163bf441a82f3055e16a410543e990ca00bc4df854086f7116442a843110ca0f4c006837b093e12b425487e30fd2211c01380cd108217342b5815f032a0fa43ef45cd801a219424f87e3095a1fa401388410952211c00385c50fbe21a429787910f3a306c1fac2e918c621721bdc45910aa10c44328029001a21442b2810b099e13fc1fa87e306f6110c423839306fe116c3c889d30122))) (q (q (ReplayFast.packedGroup 6 0xb04432800d09361f84221837f00061fdc01685b90fbe138422d87910f2e1e544e989c50ee21ef423885b714ce107c58687d9022e1eac05a837106d609d41a488fd06661fd434286870b92131c7198636816b003400187f7083e057c0788abb058e19f43fa401190ca00b4257838f0169001e00687c3000e1f840ef800d00d201cc0388a4f10ca00b41c780110f6a070c53385b718be10620e1c00d00061fdc1bf803f083e0ec43b68c5f19a9004643284970169001e006806900e601c45278027149a2194174800d000e1ed4034807300e2293c3e188650cc6219400680030fee110c06680270b4e0b7453381e11c5e0b2c05385b50f221e6c4e789d30d8e0b7c170899f057a0afc15d80c3002102d60018865005a01a401780290cd20ef42d38440800f11bc006806900e601c45278027149a03640018e3910c9000e432807300e201a400680030926127c25484ad0fc2293c3da87e9019a110c0ef80070f8600fc1bf8598800f21940068003095a1fa4034807300e2127c52784a909261f840e1837a80072194006800303e2001c526803704922da43f4400780060dec05a88648007219461d800d0f8621940178029000e1ed41e18a6700060b742cd8a6c878710cc1e14003801a219452687c300e601c403480030fea377c5278027147a1fa2001c28d001a00043ec88650ba62e740de8df10fd20b3c0018f150a49001e0068a4d0b0e0e8c0168069087e00043ec84590fc2184c08b87ab0a6a159400385c51db5161e0068a4d00021f6422c87e110ca184c2bb437b86f6218228ec5870a3911562c3845480b7161c02d41f38b0e07ca011c5870045042e4ce810a84f7161c13d440f8b0e103a306c5870ded0a1e143810a846f161c11b45ff96c6042a2f8c5871f4d1736589810a8b6f318c08545b19976042a2d7cae70215168e62e810a8b43188c085459f8b0e3b322cec5871c050e862c383a084e309c4085459b9c1e042a2cbce51021516566ff810a8a831504085457790a2042a2b9c7b3021515c65f3810a8a8b2a54085439b8736042a286c61f0215107630b810a882f15cc08543f78b0e16ba1eec59702150e7e2d1810a8687161c2d842dd8b42042a15bc59f021509ae2c3862483df161c0f7422f8c3a042a105c5871399081e2c38576822f15c408540cb8b0e18a2025c587073d00ee2ce810a805b0034016804b06f620d401d820b0582045a025c04b005a21940068861019612b424f84930fd21f8c42a803b038620d201dc00d005a219425687e9093e1f8c01388410926215422180cd0096211c01d83ff07f600fc1bf8d95014e02c43ef81950271077e00687e3004e21041748864819700341608a4d03be032c3f141df807605b61fb83fb08c9032e0b6802c816b0bcc05a8855083a09aa05acb7910c9012e016803b07e60fdc432802f005212a41de402d80760fcc1fb83d307a221940398071005e00a400687f7009600b442383bd077e125c2d685a70b4221542a1883510c2042c31280cd03c238bc1a1402d809600343fb803b07ee0fec432807300e201a405a8a4f040e21540658861034a1a1c01641a5801a293401b828d007e0692016c00d0fee032c4308869083e012c432806900e601c405a8a4f00760fec1fb820710aa03341ff85c9005e00b42fa80ff10ba077c41a803f0a1a1bb43788a7d0ee218f431982750bfa166c6058465048a3caa0efc86505e6394207fc41f10ca003477e8ee1072620d43ec82f30bfd032e432806900e601c405a8a4f00760fec1fb820710aa012c06c800d0fee0f4c017837b0bde20d42e6822f10ba150443580611b060c941818bbc816b012c00687f7007617244328027108202d4430837b0bd617bc41a81d710d220e40e384df1ba20ba476040b5807600343fb804b0a8a18ac0138841005a00a433d8dab0bea297c41a404b801a1fdc432882d009620d405a87e30196126c42a80ff108e110c0ef88610076172414b88690be21b6c41c429786fe137c70a41df807617242f585ef10d220e426f837f038e295422d40cb905a00343fb804b106a02d43f180ff108e0f7406540ff80760fcc1fb8865005e00a425783bc8197003452680010fb220b401d85c910ca0e8c2db886101960a3465087df05de3c4c0ef40b580760fdc1fd8865094e02ec233404b80760fcc1fb88650096211c1bd886107a60f44039802f005a02d414b80b510ca0dec17b83d307a201cc1ee859505b902d6006886506f60bdc1e983d100e6293430680010b460adc3ec403b87a60f444328073001a02d407f8835082e00ec52680010fb200dc41682f70c1a168c15bc625056d189e432807100d200a401584a7156e3eca15bc2b70cc9183643282f70cc500ee07f883510ca00ec42385ad07832764432403b882e0f44038803b0a86215407f883510ca0bcc00687f7016a0f4c03983c10b2a189434e45ff8ba61654085802d005202443e387ef1d5606f4727863c878321844328073005e00b443586271dc20f0214bc627052e0f0673d885c807703fc41a886505e6105c05a85950782211c01d882d09360f721e0c86500d200bc01485ad092e0f022cace5110c900ee05a886110ca03fc41a82f3001a28cc3f1837f005a00a401d8b7f0b02175c0de8a5914b500ee00688650b2a01cc1e980b50c4a0fd452582bb0216218407f883505e6) (ReplayFast.packedGroup 6 0xf164758349180e0da434f81b7047e2ee2128c4eb11ae14ba0d8c01b0362374c251848d081d06c66e980d91876243c24188c1036210040258cd1081d06c66e98c3b121e120c4608db511ba243c3fb80ef1e8a3f72085c2c7037a38aa077c98101de243c0008983130a042c4f38a69118223740e381b111060bbc59c89e10876198c2db897112ca24dc1c984431c263e0473084cf0a36170c34141b181de243c085862b0789042e4c080ef121e09444c18a1f0216237434387eb0d0a13e41d281b0890707c401b425192fe042c46e85d7130203bc4878001130a260c4b2802711060bbc59c8a3d12e212bc2218937090623042d1859f16fe146c12887c689072604077890f004e220c51e84af126e0bbc59c897112fe042c46e81c70f3207aa085c98101de243c4c182330d0e1fac3428e9309f22594013888305de0a8a077c98105d2120c26780ef1d7a2ce4460897109d216dc0858b6b12fe24dc4b2837f0886116c3cb89c51f5214860e38c4289d326044c182e901de2ce44b88ebd1182120c267866516d61154257896514d224dc22188dd038e384a077c98105d21994274852101de02fa292c15d06d51486406898089d3120c4c08463101903be4c180ef0d0d134e7048b4681df03bc4c144998b821a12247c18700d1120e343898288b308bc34e445380b60c0a1e2c02712ca260c34386850fd613e41e242b181220ac401644498736399a220c32504f50d4e15b822f01371a7c34e864d0136057405a826906a508ee0178304846b08ec11a8634887f108c613440d85e6165a200ce8912fd0f0e5a78de716410f061c98bc3103e2dfa1c0c37b019e061c07c4239870208e4615898e877b088c0a38bba84730b2411c83b7846617d21c0c5c10d0e142c27c8d2e8007000c290437b8006123a199c00308a50b0600183808373000c0dc42478006091a067c003019d0aae0018a828547000c24c429b8006173214bc0031de109e60018a808493000c5b7420d80062d7a0f1c0031699077e0018b44834b000c58740ff80062bda07cc00315a903c600182aa816b000c56740918006083203dc003153d01ce001829a80e3000c3bb406980062a72032c003162d00be0018a8a805b000c03d402b87f613f4697402985d23192011c5270e06154a00fc103155d00461728370801f146c34c400d8006003a003c4df06fe174c14b86570545000e0068865000e07c401187e9006e29341798665000e2194006802300061fdc1bd801f0b5a1ed420f801100e601c4034802f0052181477087e119a2293c015840a8053007c432800d000e07c401187e9006e293400187f70b5a1ed41bd841f00221f6401480f10fc2033441d839301fe03cc22481e503c602443fa832506921bac3b58a1f11fa39e43ef803502de37d408280a9101100a6006800706f600a4015c5c90ba61a143fa4029801a1f64014800710ca007c2d6800300d201cc0388a4f0fee1ed4206837a805300340038865003e16b43da806900e601c4527837f0006008c25981f10fd200dc52687f706f6107c008802d0bfa3b3c1fa87ab11fa0aec34f832500522dfc65a87c70b12376a014c00d000e0dec2e985d70fea3c0452d4023801a000c3fb800706f6219400f85ad0f6a107c008807300e201a4011849b094e1f845278ee107260dfc22185290fb1008e0038e9710c9007e1e080068023001c432839f0781001e432800d000e00443da859b001a1f0c0f0801f00022934003886500221ed425180f10fc2000c3fb802900560ba452286690fd2169c0668e2f14cd007e0038865001a00443da801f08f6293200fc00d00221ed400388650fb2166c078800300e2007c01187b0803f003400887b5000e21947448a6700061fdc3e1828d016a166c0f080f10fc203e43f480cd1086007c5e48065007209e207ec2bb064e274207cc8650006001c5b582ef0c4d0046006801114ce001c07887e110ca1f0c07c8001149a03f43f48efd05d216da07ec00d0002293443280290056129c17a80bb01f903e6006801114ce001c07887e10f86219401787d90a823bf420887e88023001c00687c3074603c43f0886500061fdc016841f01f21fd40088a4d034a1f645b587e9007e3bf4066838d022e174c3d581df064a0d2447e82bb0ce62dcc399873913c61bcc174868101d2198c26780a7076d077e608869f08da17f4053863309d203a20d2c00d00061fdc07c87f50022293420f80070f8603c43f088651086212c00f866d0a462dac2e987e9102236a4066806109a6138c30086090e4a0d0451340f9801a03e4526800701e21f843e1886516d61fa477e81170a5a1a1a07cc00d00061fdc20f80070f86000414680b50fb239342fe8dfb08021fe43d887c1179903c6432802f0056123424140118022001a05ac00d00061fdc43280290056057c0ba817b0fbe1fa425380f880230d6400680030fee2194017831b0fbe1ba43f48cd1034a1f82003c00d000e1fa443282ef001a001c3f4806900e601c4527886500221ed405a80f116721f82078c00d00061fdc3e1844301e20e4c1bf84711f02070e3ea87db00ee26f43b98f0281e3003452680010fb21f0c00187f710ca00b401788431096007c08b85410f56299c25e828d15921f7c0ba8ca109c2172c5a78b430f7502d600680070fd21f0c006806900e601c452780110f6a)) (q (ReplayFast.packedGroup 6 0x32fa04bc3bb0bde179c65f407180b604bc52681d3016e21d4038812502be051c47480a7122608a41e589170ce6137c4b08007122a1a042218905103232e44864071825622cc526814711d2074c0c28193005a087c126807301e201c420b869f12260cdc48c405b949a074c05b835b121a016c0968123012e14cc2664097824604ac09684cd02a2069c04b8d4e80b7010c1ad812f116629340a388e903a606ac48180b710ea20fc053845100b6028448b867309be2454020822592c2111c3408e77102a1ccc37687cb1a7e2ca464086d50dae1aaa050c147044a028202dca4d028e02dc27b80a100b6049631581ae80b7243429984f707b20f4452681d3082e016c26685f30249028633d80a086b729340a388e906b6245c3398443116602dc43a82bb019a021420b42298256095c1148254825f29340e985c9025e29442e981ae877729340e983af882e016c2ba8b6107b508a6662809704510e7e1308a4d02fe24521adca4d03a608943434261816e067c01387e903a6098444582250d0e222a130c027016e1fa40a38484825f04bc0dd82548453087c016419f90e2009c46740438086255a0b8c435033a006a093c39b09220eea021c171125e08a409389430086256c2028403033e22e413084df1aae1ee43de879d0ede0d6c1d78b39007e21ea130c171125e08a4332849304c2251a0b8c39f0b4e05c416e439f8452198a130c1270b72250a114c12712860ba417785cc833f049c4a182ed0b0e165a093c127128e255c0cf887b0a02198c0cf887b045224bc4ab804312b610242028403073e22e401f8529075e00ec3b789530fe615320cfc22912ae02ec2538a34824f255c2468229125e067c202840304c202ec093846b099e0de466e8d5684c3255c43d826103aa22e2130c229125e00fc114892f12ae067c203826102f6241c1748a328453255c114841110f508a6114894709a214060cf8957080e1014174890702f6033435f8d0089a3255c251807b12ae2a3c0b8c17112a508a606c822912ae05c46ea89528453170c4ab419f8086256c204840312ae127c2c5819f12a6174c31987ef0fe6274c3b78665147a0bb443d88b9134a166c497803f0b89067e2bb819f1172169c208892f10f60ca477e8946833f0bb4335411588661274299839b022e362a089c4f30ad200342348113099a02ec05e814d022a067c0168229180d0cbe27983da82e3010c4ad8409080a100c2cc41138ad202642b24043808613444a94043853605c4089862b0086257c29b859e808715644838171080e10242018043128614041978ae91b4d15660b8811312ae149617484e989261992268c171081f38dc2e543278c7e3b3a0b8c1710535044e14d811302e3103c3dc840708062b1c2a8411392ae251c0898171064d11e62568664864f0a6c19384a9093e1622193cc3b120d05c614d8407081210144ab800112be1a841928327147a21ec066803703c213440b88478864f12b424f84e88227044c4af89570002241c174868709ea156c292854682270a6c4a38407081210144ab8559187628f4483887b019a00dc01381e1128605c4089847911de0c9c26845598ab21a1a2dcc407080a100c2dc45cd920e009c43d45cb8d0e16d63f584f507b515b6280868688ab00b4034850d0ca5058e1778454820b058c082413f8ba604fa1cfc5b5073d01961a480648a9314045fb41a18a9206820d3c549034d145e2a485168a2b152428a45138a92144a25cc549097112ce2a484b2887b152421e41a38a92068a2a1c5490a85006e2b6801a8acf159c00d456b8ad6006a2b4c569003515962b2801a8adf15bc00d41998332006a0cec19d003506160c2801a8313062400d418b8316006a299c533003513de27b801a89eb13d400d44f389e6006a2afc55f0035066e0cd801a8913122400d4495892a006a248c491003512ae255801a8ac3158400d455d8aba006a2b1c563003510e621c801a886b10d400d44338866006a2adc55b003514e629c801a8a7714ec00d45358a6a006a29bc537003510c6218801a89ff13fc00d45078a0e006a282c505003510b6216801a8a07140c00d41938326006a284c509003515662ac801a8943128400d45018a02006a256c4ad0035124e249801a893f127c00d4195832a006a24ec49d003513a6274887a8b8b101420183ae8b870e6c66844a98952006a2dcc4431d2116d62048405080616a44a985998ba638ea23bc0cd08ed162e33089568b13250c497858788121014201837f1cbd14b60aa86848a531014201803f075e103c3b544e9804e250a207c9d3081d105647188e111b23a24469440f880a10242c542178b36085c3304301882a138c2ab42d191ce1a143f586870bd2359200dc01b13010a665448d7a83630a844ee419785ee272a032cead00ca0b42077c20d06d2065c048407b85ba199a032c1a500f5006e00d888305de03bc3fb86e91546228c18e88dc803706c44b28027121e0ba47d481b112ca009c487801b1ba603bc032866d05d20a6427588a301de0c4c61c88fd066625fa14cc30101dd019607781b112ca009c48789850802006c6e982e910ae248c4a583c5021a019419282bb06be2c7c22184470e6625c44de8a7d1ac6001449b837f16fe1774045406581de0da41b581e104ea0e5c46e829900ca1a821e2c2e907891006174867311fa) (q (ReplayFast.packedGroup 6 0x14b22e1c5090d0d16e624e84330add0f461e884310ad605742a345a188aa15aa2a9c19b05e23cba2a8c4330c95096e12d887e897312e4234429d853a0a5a239c5510aa50b4e32d82d308e5077634286870fd617940ee459f89de00322c4ca7b00191546043855080ff039c03f80e88b0f0cfc34945738b420a5a2b2c7fb1386359c5e4455b838e36645a485a48a931ac40e082bd03b61b82294c28b1a3e15ec6b08385090911f614b810087ff00bc1b6432d86060c241a38b18840f26641d1832d0d0a172410388e705d2198c2d382dd132608460e38c37050a08443e8432d91963064708420793323c0417486631546081c16e41e7839231e2061c0c905c20cb448c82e90596029c06181e70d2d030e38e86f3018503d601c80f4845b127c234406387fe018c343899908fa25bc5d088ad1d6e27ca031c919045a11f44b7806311ce134618c8999143e1342116c47d12de02f4456800d061a24047b28d7509f208b45dd44d798be15f225acbff034111f67e5888d004e24641ffc2e51de50fae29b849308f90f9e3028cd30c66146c2098564875305ec0f08325016a27445e4807d057a1d443aa89cf13a61c641708d0f07fd0e0622c85950a850df6348851b0ac90d4e0c5853900350346068896a851301f40bb41a58ad20fc400d40d1851204fc46c808d1216279c45e81c7050203441778b390b6e18bc4b1893303c207f45d18b7081a30a24046890b027e23644f388bd10fe0344499803f0eb61c5c53e8d9912da069434240d18512023448589e7117a21fc1a9813f11b20a040e3891f191a169c4b1866109522c74066817b0e2a37ac4e7879d13a60344131435385120234485800112de04fc46c837d06a60c644b683170ab61a1c27e889e86fb0a242bb808d121600044b789e7007609c41d48458851325ac144890b027e0df403788ea86fb0a241c0890a852316b42548668810725ac148813f11b2020c75f4291827e23644b4896b052225bc144890b05d2198c1be89330cca0b240de85d7117a0a141f3841f095a38f443f43e7850a12d418e87fb113e1c7c3748c7f10fd0df62d682dd187222f2148c289121625ac14883c511e50a4609f831311b10a2609f88d905120c2c4794289800225bc4b58969027e236414485d709ae22f41be887f1f0a227c18c896d0d0e14a41f584fd02f60c941a883e706c20a4461a869d126615cc2a1437d92d604fc46c86e906f9135e24189ad10fd09b6172836906d609b413c438185ca3d721bdc2e506d20dac0c5827886bb0b9c0c680b704920dac26b809084ff1a1c34287eb0bee0f6428a425d8316067407c809106d104fe12e896d17da227c4b5813f11e631ac174830d121509761ae890b12d60ba4635424584d61a7211fc39b17a904fe2c4890b0ab204fa0a6c4910ac904fe12e89690b12242c0a6813f10fd05361738380827f1624485814d064a0d1c07c896b048a09fc4b785891216375c17488eb059622f42a481bd014e018409f89630de6001459b8932829b1624485896b05d223ac1bd8369047e03e40a68306848b1624485896d0b0e1a1434384c906120914475896a8b1309fc000896e8a9b13d4343427f92d63674167827f113e0f14485854d12d229a47b1454d92d63674167827f113e0f14485831b12d6375c45e83c512160a346ce82c905de21fc2c486a1064a1a742fe896d0b0e153434385c909ea37f45e445898b122004184459980e619422c5c18b033a00b22c4cf710495161e4b686850fd617a469a455b8bd629e22acc08d12d506962e485ed186e23620c3c1e1007e16941aa8c29038a09dc14180f08133124c330409780d2061c1b5408d813223cc5ad85a7126616a445e82e90b6e18ac0468369064a02e443f8c5f03c20aec2d28a3905b5023604c88f316b616a445e82e90b6e02344b78275055223640e3809681332d6c2d389330b5222f417485b711d60ccc16082cb037a029c04c8069030e02fa04cc15f019e21fc59a8b4b0b4902365ad82e9011a2364032820d11e60c4444f81a5053e0922046c5a7126616a445e803b055203bc1b8836910fe0d24048834b1dfa0264046896317ca279419385ef0bce34d22a6c68512d915261bd8369033a00ba294c5490d0d0e3e05d82e701f5049e21982b709220e6c22a81270ade2f4c1c74455833a062c22a41158736390415b81148a030a1420f8c7f0e321fcc42644d1862e22b2266c19d05660db21c4c3890ec2051a175c4ad147901fe03f81808087010c17542638086098a0c7c043031d129e02186a88117010c0454485808626e20bbc04302ed0056021801488d7010c785440980863b5a203c0431d51101602186ac8807010c61840c78086031a1ffc0431bed0fce0218d3c866b010c19a4181808606021ddc0431a950ebe0218d22873f010c513435b808633a2130c0430d6908a60218782844b010c3c0421b80861aea0d3c0430da9019e021806682b3010c61e414780861dea097c0430d6d04b60218c7a8257010c62341258086086a091c04317e903c60218b80814310c42b7409785760ce4383407180ea20c202dc0b7033e09841cf8043116629340a388e903a606ac48180b710ea20fc0538451025e016c03880a1122e19cc04b891301e2137c11240f1949a074c038805b01e20ebc0a3857507b60ffc1f9813502b215aa078c5070aea) (ReplayFast.packedGroup 6 0xf9a20ac89f081b127c33244018ba2178411443eb8aae12fc2aa41df8c32077c6b7409b8b2a08bc326806901350f3650f80d087530e8c25c43a5985a31fa1aec4230c790a76665848483731a7434f834d0a85000e0dc829d000503260b38341019109ee255819b020104b62728a90817736e4096404785ce02ec023847c82af055c2a140c98192050c293814a84e3281c2a241e385161a042ee822483bf1a7c0ae854281b7111c06d808a833f0af42a7417b8a36159a072c19506e1031e034836c81030dac1b4818b00d101ee251807a80e301c406c80c7033e020447088e305d20394457817b11b610ec0ef417b818e020447088e300e203640cf82e90b6e03944578c8d11a601c401f80d9033e238c1748c5f07990396471808113ce2382063c08111c2238c06389e7115d031e46c8071018e236c471808111c207c407288cf0002239c20a8efd042d039604088e111c60ba40728a8f11a50396063808111c2238c17485b708e201c2063c8e30102238403880d91ba90206471817b119e0ba404080c711a600144714081818e234c471808108be2362040c8db01ca22bc06388d302f6233c47181df05ba110c04088e507d601c447188d1106e033402188e708020f1404282bb1199077e33188e281cb031c469817b119e238c2d686690946125c46c88db01ca224404088e507d601c4468883703c638b4048804311cd039604088e507d60cac03840c782f6233c315808111ca0fac47183a3018e22bc179800711b228cc2068fa311ce077c1b482490692185a063c27b07463ee41ae827b02f6233c47182e900e200fc1f5808111ca234446c827114661f143dd87bf11b61b1c53e87710ba6347c1c18bc104ea09f414780c7157203921aec8e302f63894467427b82f6233c47182e900e200fc1f5841f010223941d8876d0ede26f43de82710f323cea138c8e302f6233c174808111ca0fac46c827b09ca09c213dc17b119e238c17488d907d601c45a7816f04e32d9c44841cd8ba62f020bdc3eb00e2000424188e7115e0a34138803f02f60a340e6417b80e2120c45783eb02f61592138c071090622bc14688e3004e236400088e707d60204472862b11a2234c2cd830f11fa0ea413d42178076085c13840818102233c03880d9033e236450f86870fd61a1427c8f110bca0e945ae41559dbe1e5c4e281d9190d0206471815508f6238c038835d02aa1a1c26782e9000a236c44883eb010223620aac35d11c60ba41f588d302aa18ac61d86850d0e1fac2fb83d90a2a118c165415586ba22441f580710d0a1a1c2e4815509f2236474c8ede86bb238c1748541115e0d744698585014e02f471488d88b0b2034471454189de296a1aec07111c60ba400288db019a0fac33185a705ba23840f08e2f06ba239a1f5c8e30b0a127c46c849311b615042e483eb0c3a184c457807103ea234c01f8fb905d2165a2a0c5410d0a239230ec54111ca1a142e488e30b0a127c46c84a911a6124c46d8071019a0f022a0c5410b0b161433288e28a83238c24988db093e236425488d30a8201c42e9861d115e03341e085a28c3b15042e988e30952234c24f88d91f72124c46d858507d601c401f8597888603346ca80a7016222440ca837104ea042a2c2c8e305d20faa2a0c54111c60fac6c482e911c5150647088e307d6150445782f30b520a4446985850b46238c334849f11b2306c038458591c616a41f582f30cd2127c46c80710f3e26f429788910ae70654799454191c2238c1f582e90b6e10ec47180710cd23bf425488d2887701c4471803b0b4e3bf446943eb80e2036447188cf033e000424188d911ce22bc24f86610876238420a803b0b4e012c1f584719dfa236a21dc43b11ca174c4678071090622bc69288e301b2067c46c849f063622444f98503017a06f42338b9d06f2166c2c28e0911a510ee03880d9033e15b446c407190e2238c177807086bb1a1c3f5868509fa3c442df869f0d3a070e0ae819880e301c42a0861d11b2187c47188710b2e22bc33284af11a6070c470841f1a4a1a142e48e3e838721c44718b3911b61994257861d11b2165c45785b70c4611c2038c8e310e2165c45782f500e2070c2db40718c3a21c4471854105ea01c447386631556187c2cb83f70ae609fc1b5834906b901c630f88e30a82187443885970002233c46c8ac71676236c17a88af00e209fc2db843b08e101c617a868d031a0dac1b882690d0e1a1427e81550c5601c406a83568c472b1c2a0461f90e20bac47143e783c2174c33681a91412274c3eb84cf0fde208c1f3454191c621c417588e310e21504472861d11b2001c46984af147a238a2a0c8e310e2187c257849b11b6239430e88d9095a137c72188e10b2e22bc2a084718886234c7dc8e9508e11506438859711c615044738001119e0bd42db461f91c628f4438461d90e2104447145978b2e238a30bc8cd062a22422cbc2f70b2e29c44698b6911b23ee417b89cb1672199447088db095a001c1c98443083e239463b8aa11969184e4718597081a0bdc467848310e107d625485fe83872ce421d88db11a60e4c33289e1095a23641bf8b2703ea110c0e14609918e0b947a645f5862623f228ec6530caa16fc28e45f18a36006a2e6cb41038e336a2e5c69b0d9117162f888ac8333131c2a1418983320624016452d9d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x12c21f1c2e912160bb445983e312310a66174843f121624640d6891705da22cc26783e30082124c254890d053224121f1c041087617fc1f18904887f0ba421f856d122d10fe174891900820bb4459849f07ce0a6a14bc37f087d08b61878e7c8217034c006402b8a0602f4116402188a2263c4c88107118a00844c98297110e009c4898c2b0d0a1a1c2e4810b04fe09240158275038e2e7408b410b820e2314228898f004e30ac48986630a5a229c1618cb702150a5e4c7899105de1ba4632845104fd0086533898f004230ac5174071852e01c22cbcfb100e107660ec807087fb0ff403842338b2e01c2104c233041109fe119827e8bdf180c038425d84ba01c22ccc59900e104fe09f8070877b0ef403841b1836201c206ac23301a917b6780807085470a8c03841ed846607b20dfc1bf00e117a662580708bcf3d1403845b595e201c22d6c9ed00e103fe07f807081f303e4038459d981e01c22c7c233177101ce03980708a832a9c038405980b201c210fc21f00e1089e11380708a2f17a40384505846617e227cc2330bed088e111807085430a8403841d78466075a02fc23300bd0ad611982b4854f2794038425584aa01c2129c25300e1093e127807084af095c03842638bce01c20e9c5ef00e1034e0e9807080df0a9c0384029931e034c131898f05d20b240148107046601ba069c991131e034c27c807106260f1447e44f9931e0ba4637410b85ba24ea069c9911226263c4b4802701a503964c7896901ca042c489802705d6221a085c107118a30ec1748525095a12a44ba88871276110c066803f06fe365405380b1114e065412480ff04ea01c42ef810a81cb263c13182e909f2221c16580bf05d20b240de8107118a039401485df04ea2e740fa8e3d127513e6175898e89eb137c4de8a7d180a3cea25ac403193d071601c8d32830f078401f85a5030e0d5461481c511ea0a0c13b86b111ee04ba23dcf3708f512662b282e0889702ac5d7416982d201c2144c325051200ba1eac27304d50b0e343859d08f9041e1ea898e814b0b0c08380a9089602943d389a289170c5447e4221844201c2126c24d00e10f2e33a877c852f1a1434384f507950a565f5807081c30a5c1b7406780ce0a5202bcead0b150136070868709f2222402b887905d219943318499110e1a1c16b887f091601347f38f011e9621ba245c2e90cca198c24c82d7091611f202bc2e90cca198c24c888700ae0b72245c6850916082224cc2e90d0a1a1c16b8a6917ba191c2d3863f08fa0da41b884b3029e035476784b480af126402b886e893318ac17486630d0a172434382d703e20fdc00288eb037a15f43e389d30352269444685fd0b3a06e2245c2e918ad11f634387eb0a29055e182830303e62c040ab86a4887b0a146bc407580da01d40d0441d98720a6a16bc687093216d204cc099035b01c434286870bd216d204cc0990ada21fa04cc40f110e026443c84a903ea19842d68db510dd02661d1840f110e107443a8001111a0dfc2eb80991102110c16b85a310de14843e786c3158e116a04cc41d10ea0004446840f092614dc04c86650d3a0bb40d6441d8d0e30ec24f887f095221e41bf84931102110c26789c108b50b5e5bf85410f8d07a653e86850b9217b461b807080330064038418994d201c20a5caa300e1052627f81e8828710cc0c4413d903a273c29383410292050c09e814a8557122c22442a5811a25a213ec2ab00e1098e4c98001008107660b48a628247107478740e389ea141478740c383c20a6a041c1e103ce03d42e98d1f01e209f43038634804b009c06840158ba607844e9858f06ea267c5fc8025139e020c4bd80c3019a098c16f88f50576048c5ce8203037a07240ec871d059e36cc48c86f3014e0054071408393a626942fe89cf054a174c0f089d30b1e0dd44cf89cf019a020c1928b1f05760af447e8349016a243403e828d01e207245ce4083939e020c58f82bb08a623f2041c0cd0ba607844e9858f06ea267c01289cf0bf607c4315843d173a07240e086b905ae1da438b8719072a29f43f983a317820fdc3308b7f093e020a21ec275051a23c4486432991920ca44c882850a02175c49f859b0c0a11f2194c8c90002245c28b80d90002245c1d1832912f20ba421e4517927e128c464859b18722644174894c8a03071c280443d838e3bf42db85011321013e049804e83df17f40dac6531e7a025621e895d00da02540da81ee84b70a04000888d03e2114410b8dd503c222041c98de10e2a07f418b81bd04b50ff600682231006145c1fd83fd04a900de01b886e8bc30c3c186862c8ba328c443a459785d20a8a0c4c189003511ce79c8473034d161626f85428acf137c340456586820ebc2028ba488f71014170847b05bd0f8e1bf866d0ba60f8a2a1c37f137a29f46b185428aab00fc1bf8d8707621db42a7c9bd14fa358c06d454381b6116a2a0c3930f3a274c6cf8076823b03a408e80ea8a5329f45f1450b882615aa154c2a900e112fe2858ba887c70f8c340443f807e307421f83b085af0b5c07a81e701e112e6411881506722ecc340851b099e15a214cc44306fe0a6422d447d945a2692134c6210ca609a434f42d38a4603340f082df11ea0b4c3d386c70e3e3cdc0f3847b9b660eba238c4df137a29f44f18c4d099614a221dc1e10e0a) (ReplayFast.packedGroup 6 0x2b0424b8055012601ac321869d03321a1a049c5a700aa01245608e890b620e84295405580aa0022048c88b004e25b202ace89158212bc00e8497006a18ac02089e701a2009c445886f0bbe0a040e38b9d0b6207b41c040498b4e024c2b886550b9218ac00e80410092385c004404980d601b47068049006d00d601a805480cb21e4013893280af272c437405580aa0024315801d0632010202ac2d705d6279c315801d00822324445802701a2085c24f804b1cce018a01ac4a915810076174803501d6007402a805713d5015602a805785d218ba02ac035045e17f400e82e9015a24d40f089a50fba015439d8879019a27dc1704055806a00742e5809e806b3ab401a82e9021500d634f834d00d20fd447e869d003a0ba431780ad03321a1c070893e803b024475682b1056600d434e8ecf0a6a03bc00e403585d2198c31f80fe803b0074174809100ca23f42db8c3b074612cc70d80f4803b0ba42db80911d5a0ac4159824900fa12f4004806511fa279c1338265106621bc447839300ae084c15d80cd01e60294192810505c6079440581a7015e0e0c0e5803500aa100400e859280af0ba402b409185d2198c75680910c7e041c0dc810b8b160832083c2e90cc6024432380ac812303fc34f834d012201a43288439015a06e207fc2e90cc6191407780ad0d0a03fa02bc057041903fe004806511fa0ba42db89e7074603d418988c881eb0024189806281df0ba407740eb8c8a198a03bcc870f9e1dcc3e3879d06fe0e4c782844300ee12b41d5854b1c2502b659d82e9015902fe24b894c815b375404685250cc6019447e80e1049202fc79480ac81c30c4c00440bf8d0a0c9c23e40ad987e002204fcead05ea038204cc3d903bd016e16e8662802f14741b74015820e2312005c447015a1172004c23300120344005807100b628c405f400b80120344013800b002a221c0c4800901a2009c038805b002a005c436400b8016005617782a28017026400a862b00120344013807100b60904436888b0d0a05d43f586870b92145c1ed84c718221a743d885fd04e609ac2d1886f051a002a04cc00901a201c402d831b0012034401383c710d9020e0e78bde801737f41b04009801600540048099017a118c61d8c15010622541fe848b122d026611985410131020e00586850a2e2f5a004c07101061a1c208800b002a029c05e809f1876003402085d1122e22540bf816f09ca22cc6d189050ba603ac6fa890d00121122075c4e50dd61bb44e789e3062a1a0447e8659082e2f442da409f817a029c00580150946027c02085d1122e293444a8905083e05fc0b7812d1166368459a409f817a020c17483c511d6304c47e831519ad020e04185ed11da1a1c041c10b010502660058a4c8107002c00a8083047a27cc6d782cf07fa23ac4598895014e293448c80410ba2245c0b784e5013e037c486866108ca399c1c883b30131037e0b78a031b4237d204fc04112321234251890d120a3b8420b408391fa020c006409987862412041c00b0bce23ac11689168017002c0008083133200342f38f8a8107002c00082d08017002c038c5410019002e208829b08a2005405e800d01a615d42cb800b00120ff42f088fc80170034151859708220bb401b81bb0aea02f414d801500163a24015831b00c5002e005815706120d3c125824480c703ac445402b91320096306886c80131234668804b0012059200ac09f01fe0bbc00a856d013200940384015802a037c04180d1005622ac0318f8c81d725e477e893e80c7018c04180d1093e03ac07a40df80c6020c068849f01d6037c47e80f5877a0032075c5350225037e18780158106034404f89170536027c07f82ed11661744020806301d61f1c4e9801501be2432075c09f0082174c24f857b06f2293423284f3029100562378014810703fc176809f0296009c0208917116603ac041890d01ea14bc44a805b059e06f475580150f8d03d600a8790810703fc176809f004e22cc07589030082018c0f0862b01be1f743ea89d30e761c7c3f785fb14fa03d40f38083031e0b8422088fc81bf14dc06f40eb813e009c02080ff05da22cc41f890300c607d448280eb121a14dc2498181112a13ac05885550a86104c37681f70035060604f843a82830dfc30a40eb86fe00fc0138443019a14a46ca879f0dda1c5c3b680b1015602cc51280eb076205042118181080a11fa0a5c14b01fe0bbc44580ff05de027c43a82cf00b61b3a0a5c0ff05de321207fc09f081a19940a580d1095a1fa40138a4c813f018c174825d01fd018e14c8665093e12a414c809f02961494165825100c61f82128c299095231c20d6c4a91299027e14c843f123206b448b809f120a10343328493121a018c165409f80820a4425481f507ce22ca031c0d100c60a6421f8443013e01040d6805b122e225433684eb12a9043e2e98250813f029c47581bd01a20dfc04f4063853210fc03189191196250420686650a4a25bc256897b111a0b2c053803f08860334087443f881a1994256824087c7223401d8dd51dfa25ea14cc29900020bbc120802b115a0c6c2b6899885330ba40d6891705da22cc2e88041087e242c14c83e3092612a44868905019a00fc294837f0f3e1bb43b68a2501d60ec428d815f0a150f8e17481ad122e10fc1f1890b05d213ac44a843b80b6)) (q (ReplayFast.packedGroup 6 0x3862578a3c81b7170c00240cf976e03ea05fc605081502e650f8004814b140c002409f850a176c5e0409b94fa26f426f84f508b6072406d409587d60fca046c1950009021e27983bc80ef09f4002404d932e01dc026888c80ef03644cb800900ee2464268824080ef265c1748a2f0fb10136175804d0dd20012026c11b0012005c0268999082209fa002c005115101d604a8080808f01b40234065863e01563a48224809308d47554005802e3edc4478055009201944568001112a01d403b889f0cc60fdc0028aab017221b203dc03f0896061a03bc01700ca01d402480551466117c2e2407580aa01247db80170cc601d43324065809201547db80170cc61994032807589520fda032c065115601543328049002e01d444c84af094621b444f80270586225203ac01700aa198c7db804907460fda024c0550092227c33182dd11323edc4478017114e002414281c70bae1b6c1758e3d10d9012602a806511563edc4478017114e01ec44c840d13c201244364065802e229c7db888f0012019461c88ad06320c4c44a83c5112501967db888f0012005c453828500aa198c16e889900ca21b401f88131f6e223c00b88a700120a1402a87170e3229f43f98521039a1052032c0550cca005c45382eb000e3dfa02ac2ef1f6e223c00b88a700ca21b402a889f0b36226400482e9050a071c44a8c7f0e2e1c643f98acb0ada364c455405590da009c02a406580123edc44780171b6a229a02ac2e91129012628085ee80770ae41d7403394fa26f46b1844b011500ae2b7856b0a6612da012c0870855007617c82a2802f007431580170082000402a862b002e010400e8001006600040328998802f0ba431580770082027c0468b67002e026c05284e50c5601dc020809f011a28cc03a85b700760e8c02488a11c6217f40158025111e16a40da402b802e026c05284e50c5601dc020809f011a28cc2db807507460124157802b111d029600b80090bbe00ec3368681102a1f2c26b409f802e00ec04d866d00ea137c00485df0f99026e00b862b00ee01040708081021a0256017819d058100ee3318017003a012444680750b5200ec465855b001101d631780170c5601dc020804d11320ccc02bc0e111f9013618e8008802f18ac03b8041003a005c0d6804d127e13a402b88990cca005c024811b093e2b9202bc1950a123abc040868907a20f6a026c665002e18ac03b80410092127c24982a5009a015c16b8063911625e446480b1167e1e443ce8c1b0b45015e00b82d7002e124c0d6804900c5013600b8493035a0124026805700c7018c2db4057802e0b5a026c62b00ee010400b804d1396170c447404d915615cc4644017809a027c02b862b00ee010404681dd0c5601dc02085b7009200742d483e9055e128c50f84bf012a005c03a823680af18ac03b8041013e02342db8a3300ae013404d88c912f216a41578ae30a4624fc0f78e6e813f013404f89cb1191027e4e5862b00ee0104026805701361a1c267820f02aa02c445b80bf117e148c2264057809a012402b404d8c5601dc0208049013e0134445409f8136029404f8a33017e033c31580770082226419988fd0b6e2114152800901d7071c33c81e106620ce415d87330e6e0d7c6b1872b15ba0dda067c049015b046c572409f8c5601dc0208049001216dc056811b0cc6169c04f8098815b18ac03b80410b6e0024052809b015a023405c833311fa19e4198833905761ccc2c18eef0dfe29f41ba8395088a30dc2008764817320bc44b88a105a6148c62940ad801207c404d845106520f345478898814b01241d185b7014a02e403180ad143e00aa056c009038e18ac03b8041015a16da05cc009038e18ac03b80410b6e28cc056c419011902963158077008202945198155011902963158077008216dc1d1804900c6055419d808c813f07c416480630d0e075c0db832c813718ac03b8041003a26644e58663040e00744a08033115a232c024888d02aa0f8c2ac407780ca00740008999006601564568317001101260cb81ff003a18ac175805505ea01dc04d88fd01c224fc02488c913320ce405c8ab10b6d026e02a82f5006b00d406782b3005d01de02a8b6b00aa0bac17a85b70c560a9459d801d013622fc46588b70a460f2416680768137002431582a505ea2cec0e3809b126a110c3438685099e17242be87cf0d8627a204dc00905ea071c64387cf0d861a1c26787991679026618888fc80ab007431580410002232c00e862b008200044a08055082225ba02ac62b00820dfc00482ef04b216da01ac36b091e033a00ec01d05de00d451e849b0b6e026410582c8809325e424d874e803b18ac00e804100aa012403280908127098c1ed404993ce024c437862b003a0104049804910f2096c00440939baa0154024862b003a01042418217006e018c032c3190011015619d8055003a18ac020804900ca06244f380d1006e0dfc12c4055809200d401d85770136116425985e50bd636b2024c049003a18ac020830b00110126024842f086e043405a8c0d0d3e1a841ed86210a7e00b2024c0090092169c134802d0cc212bc331801d00aa195417682b480ab1654315801d0082172470b82ed006d01262d38e89006a007456084af092e02640248055012617ac1ed809f0ae20e841df813b013a3abc0d1409f806a) (ReplayFast.packedGroup 6 0x2dea063c111011a031a0ebc08d099a0db414f823a825302f411680a508da1274094402d829a075c07c802d03220db211dc23b022200b2134c1910059099e046836a84130ab40a141318d0e1a143f582090261098e20f83a4815b15b41748479015901ce0168073020d075e0eb826284cb133c09c426382220c1212ec05d04a5096e02583b683470f7c0d141d1817a07440064259862e0072116c0bd0459091e66b82ce845702f4052846d0253176409c4101982e0ef2074c1e503be01a204ec37f1c29012e1fd801700961642049c1bf1e49012e00b804b01ea024c040404b898e012c0264093881e005c4ca83fb0096091c049809d0202231c0f080e9032e14641cb808d1a5503a62648207060a122a04ec09d00ea005c20780e9055209940ad40e980ea096a04ec32506ca02740df809d00960fec207812904c608ac1ed409d85ce024c00b804b020210cc12385c9081e18ac04e88c7015e09a44948175032e07844eb8c351b32183c14187c70fa2273c38f82db05c2079c15e80f0812713cc1fd80e90125020612c82e70aa6020212cc40f04b2034427980a5002e265418e819684b3091c2e484cf081e005c3158995125205d449e8b7f06fe38543e387cf0cb6273c36183b508c202c410381970ab6092c463828904d9091e08b83fb002e3c3c123820684a3005c31589951252218c0ba88c7127a150c1bf803f1f69091e207825904cd06ee00b862b04a103a620785c10a09012e1fd85bf065e16fc1fd80171e1e0344135824704ba0b9c17286410c7e133c00b862b098e081c494886302ea231c058804b0372115404e80af127a00fc2a1837f0dda1db41d68d6901d1012e10380d1048e097417382e5002e231c26484c704d6190432185bf0096032c139826f060e122a025c62b02ea02c400b81bb0b16006c02580af12ee03342978791139e2fa447a404b83c224f402584b7007e07d424381bf018223f415d8e2284d7103c134c017132909762078017132a09742df83fb002e3c3c009831d040d09762df83fb04b9091e1fd85bf081e1414123425d87b613cc06880170c5605d40138914848f005c2f4422b898e01320adc08d06e1050e0e781cd005904062d58433147d035e08080f7092a035a040c19b07f6103c040837100d219240a184a1045614620a1c19b0036131c0ad838f0a3102060cd808106e20a7c0a1806884570204207814f03da0a520a1c15d028602dc318409d84ba09641ec822b1e4a091c2c58347087207dc04e801a84bb103c12e8267802e0996245899484bb0fec103809304b7103c094c017049502761738017096e15742af83fb081e09641ec85bf1e4a091c08f851906c604a432983b9013909661fd840f07b61324184800d0a0a088a128c92910c624f4463855502e9092e2fa8994849319e417f84c30d290916489840f122d04d602c81348483146c06085ae847b016409c4237856e1542020c041122908b60528468808308b400480411b6a0a6a11ac0bd059505b60b68dba817302e40684233807e35cc59a422f828a02ea079c7eb01e61a12116c2d91165085e02683d503e9084e2eb8b7f0f9e1dcc1bf83931afe084c06e83ac8427175c1e0420f8bfa0132106c1bb03dd06860dd802c8237046c0d041318236145202ec11b00b900160988004826b04d40024137826e0012099c133000906160c280048327064c002420b8a0e0012103c4f70009060e0c1800480b301640024191832200120c6c18d000907fe2878004816f02dc002412982520012088c111000907e6346835681971a3406541f78d1a151a026c69d009907d6350804c83df1a7c02641e58d4601320efc53b009907761a7804c83af0d4402641cf869a01320e6c34b0099072e29e804c837f0d2402641bb8c4201320dcc22f009906de0118472836b19cc25c407f997a01fa00ec009003900660048018835b0cfc1494163802e058a087c66d021d049e14285cc822b045409340df802e037a0d1c3730711050e2558142832f005c771403785da00da0cac0171615063e00b8c2a80270024009418785ee11e20c0c93d002e24ea0bfc863002e217a0bac889002e221a0b2c929002e249a0abc1bb049905562e485df1ecd053602682211589052e0de81f907d903f629b804c816b0f4c1ec85128027004c05a81bf0a9a02d42f482e7122a06244c7814b11fa290c1468a630a82105c05b80fd02ea00120a5c0b5002606fc531822310061a1a05ac5e905ce02d447e899509ba245205ac9950bd20b9c18789148027004c05a406b931e01ac02684390b3219541a1822e829310140fe40b58bd20b9c07a804d0292298c11185b502d2095404780b4829317a4173891511fa0c345498004827716d447e41398272001201ac2e70069037e4ca86870d0a2fbc58540af892214cc00d406189ca148c06680df00c239fc05780a906821ee43e289cf0d8e11ea096c4fd0009044e27d8004821b13bc3da410b8122245a083c0170caa19441a1850c820b14cc0a640ff8b16158430d40fb9166009c45e40f58002245200ac8c7002e005205ec0bd000903be463803d807a0bbc01b403d801203ec4598ac301ea22f407d88b3004e21bc0778017002a002413f8665016e12bc163803d116d03ee51788eb03ae002207ac4111b2200de1748037116503ce2e084f881df231c01382eb10dd))) (q (q (ReplayFast.packedGroup 6 0x25e00c8359131e063c331866509460fda049c08f0d0a17243438195098e083c4eb40798d0e19ec0ff802700f1023e00c859f01dd013e27080b100160a72026c027131d00c60df81dd06da07d40a88268804f1a14343812d0329000e00c80370062009c00181f102c624f44ca8d990f961fcc04f898f013208ea001c0ef0032009c0018a5705ce06341b5820906e1009e00c82e7006e19ec0278027009a01e60688db50041013603c8018804f0134013404f81d2025c1b4404d8d0e00dc00b804f0099011e0d081ee8063006455582e7006209bc4ca4031819e006455588c701c218ac01b86850fd6013c27c8093006204c4023827c80630784173818d016e0dac1b881270286023c01880f681c3038400c8aab131e026601a809881d3073c0cd814281c30064555823b131d033e0f88a71004f03640be401d9dbe0dfc3cb89c51db2321a00cc041003a0c5c00c401d803a0104067802703a20342067c1f1019e05f206bcea50d0d033e17685888033010400c80130b2e083202fc1cb0b5d006600c803d8012265200cc04102e6009c06880d90031007602f8041007a007418b8041004e02e2048c05d0499007600e805f808205cc18b803d006e017c33d86870d0a04b40ff81950042034202fc03d02e618ac079404d85de07bc0268b39038500f6077805f122e024418b803d003b036400e409180be00f448b803701b2042c0488995002e071c4c885d70502098c49f80bd01ae15fc0678ada81af071c00b89910bae098c49f84a31445033e25181c705021f4438f8b1d050203643e887cb13861fcc5e4843d064a2abc2fe84690222281c2a2819903c9024606c810b017a091a02fc041063600f402f804080c7132c2ab828b034615ea02fc319004e0344028c0bd00e100f6028888b007a10444ca405180a2010201ec037008200f44ca8051863205ca01ec0d1002e00f400480290db60c6408580e1127d013e6f786850fd613e201bc2d7006d01161eb8976806f00dc028804f008a265417984e902e224fc149896d03e2017c175806280bf26541798266808b265417984e902e224fc149896d03e2073c0a1804504f2018c0ad4057837e122a022c19d095a0112028c051009e00dc02b831304da23f202bc037009e06c4028c037009e07c430481bf00ad01161788044809f013c0288995063a01444ca805f009d01460288085006d01460278051132a0c740278051132a017e01b848b037e05342c581de80a3013c01b800901a20ba41758663063a13640c2404f806e0234028804f014a02f409c8475093a15bc21a842d00bd0216174840c809f014401b808d01a202444638995009e2224067811912ee033422180d7131e03f447e82bb0ce613040428325037203a41b640fd837e075a06bcdb5049609fc13984170b1d033e4ca85df038e00dc49e803f06fe156c0a0857f040a1f3c13a82850ee60db44c783b1064a06fc0dc841311fa080c26080fd12ed013e04680b705ce056c067836b0c62013c06b409181a2023400b82e9007a0bac292802902b60a241b581c70cca175c14288fd064a050c254808f01220614269893e81230a142eb81c70122134c26089348123220443c81eb0122029c132405180a200dc035c08d025101460b98037011a00240688995005a23f415d8673030e03f408c8051131e0aa41b68143087201ac025856a823303f40a940518012231c4ca8173006e034401688fd057619cc0c380fd10c624a4046893d032607d43158037005a02340e7814301f201640ad8051027204d41628119182e095a028c0d90aba01420c9c01b0ad2104c2678554830f00dc4bb808d079e0c940ef402d837e00b204ec97701b224f425b803f06fe14a43cf876d144a0ec428d809c82a712440a941738012004c44440739d0615fa01bc0370ada05ca01bc193030e05cc020807303e207ec01b840c8327061c0b9804101f6006618d80bd0031061e0208073030e265418c801282e70b5c020819301a205cc01383190309064e0b980730326061c4ca4173808205cc106c29101a105ce039804102e60c6c25d40fb801215b44ca407380e6010407d82588187030c17040fb808201cc18b8012813b104c00d40918886177c04e407380e60834437803d01f602f4118407380e6071c10680410502036c1468091132a06140528017093e19844c885d7017a119c1bc857f0fa21c7c63f8f0d18810a360398193863201020c2c2d7111501ce10680db052a0a3406880a5017a11a4094849d0ac606140c9853100e50a3614a80d1014a010405e800908d20b3c2368889131e3d5c24e81bd06f20a342bf8e0912790a560208291804e0024444420d841a0bac06d899480cb278c53e857b0d020a2c1c286710ce60192106c01305d60c6448a41dd83ba08320b8c2f30521054e0b8815285270bcc2064289811a06fc1b5427f837e0c0a13ec14303dd059e0b385271b4904ce053813283bf07d41b681df01f109ee24881f684e706fc0f74153828607d206ac68701aa1a1207bc18d027203dc002812d02a5066e0348426819f066c25580cf04f509ae173826a808f1294023426f863a09ae05b82ca84770b9c0c6836b06e2073c03442038ad6012c32840dd807606b420280dd093106b62028067040500ee6408b89025600ec2014067835a019a116c6510caa17f41a18ed107ba) (ReplayFast.packedGroup 6 0xf40358031131e0aa400f81f1003a13cc27f80811e1e089c08b803704b900760028009007a01ac018898f127a05cc00f81f1003a25dc77e829a8063122c002817300120bec01a8031008f021c5314035803e07c431585b3127a00fc431892909120e744bb80cd023a3bf400185d30cda001437586ed0de21b1c0a2828714fa278c3b883411a3e1a0401a81a709da136c39082291d020864373403d800a03ea01bc43906861952018c005001a034c1118030806b0a3c1ae4031800a11940b685d904a900b616f82e1057e1592014c0010081009e01682a90b7200342c5819d01a6087c126824f03a60172010c0050011007e00280090041006600980058006006420e800480330064001800100820014077801f0cda00a42d18027103a3244192837a803f000c000804100320ba4014840d000a006407780030002010401485a305d6061429280d1003e084c0188978803f00640018001008200a400f893f006302b406d402981de0064001801f000a00a4000804116d607542d1810d1dc213bc3f04029800603bc0008041003e0344086800501de006420f85a3000a175c05f8002804f001400186050f8e1fbc0244021800600043048040803f000c0008041000a006400f80ef05d230e402d401f800600042cf8040803300140018001008210743044017903a131400f8fc8800b005c00c800501ca000c0008041010a263a00ec48902da36ec05084310316162c0348106802f006418e8017004225ac0148005003a0234115402180320c74002801900420074014818101b21144018837f02fe059400b85df011a009c07781c7007e15fc0a0881318521f1c3e887cf038a09dc3ce86c70ee60ec460e8413006a11bc51284b70be100d61cc8c270eca2ab4119403182fe05942ef8b7f063a1f1c3e88027139e1b1c38f807b01dd00a600c8005003a005c014896b063a00b604680a50b7100a600c831d000a10cc00e8021002e000c046802701de00a415b811512ee033401685a10a3628943d386c70e762bd447e80c3011a0d64192833f0682031c099807e805b001400b80190cf6096c1058207024608da014c1c7000a10cc00e80190bbe19ec00189d7173a17f413a865106da080c02581ed02ba09ec2b7402785ca0abc0ad4021803a005c4448017003219ec01a824a803b000c00b80f4803300140018001048a00c4207898f015a001406d40158cf21ff2003c81d139e12041208af4800b001c18e80050006000401880210d0a08e40684007800a263c0018001035e0ba4003867b046a00a2003c031004202e2002c005063a000c002866d0bbe005c003817502fe059400081af002a071c00e896b017a009c00c86810596133c01687c700e500b600b896b017a000c0e381f10cda1e7440e8d990fa21c7c06481c5005a11bc29184771e720ea42f1402d802e25ac05e800312ee0aac23685310bb20e3409b813907de281c1b3822c804f071c001866d0bbe36644eb8b9d0f8e1f443e5860f0c160a0c064881504361a0426584e30449007600a8003000a19b41914019902a1f2c6cc4015800600040d780170c11001600b800702ea05fc0b2800300620014013816f002a007414d80270162000c00b81e101d623f406f832502aa07a461a87330dda09dc16d80ed02c211aa00ac031000206bc013801505ca0abc008836901aa053c0fc806d0235001e0018001035e001c4c78b6b0052034433d8020800f001c0018001013206ba003c003000209ac0d74005931e0cec4b54003806e01e4016803d000a000c004808f0032001c023807102de13942e980d9014e368c49e80571bea1bb43778a7d13c61af43de81c900c5015e4b582ab12ed011e00c803d005a0c5447e81bf08a5001e0b785d30c56002443189290162001c1958471127a25dc37687bb01ce27bc060851b062a23f40df830303ca07cc2d7402d800a023c03c80190006002401e8037008e00b44b5404780060142016c02d00ee23f2016c3590ba6137c03287bb1b0a1ccc0048863125219cc2b388150f2a1f2c62686d71a3e1ac419a84030b762582002c019000600f400280570012298c18a813a800b00640018009131e0aa4002896b005a02f400c800300be027c04b8113032d00160018009131e0064154803d006e0014016c04706d90016228802d00be0aa433d814306ca016405a8093012e00142648196816b050c02c805f05520024162815714c5027e00c8003005a0aa40a181cd00b20a9c2e38252812f050c1b2823c8127050c0e6836500b20a9c05a813880f3000c0b9406594fa0f84032405f8552024a01ec003007a023c00c80030fd61a1c2f68189001200dc2cb8f0f02e601e409f84c7196e24f410b81f5064a050c03e805f0dd61bb44e789bd1ac612d202fc0b102de090c07389770182017a023c1830322011a03cc5ed01ad00c64ca80171321000e14d801900f2000c01881f11b6a025c014403181de033c18880ef05ca024c15682790286060c1b5400380f2000c00c862b002e05d44ca85df016e36643e387d10e3e00c418888fd037e31d40f74031939e071c315817f02ca07845ce81c50bf6079c13a803111fa06cc358809e819f23f40df826c816f005c03c8995003203bc17282af063a024a04fc2bb066a05da049c36906e206440a140798d0a172401b808f03e201e404981310422)) (q (ReplayFast.packedGroup 6 0x59c15d864f066e001400c89cf0e7a20743f28af501460f2c7e481db018a1844092803902f20a3c2ab8cc704090066001800f0cf20ce40b382bb0c9e1c543c887b90f8e02246268f9b034e10141ad851f0c71004e00281728023008400c88890022218c49480130c56007418a801a803b007c0078cb7016200ac26f88291042209c36389bd13c61f040b58ccb0516129c1fc401b800602c4015800f003e137c3368005003626f44f18d63013611c40058c9f19960a2c0f185790cb6121439381db0dc2087412f85868037007c0078cb7000602c4015816f0002001439986ed0e2e1eec0b5816101ce0f941fc8067018a056421481fd1ee61e2a009c00f000619b433d8f570ace003c40d880f0032222400188190f82007c26f813d102a1e5462688170ee21f2c4e78863125219ec4c78f57028a1b5c2888d1f080a03c40164011803222244318929002618ac00f8003001e137c0008005003600440128585007e155421087330dda1c5c00e4013803e00644448003001e218c49484df0cda19ec4c78f5708e2159c39986ed0f76208440788150026008c6c281450f9602cc055812f1a3e1ac2015c00f000619b42ee8385149100766ac844b00ce350c0d64011803e003c0018001000a006c01280110f721f143dd89cf0d8e0072012c01f001e000c000800510522084363873b003b26f46b1803a8023006c00885dd0b9e007c001800f0086137c3368001000a008c00e89bd13c6358c6268b891996078c32d8229028e12143a487650a920c7c1ca82fd042a028c2c18778803b000c00780050e661bb464086c516520cfc18f8fc900a9006e008801f0006003c3368001000a02cc055801b0f721f143dd87c1139e2074363871f019226f404d80dd0af2115c01c8f370cba0b54100401b815602cc008801f0006003c26f866d0002001400d88291042208c39d871f013615e422b80890e0204ac0cf401b815602cc001800f003e137c33680010046006c0e082bd002a1bfc53e8be0803702ac05985dd0b9e003c26f80030cda2ab4242851f036d005638b87330006003c002808900ce0522008c01f0006003c26f866d0002001423885670e661bb438b87bb104220540118795189a004c059801101ba106c2c64013801e000c3368567102a1e5400f8001000a29241c3803a8023007c00780030cda159c40a87cb1a3e137c3ca8c4d101e000400280b301161acc22b8747002a0c7a007c00f003a0342007c00500260084007800500ee222400180010082003c046800511fa0ce415d801b004a012c0cb8011086615ac0578044802323f400d8005004a065c0258011006e000c00e80010082003c046802b082600ba012c8fd0022000c0008041000a0aa40128433006219543ee82b70e760cc2012c00300020104007808d000a0aa41b6801103e200dc01784130ca2195401283430416081c0914025803a000c015856b004a05740fb402f911224f401f837f03e2218c49481bb0762139c3ba876d0d8e00ca012c0030002010400282a90ad6041c29c81f8803700444448003006e19b433d801d01ca3d5c00d802f12ee00f4012880f13e100be15d800306720f3a012c037003a039400d8011000619ec7ab82bb067224a444480010082003c046803d09221f1c3f7856f036a1b5c209873509e20eea00dc2bb0006004401b866d0c9e0cdc4318929111200740008041001e023449e809d06fe11bc00d82971a7e14a4399401b80060aec336876d0ee6153c32e4011918e000c0008041001e023400282a10021003e0028009111202c400f8037008e0014007801b004a012c0cb802f086604144bb852f019a1e443cd879d0d8e2894073851b02be15aa017c01b000a011c01b801f1112003c0128197009600740588863125207c4275867b037624f41288413074e150c01586ed19ed0096444800309d619b433d801d00020104072810f0d0225dc4078815103a1f2c5f1893d092200bc08f83050be60d141fd858b004900be00189d3035209c2012c325005e2ecc21a817a8037011c01b801f1112003c00180010082001400d82a9004a10cc01886510caa1f5415b8a7d0afa06f41278221044e032a012c889016200dc275893d06fe2e34230401b8162000c275866d0cf600740008041000a0394087868112ee203c40d881513a6207437e87cb03522f8c49e84910036009411f851907e206941a9851b01f22fa45d94025892215a42b78539086a03e41ff401b80060004020800502be062c2c580f9068a088418282530206014c090400f8162000c275866d0cf6000402080050b923d5c1548075004a24f421980310ca21f543eb85fd137a208c29789770922012402b85ad00360c9400740578552162c1b280ff04422fbc2ce8f0e8093000c336837c804b000c0008041000a19ec7ab82a90ba617742e48863125207c41d1803f0aaa150c20986ed0eda195459a8bb1183a0d0c012875d0731011e47e8315006d00f64e780030662001a01bc005001226542f680e30d0d00d657a8339067a0922018c4330ca219542fe89a5056d009e0b58cbd028a05841cf401d800600a4035803d091600c400e80050012263c154802700960762018c03d09160014004803d0c56007424e867b008e0014006846501a6088c1c5803102d20954037805c80630014080401d807a01ac24580050012) (q (ReplayFast.packedGroup 4 0x2e6c0f34001903a00fc007800b09ca000c336816f0002001c37987c1166e36e46ac830109aa39fc054801514fa278c2c0828b08120af42274011804224a2005c00b000a0142005c0d1000f00140048011132a00140038189131d001e00d8013001e007c65b893d000605bc05884e1010625dc4318929001619e415d83370c9e001c3758019038202ea005c00f003e004c00d84e102de02c4001808312ee32dc49e802310c624a447e8017003a07040128b83001500963c8879b0d8e08ba005c1c1039202c4007816f09c20014001800b1faa117402783f30d62196c30087230c9e08642de80ba8047003c00187c713a606a41cd8024803b009c0118fa50039009e66680b1001e13840018b830afa1e443cd85d50d8e009a012c7d10f9e1b1c3e08b7d01cd008e058800f00060d6c00e87910f3605143638c81080d007666680b1001e00440018001000a3f5413087470641005e00780031996005c3c8401b802226540268013000a00444ca88631252007c03b88fd158e003c001801b0392070400e88291042209c412873b137a1f043b8812b0a2210940bc8094803b006c0e081c9000619e415d864f0672003c00283cb1f9200744e7873d15ea00d40628c66803b07040e4800f00061e443f78c4d07e61aac28884068037000c00786790672) (ReplayFast.packedGroup 3 0x8800701a20014004829b000204244ca40018016122c0028009000600a430481e102e6003c005816f001a24f400086eb0e2a16940a5835480030014004800d127a000c014800b001e139430481e11412263c154866d02e6218c4e789d3103a17ec4d2860f000206f40e481c10d56298c2038169044601f40e98090800300fc000871d040100360018029000a0024005800f09ca18240f08a09131e0aa4336800d101e1a042e481d8801b0e8c0018029000a0024005800f09ca18240f08a09131e0aa40b9886300c2273c4e985fb164e0e543b2800d035605a435585c90392)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296198 : (runProg 6 (evenMask 217) (s2296198,get4 s2296198 0) p2296198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  intro h27 h28 h30 h44 h50 h52 h58 h59 h64 h66 h73 h90 h113 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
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
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2296198 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3837,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z994 u28 28) u52 52),Z1958,Z2808⟩,⟨⟨(R u7 Z340 7),Z3952,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1193,(R (R Z2219 u105 105) u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z598,Z4064,Z598,Z598⟩,(R (R Z1494 u89 89) u94 94),Z2367,Z3467⟩,⟨⟨Z782,(R Z4150 u60 60),Z782,Z782⟩,Z1727,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1051,Z2029,Z2841⟩,⟨⟨(R u1 Z392 1),Z3972,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1219,Z2262,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z674,Z4087,Z674,Z674⟩,(R u30 (R Z1522 u26 26) 30),Z2386,Z3519⟩,⟨Z806,(R Z1817 u97 97),Z2681,Z3719⟩⟩,⟨⟨⟨Z163,Z3910,Z163,Z163⟩,Z1106,Z2061,Z2888⟩,⟨⟨Z493,Z3992,Z493,Z493⟩,(R u57 Z1253 57),(R u37 Z2285 37),Z3335⟩,⟨⟨(R u7 Z714 7),Z4113,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u27 Z1572 27),Z2427,Z3596⟩,⟨(R u50 Z868 50),Z1868,(R u113 (R u101 Z2732 101) 113),Z3762⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3932,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u7 Z1148 7),(R (R Z2143 u44 44) u58 58),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z557,Z4013,Z557,Z557⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2342,Z3401⟩,⟨⟨Z759,Z4131,Z759,Z759⟩,(R (R Z1631 u28 28) u64 64),Z2476,Z3635⟩,⟨(R u27 Z926 27),(R u37 Z1907 37),(R u50 Z2772 50),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1017,(R u37 (R u7 Z1974 7) 37),Z2815⟩,⟨⟨(R u7 Z344 7),(R Z3957 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1197,Z2250,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨(R Z620 u5 5),Z4069,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2371,Z3477⟩,⟨⟨Z791,(R Z4159 u60 60),Z791,Z791⟩,Z1734,Z2613,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3886,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1060,Z2034,Z2858⟩,⟨⟨Z441,(R Z3977 u60 60),Z441,Z441⟩,Z1223,Z2266,Z3318⟩,⟨⟨Z687,(R Z4097 u60 60),Z687,Z687⟩,Z1557,Z2394,Z3528⟩,⟨Z810,Z1831,Z2691,Z3733⟩⟩,⟨⟨⟨Z186,Z3918,Z186,Z186⟩,Z1114,(R u57 Z2076 57),Z2901⟩,⟨⟨(R u27 Z499 27),Z3997,(R u27 Z499 27),(R u27 Z499 27)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R u101 Z2311 101),Z3341⟩,⟨⟨(R u7 Z723 7),Z4117,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1583,Z2435,Z3604⟩,⟨(R u50 Z880 50),(R u37 Z1876 37),Z2753,Z3776⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3936,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1163 71),(R (R Z2166 u105 105) u122 122),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4050,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u90 Z1433 90),Z2347,Z3424⟩,⟨⟨Z768,Z4136,Z768,Z768⟩,(R (R Z1654 u94 94) u128 128),(R Z2484 u128 128),Z3651⟩,⟨Z947,(R u37 Z1911 37),Z2788,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1024,(R u101 (R u71 Z2000 71) 101),Z2829⟩,⟨⟨(R u71 Z365 71),Z3961,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1202,Z2254,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z628,Z4074,Z628,Z628⟩,(R u30 Z1508 30),Z2375,Z3500⟩,⟨⟨Z798,Z4163,Z798,Z798⟩,Z1765,(R (R Z2619 u52 52) u59 59),Z3707⟩⟩,⟨⟨⟨Z141,Z3898,Z141,Z141⟩,(R Z1075 u69 69),Z2051,Z2875⟩,⟨⟨Z453,Z3983,Z453,Z453⟩,Z1227,Z2270,Z3322⟩,⟨⟨(R Z699 u94 94),Z4104,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1562,Z2408,Z3572⟩,⟨(R u1 Z823 1),(R (R Z1844 u44 44) u52 52),(R Z2697 u114 114),Z3753⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3922,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1125,Z2117,(R Z2909 u128 128)⟩,⟨⟨(R u27 Z512 27),Z4003,(R u27 Z512 27),(R u27 Z512 27)⟩,(R u27 Z1352 27),Z2330,Z3380⟩,⟨⟨(R u71 Z740 71),Z4123,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1595,(R (R Z2456 u44 44) u64 64),Z3614⟩,⟨(R u90 Z892 90),(R u101 Z1891 101),(R u50 Z2760 50),Z3783⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3941,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1172 71),(R (R Z2191 u44 44) u59 59),(R u57 Z3111 57)⟩,⟨⟨Z585,Z4055,Z585,Z585⟩,Z1437,Z2353,Z3436⟩,⟨⟨Z772,Z4140,Z772,Z772⟩,(R (R Z1658 u94 94) u128 128),(R u121 (R u113 Z2525 113) 121),Z3656⟩,⟨Z970,(R u101 Z1933 101),Z2799,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1044 u5 5),Z2025,Z2834⟩,⟨⟨(R u71 Z369 71),Z3968,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1210,Z2258,(R Z3237 u59 59)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4078,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u30 Z1515 30),Z2380,Z3510⟩,⟨⟨Z802,Z4167,Z802,Z802⟩,Z1791,(R u113 Z2632 113),Z3713⟩⟩,⟨⟨⟨Z158,Z3902,Z158,Z158⟩,(R u30 Z1091 30),Z2057,(R Z2883 u64 64)⟩,⟨⟨Z479,Z3988,Z479,Z479⟩,Z1233,Z2274,Z3327⟩,⟨⟨(R Z704 u94 94),Z4109,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u27 Z1566 27),Z2415,Z3578⟩,⟨(R u113 (R u65 Z847 65) 113),Z1864,(R u37 Z2710 37),Z3758⟩⟩,⟨⟨⟨Z287,Z3926,Z287,Z287⟩,Z1129,Z2135,(R u57 Z2925 57)⟩,⟨⟨Z546,Z4008,Z546,Z546⟩,(R (R u27 Z1362 27) u28 28),Z2336,Z3386⟩,⟨⟨(R u71 Z748 71),(R Z4127 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1606,Z2462,Z3618⟩,⟨Z917,(R u101 Z1901 101),Z2767,Z3789⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3948,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1184,(R Z2196 u59 59),(R u57 Z3118 57)⟩,⟨⟨Z594,Z4060,Z594,Z594⟩,(R Z1445 u91 91),Z2361,Z3445⟩,⟨⟨Z776,Z4145,Z776,Z776⟩,Z1712,(R u50 Z2560 50),Z3663⟩,⟨Z982,(R u101 Z1938 101),(R Z2804 u114 114),Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3840,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z995 u28 28) u52 52),(R u37 (R u7 Z1962 7) 37),Z2810⟩,⟨⟨(R u7 Z341 7),Z3953,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1194,(R (R Z2220 u105 105) u123 123),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z599,Z4065,Z599,Z599⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2368,Z3469⟩,⟨⟨Z787,Z4151,Z787,Z787⟩,(R u50 Z1728 50),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1054,Z2030,Z2850⟩,⟨⟨(R u1 Z398 1),Z3973,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1220,Z2263,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z679,Z4089,Z679,Z679⟩,(R u30 (R Z1525 u26 26) 30),Z2388,Z3521⟩,⟨Z807,Z1818,Z2682,Z3721⟩⟩,⟨⟨⟨Z164,Z3913,Z164,Z164⟩,Z1108,(R u57 Z2067 57),Z2889⟩,⟨⟨Z494,Z3994,Z494,Z494⟩,(R u57 Z1254 57),(R u37 Z2291 37),Z3337⟩,⟨⟨(R u7 Z716 7),Z4114,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1577,Z2430,Z3599⟩,⟨(R u50 Z871 50),Z1869,(R u101 Z2736 101),Z3763⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3933 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1149 7),Z2156,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z567 u28 28),(R Z4014 u60 60),(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R u27 Z1367 27) u59 59),Z2343,Z3405⟩,⟨⟨Z762,Z4132,Z762,Z762⟩,Z1637,Z2479,Z3642⟩,⟨(R u27 Z932 27),(R u37 Z1908 37),Z2777,Z3809⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1021,(R u101 (R u71 Z1988 71) 101),Z2817⟩,⟨⟨Z360,Z3958,Z360,Z360⟩,Z1199,Z2251,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R Z621 u5 5),Z4070,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u30 Z1502 30),Z2372,Z3479⟩,⟨⟨Z794,Z4160,Z794,Z794⟩,Z1749,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3895,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1064,Z2035,Z2859⟩,⟨⟨Z444,Z3978,Z444,Z444⟩,Z1224,Z2267,Z3319⟩,⟨⟨Z689,Z4099,Z689,Z689⟩,(R u27 Z1558 27),Z2398,Z3536⟩,⟨Z811,(R (R Z1839 u44 44) u52 52),Z2692,Z3743⟩⟩,⟨⟨⟨Z187,Z3919,Z187,Z187⟩,Z1115,(R u57 Z2080 57),(R Z2906 u128 128)⟩,⟨⟨Z500,Z3998,Z500,Z500⟩,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R u101 Z2317 101),Z3351⟩,⟨⟨Z728,Z4118,Z728,Z728⟩,Z1588,Z2437,Z3609⟩,⟨(R u50 Z883 50),(R u37 Z1883 37),(R u50 Z2754 50),Z3778⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3938,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1165 71),(R (R Z2167 u105 105) u122 122),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4051,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u90 Z1434 90),Z2348,Z3432⟩,⟨⟨Z769,(R Z4137 u60 60),Z769,Z769⟩,(R (R Z1655 u94 94) u128 128),(R Z2485 u128 128),Z3652⟩,⟨Z950,(R u37 Z1913 37),Z2793,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1028,Z2011,Z2830⟩,⟨⟨(R u71 Z366 71),Z3964,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1205,Z2255,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z635,Z4075,Z635,Z635⟩,(R u30 Z1509 30),Z2376,Z3501⟩,⟨⟨Z799,Z4164,Z799,Z799⟩,Z1773,(R (R Z2620 u49 49) u59 59),Z3708⟩⟩,⟨⟨⟨Z155,Z3899,Z155,Z155⟩,Z1076,Z2054,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z455,Z3984,Z455,Z455⟩,Z1228,Z2271,Z3323⟩,⟨⟨(R Z701 u94 94),Z4105,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1563,Z2409,Z3574⟩,⟨(R Z833 u49 49),Z1847,(R Z2699 u114 114),Z3754⟩⟩,⟨⟨⟨Z247,Z3923,Z247,Z247⟩,(R Z1126 u94 94),Z2122,(R Z2910 u128 128)⟩,⟨⟨Z515,Z4005,Z515,Z515⟩,(R u27 Z1353 27),Z2332,Z3382⟩,⟨⟨(R u71 Z742 71),Z4124,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1600 u91 91),(R (R Z2458 u44 44) u64 64),Z3615⟩,⟨(R u90 Z895 90),(R u101 Z1892 101),(R u50 Z2764 50),Z3784⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3944,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1175 71),(R (R Z2193 u44 44) u59 59),(R u57 Z3112 57)⟩,⟨⟨Z588,Z4056,Z588,Z588⟩,Z1438,Z2356,Z3437⟩,⟨⟨Z773,Z4142,Z773,Z773⟩,(R u37 (R u1 Z1666 1) 37),(R u121 (R u113 Z2529 113) 121),Z3658⟩,⟨Z971,(R u101 Z1934 101),(R Z2800 u114 114),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1046 u5 5),Z2026,Z2836⟩,⟨⟨(R u71 Z370 71),Z3969,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1212,Z2259,Z3257⟩,⟨⟨Z652,Z4079,Z652,Z652⟩,(R u30 Z1516 30),Z2382,Z3512⟩,⟨Z803,Z1799,(R Z2645 u123 123),Z3715⟩⟩,⟨⟨⟨Z159,Z3907,Z159,Z159⟩,(R u30 Z1094 30),Z2058,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u90 Z482 90),Z3989,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u57 (R u27 Z1248 27) 57),Z2275,Z3328⟩,⟨⟨Z705,Z4110,Z705,Z705⟩,Z1568,Z2418,Z3579⟩,⟨(R u113 (R u65 Z856 65) 113),Z1865,(R u37 Z2716 37),Z3759⟩⟩,⟨⟨⟨Z293,Z3929,Z293,Z293⟩,(R u7 Z1135 7),(R (R Z2138 u44 44) u58 58),(R u57 Z2928 57)⟩,⟨⟨Z547,Z4009,Z547,Z547⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2339,Z3388⟩,⟨⟨(R u71 Z749 71),Z4128,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u30 Z1609 30),Z2465,Z3619⟩,⟨(R u27 Z919 27),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2768,Z3791⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3949,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1187,Z2201,Z3158⟩,⟨⟨Z595,Z4061,Z595,Z595⟩,Z1447,Z2362,Z3446⟩,⟨⟨Z777,Z4146,Z777,Z777⟩,Z1723,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3665⟩,⟨(R Z991 u28 28),(R u101 Z1939 101),(R Z2805 u114 114),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3841,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z996 u28 28) u52 52),(R u37 (R u7 Z1971 7) 37),Z2811⟩,⟨⟨(R u7 Z342 7),Z3955,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1195,(R Z2221 u123 123),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z602,Z4067,Z602,Z602⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2369,Z3471⟩,⟨⟨Z788,Z4152,Z788,Z788⟩,(R u50 Z1729 50),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3884,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1056,Z2031,Z2855⟩,⟨⟨Z410,Z3975,Z410,Z410⟩,Z1221,Z2264,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z683,Z4093,Z683,Z683⟩,Z1553,Z2389,Z3524⟩,⟨Z808,Z1819,Z2683,Z3722⟩⟩,⟨⟨⟨Z184,Z3915,Z184,Z184⟩,Z1109,(R u57 Z2070 57),Z2892⟩,⟨⟨(R u27 Z496 27),Z3995,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u90 Z1328 90),Z2299,Z3338⟩,⟨⟨(R u7 Z720 7),Z4115,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1581,Z2432,Z3601⟩,⟨Z876,Z1870,(R u101 Z2742 101),Z3764⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3934 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1151,(R (R Z2164 u105 105) u122 122),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z568 u44 44),Z4015,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u90 Z1431 90),Z2345,Z3408⟩,⟨⟨Z764,Z4133,Z764,Z764⟩,Z1638,(R Z2482 u128 128),Z3644⟩,⟨(R u27 Z935 27),(R u37 Z1909 37),Z2781,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,(R u101 (R u71 Z1997 71) 101),Z2821⟩,⟨⟨(R u71 Z362 71),Z3959,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1200,Z2252,Z3211⟩,⟨⟨(R Z623 u5 5),Z4071,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u30 Z1503 30),Z2373,Z3495⟩,⟨⟨Z796,Z4161,Z796,Z796⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3896,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1067,Z2048,Z2862⟩,⟨⟨Z447,Z3979,Z447,Z447⟩,Z1225,Z2268,Z3320⟩,⟨⟨Z691,Z4101,Z691,Z691⟩,(R u27 Z1559 27),Z2401,Z3545⟩,⟨(R u1 Z814 1),(R (R Z1842 u44 44) u52 52),Z2693,Z3746⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3920,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1123 u94 94),(R u57 Z2083 57),(R Z2907 u128 128)⟩,⟨⟨(R u27 Z503 27),Z4001,(R u27 Z503 27),(R u27 Z503 27)⟩,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z2325 u105 105) u125 125),Z3353⟩,⟨⟨(R u71 Z733 71),Z4119,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1589,Z2444,Z3610⟩,⟨(R Z885 u26 26),(R u37 (R Z1888 u5 5) 37),Z2755,Z3780⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3939,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1169 71),(R (R Z2168 u105 105) u122 122),(R u57 Z3106 57)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4053,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u90 Z1435 90),Z2349,Z3433⟩,⟨⟨Z770,Z4138,Z770,Z770⟩,(R (R Z1656 u94 94) u128 128),(R Z2486 u128 128),Z3653⟩,⟨(R Z964 u91 91),Z1931,Z2794,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1034,Z2022,Z2832⟩,⟨⟨(R u71 Z367 71),Z3965,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1206,Z2256,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z4076 u60 60),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R u30 Z1510 30),Z2377,Z3508⟩,⟨⟨Z800,(R Z4165 u60 60),Z800,Z800⟩,Z1787,(R u113 Z2621 113),Z3710⟩⟩,⟨⟨⟨Z156,Z3900,Z156,Z156⟩,(R u30 Z1087 30),Z2055,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z458,Z3985,Z458,Z458⟩,Z1229,Z2272,Z3324⟩,⟨⟨(R Z702 u94 94),Z4106,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u27 Z1564 27),Z2411,Z3575⟩,⟨(R u65 Z840 65),Z1849,Z2700,Z3756⟩⟩,⟨⟨⟨Z264,Z3924,Z264,Z264⟩,(R Z1127 u94 94),Z2124,(R Z2911 u128 128)⟩,⟨⟨(R (R Z540 u73 73) u91 91),Z4006,(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,(R u27 Z1355 27),Z2333,Z3384⟩,⟨⟨(R u71 Z745 71),Z4125,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1604 u91 91),(R (R Z2460 u44 44) u64 64),Z3616⟩,⟨(R u90 Z901 90),(R u101 Z1895 101),(R u50 Z2765 50),Z3786⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3945,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,(R (R Z2194 u44 44) u59 59),(R u57 Z3116 57)⟩,⟨⟨Z591,Z4057,Z591,Z591⟩,Z1439,Z2358,Z3439⟩,⟨⟨Z774,Z4143,Z774,Z774⟩,(R u37 (R u1 Z1672 1) 37),(R u121 (R u113 Z2532 113) 121),Z3660⟩,⟨Z973,(R u101 Z1936 101),(R Z2801 u114 114),Z3829⟩⟩⟩,⟨⟨⟨⟨Z61,Z3880,Z61,Z61⟩,(R Z1047 u5 5),Z2027,Z2837⟩,⟨⟨Z386,Z3970,Z386,Z386⟩,Z1213,Z2260,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u30 Z664 30),Z4082,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u30 Z1520 30),Z2383,Z3514⟩,⟨Z804,(R Z1813 u97 97),Z2678,Z3716⟩⟩,⟨⟨⟨Z160,Z3908,Z160,Z160⟩,Z1099,Z2059,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u90 Z485 90),Z3990,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u57 (R u27 Z1250 27) 57),Z2276,Z3331⟩,⟨⟨(R u7 Z710 7),(R Z4111 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1569,Z2420,Z3589⟩,⟨Z864,Z1866,(R Z2722 u49 49),Z3760⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3930,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u7 Z1139 7),(R (R Z2140 u44 44) u58 58),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨Z548,Z4010,Z548,Z548⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2340,Z3390⟩,⟨⟨(R u71 Z751 71),Z4129,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1614,Z2472,Z3620⟩,⟨Z921,Z1905,(R u50 Z2770 50),Z3792⟩⟩,⟨⟨⟨Z334,Z3950,Z334,Z334⟩,Z1189,(R (R Z2217 u105 105) u123 123),(R u30 Z3168 30)⟩,⟨⟨Z596,(R Z4062 u60 60),Z596,Z596⟩,(R u30 Z1449 30),Z2365,Z3458⟩,⟨⟨Z778,Z4148,Z778,Z778⟩,(R u50 Z1724 50),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3666⟩,⟨(R (R Z992 u28 28) u52 52),(R u101 Z1940 101),Z2806,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1010,(R u37 (R u7 Z1973 7) 37),Z2813⟩,⟨⟨(R u7 Z343 7),Z3956,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1196,(R (R Z2222 u105 105) u123 123),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z605,Z4068,Z605,Z605⟩,(R (R Z1497 u94 94) u125 125),Z2370,Z3475⟩,⟨⟨Z790,Z4158,Z790,Z790⟩,(R u50 Z1732 50),Z2594,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3885,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1058,Z2033,Z2856⟩,⟨⟨Z440,Z3976,Z440,Z440⟩,Z1222,Z2265,Z3317⟩,⟨⟨Z685,Z4095,Z685,Z685⟩,(R u27 Z1554 27),Z2392,Z3525⟩,⟨Z809,Z1825,Z2690,Z3724⟩⟩,⟨⟨⟨Z185,Z3916,Z185,Z185⟩,Z1112,(R u57 Z2074 57),Z2898⟩,⟨⟨Z497,(R Z3996 u60 60),Z497,Z497⟩,(R (R u90 (R Z1335 u89 89) 90) u94 94),(R u101 Z2304 101),Z3339⟩,⟨⟨(R u7 Z722 7),Z4116,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1582,Z2434,Z3602⟩,⟨(R u50 Z877 50),(R u37 Z1874 37),(R u113 (R u101 Z2745 101) 113),Z3775⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3935,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1158 71),(R Z2165 u105 105),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4016,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u90 Z1432 90),Z2346,Z3410⟩,⟨⟨Z765,Z4135,Z765,Z765⟩,Z1649,Z2483,Z3645⟩,⟨Z940,(R u37 Z1910 37),Z2783,Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3873,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1023,(R u101 (R u71 Z1999 71) 101),Z2824⟩,⟨⟨(R u71 Z363 71),Z3960,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1201,Z2253,Z3225⟩,⟨⟨(R Z625 u5 5),Z4072,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u30 Z1504 30),Z2374,Z3496⟩,⟨⟨Z797,(R Z4162 u60 60),Z797,Z797⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3703⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3897,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1072 u69 69),Z2049,Z2869⟩,⟨⟨Z451,Z3980,Z451,Z451⟩,Z1226,Z2269,Z3321⟩,⟨⟨Z696,Z4103,Z696,Z696⟩,(R u27 Z1560 27),Z2404,Z3550⟩,⟨(R u1 Z817 1),(R (R Z1843 u44 44) u52 52),(R Z2696 u114 114),Z3752⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3921,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1124 u94 94),Z2086,Z2908⟩,⟨⟨(R u27 Z509 27),Z4002,(R u27 Z509 27),(R u27 Z509 27)⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2329,Z3359⟩,⟨⟨(R u71 Z739 71),Z4122,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1594,Z2450,Z3613⟩,⟨Z891,(R u101 Z1889 101),(R u50 Z2758 50),Z3782⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3940,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1171 71),Z2170,(R u57 Z3110 57)⟩,⟨⟨Z582,Z4054,Z582,Z582⟩,(R u90 Z1436 90),Z2351,Z3434⟩,⟨⟨Z771,Z4139,Z771,Z771⟩,(R Z1657 u128 128),(R Z2487 u128 128),Z3654⟩,⟨(R Z969 u91 91),(R u101 Z1932 101),Z2795,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1041,Z2023,Z2833⟩,⟨⟨(R u71 Z368 71),Z3966,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1209,Z2257,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4077,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u30 Z1514 30),Z2379,Z3509⟩,⟨⟨Z801,(R Z4166 u60 60),Z801,Z801⟩,Z1788,Z2626,Z3712⟩⟩,⟨⟨⟨Z157,Z3901,Z157,Z157⟩,(R u30 Z1090 30),Z2056,(R Z2882 u52 52)⟩,⟨⟨(R u90 Z478 90),Z3987,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1231,Z2273,Z3325⟩,⟨⟨(R Z703 u94 94),Z4107,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u27 Z1565 27),Z2414,Z3577⟩,⟨(R u65 Z843 65),Z1858,(R u37 Z2703 37),Z3757⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3925,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1128 u94 94),Z2126,(R u57 Z2924 57)⟩,⟨⟨(R (R Z545 u73 73) u91 91),Z4007,(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,(R u27 Z1358 27),Z2335,Z3385⟩,⟨⟨(R u71 Z746 71),(R Z4126 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1605 u91 91),(R (R Z2461 u44 44) u64 64),Z3617⟩,⟨(R (R Z913 u66 66) u114 114),(R u101 Z1896 101),(R u50 Z2766 50),Z3787⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3946,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1183,(R (R Z2195 u44 44) u59 59),(R u57 Z3117 57)⟩,⟨⟨Z593,Z4058,Z593,Z593⟩,Z1440,Z2359,Z3443⟩,⟨⟨Z775,(R Z4144 u60 60),Z775,Z775⟩,(R u37 (R u1 Z1677 1) 37),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3661⟩,⟨Z976,(R u101 Z1937 101),(R Z2802 u114 114),Z3830⟩⟩⟩,⟨⟨⟨⟨Z88,Z3881,Z88,Z88⟩,Z1050,Z2028,Z2839⟩,⟨⟨(R u1 Z389 1),Z3971,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1217,Z2261,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z670,Z4085,Z670,Z670⟩,(R u30 (R Z1521 u26 26) 30),Z2385,Z3515⟩,⟨Z805,(R Z1814 u97 97),Z2679,Z3718⟩⟩,⟨⟨⟨Z161,Z3909,Z161,Z161⟩,Z1103,Z2060,Z2886⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3991,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2278 37),Z3333⟩,⟨⟨(R u7 Z713 7),Z4112,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u27 Z1571 27),Z2424,Z3591⟩,⟨Z865,Z1867,(R u101 Z2729 101),Z3761⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3931,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u7 Z1145 7),(R (R Z2141 u44 44) u58 58),Z3098⟩,⟨⟨Z551,Z4012,Z551,Z551⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2341,Z3397⟩,⟨⟨Z758,Z4130,Z758,Z758⟩,(R u30 Z1620 30),Z2474,Z3632⟩,⟨(R u27 Z922 27),(R u37 Z1906 37),(R u50 Z2771 50),Z3803⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3951,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1191,(R Z2218 u105 105),(R u30 Z3178 30)⟩,⟨⟨Z597,Z4063,Z597,Z597⟩,Z1473,Z2366,Z3463⟩,⟨⟨Z780,Z4149,Z780,Z780⟩,(R u50 Z1726 50),(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3668⟩,⟨(R Z993 u52 52),(R u101 Z1941 101),Z2807,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296198 ok2296198)
