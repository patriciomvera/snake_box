import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2479467 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 572024230805094494) (lf 155653) (lf 155653)) (lf 18143888220177) (lf 105015911276699) (lf 53332555817045)) (node (node (lf 918828891648401540) (lf 3178789) (lf 918828891648401540) (lf 918828891648401540)) (lf 125905692565637) (lf 35738221944865) (lf 53332690051105)) (node (node (lf 954846693886673028) (lf 1245208) (lf 954846693886673028) (lf 954846693886673028)) (lf 102815948431523) (lf 128106595147913) (lf 9076870068535266394310)) (node (node (lf 102814874558611) (lf 117661971955796) (lf 102814874558611) (lf 102814874558611)) (lf 97318524526761) (lf 46734814781461) (lf 974931))) (node (node (node (lf 4630814725) (lf 141304359002337) (lf 4630814725) (lf 4630814725)) (lf 106113677910169) (lf 68723570745373) (lf 105180088500219139439820828)) (node (node (lf 5436088337) (lf 3244349) (lf 5436088337) (lf 5436088337)) (lf 10846928735012546469922) (lf 1153027620231119008) (lf 141302345441441)) (node (node (lf 87421443301523) (lf 139648446742556) (lf 87421443301523) (lf 87421443301523)) (lf 2213825486369090469900) (lf 15705260236) (lf 1007723)) (node (lf 51131384602653) (lf 3959840787) (lf 9002984002601856041108) (lf 1859795))) (node (node (node (lf 40134925950981) (lf 3326211) (lf 40134925950981) (lf 40134925950981)) (lf 3422855203) (lf 34638576148511) (lf 121510330736797)) (node (node (lf 1812111379) (lf 3162443) (lf 1812111379) (lf 1812111379)) (lf 26940786663461) (lf 125908377215173) (lf 15369789603)) (node (node (lf 18143619768329) (lf 1490998) (lf 18143619768329) (lf 18143619768329)) (lf 4228243499) (lf 14832738445) (lf 1024077)) (node (lf 990878240020267148) (lf 4353710854812276670486) (lf 9076770979996205891734) (lf 7986798679))) (node (node (node (lf 110512261243017) (lf 3195157) (lf 110512261243017) (lf 110512261243017)) (lf 24741763391523) (lf 140200686117039) (lf 12913288357932669026334)) (node (node (lf 46731190509587) (lf 3342687) (lf 46731190509587) (lf 46731190509587)) (lf 101716168319113) (lf 14362935495) (lf 1099005867796758692)) (node (node (lf 6789122479188201341064) (lf 117660227125306) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1450033) (lf 123159329734800) (lf 13503584176538450182190)) (node (lf 12819112095) (lf 106115288719513) (lf 1008925627771322520) (lf 8255266875)))) (node (node (node (node (lf 1204357) (lf 572022031244836926) (lf 1204357) (lf 1204357)) (lf 53328528777233) (lf 104466155454618) (lf 51133398294557)) (node (node (lf 148437157003280) (lf 3326245) (lf 148437157003280) (lf 148437157003280)) (lf 1026915284316102788) (lf 35738289045536) (lf 436900847076114464)) (node (node (lf 17044108140563) (lf 92369446043676) (lf 17044108140563) (lf 17044108140563)) (lf 129204361715875) (lf 8560262142083443769540) (lf 9076870068535266164902)) (node (node (lf 120409073901723) (lf 139652204838996) (lf 120409073901723) (lf 120409073901723)) (lf 97318390276241) (lf 46734747664404) (lf 1007667))) (node (node (node (lf 11074084997) (lf 141304291885280) (lf 11074084997) (lf 11074084997)) (lf 106113677893785) (lf 11658900736126696652828) (lf 139103322218715)) (node (node (lf 10805715085) (lf 3211583) (lf 10805715085) (lf 10805715085)) (lf 100616656707747) (lf 1613893) (lf 9445746397715736690848)) (node (node (lf 118208171548823) (lf 109962437656616) (lf 118208171548823) (lf 118208171548823)) (lf 97318390243469) (lf 663629) (lf 7449960491)) (node (lf 3394345040695296950284) (lf 12282388627) (lf 47834326425623) (lf 16980549861))) (node (node (node (lf 40134926082057) (lf 3227913) (lf 40134926082057) (lf 40134926082057)) (lf 6644129827) (lf 69823216672815) (lf 8265136760400524181660)) (node (node (lf 10134659219) (lf 3293515) (lf 10134659219) (lf 10134659219)) (lf 22542538801160) (lf 117111747289221) (lf 1053968771944571042)) (node (node (lf 17593863946248) (lf 1736788) (lf 17593863946248) (lf 17593863946248)) (lf 7449600047) (lf 5436448841) (lf 8389435437)) (node (lf 2214846487) (lf 105015642841239) (lf 119311441764553) (lf 17114783959))) (node (node (node (lf 24740957888517) (lf 3162391) (lf 24740957888517) (lf 24740957888517)) (lf 55528357437477) (lf 140200551866551) (lf 140202833862871)) (node (node (lf 46731190509573) (lf 3178861) (lf 46731190509573) (lf 46731190509573)) (lf 8560118009301034123428) (lf 44535120453701) (lf 531485236082262086)) (node (node (lf 7969822190145161576584) (lf 138550948364346) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3288719401) (lf 5704933395) (lf 140203773452463)) (node (lf 14966579355) (lf 105565532897432) (lf 8255168603) (lf 68727664771132)))) (node (node (node (node (lf 1089541) (lf 141304358756543) (lf 1089541) (lf 1089541)) (lf 53330676293657) (lf 35738222026781) (lf 53332555767837)) (node (node (lf 11678236816) (lf 3162411) (lf 11678236816) (lf 11678236816)) (lf 56627600613411) (lf 141300197744825) (lf 53332488618016)) (node (node (lf 47830836387863) (lf 102265050841116) (lf 47830836387863) (lf 47830836387863)) (lf 1053937981860438178) (lf 8560262142083443769480) (lf 128108608430249)) (node (node (lf 981886983952621714) (lf 139652339056726) (lf 981886983952621714) (lf 981886983952621714)) (lf 797232803100295312) (lf 119311307530437) (lf 549504032302579762))) (node (node (node (lf 13221601413) (lf 3162371) (lf 13221601413) (lf 13221601413)) (lf 123708011454621) (lf 35738356244511) (lf 139103053766813)) (node (node (lf 11879456905) (lf 3178821) (lf 11879456905) (lf 11879456905)) (lf 127005875314855) (lf 46734143692805) (lf 7181475939)) (node (node (lf 118209782210711) (lf 1409068) (lf 118209782210711) (lf 118209782210711)) (lf 96768634470540) (lf 5167947789) (lf 876645)) (node (lf 3394471143134332092428) (lf 34638307680279) (lf 531472590289027094) (lf 2023543))) (node (node (node (lf 84122371432581) (lf 3195149) (lf 84122371432581) (lf 84122371432581)) (lf 12013838499) (lf 96114251522628260181950494) (lf 53332690034719)) (node (node (lf 10403111059) (lf 3342673) (lf 10403111059) (lf 10403111059)) (lf 101716168335525) (lf 1026932878649892996) (lf 55531981545509)) (node (node (lf 101715094462613) (lf 1884262) (lf 101715094462613) (lf 101715094462613)) (lf 16040468655) (lf 5436416017) (lf 7449960551)) (node (lf 4228112411) (lf 135801968320663) (lf 119311441666201) (lf 16577650871))) (node (node (node (lf 95117487743109) (lf 3326231) (lf 95117487743109) (lf 95117487743109)) (lf 88255274378863047984037892) (lf 140200551833759) (lf 140202699612319)) (node (node (lf 117108257235091) (lf 3211631) (lf 117108257235091) (lf 117108257235091)) (lf 8560118009301034107016) (lf 43985364631620) (lf 131407277777123)) (node (node (lf 32437539397651) (lf 123158187999296) (lf 32437539397651) (lf 32437539397651)) (lf 35737416605713) (lf 14698586323) (lf 139654017630382)) (node (lf 8191210140627843104918) (lf 34638710399027) (lf 14967087323) (lf 140754468896988)))) (node (node (node (node (lf 4630585349) (lf 1153061708850118846) (lf 4630585349) (lf 4630585349)) (lf 87046201075363972919820304) (lf 68723570860061) (lf 68725718556749)) (node (node (lf 2214731785) (lf 3211569) (lf 2214731785) (lf 2214731785)) (lf 30239724199971) (lf 141300197695649) (lf 123709890961617)) (node (node (lf 47832447049751) (lf 123155772080156) (lf 47832447049751) (lf 47832447049751)) (lf 1417261) (lf 181426532859980) (lf 128108541313192)) (node (node (lf 15944730714125) (lf 139653412798566) (lf 15944730714125) (lf 15944730714125)) (lf 3959873587) (lf 121510330671253) (lf 2007219))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123708011454609) (lf 69823350956087) (lf 139103322218701)) (node (node (lf 14027202705) (lf 3211591) (lf 14027202705) (lf 14027202705)) (lf 819750800968704162) (lf 11953940561512800755716) (lf 7181459491)) (node (node (lf 963870386419851410) (lf 117659287601196) (lf 963870386419851410) (lf 963870386419851410)) (lf 3288719403) (lf 14832771277) (lf 8389484589)) (node (lf 121506572230797) (lf 531458844581576742) (lf 122609976631447) (lf 974903))) (node (node (node (lf 110512261111941) (lf 3244303) (lf 110512261111941) (lf 110512261111941)) (lf 12013887651) (lf 140200686117051) (lf 69825364451415)) (node (node (lf 7748434236364146507923) (lf 3211615) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 128104984289447) (lf 179226167279687) (lf 1099005867797004452)) (node (node (lf 88520954912905) (lf 109963377180726) (lf 88520954912905) (lf 88520954912905)) (lf 12819226791) (lf 123709085556881) (lf 8523735087)) (node (lf 6375858207) (lf 9076626847213796245654) (lf 123709622395033) (lf 8389615675))) (node (node (node (lf 112710479093893) (lf 3326235) (lf 112710479093893) (lf 112710479093893)) (lf 125905692565667) (lf 1581121) (lf 1144037465621446814)) (node (node (lf 117108257235077) (lf 3252619) (lf 117108257235077) (lf 117108257235077)) (lf 10994736881380318609451) (lf 114912455614661) (lf 128108608413863)) (node (node (lf 10404369013426501148690) (lf 125357748158536) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4362477609) (lf 14698569875) (lf 663601)) (node (lf 53328528793629) (lf 4501284810151336230938) (lf 14967070875) (lf 69827243663455))))) (node (node (node (node (node (lf 286725) (lf 572024230805094462) (lf 286725) (lf 286725)) (lf 35736342732825) (lf 105015911211163) (lf 68725987057755)) (node (node (lf 253969) (lf 3195173) (lf 253969) (lf 253969)) (lf 774711505958748292) (lf 35738289143856) (lf 53332689952801)) (node (node (lf 954848892909928580) (lf 102264782405656) (lf 954848892909928580) (lf 954848892909928580)) (lf 129204227498147) (lf 114912455598217) (lf 9076870068535266394278)) (node (node (lf 120407060603027) (lf 123159530176596) (lf 120407060603027) (lf 120407060603027)) (lf 106114751783085) (lf 51132995510293) (lf 974899))) (node (node (node (lf 2508919334607006007301) (lf 141304359002305) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 123705863954585) (lf 11658630518499585654812) (lf 105181121531399715726917660)) (node (node (lf 5436219409) (lf 3277117) (lf 5436219409) (lf 5436219409)) (lf 10847144907794660253730) (lf 1153027620231053472) (lf 8302034753247350751392)) (node (node (lf 100615582834835) (lf 1376296) (lf 100615582834835) (lf 100615582834835)) (lf 97318390292645) (lf 1679437) (lf 876587)) (node (lf 33537050976269) (lf 11289668611578869858322) (lf 9003002017000365523092) (lf 1859763))) (node (node (node (lf 22541666230281) (lf 3350935) (lf 22541666230281) (lf 22541666230281)) (lf 6644080675) (lf 69823216705591) (lf 139103053717661)) (node (node (lf 3422724115) (lf 3195211) (lf 3422724115) (lf 3422724115)) (lf 26940786663433) (lf 117111478853765) (lf 15772475619)) (node (node (lf 18143619751945) (lf 1523770) (lf 18143619751945) (lf 18143619751945)) (lf 7449468971) (lf 990906280989720716) (lf 1024045)) (node (lf 990879889489035404) (lf 105015777091751) (lf 9076798002144061472918) (lf 7986798647))) (node (node (node (lf 900803498022609028) (lf 3227925) (lf 900803498022609028) (lf 900803498022609028)) (lf 55528088969251) (lf 140200686117023) (lf 12913288357382577635358)) (node (node (lf 15944596496389) (lf 3228003) (lf 15944596496389) (lf 15944596496389)) (lf 128105521160357) (lf 15436677319) (lf 1892455)) (node (node (lf 7969714099905612644488) (lf 123157785346106) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737416622125) (lf 1728595) (lf 140203773485287)) (node (lf 14966595743) (lf 101717107875993) (lf 1794139) (lf 8255135803)))) (node (node (node (node (lf 1335429) (lf 141304358953151) (lf 1335429) (lf 1335429)) (lf 53330676293661) (lf 104466155389082) (lf 68725718605853)) (node (node (lf 1302673) (lf 3211559) (lf 1302673) (lf 1302673)) (lf 1368103) (lf 35738154827808) (lf 53332622934048)) (node (node (lf 30238247673875) (lf 94568469331996) (lf 30238247673875) (lf 30238247673875)) (lf 129205167055019) (lf 7969930299079227113608) (lf 9076870067985174806694)) (node (node (lf 120409073868947) (lf 125358687682646) (lf 120409073868947) (lf 120409073868947)) (lf 106114751766673) (lf 414377900465750036) (lf 811091))) (node (node (node (lf 13221568645) (lf 141304291885248) (lf 13221568645) (lf 13221568645)) (lf 123705863938201) (lf 1564735) (lf 123709890977949)) (node (node (lf 11879456909) (lf 3277119) (lf 11879456909) (lf 11879456909)) (lf 127004935774371) (lf 46734412161093) (lf 9445746396616225063072)) (node (node (lf 118209782161559) (lf 116559507521576) (lf 118209782161559) (lf 118209782161559)) (lf 792728653582860428) (lf 5436448781) (lf 16040943787)) (node (lf 3394471143134332141588) (lf 12550824099) (lf 52232641372183) (lf 16980549845))) (node (node (node (lf 9740061028098951421956) (lf 3293449) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 3615787041520735256611) (lf 69823216672799) (lf 1826911)) (node (node (lf 10403094675) (lf 3342667) (lf 10403094675) (lf 10403094675)) (lf 26391030841352) (lf 125908377182341) (lf 1876069)) (node (node (lf 17593863929864) (lf 1753174) (lf 17593863929864) (lf 17593863929864)) (lf 4058562945784431853606) (lf 6510223437) (lf 8389238829)) (node (lf 4228128799) (lf 100617327796375) (lf 119311441764505) (lf 17114783927))) (node (node (node (lf 9887797121270329483268) (lf 3211543) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 55528088969221) (lf 140200551866543) (lf 123710025162911)) (node (node (lf 10182728842672787832836) (lf 3195245) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8560081976655523119240) (lf 40136939708425) (lf 531485236082262054)) (node (node (lf 7969822190145161560200) (lf 139650460008506) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4362477615) (lf 6107619411) (lf 139654017663206)) (node (lf 12819095703) (lf 101717040758936) (lf 6376087579) (lf 141304224719069)))) (node (node (node (node (lf 872488965) (lf 140204310257855) (lf 872488965) (lf 872488965)) (lf 53330676293649) (lf 68723839311931) (lf 68725987057741)) (node (node (lf 1187857) (lf 3244331) (lf 1187857) (lf 1187857)) (lf 30239724216359) (lf 141300197744817) (lf 123710025212065)) (node (node (lf 47832447000599) (lf 109961632350236) (lf 47832447000599) (lf 47832447000599)) (lf 1053944579064430763) (lf 8560262142083443753096) (lf 128108474212521)) (node (node (lf 1286173) (lf 139653010145376) (lf 1286173) (lf 1286173)) (lf 864788446912512144) (lf 121510330785989) (lf 2023669))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (lf 106113677861009) (lf 69823350956091) (lf 123709890928845)) (node (node (lf 14026940553) (lf 3195205) (lf 14026940553) (lf 14026940553)) (lf 100617059360931) (lf 55530236715013) (lf 6778806307)) (node (node (lf 819742003801809042) (lf 102266124582956) (lf 819742003801809042) (lf 819742003801809042)) (lf 95119165653132) (lf 761933) (lf 1024107)) (node (lf 88521223397517) (lf 30239992635415) (lf 531476438915268630) (lf 1040503))) (node (node (node (lf 92918464454789) (lf 3326221) (lf 92918464454789) (lf 92918464454789)) (lf 11476983971) (lf 106115691405495) (lf 69825498701911)) (node (node (lf 14161207443) (lf 3178845) (lf 14161207443) (lf 14161207443)) (lf 92919941079177) (lf 1026937276964839556) (lf 6778560549)) (node (node (lf 88520954929289) (lf 2064508) (lf 88520954929289) (lf 88520954929289)) (lf 11745452199) (lf 6510223377) (lf 8523735147)) (node (lf 6375596059) (lf 7010591510958326464662) (lf 123709622493385) (lf 8523849851))) (node (node (node (lf 95118293082253) (lf 3195163) (lf 95118293082253) (lf 95118293082253)) (lf 10773348923200854310916) (lf 7084410014100092207262) (lf 140202699579551)) (node (node (lf 117108525670547) (lf 3244399) (lf 117108525670547) (lf 117108525670547)) (lf 1400875) (lf 40136872591368) (lf 135805726957799)) (node (node (lf 50031738724379) (lf 138551351017536) (lf 50031738724379) (lf 50031738724379)) (lf 4362477613) (lf 14295916691) (lf 909393)) (node (lf 1318945) (lf 67624193466427) (lf 14832853203) (lf 17181941980)))) (node (node (node (node (lf 4630618117) (lf 1153061708849987774) (lf 4630618117) (lf 4630618117)) (lf 88521357631641) (lf 35738221912093) (lf 51132995575837)) (node (node (lf 3288473609) (lf 3309875) (lf 3288473609) (lf 3288473609)) (lf 56628003266595) (lf 141300197630113) (lf 141302345474265)) (node (node (lf 10256632915856673923090) (lf 125354795368476) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 33538393350181) (lf 1794253) (lf 128108407095464)) (node (node (lf 33537051025429) (lf 139654889193596) (lf 33537051025429) (lf 33537051025429)) (lf 3691405347) (lf 9003002018649834406084) (lf 2023651))) (node (node (node (lf 1122313) (lf 3260675) (lf 1122313) (lf 1122313)) (lf 8265006124671624741008) (lf 69823350956079) (lf 123709890863261)) (node (node (lf 7674638256168252833928) (lf 3227975) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1035923583082487970) (lf 11953940565911115702276) (lf 13060772241828668530722)) (node (node (lf 1253401) (lf 125355869110316) (lf 1253401) (lf 1253401)) (lf 3288719399) (lf 14027432077) (lf 1024101)) (node (lf 720662262378037388) (lf 531458844581576726) (lf 9076798002144061571270) (lf 8523800679))) (node (node (node (lf 92919001391241) (lf 3260687) (lf 92919001391241) (lf 92919001391241)) (lf 15235113123) (lf 106115691372719) (lf 69825364451359)) (node (node (lf 1220629) (lf 3244383) (lf 1220629) (lf 1220629)) (lf 128104447402121) (lf 179227241021511) (lf 1044961022799544484)) (node (node (lf 119309428007061) (lf 117659958689846) (lf 119309428007061) (lf 119309428007061)) (lf 16040452263) (lf 123709085524113) (lf 69826438324327)) (node (lf 3468267126628559306774) (lf 9076653869361651826838) (lf 1008925627905638600) (lf 8523833451))) (node (node (node (lf 112711552835717) (lf 3178785) (lf 112711552835717) (lf 112711552835717)) (lf 95119098552453) (lf 35738356260913) (lf 1144036915530088606)) (node (node (lf 117108525670533) (lf 3187075) (lf 117108525670533) (lf 117108525670533)) (lf 96218878664867) (lf 110514274869385) (lf 131407143526599)) (node (node (lf 87421711769747) (lf 126457259802696) (lf 87421711769747) (lf 87421711769747)) (lf 3288670225) (lf 981902380739747986) (lf 7382630448)) (node (lf 35736342749209) (lf 4501284810151336165402) (lf 14698569883) (lf 69827243663423))))) (node (node (node (node (node (lf 286739) (lf 572024230804963390) (lf 286739) (lf 286739)) (lf 53328528777241) (lf 102816351084699) (lf 53332555816989)) (node (node (lf 385041) (lf 3227941) (lf 385041) (lf 385041)) (lf 1026915284316102818) (lf 35738289143840) (lf 53332555735073)) (node (node (lf 954848893111279748) (lf 138548666662936) (lf 954848893111279748) (lf 954848893111279748)) (lf 129205167038635) (lf 119310502109321) (lf 8781695141208057757862)) (node (node (lf 120409073885339) (lf 126458065109076) (lf 120409073885339) (lf 120409073885339)) (lf 106114751783081) (lf 50583239802948) (lf 1007715))) (node (node (node (lf 9463472261) (lf 141304358772929) (lf 9463472261) (lf 9463472261)) (lf 123708011454623) (lf 11658900736126696767516) (lf 105181121517887267174711324)) (node (node (lf 2951695242168969035784) (lf 3309885) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 10847144912193109418018) (lf 9445602264933327044768) (lf 9445746397716005191840)) (node (node (lf 118207768879251) (lf 100066832859176) (lf 118207768879251) (lf 118207768879251)) (lf 97318390292621) (lf 5436448837) (lf 7449960547)) (node (lf 51131384569877) (lf 12550856883) (lf 9003002018649834291348) (lf 1728691))) (node (node (node (lf 40133852274697) (lf 3178761) (lf 40133852274697) (lf 40133852274697)) (lf 2886000675) (lf 69823216705583) (lf 139103053652125)) (node (node (lf 1812127763) (lf 3244363) (lf 1812127763) (lf 1812127763)) (lf 26940786647049) (lf 125907571875973) (lf 15504007331)) (node (node (lf 17593863946260) (lf 1572928) (lf 17593863946260) (lf 17593863946260)) (lf 4228243495) (lf 1712209) (lf 630829)) (node (lf 1302559) (lf 105015777091735) (lf 9076798001593970114710) (lf 7986667575))) (node (node (node (lf 900812294115631236) (lf 3277077) (lf 900812294115631236) (lf 900812294115631236)) (lf 55528357404707) (lf 105015911309487) (lf 123710025195735)) (node (node (lf 46731190542357) (lf 3309923) (lf 46731190542357) (lf 46731190542357)) (lf 128104447385737) (lf 15436792007) (lf 61029808365639)) (node (node (lf 7969822190145161576596) (lf 125356808634426) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3288719405) (lf 5839167571) (lf 131407411994799)) (node (lf 10671579287) (lf 106115288604825) (lf 6376104027) (lf 2072701)))) (node (node (node (node (lf 1335443) (lf 141304358887647) (lf 1335443) (lf 1335443)) (lf 35736342700049) (lf 102816283967642) (lf 53332555767885)) (node (node (lf 1433745) (lf 3227943) (lf 1433745) (lf 1433745)) (lf 25841275035683) (lf 106115691389105) (lf 436900847076114464)) (node (node (lf 47830433718291) (lf 1277980) (lf 47830433718291) (lf 47830433718291)) (lf 129205167022243) (lf 8560226109437932765320) (lf 128108608659657)) (node (node (lf 837756402579759250) (lf 126458199326806) (lf 837756402579759250) (lf 837756402579759250)) (lf 106114751733905) (lf 50583239688212) (lf 811059))) (node (node (node (lf 10000375941) (lf 141304291655872) (lf 10000375941) (lf 10000375941)) (lf 106113677893777) (lf 35738356244535) (lf 139103053766869)) (node (node (lf 14026940557) (lf 3326271) (lf 14026940557) (lf 14026940557)) (lf 100617059377319) (lf 55530505183301) (lf 1859683)) (node (node (lf 100615985488019) (lf 117659019165736) (lf 100615985488019) (lf 100615985488019)) (lf 96768634470564) (lf 6241755205) (lf 15772442795)) (node (lf 3394471143134332141580) (lf 12550824083) (lf 531476438915366982) (lf 16443547861))) (node (node (node (lf 9740205143287027277828) (lf 3326217) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 11208532131) (lf 96111964126363120197550110) (lf 53332690034775)) (node (node (lf 12013707411) (lf 3178833) (lf 12013707411) (lf 12013707411)) (lf 26391030824968) (lf 1026937276964864197) (lf 6778806341)) (node (node (lf 88520954929301) (lf 1835104) (lf 88520954929301) (lf 88520954929301)) (lf 11879702695) (lf 6510223433) (lf 13429788190295175299116)) (node (lf 6375612447) (lf 105015642742935) (lf 123709622509769) (lf 16577781975))) (node (node (node (lf 9887797121271134789636) (lf 3227927) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 55528357404677) (lf 140200551866527) (lf 140202833862815)) (node (node (lf 10182981046450943836164) (lf 3244397) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8560118005452542083208) (lf 44535120453641) (lf 531481387455791142)) (node (node (lf 1269787) (lf 116561118134336) (lf 1269787) (lf 1269787)) (lf 35737416605737) (lf 5839151123) (lf 131407344877742)) (node (lf 14966579351) (lf 105565532782744) (lf 6107586587) (lf 140754468896988)))) (node (node (node (node (lf 1409359877) (lf 140203773386943) (lf 1409359877) (lf 1409359877)) (lf 87045020344130017658339344) (lf 33539064438813) (lf 53332555702301)) (node (node (lf 1140957193) (lf 3309867) (lf 1140957193) (lf 1140957193)) (lf 56628003282983) (lf 141300197744801) (lf 141302345490649)) (node (node (lf 30238650327059) (lf 116558702215196) (lf 30238650327059) (lf 30238650327059)) (lf 1053944578930204834) (lf 745549) (lf 128108541542600)) (node (node (lf 18143888236565) (lf 138553766936676) (lf 18143888236565) (lf 18143888236565)) (lf 864788446778294416) (lf 117112149942421) (lf 2007267))) (node (node (node (lf 13221666949) (lf 3195139) (lf 13221666949) (lf 13221666949)) (lf 123705863905425) (lf 35738356211759) (lf 139103322218709)) (node (node (lf 11879587985) (lf 3227973) (lf 11879587985) (lf 11879587985)) (lf 127005875298467) (lf 55531042086981) (lf 7181492323)) (node (node (lf 963857191877664914) (lf 109962706092076) (lf 963857191877664914) (lf 963857191877664914)) (lf 96768634421388) (lf 630797) (lf 876589)) (node (lf 121506840682651) (lf 34638307581975) (lf 122610110882003) (lf 974951))) (node (node (node (lf 92919001325701) (lf 3162383) (lf 92919001325701) (lf 92919001325701)) (lf 12013854883) (lf 106115691405487) (lf 53332690001951)) (node (node (lf 12013756563) (lf 3277149) (lf 12013756563) (lf 12013756563)) (lf 101716705222823) (lf 1630279) (lf 55531914428452)) (node (node (lf 101715631349911) (lf 2080894) (lf 101715631349911) (lf 101715631349911)) (lf 12819226795) (lf 12396644407632368042000) (lf 8523735143)) (node (lf 4228112407) (lf 9076653869361651925158) (lf 123709622493337) (lf 8389615723))) (node (node (node (lf 112711552868493) (lf 3244315) (lf 112711552868493) (lf 112711552868493)) (lf 95119098552483) (lf 9371810785588751483038) (lf 1008928926708973726)) (node (node (lf 86321931657349) (lf 3285391) (lf 86321931657349) (lf 86321931657349)) (lf 32438747488291) (lf 43985364631560) (lf 131407277777095)) (node (node (lf 10404224882845128286226) (lf 139650862661696) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3288702993) (lf 14698602707) (lf 909361)) (node (lf 18144022470681) (lf 2287666513556575436826) (lf 14832853147) (lf 16980541660)))) (node (node (node (node (lf 2483200005) (lf 1153061708313116862) (lf 2483200005) (lf 2483200005)) (lf 106113677910173) (lf 68723839311917) (lf 68725718556701)) (node (node (lf 5435957257) (lf 3178813) (lf 5435957257) (lf 5435957257)) (lf 56628540137507) (lf 869299194036617376) (lf 141302345474257)) (node (node (lf 10256777031044749778962) (lf 126454307012636) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3288703013) (lf 1925325) (lf 1925227)) (node (lf 33537319477269) (lf 3691405331) (lf 8117540287063797563540) (lf 2023635))) (node (node (node (lf 22541666164741) (lf 3285391) (lf 22541666164741) (lf 22541666164741)) (lf 1335331) (lf 69823350956063) (lf 139103322218653)) (node (node (lf 1204243) (lf 3260743) (lf 1204243) (lf 1204243)) (lf 1035927981531652258) (lf 125907840344261) (lf 15504023779)) (node (node (lf 18143619768341) (lf 138550008840236) (lf 18143619768341) (lf 18143619768341)) (lf 4228259887) (lf 14832738501) (lf 827469)) (node (lf 990879889489084564) (lf 531454995955236886) (lf 8191327264458147414166) (lf 8523800663))) (node (node (node (lf 110511187435657) (lf 3293455) (lf 110511187435657) (lf 110511187435657)) (lf 8338730055520019054755) (lf 106115691372703) (lf 69825364418591)) (node (node (lf 15944596496403) (lf 3277151) (lf 15944596496403) (lf 15944596496403)) (lf 97318121808009) (lf 179227241136199) (lf 9003056068993060733092)) (node (node (lf 119309428072601) (lf 109963645616186) (lf 119309428072601) (lf 119309428072601)) (lf 16040583343) (lf 123159329734856) (lf 69826438324271)) (node (lf 10805829787) (lf 9076653868811560468630) (lf 1008925627905638552) (lf 8523833435))) (node (node (node (lf 112711552966797) (lf 3211553) (lf 112711552966797) (lf 112711552966797)) (lf 125905692598437) (lf 35738356260897) (lf 1843297)) (node (node (lf 702645114753925252) (lf 3219847) (lf 702645114753925252) (lf 702645114753925252)) (lf 102816082665643) (lf 128107132035271) (lf 131407143526567)) (node (node (lf 102815008792731) (lf 138551887888456) (lf 102815008792731) (lf 102815008792731)) (lf 4362477585) (lf 1744981) (lf 1007735)) (node (lf 53328528793625) (lf 4501275802401721630746) (lf 999920078253867162) (lf 69827243532351))))) (node (node (node (node (node (lf 141839281831940) (lf 572024230268092478) (lf 141839281831940) (lf 141839281831940)) (lf 35736342732817) (lf 104466155454634) (lf 68725718605909)) (node (node (lf 385055) (lf 3309861) (lf 385055) (lf 385055)) (lf 1026913085091496068) (lf 292768064666468384) (lf 53332622934096)) (node (node (lf 1237015) (lf 139648178307096) (lf 1237015) (lf 1237015)) (lf 102816082649251) (lf 128107668971721) (lf 9076843046387410583718)) (node (node (lf 102815008776339) (lf 138552693194836) (lf 102815008776339) (lf 102815008776339)) (lf 106114751766697) (lf 50583239802900) (lf 1007699))) (node (node (node (lf 10000343173) (lf 141304224555201) (lf 10000343173) (lf 10000343173)) (lf 88521223381137) (lf 11658900734477227884572) (lf 123709890978005)) (node (node (lf 9731940489) (lf 3326269) (lf 9731940489) (lf 9731940489)) (lf 96218610196643) (lf 1153027619828400288) (lf 9445746397716005126304)) (node (node (lf 100615985504407) (lf 102265856147496) (lf 100615985504407) (lf 100615985504407)) (lf 95119232770189) (lf 6241787981) (lf 8255299691)) (node (lf 2213753419977885646860) (lf 12282388643) (lf 1761367) (lf 1108019663920054450))) (node (node (node (lf 40134926016521) (lf 3211529) (lf 40134926016521) (lf 40134926016521)) (lf 6644097059) (lf 69823216705567) (lf 9298167940976811344076)) (node (node (lf 3422740499) (lf 3260747) (lf 3422740499) (lf 3422740499)) (lf 26391030841380) (lf 125908377247941) (lf 15772442787)) (node (node (lf 13745371906056) (lf 1638472) (lf 13745371906056) (lf 13745371906056)) (lf 7449468967) (lf 53331750395977) (lf 8389435469)) (node (lf 2214846491) (lf 105015642841255) (lf 123709622509781) (lf 17114783975))) (node (node (node (lf 1155085) (lf 3326229) (lf 1155085) (lf 1155085)) (lf 24741763391493) (lf 105015911309471) (lf 140202833862875)) (node (node (lf 46730922074117) (lf 3342691) (lf 46730922074117) (lf 46730922074117)) (lf 6789194545579406164104) (lf 1646665) (lf 61029808136231)) (node (node (lf 7969822186296669536392) (lf 126456320278586) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737416622121) (lf 6107603027) (lf 140203773485231)) (node (lf 12819095707) (lf 105565532897448) (lf 6241869851) (lf 8389369917)))) (node (node (node (node (lf 10872832132) (lf 141304358887615) (lf 10872832132) (lf 10872832132)) (lf 53328528744465) (lf 35738222026797) (lf 68725987057749)) (node (node (lf 1433759) (lf 3309863) (lf 1433759) (lf 1433759)) (lf 30239321546787) (lf 106115691389089) (lf 53332622835744)) (node (node (lf 30238650343447) (lf 100066027552796) (lf 30238650343447) (lf 30238650343447)) (lf 837765199746654370) (lf 8560262138234951729288) (lf 128108608659625)) (node (node (lf 981871590655615122) (lf 138552827412566) (lf 981871590655615122) (lf 981871590655615122)) (lf 864788446912544936) (lf 121510599237843) (lf 679987))) (node (node (node (lf 11074117765) (lf 141304157438144) (lf 11074117765) (lf 11074117765)) (lf 123705863938193) (lf 35738356244527) (lf 121510733455517)) (node (node (lf 10805715081) (lf 3350935) (lf 10805715081) (lf 10805715081)) (lf 127005338443943) (lf 55531042054213) (lf 6913040483)) (node (node (lf 118209782145171) (lf 138549740404776) (lf 118209782145171) (lf 118209782145171)) (lf 792728653582860428) (lf 630853) (lf 130857656139946)) (node (lf 3394471141484863324172) (lf 1499191) (lf 531476438915366934) (lf 138554908639444))) (node (node (node (lf 9740205152083120300036) (lf 3178765) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 11476967587) (lf 96114251527134608856825886) (lf 69825498701915)) (node (node (lf 14161191059) (lf 3211601) (lf 14161191059) (lf 14161191059)) (lf 97318121824421) (lf 954875284611965060) (lf 6778806309)) (node (node (lf 84122774184073) (lf 1867876) (lf 84122774184073) (lf 84122774184073)) (lf 12819243183) (lf 53331750363153) (lf 1957999)) (node (lf 2080595991) (lf 135802505322647) (lf 123709622509721) (lf 16577781943))) (node (node (node (lf 86321394720901) (lf 3277079) (lf 86321394720901) (lf 86321394720901)) (lf 10773096719422698307588) (lf 140200551833775) (lf 140202699612375)) (node (node (lf 86321931657363) (lf 3260781) (lf 86321931657363) (lf 86321931657363)) (lf 8560118009301034123400) (lf 44535120437257) (lf 531485236082032678)) (node (node (lf 32437673631771) (lf 117660629778496) (lf 32437673631771) (lf 32437673631771)) (lf 3288703017) (lf 14430150867) (lf 139654017663150)) (node (lf 14966841503) (lf 1531963) (lf 4501428942933745877018) (lf 17181942004)))) (node (node (node (node (lf 2483101701) (lf 1153061708850118878) (lf 2483101701) (lf 2483101701)) (lf 87046200935750735069642768) (lf 68723570860077) (lf 68725987057693)) (node (node (lf 2214731789) (lf 3178801) (lf 2214731789) (lf 2214731789)) (lf 56628540153895) (lf 141300197695665) (lf 123710025179297)) (node (node (lf 47832446984211) (lf 117658213859356) (lf 47832446984211) (lf 47832446984211)) (lf 1053944579064422562) (lf 876635) (lf 128108541542568)) (node (node (lf 51129505521691) (lf 139653278580836) (lf 51129505521691) (lf 51129505521691)) (lf 1466419) (lf 119311307415701) (lf 2007251))) (node (node (node (lf 13221798021) (lf 3227907) (lf 13221798021) (lf 13221798021)) (lf 123708011454617) (lf 35738356211743) (lf 123709890928797)) (node (node (lf 14027071633) (lf 3342661) (lf 14027071633) (lf 14027071633)) (lf 127005875364007) (lf 55531042021381) (lf 6913024035)) (node (node (lf 963870386419859607) (lf 116559775957036) (lf 963870386419859607) (lf 963870386419859607)) (lf 1433647) (lf 14027432133) (lf 8389484645)) (node (lf 121506572230805) (lf 279253416822489110) (lf 122610110881943) (lf 974935))) (node (node (node (lf 110511187370117) (lf 3211535) (lf 110511187370117) (lf 110511187370117)) (lf 15235080355) (lf 106115691405471) (lf 69825498701855)) (node (node (lf 14161240211) (lf 3162463) (lf 14161240211) (lf 14161240211)) (lf 97318121824393) (lf 56630687899719) (lf 1099005867797004484)) (node (node (lf 119307817394327) (lf 102266795671606) (lf 119307817394327) (lf 119307817394327)) (lf 16040452267) (lf 123709085556937) (lf 7449927727)) (node (lf 6375596055) (lf 9076653869361651925142) (lf 119311307448473) (lf 8389615707))) (node (node (node (lf 95118293049477) (lf 3277083) (lf 95118293049477) (lf 95118293049477)) (lf 125905424130211) (lf 9371810785588483047582) (lf 1144037465621479582)) (node (node (lf 117108525703317) (lf 3342703) (lf 117108525703317) (lf 117108525703317)) (lf 10994736874783114616866) (lf 43985364615176) (lf 131407277777063)) (node (node (lf 10404368998033204142098) (lf 116561655005256) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737416572945) (lf 14430134419) (lf 7449747505)) (node (lf 35736342749213) (lf 4501284810151336230954) (lf 14967070931) (lf 2089087)))) (node (node (node (node (lf 4630683653) (lf 1148553160883421374) (lf 4630683653) (lf 4630683653)) (lf 123705863954589) (lf 68723839311901) (lf 68725718491165)) (node (node (lf 3288604689) (lf 3195197) (lf 3288604689) (lf 3288604689)) (lf 56628540203047) (lf 1153027620231119024) (lf 141302345441489)) (node (node (lf 10256777044239291965458) (lf 138548935098396) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 4094009381) (lf 1925339) (lf 909419)) (node (lf 51129505521685) (lf 3959840803) (lf 9003002018649834406036) (lf 2023603))) (node (node (node (lf 40133852209157) (lf 3293443) (lf 40133852209157) (lf 40133852209157)) (lf 2617548835) (lf 34638576148527) (lf 139103053717709)) (node (node (lf 1543675923) (lf 3342663) (lf 1543675923) (lf 1543675923)) (lf 1384489) (lf 112713432342661) (lf 15772459235)) (node (node (lf 13745439023113) (lf 139649520484396) (lf 13745439023113) (lf 13745439023113)) (lf 7449485359) (lf 13758931085) (lf 827437)) (node (lf 990879889489084556) (lf 531458844581478422) (lf 9076798002144061571222) (lf 8523800631))) (node (node (node (lf 110512261177481) (lf 3326223) (lf 110512261177481) (lf 110512261177481)) (lf 1351717) (lf 140200686117047) (lf 12913153249393756520478)) (node (node (lf 46730922074131) (lf 3318163) (lf 46730922074131) (lf 46730922074131)) (lf 128104984289445) (lf 127008023060679) (lf 1099004218327990436)) (node (node (lf 119309428007049) (lf 116560715481146) (lf 119309428007049) (lf 119309428007049)) (lf 8781505959783715651750) (lf 114912656949392) (lf 69826438291503)) (node (lf 10805829783) (lf 106115288719529) (lf 1008925627905540248) (lf 8523833403))) (node (node (node (lf 918820095555379332) (lf 3326241) (lf 918820095555379332) (lf 918820095555379332)) (lf 125905424130181) (lf 35738356162593) (lf 53332690051153)) (node (node (lf 954848893111279762) (lf 85772107743256) (lf 954848893111279762) (lf 954848893111279762)) (lf 129204361732267) (lf 128107668906183) (lf 131407143297191)) (node (node (lf 120407194837147) (lf 139651399532616) (lf 120407194837147) (lf 120407194837147)) (lf 91880723694654925561987088) (lf 51132995624981) (lf 974947)) (node (lf 53330676293663) (lf 4501284809600976371738) (lf 1810525) (lf 69826438225983))))))
set_option maxRecDepth 524288 in
private def p2479467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0c2514b998aca16125cbc78b0b021b525cac1250b7d1b6e13e86bd0db52e4e01586dc97230f5c1ea8127148d2e3e15683d4971b00cc0814b8b88561d3c4014b898be617c42dd4b87820e16ba5c2c53d0a7214225c1c7a50b7d27ae3a789ea9703117422d809094470e345114b7f8f96206a5bec46f08e202425bdc12b02d12de62b284d70b612dde02d80ba96eb0e942044b738fd22dc63c385848dc31b843ca86da96df1e042c34b6d8aca16c25b5c51f0c8d2da63e987e896cf041c2df4b65820e192c2df4b638e560c425b0c7a915a92d7e13a830106552d76180825c96b7017c1774b598ad619342d64b578fa620125a9c07316a52d563cc8a8915262d4e11381c2906323ec4188006916b23e445a4b518226051a5a7c06105dd2d360858146909323e44244b4b837a06ec2f985410c8d289e1ef8a26969317042e185750ced2d1e1c3849e968b1f645a1c6170fd1232e465851896831e742cd4b3f8c86167a59ec62d0bf92cee2a784f494530f641eb8359145116963d285a08b3b16743cb85a49673041c0a24b378aca2cd62578588966701842874b318d6a1adc4db4b2f8c1e161a596c7870b0d2cae087810b13852ca62a684f6964f0a443764b2582261f141dd4b2389ae1bb2590c38b0706024244bc37f112e022258fc2050d212c761b9848a90af215c0444b1b86e62c3258cc6af0dd12c5e1b6848a962b07a40c84b1380fa0cca588c089119a23ec42a4b0f85620f52586c20b09152c2e2b2858695e703945794b098a9a1a42583c12f07b12c162088b02918b231428c4b0384061212580c12b0b812bfe14582c695fb08440a24add8382034456e4afb8c222bda57cc6d50f16162257bc4af0b192bd609583d695e708145774af189521632577c04902952bb609583e307ad2bae38786d895d3054c1734ae785520f52572c4c70dbd2b8e2078482918f235441ec519107a231a570c07d06692b7e149843f07710c5e1a98253062d2b760f2819095b701240a34ad9898a1b7256bc30506652ace35e870f15652b5613f86d893bb088c4ee4ad38a9a13d2568c12b07b12b3e35e87cd09be1c3438349cf8f86273a566c595099d2b2e14b82c695930a5c1644289874a114c2044285850a002c1444ac781962b162fa818e958708cc1c683e509492b061208272957f022422888ab90b623d44554abd816a024255dc4c70b352ae635e84c10e1a1b7255bc7ad04fe132c36e4ab5824e0242559c2770db12ac621c8804955f1afc36b4aad81f21682555c0570986143a460c0b506a20242419c83311821462554c12b09be1702553c7550ca6201a552c3bb0772045c14f8aa3853a270a550c8fd10692a7e272871109c12a7620485f9103d2a6e04d809909112a660f485f90ced2a5e2b285ae901313cc04e84f0900f20243be8806952b1e0c3c4880495271e640398a8895230d6c1a882ee951f1efc22183ba951b158c2df4a8b8f121fa2544ca7b150f299c0484a7b85fa29ea542c385093a0d641774a8389821b5a540c8230fdd29fe26f85c494fb060450548c39186146253dc465080d29e63e583d694ef11ac236809094eb2084539c6690f92206a538c27504b929be307858c94db0c042064a6b81ee190c3d5856f0b3d29a61d28a6782fa119c2044a3188aa28c2532c65310092916204840d03c22912531c381012129863e8894a94bf1e4c3f84a5d88d20f5a52dc2ad08ca0f4a52cc5d701ee058a52bc7a10b3d29563d589fa94a717ac2f3868c94a328444a74a4f88c2118c0484a4d85de09341784a4b8c1e1a42524c45307ad291e1568090948b0d540484a4384ee0bb2520c53d0fd928fe15882ec917b23d445e4a3d89be1f342e04a3b8836122a51cc7d90fd128de3d684c10db928d615483a707b128ce22f87cb103128c622b8090944f0ab4513845b145f1e7c1ed4a2d85520e9c1e94a2b869e28a60f08090944f116c1e94a25870a0ab41774a23870a0242510c5710b3d283e3d687a10d82283c2d04a1f89be1c1a50ec86b10e723f44394a1b8f521fba50cc27d0e260baa50bc5d701e2059a50ac6110b19284e1f2894494231abc36a4a0f81e2003a506c5650b11282e2b980d892e320844b8486991f621a2504c1e9031d281e2218804940b1d5c3a88a038112146442b8a0191fa230a4ffc3d507b207ac09a49fd8f42164436e49fb8c861fc24fcc6e7058d27de2b785c093eb18444f9c20b0d1527c635e870f0e0527be0f280d1026527b6101848a93d7192c40049e98ade16fa4f3c6430fe9279614b86ea93c715bc2dd49e181e215cc2cf49df8c3a1fa24eec2350121276e01d814893b30224027885511f621124ebc7c30dd61e341de49d580e60cd242fc8bf10870224421885e93a7185c34549d184a60af24e7c29707712736254858893531f0c4d449cb866a0cc412783169393084424249c7841612124e2c5790f4d270e0038089106a23f442b4839800e20de41c8836938315d42e249bf8c5a18fc29049bd820e0eea4ddc08b011a11ca4dcc4b5136f001c28c883711f223124dac0071086210244bc85511f6225a4d9c403066126c6117821f012126be11884a2935b25744b2895f095e16124d5c24f001d26a614b86eb0f1a0ee24d3c29f0eae1baa4d2c1190caa10dc4d1c5af0f1e0eea4d0c54b0c2a1a424cfc6050c9a1a2a4cec4c10b35) (ReplayFast.packedGroup 6 0x75c0a24cbb8f661f7c2198805197a200c65d8c9b0ea6215c42d88c311ba197c585852d141932f62b385e50b0d32ee23c8cb98fee32de33e882c8da30ebc3d987df0fea1ea44a2894f104e25346518c9b0da221ac42b8043041e154c62381490d1e037c329811e8da31b4406f80e7194220d2368cc890da132d61078ca49967159c300864f0bdd32c6329894a995f15942b48aa19542047a41bc5eb106d320e3ef81d7190532b642a8857116220d42b485870b1214b425c4cab839607344024ca9976a086241bc0c5106d329e5678950994b010c1bd8553014932861cf8ca099471f7c32b8c829943098c3598b970f21327e39a8c9d8e8a230a64dc7df088a32663ac88028da31b443c7839f0742162425b88348da31b443988c9915f11b46131826b106a15a43c886d10b11326625a88c2992f1d3c3814bb985162ee264ac73d1189324e2198804992310cc6324c8f8eaa1eec4004c8d81960402645c68f0eee201a644c5670c02161a643c3d909220f72642c77b0d06201a641c4471009320625e870d0dad31fe2198b0498fb07f40a24c7b9066213a63cc4a7094211745904c778c12161a63ac42b18c931ce145810707b931c626a874f0e0131be21d843d107d31b63ef843314c929ce4a68a7312a924661088203123131ae07286110b0d31a61ac82ba98cf1f7c5324c658fbe2f92631c4df0d7a2b3c380835b0572093436c4c6186a21db262fc6010c1a232a62ec4330905316e2a785471891316635e877b0e9e1b5c3808c57895213542784a658f7a29925f2c7bb17c9315641f8c539176136a628c297189f1abc3764c4d895e2be2625c08910b6225443b82f702ee0ffa624c64f0cae280a623c043188b083c0a54c4380920b32620c14b028a010c5954c3f807a0b22546c67d040a2a3261ec5690b0d30ee2a58a029873192c61bc4d50b791ca63948007112a0bda50ec0c502ee287408e4c358f4216ea619c0490a9a2bbc27b85830d212b8e1b68ae296df110c3df8399151e30c41dc4a8d81ca052c0a2803d00862a343088c3116de0ee2546c993186230aa133c64b151901a60248ad2804703a403484b10082099c0114c3185260a3c5954c2f89621632616c85f09b930ae3df83b89853185c10581aa984f07940688138984b0dac3998a029847210c4704c218ec61b0c3974a578f2a295a60fc6ab10221a8a531c38914c530761d2830104ea0aa412e879b07b20f5409384650122016c1c482e6824303c4091812102c2296c60dc05b0121306622983e1182e12741c18b21024e305260bc38707ca127260ac3a507a60f5c3e7840706020aea609c3ad18232f142904c0f8806124c1984c0d8b7a16fc3e684e298171eb4604c6bf0f4d237e1d688de933b1eb44ce4c0791ca1022602c3a508d2101a601c053017523ee1c1838b11f53006358879097eb1e7c2044acd8d661e4247ec7ad0dbd04861d685730242061c06c48fb946202440be840a91d717d447588f98756103247ac16b02c2172c09c48ef8f321e942d148eb801e23941d6840c8e0b1c143cd870891cb062c00748e3860a148246fc3ab001d09c64188839110223143a3827091af1f145fa48af806a2b32456c8af1159229e45788a6911322bc444487f915e21fa43cc8af10f121c6457887090cf22bc4334853915e214a426c8af1099146646f85188113237c044400791be001a425c8df109520ee47a883a919323d4477485991f22162446c8f91119221647c888490db23e4436486391f2218a45dc8f91175230e47e88c2906b23f441a48b391fa23aa44fc8fd1165226e47e889e90c323f4430485191fa214242ac8fb10a9224647d889090bb23ec46b46bb91ca1aea42cc8e30d75146646485188747226c1d1408990ba022242ac855011120fe42c8088800f20fc003483b9076001a552c7c115492ea61bc8ba897230f8c5c84a89874a2a224d2c7c513492c6e20d8b1a934f1f0c4d346db8e1e1b6a59ec57116792aae2eb8aaa94f70e9453d4a5b874a296a547c399151d28961ef8a2497db11a45f64ab98f5a2ae24e8c35313a12d8e1ab8b62958f06dc5634bb3949e2094336881d17661a9a5ffc5450ef52ff63aa8bfb8d5e1baa5fccb2d0fd12fde3e684df0e012fd62b281130b5d2cce26f8b3297e721bc42dc85b01112fc608e8aa1800e2a844354bef8ef61d3c40f4bed8f96207a5f5c5690f2122ae455844c97d31e6c3c986de9403146450088d8906b20d40034be780a60b9a5f2c75510052f8e3a786ea97c3192c40f4bdf895e13c2515c0b514552f76360825c91cf04bc1eb4841800e1aec42088af11cd2f6e180840690eb0c0c12e483782ee001c41b887497b3192c4024bd78ab61a8a5eac64b0b752f4e3e8813107ad2f462a08330979f173c2df4bcd825616f25e5c06102d52f263d0872e978f0e945e2c305080d2f0e3cf84069783063c2044bbf8cba19645014bbd972e16125dacbb501112eee34384e90b592ee63a7870a976f022410a8bb590aa23ec43d4bb38a8a1d3c3bd4bb1852e1d5437745c389522e622dec5bd0f3a170a5d7c88b110723f44414bad8f9a137c2e14bab906622c25d4c36906f62e9e22788ab9156022242dc8f510b52e962d586ec9747154c1bd877a974317d4204496b8f6e1ee44ad496392c625ac3298960973f01cc0dd4b9d83e6128a5cdca4f0122)) (q (ReplayFast.packedGroup 6 0x3a086c7b3193611e41b08b21038a04342b385850b0e007c06f8d651ace012442b889f1a7904363d98c9b021a280c06f80e71acd220622f8acd135d0ca63a089310c1e1ccc39d894f1a7e036c06f80e7038606f403b80731702128c1b08b21064a0ca40bd800f047a1b041d3883104ba22041458273058d33266648948973707240eb868a959b0d841c58b9a838f10c40e38484873f0e7c56643a187422faa6bac347067e0b1a6b9c7d90832277a6b8c2730591071e0e383f89adf1ad43c84adf87322b7a6b6c399021e34526b5cadb03922bba6b4c78b0dd9359e021837b1acb347c6b1c2cd176720c45d94d5b858e0a2c1ea4d4981ce20e26a2c8c50d6620e26a1c4d50b89019e03389429a83183c5b44d1d876a0b2a64cc8c31a0232645014cf186ce10ec2414ce38f9e1b1415a870280cf019c4804cdf896e09ac57c4c338732356a033c6d112921f643a08cc908f2019c39d87e90e861ccc30e860f0c0e24c4486894d119620944aa8b6f8f66043406d80df01ce070c0de807300ee01f466f410d8f66326c4658889118634746a4810c80cf332423c87d90e821f9420b841912622434399873b0fce019c4a6882512aa1ecc64d8c3301b6037c07381c3037a01cc03b807d02da337c45f88b71196159c2f785850cb6196425c804916de0dec2a8877b09ea1d5426e4b6f96de216c654886f023e052266fc16d193626d411e800f030605ec2908b2101220bfc196825f19be111c421804306f6347a66fc39f10060ffc3ba8cf09867161c2c68d1d1a82159c2b48a03013e232c0218cdf1a3e26d2033c67d1a7e20a406d80df01ce070c0de806700e601dc03e816d196a293c6a28c330bc6159c2f785210b0a192c328864d12961f2440f8767012205ec007823d106a20c442b88b119c612e2619cd3f01ce037c4a788cb186626d45cc823d073e350c4a5800f12821f2406a818302f6034429083dd01221afc1ad82ff0e5d351669f80e70f621e043da858512a230cc2f185ef0a42192c3b1881e986720cc6a288b103fa30cc25c4cc9999225126b0c399139d357e2198b569abb110c4014d5b88860ffa10cc5670b09043646188d9119621fc68e87b3140608642228aef028a052c402803d0cbe1594506810d19d135663ae88029aaf0ddc6aac20d0915354e0fe810f02913546325872b103d352e1cc8d4b1406353e1b482930595231e3a988028c43231c3104a7988be29e26a6c1cf07f1352e021803d1a5a110421f8a029a93010c1bd814b1a3e0b3416580a104e61dec66f87550b121e3c6694d47809213d269fcc471a7e07f42c68c891a8b280c419836919c622c469e4d43851e33fc1dc83bd06d20dec0ea8a029a83161c69d8567175534fe6448bab1a7534f666f84b89a772bbc0a5858d007a12e269cc8cd0aa934de3f38af10dbd34d635e870d0db1332620983790fb23324245820d19961fa43a087331a67181c5014d3181b62732368c6d1124529fe3e68a7e9a5f1d443744d2d877230c41dd4bb3910209ca5cdcbb3173534ae106883e9a2f345c0a44d2989b21bb2693c6c10dbd349601e826b0599348e03b80389a4307ec2424d1f859a08fc1654d1d8f66312a49ec36d1279346e1a382ca9a330a9416546d18da2254a68bcc730595345622083ba9a271cc439e88c28213037c08481449a230d0c1ff4d0f8e7a1cc436988cb136a15a406f858896232c442aa46d192921b443f94d0d808608040a54d0b8f52253a684c7b7152d2b8e57189309a0f0de4682c2110915340e3dc89408da31b444a14d018896112442b4cff851e0e6c1de813f059533f60ea814499f7010c106814a8da31b444804cf984121a4267bc411138d188e66d862299eb0b1c00b82ca95c710cc5714cf380920b224c9c6010d1525d6328868a904f208c413899292e325c44ba4cc988623322678c245058d33be45a84b899db0da41a286d3058d33ae00388a499d3232c41989b51162339e1cf8acd09713396297858c99c70da40248ce18a9a0b2c1a3877a99bf00f401082cc99bb152c306868699b7161c29685888c4720f446a862291a732f442a885b11a6237432f8565141a161c296862299a7222c46c8cd305493366292869099af06842c34cd58ace05cc3048cbd0bdd334e3ef8443164a2014652ccbd0cbd318e3e6870d18c51b463688cd301b6039406f80e712aa3314486882310420fb44a6821106f2122c20781c3037a24c4244806700ee10ac216842f086232944a088570f9620d411e800f075203441eb4cd3998a11e41f68955104225341088379028a041c244842b085a25043e583d719a31e643fa4ccf83f63336218848499970d9c2178482998b25544118944951b1ea43fa46d18da22a3406d80e501ce25044868443151e2dbc660813d128a209c4a681c300ce3292546ca8d0086311c0a5820d1987251465dc82712992a363d98c4b19762a32625c7df1956320c0a24a8d8f661f7c3fb8941128a0e642218a8f16de209c40288030772042c001894d197a1d4c1498a8d1896327e64f88568da31ecc3ef86d108662c1457188030e9e24344988cc11976036c06f80e7038606f403e8077198620d46628cc983f6331e1bc8488998b326c42b4cc382da08f41cf800f07fe060c17985210e5e1e543fa4cbb8f6610cc66087df100a32fc65d4cc186ee08342444cbf83f6) (ReplayFast.packedGroup 6 0xba277fc08d00c6289277ecb8117a6024277dce9100c60bb277cc3a5055a11941ea4ef78f4a16ea77ac7551d113bce0728afa9de315dc09785c48a9f153c10986909ddf153c3474eed8d5e2c8a259c4ad096626da775c65314ca1e1c2d64ee987b207ac1ea4ee7806a133a772c7d310013b8e0838b6c9dc311a440c4edf80560b9a76ec57b0f4d3b6e03781ba9db3190431785209daf16842cf853d09a13b5610286170d213b4e156846f07a93b46174802905dd3b3e1c480531d9b09ec1784ae7874e2b9a6b4cd690b613b2e1c489d49d930164262850c9d8f254c20b89309d4f03447534ec587aa0bbc02f8b8093d7137c5fb89eb0b753b0e3aa8d7c9d831eec21d875f10053afe02c8ebd84fe0bc275dc7d317c93ae6072861d0b0d3ade2218c649d6b0d541884eb388a6127a758c7bf1a02215c32b88049d5f1ddc3754ead8f762ff2755c3a91702024409683d69d53017c178487790b621dc50181770fc20fe2753c1e502693a9607b85d70b393a8e333881a9d430e9c15a83d89d3f01940b44e9d82ca009c0b44e9b8df2138a74cc00b05753a5e01584d29d2b18745854e93874e003a143c009001a0a1a748c2e901620bb2747c7d316852c1e1d48b069d1b09fc745c277001d28be1bc848287a728bc1e94e8989ae1ef432986e90f0a2002558c7b315613a1e15c87cf05752af60ee8abc8e131f3438884df0e113a1620a83f89d071814327868a9d0317fc3484e7f8a9a1a1a6a2c6b11a8939f63aa86ea87b70f941c683851702024409383da9cf7048c50b4e3582561f442e589f68c17182c71a4e79833a06943484e778c0a193c3434bbb8c9a2eea6c9c7cf1b2528fe1f18a3e9ceb03e40074e7387c6049c0b44e7182d6077c0b34e6f867e0cec3754e6d8d7a39ae3d486d69ccf08b47334e698c623982733c21d01212b3e35e8acf1af22fda732c0310f5a14fc2674e638f521fc2730c6450a41389e22f87cb0942127c71388c09b23137c6c84a838f5a2a0a72fc09d01321a3a72ecd690b59396e0bf85fc9cb30df43a08c249caf135c2d94e55841e0522729c293051e270a728c3bd0dda041c26a85c09c8f1f0c08984d71c8d393e3c686ec9c9b0844725c60f0d1539266c488569c8f0ef4722c78f0b61390e3e1811316f1390606d814a9c7f044c0a44e3d828e38ee06f80e7106938e606f81469a3b34740a44e378c0638d63eb87e89c671fa42998603118938c6241848b1b6a10d4717c213140538b61bb8213091538ae0f681389c5319543268a029c4f078c40d4e258596355c2458483068a07ec55f4e238cb21ef43aa88009c4310ec70fc43d140538762b9800e9c371d643a98a029c33009c01982ec9c2f00ac01b82ec9c2b09ec03b83349c2703cc07d800e9c2308144e94e0f85161bba706c0470aa2381a705c7570ef5382605f811a9c0f135c27a4e058ada380e436811a9c0316fc1ec835903de11d26ffc7bb0eaa2c62393c7270f2137f63d0879b160137ee1d387cf056a0f726fcc54d0d1d37de06d85a0826717042dd81ed019204ca6fac6830ef537ce5f287850dd137c63bb8c3b0fb6200a6f7c489100e29940ff82130eb21d4c3ee8a03187614cc3434ded8b7a17045a487a503de2f4a6e5cdcb0dad378e3ed8de29bd715942d64de98876379e1b58488992b1cc464a40c7818e046a6f2c75517ca201c3ed8c489bc71f745014de1895a13c26d2c6d5007636926efc89b084d377608385bc9bb71e2c3744dd98d861e9a6ebc0f90b4200ac0b34dd58c5a167a6e9c7dd100137462618aac9877154c61d4dcf82262c943c785ae9b9b1e3c3c08d2c9b9700dc2674dc984161a326e3c54d0ef5371631687f0820b1e1c6be40ff81fe00240824dc386de310a6e0c379188536fe13c8281001d36f635e87069b77041c3258c0c9b731e942cf4db78bae16826dac4371b6707fc2424db18826250a6d7c16902ce089c0814dad906a36ae45c84d89b4f0d4c6d34bdb87562f6a6d4c3ad030210226d3c25306213696254850a94930e945244da389b2368645d88c49b3f1bac37482951b392d960a28b650d15367642f84d89b370a545014d9983be04ca6cbc03d01c6052a6cac7891005364e1f08b8107aa0f5c15b8ab49b231f4409589f69b1f0c3412e4d8d874e362e1d4800e959709a41b78aca9b130e6c1ce88349b0f044c1df4d858f5a130436e8d838f2a1e842d04d818ca61a1a6bfc297059535f63de8653100131c63de85ad18e220026bdc58d191212ac5014d7986b60ae26bbc3f9018a1c8e1fb83f90e4605dc43c88ca9acf03941018aee9acb181c3f44d4b86f227b269fc553041e292a502c5530a962812669c60f0aca1ef43298b2f0b5e04f43454cc98886319a21fc441087e20fa5b7c7970dad2b3630e8b68949f105c5b4488181b62832194c7d9021b183c3f44067928624044a486d100ce332408687d90fd2183c4a686190c0e35cc486873b0e661d0c498832912aa22041f584a1094e0e2c5274329921a24c4465847916dd04363688067199235cc486841712621f643a0810d07d6250425084a70f720e6456f8d6d08560e2c59083b9139e293c0f3828f12aa06f4402880301b61d4c65e8d4b1186311c669410d8fb21d046b9890d082e24c4194894d110225543f387330e7604342518b8100e6070c0df8331066a032c12789af8066))) (q (q (ReplayFast.packedGroup 6 0x2632765cecb151140364108816a0171c2c54f8702a0131d8c361870a9467208c5194c39820e30e2803c7b50f6e2632768c2b11da23632802c70f0d7a2adc6c687a6a00714b4278500188d20e941ee4fff837a07040ef80a904753ff62bb87a69ff7131c2904ff9840a052a7fbc6c10f4d3fd626386e094bb0e9452e4ff38076142a7f8c4c30b39389e1d287a69467389c5194983930618f448a4fef90d6047a7f3c1d5029126667f389989fdb10ac2424feb85163fa621583d29fcf1f044c84fe58cde27027f1c5ff0b3921a6035811f10d2213a2c9c7a10b261b7a7f0c6910bca198a7efc37909153f763be8b429fa315bc7e84fdb8376070c2fa81909fb32a642df4fd780fa0cac5e8803303853f565d085209df71c3c77d4fd38b3600d42cf4efb8d7a3a3456a8efa893302cc05c82ee892b126424a83d69fa317244ce4fcf806a142a7e6c82d0fe53f2e260859c9f931a2c293868e9f8f0e941ec4fc586e6103c7e1c42d09053f061088b1c9f7f082c5844fbd86fa3552576c7d1074a2bb27ddc37d09113ee604e877a9f6f084c1be848a99f3154c67c4fb5936a22fa7d9c229182d3ec6003888704dd3ebe03182e69f5b135c2d64fab80ee07027d4c41f1a953e9e2ff87f497fb0a5c5fe4025837600940324fa58aa608243474ec587aa3b141e94fa387c208a424e4fa1840a1a2a66bc19d19ad3e7e3c38c8e9f3b194c4fa4f9b8d66092a15cc25305713e6608385b29f2f185c7cac42116d13e4e09183d89f231e143754af58fa22bd27c7c42d19ed3e360268849107d30d661a870a9f1706046d483c501b13e2610988429f0f0a5c1db4f858f2216a62d486ec9f071f444f14f81817e0ef27bfc39d02160ef2615c39918553dbe31885209ecf3ba477c80909eaf07cc24443bf852e3caa0a0c14105950ede1df8783076d23e618088f91ede253a6efc30111f23dbc7b28b5e9a731f3c15a8dfb02a20f52692c7bd129532163c6877f07712f566ff8c8f09aa2f5260fcc8509112d7e18088f91ede253c69c83ab0602101c53b809311f211b45af8c051eae3dd418c83ef12a60ccc198825f06c228ac05c8923128a340c163842b090612240c98949084e250445088a30526349442d8901039a07240ff8d09129a252c31e85cf183d34e618088f906620c0447c8f6f129e3dd44a489551a7210ac5ed4d399f060d847c0825f1efe0b34163848909062a6c69c87590eaa0c0418c83ab07de08f40c98407081a079c7b383af054a377c4454d398e621ecc3bd8803190a1cf43c287dd0daa12bc4198d389f073e0413a89229f030c0447c83329eff251418088f91efb23ec1984f7b8d4e25327bcc641038523e647c8bda9eef0aac5ae4b5f94c62d7a7bacbdb11f2279c1808f6f1ee7253c7b8c73b12a5279e3d589e69edf09e41994f6d86f2248a572c27915c93dae3e98a6494db1224108890091f30c040058a6d00fa01cc2908a3114ee1b1c47c81e7151211dc1ae872e9ed32f944a84f67869e23ec23b4f658e76253a7b1c4c301f61682692cd25058e0b34147804310720e746964b3b808e2cea615c44318552dae28e8b6a94db061446f8a6c9ec3039c66f4c3d81be30f27afc37b06d231227aec7dd0c9e20047adc7730d0d3d6624c80669eaf11642034f5588aa102a7a9c63d0fe13d462b185869e9f368c3744f4d899623ba7a5c30d11f13d260c281be9e8f20141a488009e8b010c0a44f4385fa0caa7a0c18508112e562bb8b949e7f216c437811e9e7b3ba41ea825d06aa11d279dc84d117d3ce61f083d6976b2ed410b4f37952a273a5aec3ab0d8a09d45ae4f359db2167a64bc28b192d3cce0c285fc96df1e845b74dc58f56371264cc7bf193139560218e549b1f011459d4aa98fa22aa21cac6c71b1d0e3e1c7808d072937be3298dee984b0df461249eb8f9a27aa5ddc56b17753bae3de8eea93471f144d14dcf8f8a373a6c3c7c51b0d33563f18cd482430f8c0904ddb8f82376a788c27f1e21287e1ef8a1e9e071ea47814e238fba388a60ec3e318392aa62e88aa89dff0f7c77f4b4588322d12705c3691c153c2620b8942959f1c345674d658fae3592614c41f18512f9e1c48be69de31eb478443cb8f3e0f2a764c7131d913afe3898ebe9da71f2c7694b018fa22c026c7c3ab1b1d32ce3ee8cb299031af46404b078fa22c1a4b8c7d11de1209e41389709e631e4c3cd8031005e1b7a797c483091610bc109883e9a5f159c2b489b51a5d3cb612982ba9a5f22fc46584d91a5d3cae1bc82c69c93010c01e8e489e530bf42034f279ce204e2792c0af00c93c8e182840c9e4313042d04f1f8a9a13c278ec8e10cc13c6e4a38ef512953c6629b855e9e2f01c4004803700520c8c20480bb0a8606d40c74eb583de17dc33b4c0783160eb400680090a3e301c75a840c9e2b135c6edcddb0b613c4e3cd87930db13c4638984c50dc13c3e15887cf1b793aa61c68ea89e1b114c780c3a507a92f9e13d8be69d8b1f447534a1f8e221f3c15884df143e1c1c1c683851e0113fe2e284ff0b7d287e15887111d8a287a6d1c6530c9e368a762c7a30f360ac43888ec49e171c4c36b4f0989822abe3898aae9e0f03cc0074f0580fa272a781c4cb0dbe1fd435f89be9b7b1c3c6de49cd8d5a1e2c4e686dc87971e941e585c49e031e8c77e4eff944a0ab41c28eff0052) (ReplayFast.packedGroup 6 0x24327edc15b004a17442718d7702ba1f447ed907114ce1e5c2e28a990cee42a631881bc9fb705740ad87d11fb624f4853c077001d3f6e8538fdb07ba023c15d50a79fb6079c0dd50a587ba101c1a982baa1470d7480550a18ca63422830c611177925a6241848506da082c485493992d224e43a4898b18da2592777c41306512d4e40188070fa6194c4c74025928a25340128eef12aa243410590a112862d4c10585cb0ba225248308946a1430f8c15887cf1f8e04ac4a58653213e175c84b509f9bf2251a5aec3e305621f3c20d84111262250c5ae83a51ecf3f1c7b381231e772f9c0074eef804a0f8c15887cf12aa3bbc84f83e305620afc3e786e30276169c09585cb0ba22c1c82383d91d4225244a3800f08562b5400880f500aa253c0b084af03e6153427b848701363cea777c3e305621f3c777909f9296194c636901312861e1c5c38fc6a12f25243298d0918da041c7e389429ddf0f8c15887cf02562c1c8238fc71d42420c777800ea027194c15887cf14ca2004215874f07aa1e8c8054eef84f603d402a901305cd00960128944818f08247774025929a1b8c1d7813b004a139c2e885d712aa248c4a589490ca6159484d8d0909b622e445f88bb10e2031c84e81ff0426425c6788c54a13b1a2c7e486011185031e3ed8d7d14ca1c9421e80c70f2136ce21e8db2a137194c6f550998ca629947758b990d0e1f6c3ee84db0a4a368284bc56503fe11f47048a651912336c2c7c7db11890096012858f212b2554849c953121a424630b908f883e2da2846c4331285163e012858f12aa41e64a1890d086633da2c7c0250f9e0e942c7890ca0ef106c1b68b0c8b1f41bc4a487ab0b1e338a837c94720d3082c830c6111611415e41f8c6f06ce1222828c36d058d163e3d5862d0c7e163c8344d1b8bfe338e41687f09697194c2a786870d16151c24081ff08fa299477588071bc613b468d4025804a2d2c671895492d3263c636896896972d2c012895512a625243e985cb1296194c7b58d7d1e8e10f48168b690c06184c38f904d9f6e280a816cb6b08fa413478fc0f7201d24e649c8c6d1265338e4a189490b962d4e636894a96970094571c94914ab20b452a493792ee024449b8b530c62191429088e30d8640b4397493d92462b8c4a1402592aa15f42ed812b19c641e483b8ce30f9e15f42ed812b16961e6482b802502be24f2671c57d0bb604ac83c8b4b20c21ea43e7857d0bb604ac3cc905720a23c7c6fd842b12861f7c401874f0e36338a828c7cf07b20f5c0b082b720dd3c7e83087a90f9e15f42ed812b0f32415c0af90511aee13544a3894f095e3c7a828c00f0f52169c2be86e3211a248c6789050a11b1ea43cc87cf1246420c03b81c31fb606ec32281e7099a0f7401c828b04be3db416350618f9e15f42ed812b0f32415c83c9060a0c719dc2e250618f521e643ca812b20c6377c1429060a0c71e64095905f02c2418c543508b8302003a82fc7970f323e2c00787a90f321e542be8a8700de417c0e182850c6219142908305178e0cc4397842b06c21d3c60f4b4b8afa176c0958b4b20f3056c07780f5001e3a863e78ea0969741e40ae815f20e241dc49ec57d0bb604ac5a58ddf1bf610ac5b58d41090624f44974b6b92a610744984b4ba0e61f3c2be8b4b0bb604ac5b54aff87ba097c57f4b6b874a15f44a3800f12a6183c20e8a87126201bc5a981bb16d617d4290853d0072097c1408bbd129d42263ef8942a10f1484842c6450fe9420e4a1840f126141464a78947128612bc3ef8433194620142418485013e1a0c82850818c8a41fe03c81c2977b12bc5de8af6a0fb12c42c2507b83fe1a2a83cd071004a0e9483bd07320eb36c44a950739a82254a012c57d0bb604ac3e7906d07b20f5c0b082b7056a009423a857d08ce2d2c0488051001d41c641687eea0df11d4012c08b03ce0092831c051014e418c007506d82ae4152835c3a50f9e377c544906700e6089c5a981bb0c6219140c0857b20d33764290506781de40a25a5c3a50246060406c9057169541962b88f32a0c706040dd4a7d874a048c53e5061856a09746fd83950806416282fc22720bd2a1e82d8a86a0bf0144037905d838600e432284cca0b71f3c15b846507b9416673481bca0af057482ac227145135de2bb812f01b22a644b84d4d9a9a35da7ecc3a90aee04bc7ec80d8a04f1b148134d259a4a2552829c18101b1410e279880900952b0e56190431035375e09585cb1bae003a56ac7990f462b546c64f3b89e213dc26e8f3b0095414661684f0a09f15bc3d585bf0c96167c826c5ff0d15412e07a80512093089c0b14aad8f5a2ab27fec3a91ff940561f182b1202a36341ec504787c60ac41e94aad89962ab2822c2b107b5410e3398090a0830ac41ed82eea07f19bc40f503d89960a0447e503b84660884048503982562922691c0f51a4540de3d4827d0db1306e0b2816b0252306a81ac43506d6120a819c227012140c61828c20a05f1df4086502d8e9e405a815c769201540a607a800ea04f0ad4383502596fa2e42521c2a91485408e6058ffaa04303d480fc05102d5407602e9018a03701740485019844e05aa80bc3791b8d405602a83e305620f4c1ec8ed11c32404e515816095ab1c3c56a501180aa3a740b38a2b00660b9a807cb53151126664cc87bb0f7a)) (q (ReplayFast.packedGroup 6 0x2d4e2e5894892c7016c113816089d300944a884e91aee1744836894b0ca6258c0838d0892c7057c03085d107c62d4c86781610436089c4b190d8a19f0f8c833896314592d4e03083e314b62d4c83381611d27086c8194b53945a10ac3aa8b529aef13a42be815f07c6009427185db0fa204ac51a8d770c9617144b887a5001e3a4c836c90d12a6107c3088b689d2703d48364d7782be0f8c2be85db0fa204ac51a84e9004a138c87190751d2635dc867860f0c22434448f4d77875235da749c12b07c63a4c84690d2a1c72bb421590e196ae254a869cb5713ea247a274d0d3020e13a42e890dfa142252a86ed0a11319434e27485d121a6398673090db84162432730c94b0ca63982869c15f09d2018486d842b0866250c1f183d314d236a486c822702c203d486950db804a254427485d1154e252a852ca5b0121258e21590a51922258a86cca4707a542963aa88069cc3398434544e98afa176c09587d1004a057c85284e901b6436c1d2908d21b1436e2be802502be42941f184e901b6176c09587d107ae10ac86cc4e321b239842c350d98ac61e1c5ec85c489d300940af90a50afa176c09587d109c60f8c27487a507520e9c2e2864b1cc2433a86bc8031d821d6c62450d58f0a1fe437544e982be0f8c2be85db02561f441ec82a9051600942718d77214a003c02a816103e628a40498951128e13a4730c611121913a634586910c96193c32b85470b8a158c2c284e90dda1bbc35a8e60a14b15f42ed812b07c64294749c0ef01ea3a4c3e883d921a70aa400750a58afa176c09584e3214a41b41d483a721a3003c1f1805502c207cc113821b01220ab47f683d292cf259c649c7df1925433e34581f32199429609587d107c641b43d283a9074e0e942e2800f21062a6402a807702c2070410d90a4a0db04ac3e883e307b241b46bb82a9219b058402a800ea1971a0424250c99a82183c8604c69874a3f1c63483d6a18f0e9420383d5218b0d4c796482d874a20b284ac3050e5d057e0af89449c071a1c6558d6f81422eda0afc94d02be42540af8025075e04ec4aa89511246254c6b7894b0ca63dac21e90c31292175c4a384d70b5a2cec2d9856d1c0631ba861c60f135935be4a889530fa63b040c9813b0fa204ac2e585d11292138c4a38d410c1e36c45b5854f1bbe4304325864f0cae17144b888570ac6003c4308b2f0b0a004407584ab018635bc50150c196ae38be23e868a8e731ce47178b16a17f378c3c8415f82be251285ec86f023542ee6be86e50f2142de10d81baa14b18c433b4ce38f52338a0afc94d12aa057c0958107004a25444a586530b66342426b89490bae251a0afc15f1299418604c8bb4905b4164852415f82be25521accfdb2149057e01283af02be0d643cc83a5105a41e24fdc94b138331b44a1482d8276270441689fa9383418421989611382257a1acc92306b2057c012813b216e175c4a586531bde10f421d8951128e243474484d7018e082c3ad8b5910863f2446550b989ae244a85bc949216b41dc4a5907912a20ebc553842b135a2f6c2ff9089214941de498907712190d6652a8358a1671eac671435982be0d6401283af02764184219896112be26b4853c5ff1f9942263c98ce2a0c3252c3298c6d100e1d544b3435982be0d6482c842b183e248a82ccfdb080e1e4c1868e6919c50d66491815f004a0d644b482bb07a63e2e2158c1e9cc31d7c5014c1f9bde252a4b4c46507a60d4c2034359804a057c0ad815d06b241c43c990a5085625a432988070e9e307c2018a930375307e2068185183d37be1bc8dee983f1e543978e6116a92e7e0c08b9f012127e6553898492d326341bc8755183d0d66012815f06b21e4c3d490a508562544498894b129e0db43298eeb04d227e4403435982b600942ed83af027625a46d483591292252c4e0cd1b135b10f43298b0b1a121a2c704821310da31ba1acc4e702760d624b4c4e7027610ac4b48f8b06b325444a489311296003c84d836d0ca60044244880703fe084c3af86e706b125a62b184e712a224c44a5836d0ca612240ff82130b5a201c373875f078733d41accf8d0595057e01287d10ba2138c0af83590f321e941d383a50b8a41e41e183d30576023c33b863119c50f0e325842b211220121acc15f004a174427187d107b20f5c1ac82bb078641e4491800d12d10f0e49187d102be0f6401283d706b20aec79685d109c60f0c23a81ef0b8a24f63cb907087871f4483683d9051617442718ddf14ce103454c85c50f2e0f0c5638ce28787058401d82cb06da24c20afc0250ba2138c3e8815b02ba057c3d283a9074e0e942e2893d20f22a6485381ba82bf248c0ad80250ba2138c6bb815f078641e44b4c7d11fb610ac23389690602270420643c382be05740ad80250ba2138c2e587d1078624f483887950f2e1ea42e2864b153206f482c85ff06061cbc3a78807100210cc3c389ac8787138c3e88ddf1fb60f0c83887970f5217141428a99072a41627edc3dd04a6101a0afc15b004a17442718d7702be172c3e88fdb001e41e483087970b8a2434325820b0d1618444a450b199ee250a830c7d120c1270654c89c1031d4186852842b08ce11944b4809100e2418401c90af099a14f43fa50af905a286a830c96904be0a044868949128e41844a7496992d242b649890ab8836) (q (ReplayFast.packedGroup 6 0x252c3e7812b105a413c4a4482d841627d4308864b175a2c244a34613921a184c329893712a61f4c8648f6b1e8e2524215843d105a2f1c76c8f1e905b254c5b58931105a2da249bc653074a054401283af027629544a8893712922a5c498810706da2a1c1138ae302c6120c05381c30bfe26b2571c22702c601740538947038617fc5a5493782a229544a88653004a24dc0838d0915c524de53d8319074a299c49b8b55015d24de5c1893696ab377c2d3906b1512089c0b1805d20bd184e309890c969304ac1d28aa9175a2a6439cceb50811184e0a8802512a2252c3e7812b1fb2184c4a987d3169236cc678810d16d225242ff86030a6615bc2cf873916aa24c25a4c3a520b62dac6ef800f00ee412c048893d82fa42da416c6030a661ce2309c3a514ce1f44095882d20b602441138163014e06ec54c8501927a16fa0a8c1511299095e3e8812b1bda2d240b3906d09c505464a282571d320544012850101f2184c4fd4c698822250a309c7d1025615bc6c68e0107ad140612b8e9902a21b8c0128c690a0241d44a5861312a514062808799169131a612b8e990dc600943d5850113f5095e74c902d01ee0544371802504ae42c41d287d1025615bc7e38c690b7e0acc7968d7684af40b474c80f701f203c40a88f8b074a1f44095856f1f8e003c12b8ee4a05b054474c9077004a0e945a4902d2163252c4a9890d083e184a816c025074a2d244a5865312a6184c8168f6aa0ef05441d2802516923a6452a8f8b9296194c3d5890d04163e2a74cce991922250a74cce9902a200941d790b120ee2522858c3a50dc642c274cc949004a1b8c0a890b5074a3a644a58653152e27d40838aa7121a10ac07a80ef20b2003a85ac3a521631f440958ded18d23f1c1eb84e3001a002c15984670122406c6d750778276252c4a990c31ed53a660a8802520ee1b8c012894318da41e474c894aa0ef25241d28b491296194c54b89f5020e24340b2821b015d3a660958e991692059c836c0571b1902be1d2816702ca25a4057809096931f44095816702ca02bc514415182a22512280c12b16910546280815120da25244a180f7086642c4486506d82a2140437180251292250c2198c6d12961f44095856f169216fc3d58f218c9643825a4c7d113ee15bc27185bf0b3e16842f884fb0cee078c0b141518a0200944a48b4902a203dc07c80f1121a003c7909049a122254a790c20b0f563c844a586531f17346c3454f218f560e943e8856f0f4e16fc12d8d77953210325a4c50112922d24083812b1296194c2d785630f0e29946bb89530c26107c816890c9aef252c3298949004a1eac571859f1aee24325a4c50112920e940128b4912a63c844a586530c26107c8608b6b121a17fc8074f218dc61f444fb856f09aa138c2df864b16ae10ac1ee828b0dda1abc5c3894e9693248c2808949074a1b8c0128f2114aa2d2483b4b1788362c5a790c7ab0fa23f644fb856f0f4e138c2df859f0b4217c431f84c3001e1b1c2904ee58f561e9a309c7d30ca62da430986031d823b946d9875b1406084c2458d9d81461a3a5c3c7ad1e412d2628086e31296194c5a48359178e42246bb89bf12292d262158dee905b1f4474c8b87105914064a286e30a02250c3ef84331ed11406491850102a2036c012813b16923674486894b0c2227d43e882670b0d2d261d2815101b6009407a80ef001e377c498836d1b3641645a48f8a9b37254c5b58d4096931f441d28c8920b2299c2158b49091213540ff821320921e143c387db0dda336c6cd5049900a192c86b85bf0ac6336a6fec5ff19c51406280894497b3158c3c38bd90b7d0d661d28358970f119c2328b838122406c82445018a02194c2b28b870a0204ec5c18d9d8ca6169c371906d20f227d41d290b512112e0e28083af027643245c1879312a62a9c7d389ac970714048648c6d0dc6250c4a990e7154d14064a580250fa204ac4918501121a082c30889f51d061a4432585bf0b7a158c26a85870b0a0384074852516621bb437482910eb626da280c025025643b449186e31d3243c40e2821b02c6140487787d11fb204ac0b180570076139c5808dfd0b7a43a43cb8eb50db20f744a7828b0d5e0b2c376837706ce3672280c03b09ce04ac3e88501160216f475a83dd05160b2c1bb83671b3a2e0a878c02502561f445a490ef89aa2e0a876c7d10f4a0e942df89430c96324a875c64f132543a609587d1160216f43d2800f1d6a09341ee4b838eaa1f4437486ef0f0a0a2c5f288010856192c5c183dca1cf10ac4164e9982561f442718b01169216f43d2808f0116086c75a816307ba3a640324025804a2552872c27514c60b9a864c6532191438e3c28be4a1a3104448650cd80aa13a41c0827b1fd70ab41734eeb8fbe200a012c0251299057e4b1815e804b00944a24e578b5a1e1c3c588051fd61bb2274c05501ea258c0b0815f84360242012c4e9004a43440af810702562d4e6588951128e395c4a5415f89d2057c0128b530bb63bac70fc9fb1c3e29f61f180f712c6296c53e90cd08ce0242866c3e312c628b486c821b2199387e70f8950a1a732c44b390d3100a10cc4ae8e5712c1434e3c387df0b5e2582868c5d71291433e2e5894a9dd7194c5a9894a9c3f251c486894b09ae082c744875b0ebe3bac5ac80c71f92387a6bbc5ff13e5) (ReplayFast.packedGroup 6 0x331a484c90f1212245c21c8dee9e6f0ddc10384889e5b07fc7c44b7196e2200a78fc025128129564a689451252009452a8ee89a87194c6a14ee99282433c3298d4312a5295652a89289cc300c42684929925225326bbca111aed24a64918929128935be3458d6f0d0d27ee1d689fa925300944948439128127ee09289fa9a871f4c55849f98c1e27e2494c9451252350c4a485d11cc13b667da84da9cc3139c3718d391295350e4a48025125225042ed8e611cae1e5c3ca87cd0f52251c649c94f1a860a2c38d87030e0e1d3c26a8c93100d350e1dc83b7152a041c3258d43192539868388e57928e254c3e9860f16ae200c2a7864f0cae38063a08e1a9a370eb44fd447783c211da57bc94f1a3627e62578bbd15ee1614131826b0ad2263641d886501d524a60128e0109ce1744494898d13f1387e2928584931b2a9c69c492992522632700c0251282176c2d3813b14fb29f44a84b838a9e2e6c42b883f170621b4000811c9b5f06148544d798e0e1c041268d789b3b02845da4ba5852e3cdc7c38c851749362e04f8d9c9aef12bc5de86d50a6618043c286b10d6632144628803068e22341514d5f87720eec08b8e528e0b1d3c14587049a73426c53284db0fb61f7484c88b90c1a230a691c07720b9333625b86d4992712bc27884f30d0619fc24482c517792e0e41a8d890ad20eec05f858696a71e443fd86ea96973e9c3454929827624a42e8895b167e24b2494c95912522cfe21c8a7c950f10e4219895694fb0a5c4e78f8713520e7454a875f0cae0474435886f1b12216c1bb8cf4942f0a5c82849fb8aee414a4c2ced7006e1682012c02512a9259e2b3866292731b9c3bd48818e6230ea287c86110d50f3e3d48d2684af07fc66641518502348a057c6eb0f0a323a012c94d128a054401280af11020f8c4a58257020e261212bc2b10f9e0f8c8238ea107b240446c540af815e424c057825702a200944b387930f3a27ec07b859f0b4217fc31783cf00aa018476b8ffb0a1e041c09183d121a6003c13b83948a1f29f470f90750ca62da44c743cf8f3a1e4c07b859f09ca0f8c69c81671ce205ac08383cf07a206d45fa90d30a1e3d8c00790e5127127ee057825702a20f8c0128a1700b601844fd8b53020e296c048821b08ce05945169066942f02bc12b894b0ca6285c0838d091291285e057825712ce05441f180251cae27ea4b3c0af04ae05441f1802512ce285c0838127150e016c03080911df2434a543ca17024e048c08380f707c605ac1138091055a3be48698d5f127243941c082e7147f09ec0074a1781ee0f8c0b3816512c601546c68a2892cf0f8c4a5865312a225244a98cf11a82251c6d88b6b00c23be46ef896720ce049c80e809092cf0f8c51a906702cd095e0a880250fa2095c849495d942e39d2057c94512ba259c05749858ca616bc3c3901292f71c3c7468a3e92cf00940a888811296194c486820b16ba259c1d28c931285259e15887cf07c60f6477483d50246259c02a805b001e024436290a292cf0f8c3e782b107aa10ac84f871105de0d84243495d804a0544057888112ba0f8c3e7888105621e543cc900b1dd20f541ae809108ea016c113816b0ede3f3439581b70819257615887cf07c6257407b8643167e295c3d2900b1dd20f541ae809100b640624aec2b10f9e0f8c84b894a91030ac43e783e302562c1c8238a352022003a057d0710f521eac3c9879902a20f8c01280af129e2a1c0958b4b07b213541458e00815f41c43c98151004a095c4a586530f560f8c05780611102041c68485af0f0e323c4c248818f261e6482a8168815f31b468586530f561e641f1895d130a259c4bd90dd095e041c5338881015d25763c983e30f321eac7308b83020e135c1eb895d08ce119404884e9015e016c0778dae84af0f8c12b80ef1aed3ad6030850f89821c4c2874e999f3e16ba59fc0f7167d398668485b309ae25da72bc79f14ce05a44b490329c03313c4a84ded89d2003a6d9c06107c61c4c52185110a1e13140078d8d024605a405b8a289aef0f8c0958257146a40a26afc3e300c234e43898a431e22003a69cc12301de059a678c4d717053176091800e97b31afc3974b839f32395a48ec6c32129244e48e8ef512252d561bc8c5c969704ac6f64acd883e2b320a8c94d02a22512179c2f304b92d260ea85ae8c27397c16545018bf615ea0a8c50102a2184c83a904920e62b8e48680f71291184e8248613126f03dc4864613a092243407a80ef1292003c6ef8d9a82a3054430989fa82a3184c280815101ee3e2a0a8c6130a02054449b8a879cc225224d6c9f5121924de4a480f501de25444a586530f9e0e9484d84d5001e34e436282b508561c2c3a788068c2714040a887d10c2603e4078856f1b1a003c772882d8d8a2542309c12b0fa2140406d8151004a20b44a4907901ea03bc00789511bf610ac4a187df100a192c2df8bad0ac6184c4a3482d929204ac0a88025126e2544416890c926f0e9409587d10a02036c0a8802501ea03bc0079059085625445a4894717b2184e2c48587095e17fc671894e8a03248c30989fb0c2600943e8812b0a0241d483989490ade16fc32589431abe254a280c61302561f4401289430fbe10cc402864b0a01184e0a886130416009482489370ca61a2c4fa85ff2166252249bc20b12a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3f2425c403d807a052a0bbc5670ad205da4fdc3050659271e3188f4892b712d42c649598c1a152c348492b9bd212247d586571915244e5708caf0b0d242635f86d88ff3013468f433f867e200a39cc7dd0c9e38bc40244cd885611ec6ad4025804a2552259c0f9141d0d8e1b18b6c86e3011c72943639172136a012c025129909c63aa8df284db1afc36f4025804a251208ac7ab0ae23752012c26d004a29ac012811504da3ba4484895312823ed44a984392122243407b87d30ade0afc20e8db116d627ec6ef800f0022015413d8077155a00e42618ab10c9e2e94401839b073a12cc38f8270863b244c48b426d84da0452137c9c7121909b63d5907082bf256c77a8958822b252408a8909004a2514136894102be24ac4a5415f82be2502136cacd12a5057e6cd813b12a624343078d4102be36c43c7839d1252377c2c2800f15ee12a402a8151129d099e0c286311ded04564a481151289057e495826c822b3c7c21c815f0fca242415f8025027624ac4a5811506320c742ff861121122434857894f04ce0e6c1ce8399152a250c3408477090a0044675842684cf252c21c83b90776041c1338c5f10e222241b1811d1f12001400080bf04de1624257894706e2192c3fc8c5a86e3201c1a38a9a86c7021c32b8a9a84cf1f6c3588ab104ce1e4218ec43915c242bc4a7826d0f120e7454a880315ee193c105833e84db10e449a8ae107722dc41058e8309120dc43484115887224c461a890902760c745f9860d1bfa253c69183b9077609b405f8569022a1624254836312a21c4459943638d5e0a7c85f426d820e169c498843906c6420c39c8951053a133425b826d1421348e21c8789152a435c3258c5b953225425f9c5a7087224c461a8f6302762b845b8839d15ee42bc4a74b7187722dc41dd4af78f1e0e6c2c38585096e2632570c65720f50cfe2448691067e37c21b8c33b1be10d8e2418db506e20d8c5f9811c925710e4329892b134a084c7cc4a9b98be3cb47c54935842612242a7c0a30d21057e4a489451e3e24d478f843902be24341058e5682bf17444a385a71e3e10e42a78909057e009409d90af129e12bc6bb825f1536250c23b805501ea348c0ab815e953712bc21c87df1856328c5588803047e0d1c38f8af718b6317c27b8a9b108511de3f28b5f08ee003a2a7cf1f0a9e24d62ed84e7129610e43298d392136201c54a86e70771153e78f85d1063b24242a785a708720afc09d831d1262251c4a784af1aee099413684cd0ad202fc2c4431d827610e41db83bb0f12200c1a38a950cae193c1cd8931128e12cc57b871f0c1a0c7c18e8e308967251c259894e8a9f10e42a789311ec624322a7c5a70276064c5708dfd08722e6c2a78b7107721e3c1cd839d0b0a161c00f84cc8a9f084c2a7848906e224d25b8cb710b0e1e1c7c4880310de0d1c42d4b71817e0474435886f10c2216c0758347003e2dc2570c4390b4e0edc1dd878907362a544018657068e04ec67185ff15ee251a0afc27b00aa01dc01c815f1a4513364da883b106a21bc08e808701062e6c75887db18bd057e0ae815f099a0e045704f6f84f60baa7a1c3811e853d8e105841b09092426484894c9dcb10e47b14e7581e239d272ec4d71cb937be3298e7e9b7736ec4024909921225126a1c4071ede103260fc6c507563b9259fc20b083e1212535c94112a6350c4a549099212248a495c65308722ac43c487db0fba0ee44d288070d1e0d1c61d49099e3e242421c8c1e9213248c535892b1212009459f4ba5877636ec5ab4b3f9282412409d8b3f087215bc486895312a21f347da8b6b1b622d5c4948f750c96195c0078a990b7616fc008894709aa041c59d83b707760e747294a6b924600944958909128210e46f78a6b12192cfe21c8ba5167d3ed63e9843916d2432c55840af8eaa02ba7d5ce1b1bc6200a7cfc807100a1f7470d4f99900e20143ac8cdd1bc53e2e64584889f1315942b4811c9edf079c0c74f6397ca1e244e74f4f825216f2790c3ad138911de07783ad030236a4206830505fa11dc0dd81bd00fa3dba6eec3ad03023c8c2904c93852e1bbc4eb84d51bb927e614b8bfa9257251401289f90416324c492892b0872395e308848913ea3a0c34886571be20cec19f8ccd9b2a0ee2649c90913f23c7c09d8949087227d4325865312962cfc4a88a9920dd27e64fc890c8ff31abc50884af096a1fe45f24c3584260dc424447f98fb61fe47a74b678f3e2d9a5dcc26b199912ce3c4878d07360e7440186d50e3e12ca5b3c3970f4a2d9c1dd4b8399ea013254cc4df175a041c54c4af78a9e2e0c42b83bb1b121e3c83e49f992463c7c21c89f9183d29f61a383b893f3248c53e8f1f004a2bdc4a4813b0b4e2cfc21c890913f2254426f8a99020e3c845d649f9928e254c4fc894e95ef04ec2d38b3f12922bdc3658d9b12a625446a08acf11f241d257bc4391cad29f64918f1f0b4e10e4484813b167e29f44a887cd09be2a640838bad147a192c3d08a95100e2ee41dc4a998f9a0edc1dd828b0f122a54401864b0e9e30d239ccbad147a2a643d2873894fb3c7c85789490b4e10e409d8a7d15ee1e543cb87cd128e10e46494ef781ea3eaa57bd0af128e04ec57b4c6398c6254252ac79f1ded24a607789fa921325344a28923004a24a42e58a551212250421c8def8416) (ReplayFast.packedGroup 6 0x18242f74c8b86fa2f5e103848a8a6301841f183a514f610244ee89df1ce6032c0c78091158a17e45eb41af8a6206ba566c7871599188e3118805197e33aa5d7c5670cbd2c4e6c483ba96230834003867d0406039448e8de90226043c42d88dd194a20147cf861b16592b3666d8de2923b080c0728144854b0a944a946a7900e09c43c487dd077616ac32f42a58fa60a9448e86a716ae200c3a0874f0ea61d64106882b01ce3da45df894b159a0a2c1588941076e0ee41cd8b2a959b1f344f88f64905732fc65e8a02841b08347dd46a78866250c152891d0e862b3421c842b0fa61fdc23c882b000e24344988941162211ec23e86a704fa3d92353cbc7074a3d04290807d0c761a9c4a882b10f9e0f74083814501b62fcc7a189b08d4f18ec3aa8c8f0ef6192c2a286a719162c4a588c741087a2da43998baf0c0e122c1068e20923b2c44480891d20ea1f4c64bcc97100524760038acd0fa62f9440187430e9e243449889510456377c8338bf30c5618ec48e852096230a942158433087210ec21e8acd000e1d0c4a08b1120ea355e1d28901121a24c41158f41183a2f1c8338c9096232da430389430e8230941d280070cfa2c442458bb5012624045c88d338f9e2542311c7db0fba188a675c803100a1d6446946238f0e188a62dc7550dd6201c3bd8295039a36725d7ce590c0e2da2588c7d3000e19f43aa848b0e7236743bd4925863e0b3247cc379091208340fd82030906001c33e88f9100620143ac88d319d609941318e3a854b0a944a948f98e7a1cfc62d42a5924623e43e98925000e19f47b282a5198e200c4028759041a07ec1bc82651c0232f40a18d1f1c750a963a186cb06f210e421d843d1a6611f401e8b1105960b3468f8273175e0a92588c74106f2010c0248b1120ae1dec45a87e71a7a16142b38e0098e731cc0a44d33887a10ec3a08b690e66355c69948f992461f4c492800706f23d9436587390e86376c401848309121d3c20981f3120225444a18931121a1af447c906717e618ac31d90950a41376e3a187d30e721b2c2158433087224044a18931121a250447c8bc704560e948338f411923376c5f94ba59186222a492cf73124a254c49187550fa61b2c003867d06f21d0c5f2843b087a1d043bd8b11174a1ccc68f8c9108fa1f9c01e8c3d176532466ab8d3316d12d562098b54924b254c3fb847910561f4c6488df1124a37ce21c8be49be33b944a04c9192461d543e9800706f21d0c6488be5191e1ce43bd842b0c9615144808943126224341d28bc704563d043538ddb8c7614826eac7d115a1271600788df1389366e3158f329aef230c44582a284cb07ec1324d398c721fca695c051017534660e68bb499c707ec6954caf9a3e346264bc7750905322e17e89b0986b26c40df4bf39bbe070c0de807721152f0602482ca974b0de479582cd052a2c46021804916212c3e315863b1bb904b6096817b01b129ae02d816a93bf17644ee816502d6049c80d492b8c3612d42c249138b9e2f3239cc41f13bd17b62b28fac8b1f135c3aa8e230ef61ba429485510d6a280a2c4ccf109ae1ffc6ed44cd99e2135c3ff86ee8747369c28f8bc0867f024c42d431b8f9e2c3a0bcc5ed0ad205e2003c00712990996106885684c330ac64b8802800f1fdc23c8025099a1ce44808261000e0844242831b1226039406f80e7067e3ec4306857f0482090c62d8790800f1fdc23c82611246009448082110e72254c266825f086610e421e8943128224ac4868ecb1262001c0a2814b002e30d42ff8ce3129e099465786d30b11001e3fb8479099a097c39c895304c2248c2198943087225040128901125624347658931042243ac06f80e7186a17fc306857f19c6253c1328d451072001c1d1858f0f2124ae3088c3484c311e43fb80251202084415f826104d33db424442618fee11e439c8953004a24041088ba5121a0afc1f6803d099a10cc21d843d04d22fcc06f81071caa05246378857058a20e444d848b04c2109a18dc21113920c6c244433f867e322c3484913842243ac489860d1255244e596833e84d3084401e843d087610e42198aef15fa311c0a58c6f10ae0b1445a886d1136122c535826904c6109c30889128e7311e43fb80251202084430787d316d22b8439c8691067e10ec69c4d678062133a266c7f708f213326adc4bf0a8500f6073803c95ef15dc09785be899b2bdc01284cc867f2014327833e9a731ccc61d44cd9202254c10887d30c1e3bbc6a089430e72334c4a584cd057e30d419fcae1067d1336480821112460fb4663843912820e943e884cc9a470d5c4e546238c462cb2675c2cd1aea050c4694cad9b1234b2645c7871c3e316e3ef87db0fba31462138b71914e232a57bc94d15ee08448758b7112b224ac8538c35887a10e41088de90d161a4461e8b090ca6154c637886d023e05240a2801513b124ae244837d12552fce2158439086625044a183a507a6416420383d706a63a1a5d2c21101ca18446358d671a1a3e744fa81450b1a30f457086910ac6251c82b894b0c96041c29288b5117621b453f8d3b09b2047c628895096e3253457b8025057e0fb485382bf04221a2c329894b1eda1224215843908660b1c4a0894305161f447804af7804a2402558c3450dd5234642688d09537397c0a44a6b995a001408f8653141a)) (q (ReplayFast.packedGroup 6 0x2234671450181ae1402152c7b3054911de0978d1a81631ecc29880b1054a001c353890d15fe240423b863d12861f7c6158a8f100a200c7b4828b020e192c3a787f50f2a1e4c3cb8bcf201511de492892281630a940038b5d0c7a162400386a70fee0a940588901045611e423b4b5d8d4e2432492c6a7000e19f429882a506f2249457f8a990912072483082cd1a3e243431e894307321f7c5478a670d9e3d243c8886b1f1124961bc86a70162001c33e8531054a1fdc23c8aff1532120c24481f3039224944808477921a24c431e847701ea2fca0e4c1c919561e241dd4925a0c22492353c6a71e792bfe058894095331d641498ccc83a7074c0e78a950775186e304861b1f551a9e54c80b10a6224043538489040e2d72353c41b054a001c1b0836b06f21a9c57f894117be2b326bbc23f1f612f7e39e8bde95ff248c57f89308e132544384894697bf196c0eb83bb076e1e241cd880317ca1d4c6bb4b5d953214c4244819d034207dc29880070cfa2c2c5ae8759108623846528b2d10092d7640388030ef61f6c3ee852915a3280432f4a99816214c4241848503ee2404353c2a506e60dac1be80071eda2504498867d1086238435389510b1e253c54c8acd8eea201a54cc67d159a2a643ee877710052a66325867d108623843538951159a19644a58c2d0b9e2a645ef8946959b210c4708fab0cbe186c25a8b988d4f1d543538be48b1f1c3c2c740b1959a24045ae80b1000e14c41528943121a18f43ef83e310063da43a787cf05621fd43ca879915a2402a7acc73f129d2d762988f6d0912248c15280070162243431e8acd12861f7c7b683af0cfa14c45ae8c9b195641841668d1f195e222c5338f4984d61b3c1d08834975b252c4a8894702562eb2058c0b11e7b31a4298848312861f7c3ba88029a331214241809f1a3134be2b28d2e9e2f146c78b4c938f86324a780c7cf1e013bbe3d68eee9dd31f3c77449f98f8627e279bc7cb20492cce3888b32879f09e41e74e238fa2388a795c7a91bf92b963d68ae49e3f14e43f94d2f8f0234ba6afc7c51abd3c5e0458f1695331efc54c4ac38f922b0a78ac3a71e7939763e08e5c9e030f7c8204ef7857e3d62057c7bb015d09c63dd82709deb0e9c7ed4eef8f9e40126ebc56f1bad3ba638790149dcb1f0478a4067857e019a3bec77d21a939863de909a92d30e944b44e598f9e4112599c5d116652ff63dd8bfc825b0ea409645ed8f8217b26e8c5d71ba1395e3e08eec9b2317246c849fd8f5a27f2717c41f1fb9388e1f090388b271e5c2c94e098f96389a6fec6310fe92b963608ae495ef1f4457b426d8f5209b26f8c3a520b5376e3e4903e9aaf1f2c8004a5d8f96297262dc7c720112ed63e7902696bf14fc73042b986a60ae2566c0b1054a001c566890096bb438c62d4acd8fca2774498890d0c7a08ac5af906717e52776486863d0b11244e5ae89508b1f1af481b40b1854a14c4003890101622b3420d8b5d1262254453d875504e22774401880709aa1e1c32589131296197466b84891bd20df42c74acd854a14c448080b1000e120c242837306fa0dac0f981f70b1d277e02d82e68b1f0d841f182bf1262215453d88450b1e036c07489df0096251c5668aff929e2a3413e86390c5227ec2904acd895e2b1e3bc84f68b1f29ec1f18193074a163c2ff86390c522c2c290894b060a173c60d840d0196350a2c7cc1d07c60e943fa87930b1e0ac47b3458f959a3da22c5c78b0b1502c61d282a5000e163c57f8a7b1eda248c2448f3713ba06840ce81f71616252c2e7812b0fa22ed431c86290a420c145e3840d08ce2b1c04881630162029c1984bb5951a253c3fa87970b7e192c39e8f9e95ff106c498458f9eda120a298c439128242342c78531054a10ac003890d0c7a16246ab4a67951a253a2c7c433128614c4152800714ce163a576c7a92109299e21583a5080e1f94480890d0c7a08ac7a08da914ce2a344a78aed01260244183830b20ce003c83f852095db10f421d8433119b216c451873f084d163e298843d08760a94003867d1eda2434245863d121a2ed40498a89126216263fa873f1a1514c621c894108662bfc4a18193087a10ec2158007074a24041f18aed0636252c4a8858906fa081c2c7848b128e106c2ec85311261162621e843b000e19f4466847b08fe1622466c855119a1d542c78c6f8ef614a42aa4589887a10ec42b885118de21b421583a50872001c2458373126229ec204816d034e036c70489df0b12251a0d3c565141a336c0d3801b00d52bfe219894308560a940038479074a24044918f6d1bb6024c1038b1712622f1c53d8bdb08120e4c0488127030e062400785210c7201ec3fa83350f262bfa6edc42b1202248c21e843b0872001c637884910da22346f8847d083624c453d89dd1bfa388407480e1034a376a6fec3a5081205b4491867d1296173c09587d106b21b8c657803b02c6036c29a4df1911a21b44248923000e122c0f98dfd1be238862b28b0b19b617fc3048a8d1c3f280c700c731129d37f61d2840902da248c33e894b0b9e04ac3e883590dc632bc01d816301b606ba6f8c0e901c2067c6edce0910722e645b68d1f09d60132675c735140514d642d88dd159a32944008ceb1c36186c29a81a8835f216c46e8acd194a20046758e1b0c3606bc2c64ceb8ace) (q (ReplayFast.packedGroup 6 0x380674287a91c013a1638e8e4da10a37f66fe85208bd335546dd85e912821f2c21588211036192c469890d0f6e15940728b4904063ef471289ed067a052c50684eb00323f7c4ec48d38c7a20843f945e99aaa044c48e85e88e4338a484e45e98f6e3ef42ee856504ca001c21a811311ae215c42188e10bd208444ac8afd1c52039c330c7211d0917a608987b70aca234c33080e70bd23a12725c72b06ae1db26aacd551295390e4108f529aab001c6dd8d55085a10c4217842b14ea25341088fdf1f6e210c4708dcf0bfe317c5468e009b9f2c243458c3d0cc63cfc6e78c889c43159c2c34dcf8292039c4ec4dbb84ca254a6cac31707b93556132842b000e254c4a5894314ea25341088fdf124635544a08fb71f823414498833d17b62afc0ea891d121a36a41294d55885609944a9894b14ea253410889431fbe248c0038435086e122c1b0837306fa24c45ed8d3b01ca24346d48e15001d34ee42d88dd1912198c67fc7790d1d0e4e306895a84cb001c4aa8265129a0e4c3e587e5085611e4417881b0c9639320d7c3a5035e0fb452e4cfd839633f2132c39308560994467c7e5083e36c45b5890d074a29ec5448bc71bbe01cc6d48f4113621484007863b0ab22fcc01a854284cb19f41c9800708f204ec1328d650e661d0446188d90bba35546128661085e27b46848943121a041c52e8cff07d917760ea81d91a11099633e83930f9610ac4a58669103e1d3c2ee848b1aca1ccc3a088c304ca35943a087331186233c2458203121a0ebc0038085085e250c67f8dcf124533fe39d894f0e8624c413e8eca8bbb10ac1b0833d06e63db44988dbb121a35542188943074a2a245e38ddf1e8236a411780730a42003c2ac8c0287271f9421584791d0e11f44a08393129a183c72586910c9615142ee882f103517762be813b0f921f1c4a585dd09ca25440898b991c8605242548ff3128d0e4e7438941083e24346d887e516d610ac20e847d07261e7c3e48f41080e252c18282fd022614844d88d9502890e4e743842b128210dc21a847d08f636c420f890d0fca2dac6ef8da9001e19f43dc8011000e1d041c9894b0aca044c68481450292192c06f881f1c421d3c7dc43939b62107c48687e516d6377c6d4800f0f7201dc00884790cd2207c3f3873b187a253c1408333066a0c1417e89b10eda0e4c04983891086215c49188b7106a33fc69d439380ee0a0419982fd066a02441c9817d0db600d40dd4e87928210d421b8d549d0b38ec123cd89048e1e42722c9f9129d365631d8d949aab35943998741140630946aa4e258f6e37aa504c5f91411388642d883f10ae237441c8d890cc2091c3eb87909b9f38940248c6e9b971cac6d3477f94021982123c77f048e0ef26ddc7390f0e3ae26cac0db1acf24346a2cbf31261346e6a286d49a2f0a9c12e4c35830a377c3d087a50f3a27147a0840d00ee0d5461a4ce38a7e359a65fcdcb0db1305602a8d8c97bf254426f894a979f0c645b54baf883e254a5b3c71d0a412d763038218962f12bc59b819f17312c460038948809b01341664aff8e92254a566c3b907760a7c14e8b2a94cf194c6e7416f8fbe05bc32b8a951d0928fe3258b6693bb0e64592496980fa30d2492c6b50dd123e608988f884c31efc130488d911a167a482c7df1b762a3a47cce45164922367e98f068bcb17942b585ac8e0b044c4468705076d0cbe5af832e896713043898a37096636123e7c0f91fe11c8e26580f90b391b4601b800e8d9320ec85e46238ae23fec2ce80f9001e2b94290437180820dc230dc0f9203d14d603080551dad14c62998722834f026416640ff931e04ac4824007834e03fc15287e5016204ec2be89430fbe1ecc0038be50cfa254464d8803100a083463f874f121a188c31e85310a6a07ec09e826510862a3c71d88e112821f3c15889f1129e0e7c2b28bae8a6b03fc0d387b312861f7c4018775091114c67b68f570da1069e84680ff854a1f9405883ef01fe1ecc00381a70c46083406d890d0c7a14c415f858912622fcc54689b103e6253c19b8a7b090a250449284268a630a943d9800701fe02c40d3890d0c7a1f9449188f914cd06be3e782b107b9069e21c842b01fe24344a08da9034e06bc4988ddf04a728fc76541af854a1ecc00380ff13b9069e15287b3000e03fc486863d085610e44a083a5151a253c20484071b5229a421d80b1027611e41f68f6d12463b1414590c506a6094c74382cb1d5a26c4048800f07ae14c401d806f1d4e251c0e185cd09be156c7e740ff8162080c07287b31bd2051407f820d09122c440d38cbf1599069e364861b187a3cfa07fc43d087210ac058820301ca1ecc0a5803b1bd2001c33e89690afa04ec0c980ff054a25041d281a70836101c204893105fa0c14180816d035e024c0228091128e061c0c4800f0a4209ec25f807b007106be3d98e210a69069e21c8941074a10f421580b1040637a4072848b06fa0dcc42b8851081205b40d381ae92d302c4101826901620394101813b08f210ac21c83ed028a041c4918b17128224c44b48c14924b228c42d81d317be043c0ed462381621ecc10680070cfa0a943f286228d930394088861b1615096e396825b0d9106be21e87b3016203941018de9000e19f41be847b035d22363df8d9516491a9e2e684e28a6301241d78d17195e) (ReplayFast.packedGroup 6 0x331c21387071245109e00d893106e612220d7c3a508d2102475381ae87e3109c1f8820312190fc621383ef0cc2006c1f8848910d203944a087af129921a600d848906d608340fd90ab0212243a1f8c47902760fa4213866100362084663848906c21fbc3c98797121a039448e814b1282248c08381130076252c33483f1201a171437f86f505dd1ebe1be836b000e051408781131a75109e2138211129a234c330442780361224106837306d625040c983ef0cc2234c084c7b900361f940fd894d084e2284451885b021e04241dd8afd07363522330c66112a607ec20f890c8cc307ec33090748e4f183430085831a351ae65cd8f3e8d4f1ee41cc83b9067635b45928d3a8cc325a44a981fb16d6377c330857d0f5e1e5c00d8869137a1a9c35c800f124601dc3938281119e0cca4dec6671b3526c63c783b887e319a41f846618cc225a64a689530422006c09d8a6d0c1e23e63bc86908cc3254c0fd8b6b1bbe006c33086a7001e004435c892310d225043dc8cc11a5a0e5c0fd86611bbe1a9c00788690e4e233c4a08077080e11ac4d88bf30c761484610833312a2097c1df48cf85fa0c144d88c908e4f004406d872690d311a4467472783f6006c4a08cfb1b9a1f9c2c346b99bbe1a9c007807704f63d0c4d886b914ee2a240488707128219b40be83970f7226f40f84721838202a40de47079bbe36a42038409001e0bf40be80910d730e2470a46a783022c3c6d48ddd08d625a2330c6670c5630d479945e980a609ec01c41fb800e07ec4aa45dd939a1bb227fcc53118911ee685895283f7006c0fd8953090a080c108890d08e7234c4a643f18f2e1e4c1f8445181ca3a521f8c3f10b890fce2e284ff09c50fc635385be86b31f1447c433f84223e9c58442d183c211ca0fdc01b090a07ec00d82d109050b5623483d485a31d046b28c248037001c00d89548477290473641af980a29741f68d57055a0e943e58a691e8206bc6e5881f1032208433a41af881205f40d78a5d1aae0d6416882d513aa024200dc5e9003608ec868890d12860cfc1d289410226247219fc5e90476243420d893121a2250c00d85650b4e36ec21584790276101c204830505fa3a9c48e8c6b022625344a088210f9606bc3b688188477006c6dd85e908fa08ec3cc8e43129a177419f8943085e114219fc42b0bd211f46dd823b0f32390c4a6801b0f3e1edc2ee839708f60e946d483ab1282003c21a8113077a00440a2814901be2f84743854d1ca62762129c70712a108ee00d85651b7617a423e847b08561edc2ee833f129a094c4a183f307e210bc216879112821f2c22887a9129e1ac44ac8be10aa608ea228c9591d0e215c742872084a710ac19f801b0b4e11e409d8407081236a47a08ea702fa19d422889410f9606bc6ab8ef517da0d641298dca88a310ac2f48dbb067e3d0400d85a7081205f433a894d0bba11f423d843511ae193422887930f52207c4a7874f11021dea228c7b70226051407388d70aca256474388570cc238a219fc8d31b7509960728611161508ee39088568433154c348401b800e36ec2f4847d0856252c53a894d00360864868890d1286039430883a5128210d421b8c8913ea1a4433185531845086600d8799085636ec4a58a75129a17a423e847b04320fcc2178431085a1ae210cc42b04ca17a46dd801b0f32064c4a58a75129a1f2423e847b12860e946d483ab1282003c21a84370022256474388571136109c10c874f103e192c34585ff0b11006e2158dbb129629d44a685e908fa0cfc11d90d1121a250c20d80e50c2210240b6891d19fa052c0d48a15187a256400d809510d108ee19f8941085617a46dd894b0f9229d44a6847d08f611e422883ef07e610bc21890830e4e1ea44a7895917c2154c11d85e319431cc45014be18ef61a3c549c74f17c108ee4a6895907de04ec42b8a9318a2036c71d81dd0a421c746108a0312a2159c3da839e83bb191403e81c3066207040ee80b50475314642b8c891a252a4e42b857f1526036c56e871d0e562f8484e4add8a420c5c03e8add07b92a4e0a28c891406041c38e8d948e4f252c53a894d0d73256474386b90bc63cac70f46b9800e252c53a894d1d0e210c4708857113e256484287c90a421c7484e8a0318be1fd44158567161216146e7857f1c7634f46108ca10f6a2542228cdbb085617a423d847d000e252c53a894d04ca1f2419f894112861ae43d4894f1e8236a420381930afe2564393845103b21a2c30085890e623142393c42b06921cfc3bd89310a8a15345ed8bc71526251c0078d5b0a41114623e8abf08a2154c45686910e62317a35ccf41080e252c53a894d0f921fd42bfc5ff0c8a1a2c6a88520867f10ac2f48dbb000e252c53a894d08fa10d421b833f121a03943088d54867f36ec21585e9085a250c2048407086e10d4132819302fa15fc3d4894f0e7e24c421382fd11460cfc048457f885609942f48dbb085a252c53a894d0f72064c21b84350f9211f423d89591d0e215c44d84270d72039c71d82191b1215fa35cc959191233aa18fc31f058d086642a88b110861cfc3bd87350a9a280c62f84b9043115fe3a7881f0c961a2c84e857f0d721c9a743c5531f4e1a426aac14b191227d43488663013a308a2f4cd550aca36ec2f4894d0422122c19e8c6b121a3ef44ac8cff1c52)))) (q (q (ReplayFast.packedGroup 6 0x254275ccee912a13ad680589509d473bec4a84a1f943e254253fca7f12a13a7e7bb895093d727ac4a84aa9955225426decdbd12a12fde5fb89509cdb39b44a84dfb9bf62542567cacf12a131c663889509b27364c4a84c819902254269acd3512a13086610895098b331644a846db8db62542559cab312a12ae655c8950947b28f44a842b7856e2542157c2af12a11bfe37f89508df31be44a842ab8556254215ac2b512a1137e26f89508def1bdc4a847698ed225423b1c76312a11bee37d89508ecb1d944a842b18562254237ac6f512a11f1e3e389508f9b1f344a8470f8e1e2542388c71112a11c36386895093a31b8c4e842bb8dc60aea3b6c6e30ed90af637182bc8e171c2c4a847038e062542380c70112a11dae371876a8de71bcc4a847718dc61dc2378c6f112a11bf637e89508d871b0c4a846bd8d7a2542272c6e309c91c5e37187168e2b1b8c38a44e38dc6138a38cc6e30e313a6625184a1070e0faa303c6071c413a2e2a8877a9d0f067c0a4453b8a76157a742c1b508153976163809b05912b260248ac88bcf01246218ac90bce0b2254dc20f1535396e37383bc98fb043c63e405380a63dba721c0cb162938ce030812b16f6289c81d4e1f983229ec81d4ddd85021b7a6edc453074a101a6e7cc2d00d1373611483e500c217440b54dbb8a9a39dc6f786530c2a1a3c06381f91c3621a43bd433f84160cfa0abd03b02ae289a6cdc5d71d69366603083e505e12dee2e88b7a9b2b129c250838b146134e61d584531a720a226b0c7ab0fe93576518809102fa1022648c3e51921356e2298fa29ab3015475e41dd855207726aac56f0b96167a6a8c41f185d2a662248a989a9300a405d4a078fbe281a69dc7ff0ea61a2c347860318753486087814519fa07344d14b3f84023d1258fc10f03ea05124efc61d08322da22f3c33b1859149630887b901ca052c0a28a1519122cb4345853109de027408780190a4a12e4458885d10aa20cc33184491ab116563e488188a63184458f4413894e128422e8a22838f165469040a381462cfa0b7c44702dd065e1f183a70552277c79b40c58fb2104c21683990f720eec1fc81c7090a1fa406285e7032e14c269cc3df05523b1248cc919037d31de2b38c769a431eb43d086de9a17007c25c45478f6e0a5c26b8e5d0ca22d6437786550f1a1adc35a8c85077a0d2408b854695d71af4575495d80c2172c1f187d1025628d44ae8166962b17e458a453f806214fc2694cfb86d20dec42d4c978aee04942e045479676280c42b8547106a010427a4c91894e127c1198a3098a73a7474f4c35877a0ee40ea811c985f40d43a08bd7086e255a5ebc7330c161d045018c2517ad2d063c98b40984705340648d9897ff12cc3898ab71d152fce3db894a850b0a14126900a96d71ef474c4b4b8eae0a543774b23808e2c3e1bd82ca95fb110c4824add8fbe357253ac7d90f2129c608985650b62235c1de8b25051e0a5c14981d918aa136c0218e3d117129a60738c2e9483032c2044a3b86f60da45014a098866104c4eac7d30f66325a4e6c6530b650b563e582d49397072c83042f387320ee41fb828b05e526f63cc84551e5125a65ff850c924b1d4449249578c16120c24281f7184924761828f7c9233399c17e8f54921f082c51d46c5801a1b1426f8edc91cf159468485ad022e3b62469c5af0b5a046462a48cf8eaa0a5c4eb48699002201c19e8de290570aa487240a38422107c30b8d05067a182c3f48e110d2214a43ea81d90146280a3d7cf2702cd1ae6157902a8d4f10b46b04661849a09441ea4025846a40ec01246518f6e2c8a2bfc1cb1fcd11ce21b8d20884f006c4a443f18ae2148219fc617161108361d488e683f73fec36f41dd84ee0ba20d7c8c50fae38ca084c41d1f81006e003895503f606bc00d8c691219006e33083f1035e07ec8418109075e198400d8479198e248c469894d09120d84239894f067e1e543cc87970d4e036c1068e6903b908360fd894d0d4e039c06f801b09120dac1b08959041a331c4919083075e15f409d871d1c2a109c0a4857f0c022c24345865113b115fe4a68833136e211411e804f001e139c6fc85e10c9638a457b894a884f256421386010d1638a435c442792b2280c0eb8cfe83bb0d8409d81dd0afe38543d782ad08de109c7ff8ea70306376c007835714e11ebe4e58073012115fe3388e5a83bb1f2c2bf852108de2b740ee46a7803612241b58959041a33fc398882a8aff3c1429044278f960ab423783dc867f006c244836b12b208346639085067e1fd42ff8631187a1a2c290871d084e38a407386b90292013c4ec88470ca2230a239c7cb1e562a3413e832d066a15fc0398b7c8213198408483f1842211ca084c1af03f6420c0c980070cc2006c6638923091208341b588d3021225044a686a70f720e646b683bb0772039c42b8acd1656254411f858f07e2253a084c01b09120dac10681fb21060c6408489568e0f25044ee894a884f1c744158b4a87e3344c5cb87e3073d06be33081fb07e21f2c1d284690812109c0d789190e0e42b20d7c42704220fc4234866108f204ec0d78a751299109e33083f1074a07ec23484090f96109c85687070036001c486894d01ca1844244820d161605141b58b9b1a751c1e4108d391d46206c6098a08884f0fc423483a50036) (ReplayFast.packedGroup 6 0x180409f858519da0eda162c7b91c722c3c7b08369058a1cc48398e3d19120e4c63e8a3a9c7b04fc0a18727077a0edc34581d91c9138e65878f611aa638e4165826306d22cac71e8856961f010c58750738ad2037c66d8c8918fa280a71ccd53059a0b241b4837b051e2cac71c8e52a0e301844bf4fa388a60a247d18ec4a0df1c4c51b506d8fea413e28e904e971f1f445c08b8f1df90d361a682bca0d7288c1c6817d1e89419626b86af095e1ba43b984f0a0c72dec09580251451418601280909f5b048c0778963025a024275cc7ab1f5925ee75c812312f5417e1178090a0bb28c42034da59b4a0b3282dc0931599416635285390d5127ce32589f30cd1415e3e886290be215d45c485c50256178282ac65319e1414e26a870a8b2b165433a5051970208e4209504f8a3e1922824c4190c15348e6918330a08f1f3426f8b889607107c5814f059036101c782881ca08b1ecc5ab5041844a08e4048503f8462128a81cc05f05d540ce6ca849f047228c2806cd33201940c61548bdc8e430614390502d8c5240ae31c85209fcf17640958ca709be16f415b8fe698a7022c629502982560f8411b81691df601745c08af4a04f17e433b50258ae2189c4ce501f917a237280ecaed0a41392e3e6856f1c954066181832c9c0f189c2904013802614ac035456d89ae153470385b10b6600fc2b686551385405604c8ca897e330ac5478cc9051e2fc2006c009001a0a0a809ceef05622c1c270500d856227c2805cb811e71402665d8fdaa00f08e45c050058a9a13c427b804718591b260e786c881fb064c07e43b38f1a0ecc37650018f1a0ecc3284fff8ab6142a7ccc5651f3117de2fb87a68bf717ec3d34ff38eae0d943bd4ff18cc6236c46c88bb118613644924fe98c1e2fe27f3c5d10cd6024480d855b0a213f7611b816495071c3435e8a829c97137c7254fdb8c721fca7ecc1150b3e19dc31a4fad8c6a1fc27a4c5d9046e1aaa4abc41f12ad1496102852491cf1f1447344cd8f761332566c7c3159924163df890499e31eec6784c618f763182469c7c511a507260e581c895331efc54c41d38f7e074a522c3e5148912ce2eb84b29c6710447a449cd8f823eb23dec7bd139927ae1f289ea992f174464b4add8f7e2b72503c7bf140d260e1f08e3288270f7c209494d8c5e4192012c08d00491f3e2eb87ce905318d44c1467d8cfa20a22edc67d0bb5178633e85e08c9319f432446478cfa191a2efc67d0bbd20be33e882e8ac319f42b0455d8cfa157233bc67d0ced19d633e86748cf319f433c46a98d522532351c6a312991a96352894c8d571aac4a64235846a253211cc2391299087e10f894c8447088c4a64225844a2532332c665129918ae315894c8c5318a44a646278c4e253211bc23712991a5e34b894c8b8f171c4a646a18d4225322e7c5cf129917362e6894c8bb317644a6469d8d3a253234cc699129915662ac894c8d3f1a7c4a6455b8ab62532349c693129919ae335894c8cdb19b44a646678cce2532334c669129918ce319894c8c7718ec4a646398c7225322abc557129918de31b894c845708ac4a6422f845e253231ec63d12991a5634a894c8d371a6c4a645d58baa253231ac63512992086410894c904b20944a64231846225322e9c5d312993f3e1bc877a99031ea46404fcd8f9a137c1294fc18f5a09f45754ae9822616ca179c44305e509862218260941f13042eb8a0e91f70c8c47d4a45a0760ab45748a2682671f3426f81328e431c8452281bc9f270f8c0918a5c9e1b0ea47c94d4d9a663c3256cc74f0e1529d63898ad894d70e6453a49eb846629aa3a5c71113d5105e3e98399082e110c4ef8a8f1aca1d2c6a643a38746376a7ddc2331b253af638880611d793ed618580909b0b14f429c8512896713043d684b31b3609dc13f84e5001e15bc07885a0969f0f945a749fd8f5a13046c289fd0b453e7635e87a6923323ec590832502fa2462629c12718a53e662448cd70905325e26f8c969f1710447e14f7d86e6121a7bbc41b16393dd61b5843509113ace2e48a3c957b0f7c7598453051212841c28abc9edf1b4476f4f6980b605a25ffc5d717fd3d9e81d81689ec7052c0a3820116553d5e4168d33074e1e9a7a9c95d09c638d27a4c43103ee121212dcc0504b638227a2ca3108113cf61f284931446383e09383d298c31d5426b8e0f18c13cce24e840902fa288a794c3e3063516d62da904a9e4f044c5474b8b97160f5268bc3ab060e345a6a1c00d0602377c6a14f0f9a660f72783c56f0f9a1e9a782c9510f8d3c060728b0a9df7363409583e11d3926ce29c807702fa06d45908fd7066a26cc17e84051e2e024277ac65719561a2a725c5c90b752c063e88b010256173c8314c6189ae1d5477281071fd209c2371c6e318c1096e371825a92a31b8c72546b98d722542142c28512a12bae57589508d8b1b144a843f38dc60fca11dc23b12a1098613089508e0b1c144a8431b86362542777cf0f12a1163e2c78950983f307c4a8431d8dc60c72774c6e3218d25ee4bd89509af335e44a84d919b2225426f8cdf112a13a8675089509bb337644a84e599cb2254276ec6e3200d27c64f8895095ab2b544a84ed9a0622542768ced112a1266637189989daf411c4a84c5b98b62542765ceef12a12ed65da895096672ccc4a84ebd9e02)) (q (ReplayFast.packedGroup 6 0x17fc351855b001e03fc07a83d885af16c4156903b07c600b40b482d7122b016c5c0849c9217142c485855a922300b42d882ad20760b941f1891102d2016c5c7894a922316c4156903b07c6240e09383cd1446127236ed03b07c627ac55a81648b630f8c79e82e700b62e04522849c85b3192c4b8402d82ae05341f1802d0b9e20942ec85d519760b6424e842b1702114c02d82e705520f340b080db070a124c833855912ee31844c445599d2a0f64138892089272644632896087b33a5485c42d9805a32ec2ec88250b9e055c172814d07c6288c1c68f3d0926049c5c8828b05b20b5c0b083d901b63c4c0a685590dba2cdc2d88996805b055c17283e3120600b4511838d1e7a049c5c782a905ae058473a85da805b053448184e302ae0f8c24e8b8108ba117c02d867d05ce0bc415483cd0e2a0584016800f019e2a3407885db20ae2c02016c02d1806157429c8a8c920705344c184e50bae01840ab82e507c6240c1b08a23071a3cf40938f3705160aa416c816101b624444c8898120ce1d5448b89690c222bc2488c14d08f2244433e4903930601840a6815708f20f8c24e8d9905ce117c389828b1205244634c8cc48dbb1b744c8490b88f2240e33e8cc511ab1a6436ecead13151a6632980ae8b6305341f18c608ab325e4756897e899b17c433a40ff820e1ed407f897d07b7135c328878b0b610f6657a8a7907a619f414585d51312261c4bb89810fa613345f242e587c6305417282e7148a0f1c24e43c98c3a2fe21c2c99b12fa31844c742e5982a0e9c1d4879f0f321e8c0a683e314460f6c110845d024e0b64739816105ca0f2436e8384879300d46c64385a0ce39d41c28a23070e0d840818035129e24c41e487491046254a1e4cac310362064272866d0e9e25a42ed42e59446088460a83e3024e05843cf83db05b21e643d18d8d006a1b744aa879f07b60a2c0a68ead129d05361f182b11cb20534173805500b60a166c68d92829b39641f1814d00b60b947688d92829b25ec1588d3307c60f247948dd50856117c0a68275105a0a143a78d2512f62ee434c894e829b0ac41f183c91baa3ca422f8d251a660f64091842b029a08cc4bd8e5917721b440078033005e09ec60185590e9e23544cb8eeb12c9235669286998d321a7e39f88030fbe24ca34cc73f127d156611983e302d60ac46998ebd1d6a1e542ac855d0d3e1a643f6897b1ee226543a1893a8ab31e843ca85390ab2168c2ed43c9874e0ea40a6823307c623541e489af02c123560a682331cb214de1f1849c829b396469983e31b262e043d187990f4a0ea41d38ed70da2049c09580910d72127409581071d7a08dc114814d02ae1684692895521be24544bb8dbb130113462ce85371e32134404580b30f5a05ac0b189e11aaa0f8409c48458e2627f2392c52f0a5213c2373c235044602422dcc06112ba366c272897a8b6b16e42da46e5846a156c354462581de36a453b846b08da089c5cf4615905a0aac7e646139cea168227fc5d50c6a2782212c5d917950ed621c89d4854706242054097812e136c6be88b90fb6230a04bc7fb0f220a8c04b41058b3e295c3c9870a812f1c9427f4003820a000c224844b088610e421587f712a6250c4a287d3012e251c33e8def0bfe185c4868d7d1a7607cc251891906e31d0c4984245870a40ea04bc10512a6139c1228949012e3d92122c7d30006112422586530f72159430783b11cc242ec712853318a9025e36584e70afa2a0c08289530fa6000c32985a70f721394122809702260ec42d98e5b1af9091600186530f720dc2104c1bd005a06fa082c7b9084a091400184490896110c21c842b0ca6169c3fb81050126353429985530bfe1dec347874f03e6082430a83b50c26240c47f87f50f2a1e643c984071aba0d4c75a43b5876a248a30accb70fe5184e1f286130fea127460b87990f5241ac485873f1235184e4888fb312661cfc5468964819b033452045a984fe29d2299cd7f0d1514b635e86d8876b1ee421282450fca000c224844b0872194c082861306f6154c1da877b0d0e34242d7871f0a6615ac41e88d50a59041632985a918aa234c5ac81050ea6386c61d8fc90d0e18545db45a98ca636ec5db8df88a5b1a1c34782090c49109632981130f7216cc00182450b5e1e1c6be844908962a6c62a856b1bde14cc70d4371852e0a8c1b883b18f1e0ec42d7437186e20ef2151c6530f160a8c2d643718b522d4a151c7850dca35f2122c0030ca62dac1da80ae812f25244808923128e366c4a7408380c2175c0b5400394ce194c3dc89a314ca201c54a8119022e1e1c3ee87db077216b41a386e718761a1c04188550112234c6f18845111e14b427b83710096000c15140838ca61ee453287dd100e1f6c4d18119152a0ee41a387870b5a1b9c61d86870d1e045c7b58cc90106353472f82090426025c27b852d119620f441988c5114e23544748625095e12c43a68839047e091421283209aff028434340838106194c53287870fba1f6c2d68c3b09b61a1c45c85331185184e32986131a9b194c6c5437786ee35fa687c3df1976104c82882251446127a618c145202a051a5dcc3df0562353206ec28f1ec630c406e814903ea394a2c5c0e9096e162c5dc4c7d871601c419a42c58f723d8416282c704c63dfc41c8e39161e20fc68785671912) (q (ReplayFast.packedGroup 6 0xe160f783e3146a3a843d887cb062a25541c084670122016c01281690bae41544a3438183de0d7e4e0895484df07bc2d383e321a224344a1891314ba30742338999001e02440128121062907861f1805503c209bc1af827b02ae13a404890d108ce250a1afc3e3210642b452d84e884df02345f384e9215907861f181e116fa002c16f820b17ce24c42158f7c83c30f8c8088055085607bc2d38d25062a255407c816103c2009404884650b62250a0f7c94b070207bc2e58b1112aa252c09587d103de174413784e305620f8c51a8b07001e0e041c283cb0b96251c4a4846f09d241a448642d3800e2552137c35f12960b4c0f785cb129209bc486435f929604ac3e883e3146a003c4a5812b07960e041f183db09d2436c1af43db929607bc2e58385070211bc18a435f8702252c1ed838484df0f2c30883811296001c09587d104de17144f9895484df252c3d285770fa20f8c0958a35001e375415684e907960e14215838106be09ba1edc35f1fd907be4a581ef070a07cc215838106be12120f7c385129604ac1f181691d3a018402d8d8d1baa0ab415881ef01210f2e1c2894b0fa204ac1f185cf079636346ea82ad05620f645148091048a07be0f784e317990f6602d823502d10f2e4a585cf070a1f4409583e31d3a404411a83c714510e164a587d102560f8c57a87a5070a173c6c685bf1d3a19ac11a90d8870b252c0958ed707c60f4c156828b15ea1f441068381146a0f6435787b50dda13541e5864b070a252c0958ed71ea625221ecc3d912960f8c57a87990f4636342d4894e87b30e044a5812b1dae3d4c1f183d3055a2bd43e8820d146a138c1e5864b12920e166f689ac86bf0d7c1c0c02d12890d7e1f187d1025628d41af83ef21a2420c16990cd001d0d7e4a183e30fa204ac52e8fc705623d4c18acb1112a90b7e486906712c50b765f3882b001d02e675f80b91d910b4e1d483e31baa15dc1568fac859f0ea452d82cf01220364233879d07ad0b3e0c390a482af0e047f54153915e16440b540ff80aa3b32016c3e301fe0b4c01682dd02a624520a6c4d7128d03fe01683e3059e03fc09587d1160e0f6451a89ae81ff00b40ab83db02460e144d7838502ae0f6c091802d01fe09fc00740ff82ae27ac1f1816b045207cc36e802d07b6048c1c286d101fe0b7c0a684e5059e240c51182ef0e2a142c2a285610a361474007818f04f60c5448d88230d221844307891e862b116c3b5835f062a0e947a2438585be055c0a684e5059e0f8c4818a2301fe15f4016800b049e094413b838508261b744f5845b1da60d7c3b5851d09a615842854413859e0f8c4818a23005a09dc13a80ff05be055c1ed81230afa05345c6893b1ab610ac22f869e870b0b3c1f189031446246417742df85be0e1411b8412870b00b413b8cbb1ee50b7e016815707c608dc0b5803318ba0f6a0abc2cf07c6240c51182ef01fe0534016893f12220ea40918f0d144e0f641e98a790f361e4c06d80ef0856114c3b881570bb21c5413e830f0e5e0b7c1c2855909250b7e65d82de82af0b3c1f1893f1222048c1e9845308560ea453c8157029a11e420984930cfa2a9c662493f805a09dc16783e31206288c17780ff029a1c542ec893b0856117c2298493154e255249dc3d315ce041c3e5894b124342844aa4911801e00b4485c27f04f6253c29bc73f12610b3e29b82ce85b71ed416d453788a6117c215814d12aa31944a142dfa05a1fb2167c02d055a40ec1f182cf093903fe07f8949121600b40a683e31ea60b7c29b803307b2041c0938a2305de0a2c4a583d1128d242e01683e3049a2934511890388ba383a29bc903001d0b7e0a68f5309ca240c512903b07c6175c5558e73001e288c52640ff829a00b41f182df1222260c38984e5121625242eb8e7b1242142c07f895d1276003c016814d04ea14dc21584530d3f258439f893f0f6a1d5434f4961932e31944b24537846614da49dcb810ac2003c29c8b4115cd03fe0a6898309ca175c28583e31cf608dc2ad8b8101fe1a745a0893a87b70f8c1ed495d87c6117c3e5893b95ce003a490c71309522482499c7df1af924860a6802d04be294233dc67b0d45242e2728037006625242eb87cf121627ac28585390ac1244648889489237117c1f18b7f094a19d411b49119222240c0078919805a053413b871492230534016827f0e29242e11b85d502d5240e09180f107b116c663385d487b7289c7b343d987c6289c81d816085a700b41f182d300b62e041e9431d863a2482172c4d70f8235a44e686510dde075c3c2875707f2210c0b98f1c85b71d547c88be4848b01842ec8168805b00b42098245148903fe1f184a51ce6288a016c2e5005a16c4156903b07b603fc16d83d913210f6e1f1812b1ed22e3a1ecc3e31e6e117c1c6849c85b703fc01685b1055a40ec17283e305b6240c1f18a7920e205a216dc0ff029a1ed401685b1055a1b7481d82a905160b941f183d1020e29e40b48e9d00b60b6c0078b81172203c44c48f1320ca265a1e8c4d705af1ed46b440ff829a1ed42d8828b12220b5c08383db0b620ab416b802d0dba048c154800f01f200b42d882ad0dba0b5c0a78127207602441e88123029a24442d384e50fee0aa414580ff12ee003c6d98035121503fe09181070f6a036c09d8d69152e4284585864b1976) (ReplayFast.packedGroup 6 0xab405c8105001e15cc78687930a6904160478a63055a0e9c13a82fb04ba0cbc6c140b99262020c4a78025016f2bfc05ac7ab0c6a1fd2055c0250baa020c4a781ef0b4e00b41f181671ce205ac091823501220ab405a800f074e20ac79b89310e92254c3d586350b3a167c52b84a90f3a02ac77c8f1506ba097c5088eb4816b0f8c01285d502ce048c041894f001602d4368827b0b3a02dc49840b587c600942ea8e7102d608d404882ad0106253c0f785a702ae0bb41738931153e28ac46080ab016a02de31a8afe816b1f3c38a810481571e943ce8b9081070094041827f015625242ea8aad0b261c8a055c1e303de020c02a897b0f8200941f180ab0e26251c26b80b7129202d42b28007038a088c0b080db0bda249405840b78baa03e40b340b581561c4c4a381ef010601544bd84d70f8200941f189490aca001c0b889550bda24940eb80b101b6058411a8b7d21b102c666d8cbd0efd02ae0f7808300aa25ec3e085a709ca09fc00486cb004a0f8c05b82ed05160ab40558a63012224c411a83d9017205842ea894701b6252426b874308f61772055c08300aa09fc1f180250446058401a86e08107020c0f785a707c604ec05889490b7213844a38c611ddd020e01281ef07c625543e5808305160aa4158800f0752048c7c98f3707ae250c049823507b20b7c21582450baa31a44a389490aca135c3db8e4f05c9020e01283e312aa1f2c786800f074e28d413b86c103ba3b4c79b82d517ba1c4c02d8235025a0c4c28e81e31292175460581e111f900960f785a707c600940838123024e048404185b90f5a13844a38eef07a20a2c78d89550f9602ac00783a704ee1b047698f3705aa065c5ee805b025a02d4189851d1812054c36f41e1915e05aa055c1ef0b4e0f8c02a80f9099609fc0f082e70156024479b8351059e23ba0eec3e3074e09dc7488f36816f0f8c6ac81dd001d020e0f7808312aa194c3db8025020e16bc6368787128635f440283a508561d54794408382420094093812303de169c1f187cb010602dc0488b7d1e6e0ab457387990f4a003c02a80f91c2e2a442d182cf899a0b7205bc083129e009405b82b1059d02de4a781ef0242009409185a709ca02dc4a38e5705160b3e0968536816f016c1f185d71556144400782a90931020e3e5894f03de048401281270246169c1f18a9f059e01842eb871106be02dc041861b01ee003c48683a705522b9c415820b05aa10ac49890831ef90d7e3e583e316fa3cdc573879906731e946e8800e816f175c03080b5016e142c25484c31422003c12f819685bb1f2c5be881e859f07bc3e5894f004a049c2d3873f0e2a24c4158812d01223cdc3d186b8825b049c09183e300b60b72090c949004a048c1f18121025a0f3419c82cf1e7504b60908025129207bc0f18b1112aa253c3db8107025a048c1f18ae7001e2a5c325881f0e9e1cfc4988be705162fec1584339926200940f18f58859f048402d80251292078c4a7812707c609be4158536824300944a481ef03c62c444aa8107025a049c09183e301222df41568ae70242003a0f1c1270246041c0f785a707c605c4030871312f6290c272800f04fe02e452382ec82e31edc2d384e1128e2de4777412d92921f2c490412183de1edc02a8949004a041c1f18b11129e25543e58a970c96207c08dc3510e7e0b9c063c27b126100961f1811b145a0f4c1568025121a04b47499067024100960f7811b1dae1f042d383e307a60a2c51680c702e2016c0f18121004a059c05a87cb07ae0ea400789490bb63afc4a786af0dd61d3c40f864b13e905c60b881e381b6031c4a4861103de2c2c4a4417187c6046c86c80c703de3b5c3e083d3051628b42d3812103c60c543e58f370f461e641d4881f001e1d3c02a81670bb616a45fd894e82430f8c0f785a702e1031e0f7811b1dae1f041f18a2d018e003c1d480f107ae1f2c4aa8025059e2702012c05b004a0582063c20b03de046c76b87c107c60f4c145805501f205840b385d7128e031c09090d901520784776894e83c3132c13f803882431f2c0f784d70f82078c40f874f0ddd031e0f7899f1dae1f041f18955004a194c74490d91f92031c3af875b038a280a08dc3e303c20ab4154811b024204b40c98c69215a2974137800906bd04b61f1890d05be13a47098091001e15cc09641218236078415482ad03de169c1f18121121a3a4c833817182ca058403085da82430f8c6348a5d0629046e0f082b1055207bc1f1812116fa0b7c08d89490aca18440b885850c22082c66c820b0c2215942c3899f01d20384598417187c60784154812116fa0b7c08d89490c22082c158828b03de1f0421584871d5e1a4208dc3e303c20aa40908b7d05be016c52e894305620a2c21581ef02760ebc08d800f002203e40b385d7128e0f4419c81710d921adc32843398ca21e343c283f882370f8c0f082a902422df416f820b00b6024c52e894303de0ac41e3828b085604ec1d780bd01e2282c73d816d128e0f441c08655023621bc42d848706720fd43c483fa870339ec84f412183de078415887c1078e0ab4016831502420d7e0f781e105621f0415482ad07c6003c1c0805501f2119c830816083c307bc0f0846508de0d7a0f0c1e1005a0f8c1c2800f07523c343d887cb062a04860788a0b03ce024423a80250241)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fe5e08cf51b5904f609f813d070a347419e8b2a8a372a7428d881e93cb137c3e6825317ee0a2c3a78ccc85bb1d543df8dff10c60b7426c49af8a9a26bc4cbc9971675278e16e84dc939b30ac401828b15b1270670e83a90f4d26be61688431bc2232a4d6cfb704ae3cbc1b5883e93472e0424f499d87321e4218dc105063517ae1fd83ba8a57174c4ce42238fa224420d8c56f0ae638742708e8d044506ae65b8e62802708140a581b103561a2c3488095002614ac2f58c7a93371ed458c499987762502403c025128109f6389827d1b311ba63aa854d0aa6152c4318457015e201c40082950f0a1e1c3ed8de30dd2230c4bc8daa88af1d542a685530a96194c32b8d9f0d6a31246d18b4a8547115c151499789ba30b445c804705aa230a4cac65708962e6c0e981c903b5264632b8b3b10850d8e0898e3b06c5263e3e6894a931709e449849899a161612416c82d001d1f0e3e18e50930f09f44984983949a0af237ac2b70121142e29e8d850dea142a4bfc74312a50c6e56a831a92fb403469982b115aa2e2a4bcc655169125de2ec85d3123d25d609587930f320f8479c8a7920c601745c049699e8230424b2cb0b1732007c07540978ca635f443188070f121e1c04b85ac90d31cf439887b30a9a012427b86d318861dd47af837b1bf2201c0e588688c07180c7ae48098a9a230c50188b909ba202427a801901321cec52580a092c7181c5008ca492c31ecc32e880492bb3d1c2998856917b047c550886f0d6e0a4445e8d28927f1adc1488e7c92773774498493398f224c23e0d01305623a8a2b6c2970f8627944eb86b716550a7e26b8d8f0f82391c089829d053e15b2490c7411405247e4a4891b8036240248cccad10ad245630b8dc89227419c0dd48d58bfe185c752890c919f384c486477da0ce24322d9c46b080d15ae23588190e9e27e43b4451d852e1f0c46780af0d322ec4083864b186e252a1a9cb63061e0d4c38143a38f561fba18ec56f0ef90b7645d8c9484f70f7c51989548153343c1ef8a33005a0e9455e84531772376c14482dd1d8a09ec2b58da70a3a147c54685ff0c9202a4778831d1e36241c2b0897e84f700b41ef8453074a0a24762828b14662ee468780a911aa2552054c02d07be114c1d282891d8a0ab455e82dd1a723bf43e88bd3071a083424e818f074602a4472827b066915ae546838704fa0cd42a083a508a627ec7ea40a1975612ea022c04509ea02840a4411189ae27342d9856b0222280a488c5c713c5234e21c8954915f009448048638c9e374a415c1ff0426215a3ebc6010b091f3e2c285690ace26da3d8c349156116562ca881c8efb171c57e46098ace18242c2421f843e417a3b5c1651e4a059a3afc27704451d6e3aa89328e93252c662800312811b764f3894885bb0f7c16e8453074a3cca364c9410006252a35cc00b1edd1a7e12f8dc28bdb168c2f6859c8cbf0abc17346198fa20b3a179c7df05e509863ef82608c2b32244db45ed8ade177a2eec64d11cd16e61028b648b631d541ec42718eaa1ee45f2878904e20eec61c88068b5f0ae420343d9852e0f622c8c2af169d104e0fe844b082515861028b088ab315cc2b781388763361c1d883bc8a6f17e428dc1e90ce913a62b785c70b3d13962e9902489a710d453e44ad83fe10dc24444999c52234a249c09306fa084c2a98a7717c1121e4d3829f086a321223acb9b08df10dc1dd421984260862233cb830595104e08781d30cae076a1fdc01b126a2e6c41f886310da3e242c28587003e02fc07540ab8c7a02aa1facdaf01ea237a1edccbb0fe50f66057864b19250f5e0f49026828f07f44ba40dd8292051c1cc8d6d15be0ef465480e301b90f4e36083ab0f4d0f463cc8db8879b1f1c38043cb8c9627321e3c7d50fae23121c2c015003a0b221c0c39d1f010d7e32586a2865f1ee44f24313873a2faa176c39b1a0234b2172c8011006112c32f42df8c323392041c5650bb2023402e80831a6205aa16ecddb074a126c73383531f450416158871102090b56297852909ed0b3e1d38ff6854332ec75c426f8ebe0a5421d8ec10efa201a122c7110c29088e360906e83c710cc24241e18c9e1f748758f471c0507763d48f9c832f024c5c041718fa63b0a0a9c54d1b8e2a4c343414f8aca04b63298c70824317547ee411b8a2617242724037806e3b7a082c3df08ba2e045118b5a81731b0c39740b78bf617f2055c8210fe1020e048901b046a3ffc0b484d51dc500961f180250106041405b80ab01720f62055c105016e009411a805b010602ac0f789490aca253c1f185d9128e02e40b080db166902e602d83e3011620ac5318235024604b400782b11d9e01c405c80ba820b041404180ab162225543e5894f004a0f8c79b8b7d07520e9c40c881b001e19b402a8091055a046a082c08301562c444aa894f004a20847b840b98ab61c5205bc93101063d62055c0250106253c05c83e3015603e4078800f020a049c41580b71261041605c80ab01f203c400780250baa020c4a783e302d2088c13740b9815603e4078800f074e08f4041894f03de169c1f183af057e00ec030805b029e251c79b8ea11a4a255435784d719e2196462786e909e61d7c3ad84ad174a0a82055c0250baa0f8c055805b01720244093822302c902e6055805500c200942ea808307c6) (ReplayFast.packedGroup 6 0x184e56b89308b6329ec4984555943224c2039c073126101c6038893085ff0bfc4984327864e24c217dc2fb12610c8e1918930864b0c944984383870624c2182c30512610c0e181893080ef01dc4984301860224c21c3c38712610a0e18c828281030c64040439186320e42188c31906210c3e18c830e86670ccc4984331866224c203ec07d126101ee03d893080eb01d4498432d865a24c219ac335126109d613a893085030a044984389871224c21c5c38b1261151e31887208a3b037c5a6450386b2135438244ed8abe1aa222ec42b20b628c2220c5cf0d490f661ae876c86e31b1c43a430981f601e47bc42a79a3207643bf425d8d8e0a9c184825c84430f94047822118350cae2e5832a85fb0bf4498432b8ade27847e9800e85530cac49841958f9a325c26f8711048a2aac00741758fa20e9c57382a9171e117402f90e4829b154c3bd809f0d1905062b3864f0fba14543d988010eb232cc77a895d19121f5c73f85330d1620fc44f8873003e0654060883919ce05d209fc755015d043e41988e90e9903de3ed88c681670e6405782970f721a9c56f89cf08561104059810f027605341ec809906e204fc07b89530c1e1dcc348413f827602bc3a78823103a206432587931ade17fc3f840f78166043c0a683d906e21ee4057890d129204fc4a38547219e03da09fc29707320ef44e782290d4e2b7c220813b0132041c6158a5900760b2c4a9837b028103de4a589490f920a5c1cc83bd020e03dc2b7813f0f861abc4a743d9852e30ac1cc89cf01662d140a6842b0d4e02bc3a78953198a20643c98953198a1fba1b8c6a7128909ce5858c890b0e3e24437886d10b6236c33185328283216c46e87510eee1d0413c8e290d1d043e087890081332edc04c809f0595043e05987b9052e0e641de8113139e11046158adf015e2c3c42d88dd0ee61dd40a0827881670a5c61589550166254c353829718560e6405989cf085602bc3a7810f103204f63c987ee821f209c412897281670e643dc8297077a1a9c05787d9027a0dc409d810f0166412439d87330e861d043ba88c311960b1c67a886b111209cc00282431f0a30d2059c399077a041c15f8945104a252411b890d0baa18dc07b86ab0b3a058c28180b3005601921b8c13d0f720a5c61580af12aa0a5c1cc83bd139e11042158adf0d4e1d3c14b875112021d0c498810702262c3c1b883d9209224821b8c96d12de15bc2e387c90cd216fa09ec7b90fb20e644e7844108560a5c1de8c2b15be1a9c057874f1ae60dc43a08743126204f41ec8944827b02bc3a882970f72241c5878a030ace181c3c886b702790f66412881d0cd219b4590903f11fe044c48b43718732273c21586a7015e1d3c1b8814c8787159c7c4887111950dc64a28237104a2074336837105932c84251414d852e043e6158954815f05344a282c9011202bc4d4842b14e6043c04480af0b9e0f62164c10f011202bc2e788250b6225520a6c10f011202bc2e789a9087225543348c92822f05a4064816a815f0a5c08b80af0595045e044810f02760a5c3dc80af0dde05343bd84ed08ce234463740af86f225140878089046e02bc1b089a90856128c65d8952815f0a5c3dc86ef0786045c05784d7129502be4d482970f72275c0ea814d0dde043c09d808905920da442188bf06c208dc21584d90b5602bc251832f904a2552164c14d0ef61d04276855511a2119a0a6c37b1f71045e0878297027626a43dc89d703aa0cbc35b878d13f20b24165836f06f633ec1b4883f10de221408b8c35000209ca08bc7b9052e0b2c1b489a913ae07541bd883f0592097c19786b70d5a27e408b8839070a0084506894f029a11fe23f894887870a5c087813b13521ee437789d703aa0f0c4a2447f898223f21e1c43506f21dec165809d09da0f0a1bbc7ad0f423744507436d9c3a184a0a6c94b029a1bba18fc7c912a906861bc877b19ea0b2c2a98f8c81130a5c3dc89d7065e1bbc4d481d50d6e068421a8089022e16ac1bc8cf5059620e472f883e811326a40d0832f0d6e1e3414b89d703aa1ee437789f9021e04ec1b6843508720a5c044847f10560b1c67a888304e5022614b831f10b6022442188dd10de221c45f8279186a136400084ed1ae10c7e18f837686db0db435a431f813a011c13c901f09b109e67f0868e83430a5c0d0851d06de0c7a0d0c51d1c8a0cbc3c689a9052e275c0ea87b90dde043c09d893110be097c13c8281058e33ec43781a1186a02f400741a183aa16ac0d0485f92621474722832f0d6e1ab44d4829713ae07543dc86ef13f2043c09d885f022e16ac0d082c719ea2eca0d0c33d06f61de4343868f03422eda42fc2bf0d6a0d8419e837b108622fc26c84e70e320cd436c8e650dc11ad66e3877b09b2154c45f884d08cd1476722832f0f0a043c42f894513f211ec722832f0d6a1ab44d4829713ae07543dc810f057e0ebc4a98a810fde25543a488630dd214742e8877b0b961c6451d8523197d217e0868b430fd217fc4a4890d0f5a03dc6aa894b0a8e251c26088d48a530de46e382cb0ef6027429484670e9a22cc423456d976e256209fc5cb0ade1f244fb8b8709c5043e480810f052e044c4eb410f92020a5c587810f00922f0456483690ada0084563410f852e2c3c3dc8f7f065e1bbc4eb86b7027e1364087836910bd)) (q (ReplayFast.packedGroup 6 0x12bc4a34267895e12d425b8ce8845740ac3f9420981ca33520afc7990fd902ae480894900362512044c3ab075a003c184838f07ae022407a8267095a2554115815f01561b742be83a50f32064c4a0874900060824491813f0e7e253c6318997128d082607a8dcd04110f5e2008308871f02ac4a2426781560c243cc863d19861fc2104c3e500aa12740b0816b144604a42ed40ab82be25fc3cc87a50756082424980ab0629082604480f50612082432188ef0062070a104c31501120c241fa80f52102148423c820902be0eac3cf87990f46099c40f874f0d4e1d9c20587f502fa06e4048805106e61cfc3bd85450a9a02ec1c7894f0b52251a184c97f02bd08260af897f041203d404487a50f320c244aa8405037a1fc40be83d70d2a3f64588440592aa190c588430981ea02241fa90810a421e8c200880d061206ec202872e861303d4044815f07ea4204290802f006209b47ac420982be1e644a28209061225fc65d87f0861308240af863d12fd08ae1158a3084130e946818941075a03d404489450612248c325815f072e064c09d874312a60fd4256895507ae19dc10481c50bfe35bc1498449077112b6411840086130f9402a8308892718dc2ea888c88031e643f7430982d605842db8e2a80531e643d180291725099e53b822b88023b6a0afc07701ea24f404481bb080a057c1d2822b095a099c48e87990fde1e8c397874f038618f465b89b3124602bc4a0422b81ea01dc49e8493012208ac0148089038606ec202815f075a0e943d287990c6e374418488f50aba0f9c47d80ba895b01dc07a893d011206ec20283a509260244115802903861004256802900ee15ac4a288fb05921a7405d456b8bea191c4b78944895b024403b80f50376057c3cf8479162225541f3902102c2309c2db85cf105e206a249c07701ea02240e181bb0bea1014200879f0926099c290863b061222244b783510eca1ae2249c08901ea01dc0dd84050f46234c397422b80ee03d404481bb080a0cca0afc9f7018e0aa2044ce930456057c4bf879901123932115c56b129a1f947498337045607cc0c98959092619e2133c79904ce421a249c94f074a2504491879f07de3db47ef8493095a23324acc56b01121e645768dfc929b08a44a2456b845215ac4a24765905e20622b5c56b1d2607cc3b2807705fa0a04199456b845208ac74981f30ad5234e1a883308cf30224115821b01ea1e943cc895516223cd42e58679129a1484264864111dd057e03b815e8ecb2f3c58e456b874a25044178945129e1e7c49183790ad6234c24446b982ba2552044ce9306161e8c044872e82bf031c4ac40899d260c2c11483ab0f321d3c1ad835d06a21d943b38e8512aa0574195808882bb25240038944811308ac3cc83a50f4a37440af87990f4a08ac07a83ad07562234477815d0d7202244914aab82461daa54fc56f0b922e1a54ec4c11481225628c8894953708ac4864a95870e129a549c25f1a6923ce479883f0ec22e8a548c4c516652a263d684c117fe03c42b98db6848b1f3412241b19dde1c3c35e8ecb156e06c2540c63712190bee373816b02ca016c55a42b385660bec5ee4a7d965232ea2acc06501161562118c231121929ee1f2892294f3106451c462186020eac82e838b065917963e487a683170eb4203840905fa062c0c380910eee27dc03a83348a4f17943108527200529d60428047195d20a641484e894cf1ecc64d4a659c6e38b45014a638ade3aca13ec38704f909161228c97001d297611b86ac8bbb17744db4997932e17fc54649979532001c3dc8141132a2c2452d837b132e1d4c6e34a5b985a01a45db4053831223944fb8053012126e63f08c008dab1e143f189b90da9296640f881b0eda41b44104993886e280a326c64d1325020e041809094a3022c041445b87c224cc81d845b0706127a161c7b50eaa3ab43748863052a1dec1bd82c30e621cf46f2857f140529361ae86e6948f1e642044a458d5a0e947dd4a438166250a520c98b1a4d28d670e85a288df046423742ff85fe024221fc839087d260e4c182ee946720e40fe883e945b1b1c181c3030e5d22f65cd88bc94570e645cd8d1481c315a40708586944b08643988f751c511c9e3988af90daa1cf439386b30f9d25a632c8c7092633ecc498417582ea24c2164c2c9126109f613e893086a725a449840ff81fe24c218cc31906a5055e0ab893094330c6476346258c4a24c2508d0331261283e6918930941740644984a01a07a24c24fecc7d126127ee544893093f3350c49849f794c624c247dc8fb1261003618c800c93e73f0449846db8db624c2029c0531261279e5e2893093af3a7c49849bd9c3e24c24d9ced9126126a674c893092e73654498496f936624c248ec91d126125b64de893086e30dc449845e98bd224c24accf431261245e7918930920f385449848ff8632372a311c6231261163e2c7893091c727ec498426784ce24c246ac319210523465cf8930879f0f3c498415182a224c2463d00f126122ce81b893091133f5c49848879bbe24c2441cbdb126121d678b893090e32b94498438f86320e3a42fc319180d209e5a38930904b0c646d347c39b7e24c23c6c8e312611dde60989308ea3305c4984721964224c2377cc0f12611ad65e889308d5b306449846a786322d8a346cbc71261) (ReplayFast.packedGroup 6 0x20fc437883900f230d43988e2880f324343088fbf128e082c4d089f505160a3c4918a250e223f344a5406f929200c45888955129e014448689f50c961844070833708d616cc2d88883072e1e7c1d68d03128211d440f800f0e9e1da4008821915462fea018c94900a224344fa864b009a254c23c807900620bf45468a1b011a01bc1a8834f196e2f0c40f406f86621ad4196802f00fd00c602689530f522524028890d13ea192c105861100f22a3450d806f0502021c32485f50be600c419a8361091210ac20487a307ee04e2018c2810c9600c40388f310dbe1b8404887a30d7a102453b81eb12aa0fcc658407996362432037c94900a224344fa864b041618440268953003624045468a1b00f2021c32488df174223ac21583010912003c1b0806f066a00942c7807f057a029c2aa81399f7e251a043ca8d0f52243410584790a7a150436f8be9066a1af41b08489196e10ac52c407980a201344a98949151a413c50d890d13ea082c30883ef04be262c4c3800f124601bc29080790fee3db410c8fbf198e0b1c4a3834503b232041df8abe80f311e465b406f875a24341058ba1085609a2028c949009a254c00d890108f2014403c813902a22bb474989c70a421afc54685ff0f521fbc0448cb704fe12a436f81ab010e203c03741ab880e36a44d5415195da006c480808908f202340a88a7706aa0d740d5863100de14820a8c4071e820c2c290413980a2252400d8901162225547ac88870c4a003a043c403061a244a03cc0511292006c4808089010e01e4045817d08122c4453b8954810f252400d890101120234588895514ee101c6d48307001d01e64a4801b120202240268953012201cc0538079010e10340dc8a8c810f01344a987a91292006c4808e9300a2021c007831112522a3435f894b0bfe2e64254826d0dae0a0c78582e30bb6045a043c04d12a61ea41868e4c80f302444a7873f00e501be206872f03021b1c00740519292006c4808089009a254c07a854700a201e403785211622255453b8409080e05f47da405192920b4c0268953010e16244a4801b120203d40268953127a021c00580891cd201443e58469180a1024353872d06163b8428d80910fd60d4a028c04d12a639a44a4801b120203d449e80870112151c005800908f205442048407036a1a9c396830b0b2a02443f5805106a604e482581610bb60f9c2d48f5886a71f2440f85b50f4d09fe5cc85851296158c2f241519282340c02689531cd217fc4a4801b120203d40438011032610ac53b822700a206ec2018151007212a42c68b990b0a1e3c2b48475077603ac287811c82a3054413f8f5886472f7c286415184be25044918a171841021e4a4801b1202022407a8077127a2c444aa85b31d2635148408e6906a626cc30984690d72097c4a083bf124501364a4801b0c1e01343c087b31a062fcc4808955165e16148178e2f01b612a46d8841d121a11dc60283a513f611a444388c7001e01cc0288353007214e443a404d8fca252400d83671b62107c20e890d1202221c0449067010e003c03b8741127a1ccc0268b5d09520a9439d8955129e05442d980510121021e480890d0c1e24a431287891296255443087d31dea194c4ae404d86ce107c4868949003624046d8841d110e419c30788cb10ce0c8c3c4800f00ee24f40268077126a022479688430d221224570854506c225542d98e931a560242026c3671b62107420f890d1292183c46588670646230c46c8847010e0cdc2a7804d0ece1a1a3c4c901121a02f4494896512951d9e325890d00362404044860f0fca11e4003882f12aa198c7828b0b12ca11a406180bf133101361b38481083e24344a4801b120236c420e888720ce3a4c6a2860f126a1f942a28683208a2554312800f002201dc49e81bb012206140288d2b0c8e0e2429e89230072153412f804c8a9f252430783671b62107420f890d1bce0c8e4a4801b1202221c8338089085611f47a089e70d221a2c290854503b201f449e8c3b066e10ec21a8e9311a202444aa89411a8a003c602853d00a234ac191803886cf252430787e90faa38dc5b9852f11960d9c3b389411b6a10d47188f2d0a9e210a3b3c94900362404003895506ce10ac3078bf90f96009449183790e76054c0d743678c1e1fa471b8b730f121f5429784850906230c3b3801b10560d9c49188af12811d9e1dc833b10551d963a087331c6e36d48264749930e0e9418090308b670bf42d946dd9996095c53241cf839e287205cc305017115d62ba8e268cd319a44aa46b993ee241a0d7c60f16e61ccc3a081af003e33ba1e6c4d507991a760498a31126224343088cf8828318040a0467b904219ea34ac5710baa189c2cf46799e8224320b1cc2702c519960498b5701ee2efa11ac5d90469070e0e1890c846b017411a816a8237046c2864597825e15bc2fd85f701b2165c57b42b985721cba092c1250ed518de65d8a1a8b5f1e544f28fcd085616ba317c6311219186e3e98d7c8b6f18bc48645a58f3a1e843ef89cc8ad703e41f0861b02d6364c01587990b4912b62ff8637211e243218ec7b90639124e1ef8b8e88831eb43198aba880b0adc3814401888624121fbc4c512750fd61fb83f905ee05cc44a43d78cca11020efc0e5129104de0ef8c2309d204da1c7c6590bdd0c26072858d129e))) (q (q (ReplayFast.packedGroup 6 0x2552234c46912a9115e4118954883b1f1c4aa44118f962552201c5c913d10fee52d8ca881071b9c04143f38fba25a21b1c7c506c50f8e20f8bd6879b1e2c69743bf8f7e26521d9c7c514e10ec63dd86e886cf1eec22b42f38f7e0bca172c7bf05c9061e3e2818686ab19ec35543538752165a0a8c00902a10d3e0a987c086871e543f7431b84063dda0e4c7bf03910c562b9862286171ed437543078f8a11ba17dc98b0c410b8e1f182fa85a71eac414417587be05d2159c7bb127d0a664c586d8851b159c3eb427f8e1a3f9a134c7d31005096e3c183b284771ea411d41d38896074a12bc7ad1539087e4c582b284330f7c18d4213875627e2106c5d9205107fe2ec86e483df01c42f441eb805a3bfa0e2c6bf140106e61f08902836b1eac27f41ab8f9a325a0d0c7d104190626056853a830f044c1d8417786ee2a220a9c1ef1dde169c270415181e22aaa098c3430e5103ae10f890c8183006c50089488117199c4aa40898fa204c433585be810f1eac31f87f480f320844aa40759b62107c044890c80df1adc3754031809a25244a98031128601d4037801b120200944a0842d1a060e641dc83bb1f1e01e419d8f7509a637d203cc1d700360fec2ff86010c1a1a045468489129e0df442d8a0310de3e244dc406f80de01344a980311286252400d890100ea00944a08f8f085a340c1cc83bb19ba01e41b58d8b07f617fc3008a8d129e33fc0ff80870d62280a043c48103fe21dc50187e1074101e600d8901004a250421684891a060e641dd8f8f19ba01e4796818707f501e600d8901004a2504216848903123e3c4868d0307320ee41dd84d3090e0a643bd858f0d0a38044a783c30b0e161400f80bf0d9a1b4c36a879080eb01bc01889431292013403c80751eda06244a9892321a2104400d800719ba2554075868b0a661a1c2a689470182253c23d808b0e3a021c0a985290e9a0a540a888ec810f006c04341539aea1d5c54940c18d0e1534299868b000e255466e81890036380406080879056280c43080868183030464a884902a20a5423340c18ace1f8c64480870b0a17bc00f88650da6030441d828d058d05463e38947120222ec42484db08ce3894145829312962f7c4a0812b1552316c7f28797210d03ae00389550312248c00d85ff0c022a344a780eb198e084c0c38685109a3cb43bd8e0b1aea0d1c3a786d308ce1fd427384f10f2a1c6c1e640eb885e11f4440868e80eb01344a989230c9601d42ff86810cfe2c444aa8f6d198e1dec215874f103e1e4c3fa40759eda00c44a1807921a21044491806f129201340c4801b000e08640a8842b198e1a0c3bd871f00ea054c42d88551086280c46e886511d223dc3f18c8902ee1d343b0801f01d61b343da83a082a71c7c7058d7504be054c46e817709521b4c4a7847b0d7a1b7a0bbcb9912ce16120a9c8c9107a1d342b386d30b0901d610c800700ea14bc46c88dd0b0a21cc42d878f0f0e05dc6884151800e255410c818902a6054442d88dd00e906260ff84310911054e325842f198e1a0c3bd8e0b0e9e1f1c40f4151800e255410c801b1202215441f88e9117605446818941073210b42f541518c96254c3e5881f02a61d3c4a38e010e9a38a44a584d90ba2266c5d64079924600c44a18949009a254c00d831504ae38b4665884300f23db47ef8a2f1f862c3421589410f96061c0a8864b0d062fba0c3c68518be1c7c3bd4151921a216c43280871c02280a045cf2b2039021e2b387e3191216142f7801f018203aa03cc9491c5a00c44a182571996216c46e800700eb183428a8cdd0cc614bc5cc406f8062250c4a488d5062a3f141b9894109061f2c215806f02a61d1403789ad116a01d42b38c890e7e262203ac373090610bc7db825719d501be12b8fb706e6120c21788430e6a317a028c941004a248a018c051121a2c6c037894900f201444868611009a254c0188b1112aa082c34887f50ef224343088fbf128e082c4d0894f13ea192c070801b1202122421581d9110601d400783ad0812034406b8087128228944a587c90ba22e52043cbed1c12355c12d86fc80eb022c049890d04160024008807b158a248c2048bf5074a207c4a0874f1eea394c0d0406f929201444868611009a254c4fa864b003600c458889551f7e251c10589a1129e01e4348854501c2240403787eb010e01d42158779091101d63c987991106291c203881f001e23941828951192e14844a580750b86150a043c08b01260024008807b12463db4663842b148e063c2f18731192a26dc42487f880f7022c4fb808680df1e4c3cc894900a224344fa864b162225541058f05085611a4244894106c23db44a48051121a1844026895313ea192c00d8031162225547df894700de205c03d89d7120201e410589a1129e021c0078c9702a1021e03880c7066901ee3b6904f0fe501e602689531292006c0188b1112aa29dc441806f0122253c028890d0c22082c348854513ea192c4808fbf1342251c03c840708123c1418281870312003c290805700f612fc2a187eb010e1f2c3e4894102a328944a54087903e296428585d10af61e9c37d86f10a1901e64a48051121a082c4d08611043200c44a7804d12a6006c588895514ee220c0378091038a27d432580e10f460e5c3cc879f075a0e9452c800f1a0625040088f7510b6) (ReplayFast.packedGroup 6 0x11ac3b4447f82fa1022239c073012100be198832d005e01fa21bc94115d2240221ac94909820ddc3d6847f131628041b6442f9a8e1a1c26e864f1b41106e4a789470a9a37bc4a5856f1cfe39dc348864b0cae081448085cb181a04ac4a08bfd153226ba207c45f08221452169c6bf131628044e087c282df05bc5338cf9193d00de2e7850d1e9d009e2868a22801700dc00587990fe2002c0138943006e006c4a4879f0bfe18d42da8211160a31fc345842b0c41002e0138943006e0b4c1018c7f18d201e4245800b0bfe23e2005c00b004e250c1698b050f8225041d4800f002210bc6348c8b1c66210c470803718fe01e46a58203003625243d2879902763f4c20784e70986276472088ee881f251c2ef854d0b4e09e2169c03700360b4c4a4400b804e0e9c4a087c100150fa603c8eb8804f00dc00d894911be009c1b983e901f616d47a68f5887d3106c4f640278036252401b88df05a6080c04383a512821e7c3d18027085610d421c843707d217fc31a862d19f22c2434589a10182148441f864b129e1c7445d852f1c521d3c28584d913350fa6668803685a71e643a640378f46254c12a8037179e03047b2425591be250c0628d8d128100de4a9801b12921e943cf8799006e10ac12a83a5128225fc21c82d307d203ec03b8a8103863f4c35086970a350fa612a8953074a35444a042d392a600dc12a83a5128210d421c847312fe1e8c1088e371a0a0b4c060894e85a71cdc3a388c3140623646c5809b1c7e198a12ac01b12a6250c01b8ccf085e0f8c4a4895312861f643f485ff01f63d347b94037803625243d28799160612144e480fb03e62a047a68fd311de25dc394402780160eb40078397164a252c00d8949004e1214108820301f60b4a013c7e50e5a002c1d6800f00220ebc1cb8b251296340c1dd810707720a2c23c813b07d2006c4a487a30cfa084424480270bfe18fc31685b5126a148420d8acd0a160c14397402786c23db41b980c705ce00dc01388ee801711e400d8949075e1e7c1cb813b00160eac12a825104b2340c1f4894307762c94083894b0f8a08447c78489090a0d846d89075081e282c04382a90a421cb403984d31eda100c7d747c5872e0eec083867d0b8e1f7c51f88048f8310b44a1478980922ca229cc41d0a160ae4385407180e214e46a483348f070a044fe477188be0cbc252476f80ee03d40e1476d82ca3a742fa476985fa101a1a6c00b1c320d346ac4767952209122c8c59120751cb639689528ec716d46b0474d8b6a1fd2396c72d016a2c42396cb1108f21eac65c87ee82c715bc6e886411c9606ac3e688df105a17da099c1071bf5029e2e4819502650206244848303e6106c0e181bd0102029c0b1472996be070a382c5991dcd14265c285088df702fc4c646eb9c0e2522374c669063e14a2372c669063e2442333c4110ccd1b5620e85148d8f016c230c46308c2024235cc41108be146a35bc5c90265144648081df12921844188cb0b12950a8e28f808f06220a8a284c5091d2e1442358c90103be3fe2320ca630c82392a353c2b7061d1a160c28288850f0f9411484a6832306ec19a828703211a0e2cb87f28bfb17fc3f9443b8f5a261c7fa89090a4210ec3168a8c8877261c7fa87ad121214842b889530876275c35e81b115722adc4a089c508721f344a584e11aa2000c3828673120110ee4a989871fea1eb448485210fa615c43d9875517ca10f421d880107c6192c2db85fc8d0325243a1831b12a616d42c4467f88f2286c5468cb90c690ffe3ef83ff106e201233ec56f0b8e0c7c3348403181919ee03981be8cef192c0838a7e8bfb06142fe4325837e0c9420546738baa24dc540859e8ce3007c00a8b288cdf24dc6aa41e781f638720c7c3050a3e245c20381e7031d19b63138a208cd716dc510466788d21452324c4690142254420346458602084c0c2840c83db14dc20440a188d214ba01fc0a1140600fc00f8c44826715bc5318e4b026607b408a854e8c871704320c1ed0a9d18f60c0800e8c7701dc01c46018b2e180204cc1cd013118c63a7850e8c57060448b45018f4e1404204462580ae03d40b546238d86142c294870b0cd21382310c64b0a35017e02f855b00e602ea306c07d06690f6629483d90a35180631785208beb03bc00744718f2611c428d41898312070a2f5c5e50a41064e0c986488207064c081407f832601fa0c7c193031d06360c9818c837706ec48641bf837e24320e0c1c1121906f60de890c845f08bc48645e98c7a24322f2c63b1219170e315890c8437086c486421d843a2432039c073121901de03b890c836f06dc48640f581ea243207dc0fb121908b6116890c844f089c4864229845224322dac643121903be077890c81e703cc486407d80fa24322d9c6411219165e322890c830b0614486417f82fe24320bec17d121905ee0bd890c836706cc4864183830624320c0c181121916563fb867c8a9f1fdc33b45478fee1dc229dc7f70edd14be40f89548a53205c4aa451b9036255228ac81912a9143e40e89548a1b19b44aa450b8ec6255227fc67112a911ae235895488db11b44aa446388c62552230c46112a911c6238895489a719bc4aa44bf8ce62552240c76912a9116622c895488fb202c4aa445f88be255223dc81312a911de408895488eb20544aa446f901a)) (q (ReplayFast.packedGroup 6 0x11a433c447384c620e4369828d19290d0e3dc84b50aca177424c839b051e33b41dc42c98a1602e211cc22508e5089e0248c7319e507060c281c0844b089c3554209928a00c401740b180622512056c4810da900be0568f73005e02c419784a1044a143c28a869314bd02c6017832f08c208e405684a7005e3d641c540ad9ee600bc05683e512020f7c197894f1d72082453982c90686250c0ef8d031282252c4a48399022615946848d21137202c21a1c32f0bd208c43f884a30f261faa164c02f065e3dcc1048a73015a3ae41f2890107be009c4a489411296235c780864b0bfe297c28d4027865e179c01387f8841300bc7b9832f0fe600bc230809308b210ac0568f73065e3ae41f2890107be253c2ff85e90c5218e44a181df0e0e1ba468189410a42252438e850b041235b44ad86af134e280a0ffc67b191a070a056c0ad1eb200bc1978f7308be1ae409e87f2815b02b41f5413d865e143434982c8815b250401780ad1ee608dc09e832f129e123438b902d0fe504f67b9802f065e128c390850d027a146a056c3eb1ee600bc197848f129e02b423a81ff07ae173c374905912821234285852083ff25040178461065e11d40ff84e11ee61c6c05684590856253c246841d06861c043a7881b128511d60178f73065e3ae422c842b0c9619a423d847510262502246cacb14f502b60178f73065e1234247846108b210ac4a1881703fe1c6c4a0881d063e173c37486a9015a1fbc3cb85bb141e138c37f8622903b1fbc3ca87930a521d3c40dc4e11a060e641dc828b124602bc12948178856192c334847b08ea250475c881392921fbc3ca89430732340c4a583b91bd60a2c26a8923139e1c2a408c3870ff1203e1c38a1085c302ec17083348f3f01cc33d8e43038504de2e38633026d0896250849f044a23022f3c32f0a361e7c2f3480d88a2252215dc12703720aec1d38f388ff308c42514717883a142c28a46e78ab63d2229fc9491ae6250a19bc32f046e0f8422f84a085a3171c09b41a582263a1c5a841378cd219f409b86a481070cbc22c89a880f70f8439b402f902600ba01bca39128500be4a7873f010625144a4801b120200940418f73128a253c4a4801b120200bc03c86690dd20c7c28d835d0e9e169c03d81ff012200dc26a899b17bd01ee03c85cf0cd21ba418f851b06ba1b9c35488170c7218a45ca82d10abe084c03d800e805f25047b9896b101e25144a4801b1ee624044a7894b034a251c2ec8079066e07fc29f80790fde1e4c294851b08560d7424186e706c21a9431c902d0e5600ba29fc07918d21fbc3cc846b0ff10cde7b9894f128a2524041801b1202252c0d289470aca24ac03c864b0a1a389468489f709aa046429f83370fde1e642358c691286322c1cc842d137231545528a0301d231da29fc0610bb21b9c048855b1ffe14fc5bb41a5834a1c5a3dbc74f0a5d17ae2e185ea88e314342384717a06a322c2b2892b095e2c5c304873113261212355c4c308d60242276ca9b098611ac4fb809100e6156c5bb42d180f20c7c33485cf102e1ba428d863906ba0b444dd84ec8107248c7b280830a130fa44a94083928a252400d8083120106962578b37034a2e62041c94f010601e47b84083928a020c18f86690b9e1ba428d835d0dce2032115c7b50f6e340a041c9451292253c408873b1036254c4a58f6d1f321cfc21580830822145428d874f0c96022c7e78e250a8a13541158fdf03e61764355902d0a121c5c285422b98d21f7411540839eda252c5f983e712823e2c4a187ef0f32179c235850d0105206e4a4894b0aca251c2578b35173206940cf8fde903311a444147f98ff2179a40bc0790cd21ba43528a4d0a3520566e0894690270fa47b9422f88d6130c0488073045e19ec0e180fb100920467b28953101f01e43e0480d8cd21aa437485450e9e3f3a405c50b0e5d188e20e8622900b1f2431e47b78f6e2fcc3348bac88e7130c235847303851fe6236809087ab136c6f5413588be0cbc1ef802d0822089482082ad144e0f541d486b90cd204d23fbc411065e08c422f83df094a1fae511850d0a351f8e3348bcc8fc308c4197845909411f76234868c8d6b06ec204807711bd01c603981c3037606140c086470d6a01c4180800e8faf0e1c1ef849c864b05f419247d58a36128c2868720820b10ac63281048f9701cc11685970c1a00cc0e1456d88f210ac5c080930ada3eaa3e4c3ab0c891f1e22c851487af18a411b83d68f8b13fc2fc87210cf6118425147c18bd21fca3b4c08b0d711a8649990070d411d363c4854d161212ac343820f1c520fea3a3ca03136e042c72a420181b608022f3c50f080e146c4a8841c8a6f143c28a831f0a6d0ffe2d9807d0385076e05987b90c1e1ccc69f8a0311e6215c1468c890ace22d471d8a6b0e8e090c0348bbb0bcd074e2258cab03a6076c1db80f70cb60a3c4db4201986232ac0a241a9961e0dec1478d6282631ee404a87410732105c6158f27151e110c56e8d6d140e0a3c08580f712c6039c09883fe812b35cc04a41799e8a05f404840958fa6187407287330e822c7c30385871932232c1008879029605e404a81a88e8f34fc501828d1a16181a318c64b0c611cde499821d045a1c844d14729845a0242350c49f09420e0c8204697871a1182310c42b0a35130e236847e88d7) (q (ReplayFast.packedGroup 6 0x92e0098d0d129e2c7c0f2c731193106ae4a783db031e240407280130b0e158c59684730356254c65d8b0b0f66248c4a585cd0fde1e543c98bd50e9506ae1ed818f061224020c7cf65129e119423980130f663d641ed858b12a632ec22d8941027e2a642668947031e159449580e10356224c0f286b304c60e6c1478731049609ec17c41e5802604fc23b849e8357159400987b3129e22ec41c84db0d660e6c14782911bd5063e65d8f5908b62504009894b17be0f5c0d581e5128640243f785210f32063a266c94f0b1612bc07086090e7a346c131849e87b711cc2ff83db12a511967b2847300260d0c5888f59046e248c4a98a1308c9129e0748cde893f253c39889b688ef1964473447380260d0c0ae43fd9a1a312c501417d84622a040e181bd00e605f41f58a310e421272179c777017210ac1fe417b88320bca091cf0f02f61bd2090c0f102460482232ccbb15290d0e009894f06861cec3964433886616c4075446380ee003a1a1cf650685102e17e8df108ca3a9c2054433838606f403b863c8807250c219894483c725144a1907503c50ff63a7826887832e2432185ba868725141508952848b284c59985d1048a00d423b42e18f7e34045ab4019803207f462042918f221ff41dc427b8fbe2672110c4df03cb110c5038a8f0b4a19da0d9c4df1af106464618d0082d31164441414d8366102a0a5c3c107160ff43904065845217fc307814b129201cc03b893708c206f424e872103ca05940b085d700c9052e2ff860f15c6070a029c4a50856118402d82e700a605a2009c94f0e76004a00ccc4718a1004e00c801312a5027603e854280df0a440378775058d00be20e86c30a161c0a009c01308ae0e8a00cc953129205340c8802f0026115c308809d005e18444a7801901c2162c480894103be343458f8e53058900664a4802f0026115c3088019013b240435c864b1f41006601786110026253c00c890103be08147808ef318d63e840a2894b128e158c33b40199a06184422b86af01c224044a081df040a3c040a58ef318d62c7c50a8c89129600643c7809d063e05cc41a8515053a2f8a0c8cf590026115c0a6802f129e116c0c88949128218442c580e10442107423989490c2233e4070858b177a1cc4393894706861b343f7894b17be1fcc3cb85d10b76411c32581930d0e3c7c3bc8da48443004c22b827a8323004c7ac892307ca115c54a8827046611820a6c14d12a505ce215905b08c105367ac801308ae05cc15f8191029a0b841f5845f0d721c5c056840308ae18bc11044038d061482170c45707820e2c2018720829b06440b9814d12910a563458721173905364a786af0026115c01789011ec209ec4a0840f0d721d3c325830b052a0a442fe8c3d029a28cc345419182e60b8400984571eb208a415f84630c5e165c29087170a160644516877c88c7127c00942e18026115c7ac845b02e609ec4a041919eb2004c22c846308c21c84039819084f700bc00980af01661d3c4a184590f8e14dc5fa417380263d64017894f02e60b84491894904f6250422b827b1a06127c2cb862f083a240429085e90e2e142c4a1842b08c614a41cc89dd07721334250c34b05161c22170c02f02e6004c7ac892304f6115c1c383c10fde1e4c24f85ff0942192c343868b0a8a07cc4d4846100e60b82250c4570a52146c4a8846100e60cc224fc4570fe505ce0b9801284431f1427f872882d7172c4c28535044205ac511865f207511de030871108ee05aa247c1070226298c4a5447d843a1ca20ccc45f033111de7388a230b21100e230821d03310ff6230821d09410f0624f84a7045a118219ccba71626215a182c61101ca038430a417382e6248a143c535130a0bc2104c4590939066622b84a080a7041c029417384520f9422b84a10d2e0a1a068c19907f9027642388d9009e198c04e868880273d64009405385160f02009c9451ee60ce4017894f01a2082440389410062082c4d0890100161eac0438053128631a467b8e330916322c19e88571086214439888cb0c0a05cc00981ad01c601aa029c41108d21f7444185b1081214842fc85fb0142192437886fd00a5082606889451ee60ce44038763123d03464a2802f04123dcc3498031010e1eac7c7820b1eea24044a1848f00161eac38e8305122e063c3f787f5080e03442ff847d08ee158433c89470806252a349cf8f04163dd401887ab010e250c24787ab0416147c38e830504261fbc3fa85ff1612251c2eb867912960c7c2b78dd111be003c2038477172919e6105899f134a30ec34846398592250a199c31f00ee031c19983350e5627dc25f85288bd31f2410d85e7801e13c61d6862a843701dc063861284133dcc3b1820882ff086c0bf81bc869712bc2a6828d05eb278c278429b8f621d5c14d82f51cde0d2a264cb9b0caa2a5a0f7c00b0f921aac2348475119e1f742048521100a13240f745dd926e0f4411c4499866a0cb4039807713a23eba244c7a30d550ce6491894f0e7e0ce40178f73128a006c1088cc706f2122c4a48489010e1eac215800b18d2101c182848f8a42123631687f489133dcc19c8945003611ee3b189488673253c39f8f7308f625244a289010ec600bc10587ab06f22c3463480870fea17fc3168b09042614844a38305091210ac3bb8339080d11ee2be820888eb) (ReplayFast.packedGroup 6 0x29c07f8013129e2ff44a040ff802602243d5804b1282000c4a5856f0b961f3407f84011286307c0438e75065604542ff85210e3a106a07fc08900261ecc0b182211285029e7ac8f730f56025c0448013129e29ec4a0892300060e1c4a5856f0b96029c16e8ead04e2139c145842b0e2a0bbc3a88159050d029e2e5856f1eb2004c0ca840102d6250c4eb8e74812f005c4a489451ee6029c48080ff0112253c00982c31a66253c00980890096081416189a10f6621a44a3814d0ca6025c3b9868e829b1eac044801312962f7c2b785c907821fd207fc089014e240402582050026253c7418f730f561ecc49180a91286328c53387310fea30ec74040a7802e252448080a701fe3dca085ca030e8e0a3c58740ff8112004c4a789410006252c16186b710d2251a053c9010112012c7b987ab1282029c07f894f0026022400182dc814f004c04489410006252c49187ab014e251c025808901ff3e9c2b040df808213ca066c20f1611032e59c8a4881931d741344091843a08b43908a3101220bf40a6833080973dcc3b1804a818f01cc518404b802e252200cc86d04d620e200bc0130afa2c444a2804b075e005c00987b3129e02242be8b1102820064308820501ca31ac50a8cf9165a26843c784b71dea033470d880311560d141a08731060a1b4c7cd401980261ecc4a780891eb2012c06380ff19461f7c0a083af002e00641c980cb019a154c107868f028a3254367865310da0322066c0130f66253c0448ca31936050465040cb929e004c3d980890726328c64d87df0282012c1d780170e62344c57c8a03187621ac107868f028a1b3432980c98742047a00cc0191246004c3d9894f01123d6402580c701fe1f7c00b80e701be03247d8823f073e3ab42b2834b1296287c4a340c9802e037c07380130fbe02244a781410f66099a063cf59009600647b280890026165449783df0e6d012e009857d1622251400b80130f6602240258611040a039467c8b2d13423bd44a080890026253c0a081e48097012c009894f011200644a0892300062b74615894b0e9e1d54250404b9eb23dcc00c801700261ecc4a780891282248c4a180030826252c3e4810b01b60e4c025825f018e313400788df05ba251c06780cb019203347a28a7f0856024c3258f9e80973d6400c8923070e012a085c387018601dc063821b0c1a148431781c081871f2400788df0185012e30688e3066a1484039862f06490066009857d1622251400c83af0026253c04480171eb205040258f7301fe1844070820501ca09947d08d13028a195c7f740ff92860e9422985b10d1a2dd423f88830d0a05e40c08721001e1f2c290404b80261ecc4a78089002e0b0c0a08c9b1946012c68980439116215c021837b195d012e009894f0112050400b8f6118562a3c085804a818706047a2807306110066009894f0112005c7b089410282104c54c82c5051e012c06f801880970a3c4a788391929005e48080130afa2c444a2804b002e3d644de894300261ecc4a780891946326c3088cf90282344c42b40bb846628a2025c901002615f458889450176004c04489410006073c0448013129e005c308814101c23d642a68afb00962ef407486af0eaa35dc18540bb8112004c3d9894f002e18440a084a719f203844a0800305820efc54c89c2802f004c2be8b11128a240400987b3129e02247ac801707c201ec2ca82290d5a250c6518c9b0fbe3d942be8b11028215b424e836107161c841c18731037230ec39e828b0ef6232c75688a71a660ad46c984291d560e5c3cc800f0fea01dc07a85ff03761a1c0b687ff07f1005e009857d162225140618013011225043d980170fbe326c6518add140e110c5f287530c9e240400980890006073c61d804b929e12bc17a401792023d640618923070e08a44a187511462016c03980bb0a8a004c3d9894f011210ac07b869d128203fc1c98c891186211c0e784af09ee2be400b804a839f004c0448003129e15f458882dd1246252c122894681ff030c1148013011225040018f591ee6036c07f8009039e06f42cb862f0a42250c46f862a839f06044a140ff94f608a47ac80891246250c4a583870ea2069c22a8a3100ee031c60180ff18361834283855c81872504061808900261ecc64d87df1eca15f45888f5900060e646158add140e110c547828f0ea6193c0e78c3307f20bdc21488911139030e009857d1622251400987b3129e02247ac89010186337c1c98c8904c62504001849f058309ac689886a84d70a3c1cd8c3484c708a405e85690b0e17fc3b78943034f1f2400740c39ee624040d3894100261ecc4a780891532098c1358141131a030c05f838107760b04225873118761dec36787fb0625069e4a08229129e2e5c06d8f59034e16142ff81c300e6250c192c2910fe9069e009894f01122a640a08731096a160c46583bf108630ec51d81a70d21099e3988b9704ce1c9a184c22d03750be64a58e2312850a463cc896d02f10a161928720849710ac5188b570ab60d7a106c28f07e906ae1f082310bb20834312894b14a20a12044c473129e1cec0448953031f32ec3e04089868625247b2894f031e240400981ab01ca0f6c2c684af096a161c2b18e21165a2c2c2398f5912a6251c4a58cbb0b9a092c4a086a10fa202245ea8721147a041c1e28b9d0289))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c81186451c3901964a9804502461d0c00987ad07c204dc4a98d33148a250c090845f014e251c03285d5046e1dc4629872080cb15345a2822900ca127434383610c961edc6e3412180261eb408a8a4512860f844a98d330d7a04cc2ea8237014e04842b584e1001e262c1d382b5043e0dc429d870a82671f642ca815100f5048e3a180130246117c48087ad026e248c69986bd029a250c099832f014e1c5c4a3817d0a423fec438817f0a4623f406d88cf04be2bbc8248c4303ea1ccc51d417f802605c435e87ad140228d20bec32f0ed104ce00989011a661af45a280a7128e1e24254815902d6036c467813315b505ae00987ad0bd9056600987ad0b6e16cc29082d311f9053600987ad074a20640b587a682471d0c00987b312021eb409b892308f234cc1d7814d014e251c02481591286326c0b8817d0246036c4678aef15b6312c1d382b51952041c0cb83dc82fb326c53c90490c3e1ccc1fe88c3033e010c64181488247004c3d684e9046206f40e18ea700ee01cc5c08dfb001e0ea409141718bfe29e454041598026029c4a389010f5a04dc4918d330d7a114c346815909c2102c29d870b051633cc12f81fb02db004c3d685711c4d056600987ad0ade15d42e384410a41053600980170f6624043d68137124615f43018741014e251c3c4854d1daa05344a18ca319361ccc01f414d802624043d681371246251c3c484a91a661af41d284530d1a053432288ce829b251c0a6894b0bbe3f8c6f7414d80261eb42b785750b4616cc2904137802608641ef834e808b01144a9412586f2122c0fb8ccb07c5038e2e5812481732a640ac4045808a24044a080b9128a25fc07181370baa03144a18d511502177209bc01312fe029c4a3841d128a250435e80c51286012c491882f202e1d3c28a8529140211b412a833f0026107435e87ad0f9227140a6867481c7004c4a287ad087202dc2ea80c5095a27544a1872313c2107c0d340b98e86004c05c80a7026e175411b832f02da038c0be87a5155a237c4a18a790bfe0f443528e750116262c0b8417d8026107435e87ad012e28040b8898b1c3a1e9a0b8c0130d7a1eb436f852d1ff614e474d862282db004c3878987070e0f9417886c7094904de00980a7128e1af4025854d026e05c449b822902da0ffc4c58281001e03540de81bb0b6e0c9c0bdc80b0a4105c60098b451286280446f416d8026029c4a386bd0f5a24dc11483ff02da148436f8c570a7105b60098229126e16dc0bf8f4d037a1c840c1832d04b2003a09bc013083a1af43d68137168a250c22c87a7110605aa09bc013014e107435e87ad126e08a41ff814d09c21e9c00986bd0ae214e429040b98026340c4a087d30096248c05b85d5014e2a64071813701720e5c3d28aad11be250c20c844318561d04399820c826f004c2ea87ad13160a0473a8e1d001e19b4220859f0a4217fc53c82f3128502e600980a71282012c07185d50d7a1eb405c866d1cea05ec17d89428173004c4a0892315321f4c35e87ad0dbe14b47fd871d0172250c1cc8419088630ac3a0820c8173004c35e8a010f5a0bec05c8e1d0de61e9a071c013046e17543d68937150206f43b789e11ace2c5426886a2816f004c35e87ad0006252c2b785cb155a029c200894311be3c1a022c04512a5025e00987ad0116189c2b880b6808b011400986bd0f5a25144a0897f001603144a18097083a1e9c2b985710182037600782c910e2148204bc13b128a25044bf804b12461f4c1da8439083e330404b8a81014e05c44a3894b0092044c5928b5112c20edc1ce8815003a394a04bc4391eda29b2025c9f30025011604b84791282340c025816d02fa0cbc05389470092353c06e894b0e86011206ec04902262d4459f80dd0292038c0fa8338808b004c024894102761eb42be86e50cfa0b4409b84d5020e1bac02280dd0c7105f60538947009206544a5874302f9065608981a516a205240ce8b6882fb004c3d685c70ade0c743e681710882250c31385211bb2071446f416d8c2e15840538946809704ec15f83eb009605b41978743029505b65408d03128204ec15f84790fa62a640b68947009205c44a58f2716a2250c06d874302f905c600987ad0b8e15bc18e8fd31286237c0a6416d80262a042e9848f04023f2a025c0131a06250409d86bd0f5a012c05389470e8601243c480690a9a354c2548d4f02c6169c5a885df01b61684520816b8ae62804007416389ba30b445d820f11b609e2025c6031532000c20987411296012c4a381598e662022013c92312861164013408380260cbc09d87ad15020b441188941065e04ec04189a91296250c21589dc829b004c35e87ad1e0d029e5418012812f1d0c044c01313e6248a025c0130c8216dc7e840178d96004e00b80890026012c848872c802f005c4a48945014e025c7ac8089002626f44a1814d02b21d6c4a541598026253c71a84d51bfd05367ac815912a6012c4de89430f56022400987b3022a252c0a68dbb128d0566044801302b2058c0b8894a82c7022402585a7168a0be20acc04b0112004c3e98f59148a250c0a8c4191685053604480130f66328c1d7813b0096139c4a58a670ca63e9400980890ca6315441f87bd1c0a16b208ac02d07c2172c6c8812b02a23a846eb40a7814e251207fc30104ea0cb2053c0971ee6) (ReplayFast.packedGroup 6 0xcb46718bf706ae14ea053c7cd063a0c0426f8d79061102861fe8324804b009405a8025016e04e406a8d3301e60c7405380e30382138431f80a1074e0e94290850b0e5e1a9c38540a1804a18fc09c80d51a6603cc18e81dd0a420b0c285872f0e16093c15b830f08d207b4050413982c6011418e85cb0ade3c1c1628d8c81c7029c01281c10bfe16d40718139128904564a28947202e248a071c0a7016e07042ff8163008a04544a58def128d03566998163008a15c43168f5703ba0ea40bb800e816f038c05b8025014e138406a818d038218fc290831d0a7107066b08024831b0094022848c82ef03e420d40d5816e009405380e309c2107418e83390e02142c06a82870629035605b841d004a0c7419c81c101c6029c2708305055638740ee8701001e035459e846f05f9038e0b18025063a02dc20e818d02ee172c2b782c5008a3c1c15080f311be087431f85210a161cbc11d825907ce003c07880e284770c7419c830b063106ce02285b50cdd06362b785cb008a18b4269823b0cde27840c68b3c82ef058c0bb81b286a70b4c022859f0f5e15643b5418d8b7e04a40c642fd874600920d9c31d060206cc17e43318e2e1482157c9410802250a079c02501e6009415082af07ea25144a08923128610b45178c690ec50abe01280b7059226fc10e40b7804a02dc05a42a1804a11dc15080b782c602dc4a04275855e0cc2017c623060200ba128c23703f508ee02285711e420e7c162800e83f70cbc22c87d483630ad41e783710a41058e01280b5004a058c07981b1008a029c0bfc901063a248c0fd894681e701140798275074e0ad41e7837107e23d5a079c31d07ae34cc70e800f07520772044c3a90ade03cc09789710112036207dc17f01f605aa0bdc54d0e821ccc21740f3808a003c2db80f306a605aa0b1c251004a0fa448080a702c6011418e89470a9a05ec49181fb8d3e12820bdc41d008a0c7419c81c1064a06940fd8e1d06e6077466288df04760c6418e8dc502f511de22b839282c7029c1fa831d07ae01144a0894712460d342a6804900d212a46a98d4f02c60b442d38b511c3a177c6fb4251804a02d4012848f094e127c23b89411202000c022831d04a23c1c4a54251801a094414186d1006623bc2ff85b50ac2251a253c48f05fa011418e84a1869a12a40a8448f891e250400181a5063a0ce40e08045001e252c3e68f07075a09844a1449f8d6e1b22247c045064911de05a847704be240405383f51282248c4a38003082633cc621833b06f6373a23bc0b5063a01140a883f5014e11ce254834d924624043c48946835301242794013869a004a00bc017035111b63c1801288cb1d9c0094435886a004a0edc01703b500fe00b803e887710ec009445b8cfe004a0e2c1c50025115630c801288831d2400940298052004a21cc63700250fde1fb801288532f64009441b9e9a004a0d7c017035d054e0a98012836306c4009417782ee004a205c01710810ffe54f801284af095c009421f843e004a140c28100250ff64c3801284330864009427d84fa004a1bbc37700250fe63e1801287eb163c00943db8db6004a1ebca0100250f4e7fa8012821f005c08742998532004a1e7c98b00250f162958012876f2e1c00943b5802e2eca1d0c97d00250b3e1678012873f0f4c00943958ebe004a0eec1dd00250e4e50d801287031394009427f84fe004a1afc84500250d3e4bd8012869716a400943438966004a1a0d01300250cfe640801286731c3c009433193e2004a195ceef00250c965758012863b1af400943159cda004a185cab30025071e0e38012847708ec00943099a6a004a182cdbd00250c0e00b852486031c3400942fd9572004a17dcacf00250be67e5801285ef329c00942f59482004a179ce6b00250bc6788801285df242400942dd997e004a169c723002509b6136801285a30f3c00942c5955a004a161c59300250b064598012850f3fec00942799fa2004a13bcef1002509d6438801284d72dbc00942679e26004a132caaf0025098e781801284ab28dc00942459d1a004a11fcebf002508765468012843734dc009420f802e34f2106c01710b1080600b86ba83f7316400941f597d2004a0f2c8fd0025073e5b0801283832adc00941bd802e2b020d3c5550025069613b8012833f13140094197802e12e20cac0170975060e263801282ff132c00941718dae004a0b6c6d90025054636f801282671b8400941258d82004a091c6bf002503763d48012818312f400940658982004a025c713002501163d68012804b254c3a18013008a01944a289530096009449186bd0f5a030405389470242175406e894320ea04940b8867313c21c8c18a800f0a160c0a06ec0131a661af43d683a502da1e9c2b98a0101b904864a28953105e405c3a78667128641d43a087330db903060098945009600944918d330d7a1eb45aa894302da2a0c5008947012e175425689e1001e262c15a8871072a148204bc7b30e82405c39986030eb2230c4158b090fce3f7a044c1e90a9d012e3a18013128a24040058d330d7a1eb40258089014e025c4a389f312463db440a804904be0b2c36f828b09523fec279850b20a502264a289010422029c4a3808916121f9c683404b80262514480800b1a661af43d68a091286012c0b6892301822a0c7d4881504be)) (q (ReplayFast.packedGroup 6 0x2a3c61580f719060f0c147827b040214645ae860709621bea002c7d3000a159402a84231142228c44d8041003a02143c88733041901563e987410e66359446185191196007402089b504020c4a020c39b051e2c8c68083b8803b12c40208a0d09ee00743bc82cc800b1f4c04984231142227445d885d09ba015400c80050626083428b80a081271f4c3a08a990e66359446288c3119622ec46c84dd05ca01543b984f5008e3404170884303ae0eec1ce81d2810b0e6c1ce883a80ab12c406f40178036254c01c894700061d0c4a08923120200944a480490a3a11e46818a9900aa044c46b8b510292197407380171951015609880490a3a015421188a1113622ec26e81a91a8e12c42a882ed107101563e987410e663594462883d1176237426e82e50ee6351a01cc13912fe006c0018055007101de1c58a310509015609d8d03004a25244a08953124601544a18443185608841478a8f140e03dc4a5874102320f0c32c80c880ab248c4a08025129211e42738d0307de02144a58a990e82015421188a1114e22ec26d8deb0cb21ccc4654055804a25243a085d904620c04273831d16d2359439985ff118a1dbc12588bb11be136c6f58b6d0c962efc08386a30126155c148830902e20f3c36881810eee15e407780d88073000c23c801b0602139c6818025129225044a9890102161f4c0a180851295006e001801b02c603ac0c98025129225144bf894112a6251c1fe80c5128600e403a81bc807303144a189d70e82359481a8733118a230c4788761038200e44a58307184a3a2c5014039909222ec1fe813b083a0afc2d385cf0cd213745ca800f002201dc07a8055007212a482141c187fa0e5c0dec4c30d5627dc03983348327009407580aa82d3246c4a2416381d604e2085c31d128224044a184430a06263c13040eb803625fc07940a18ea60b9200dc003014203ac0128949063a25144bf894112a6006c48080c5128613b43cc834b11bd03ae00180a1021603ac4a9874300bf0cbc1c3881100be1182050c0a1027300944a482a51289028600180a11282250c4a9802508f20ce46818163027209f20b1c7d3004a25242738901028608844a541438aca044c46b850316da197422484db186222e4073824706c502864bf80a0825317cc0c940c7899e0a0c13640b781ba1fd406e8025063a0c5429e82dc8163061435a80c7037502163e482fa80070094058800308ee250405b8003010903560608132810b254c3a18953004a2524491860f1a0611e406a873312962c2c5cc84c9003e04a44a38bbb0956230c4628a3b11e222146e38761010a35d41a481bd1abd04a601289490c1e2e64585801f0aca1ccc27381af025239e466b854b0c9a231445a8196825300944a489230c1e2c2c2738129003e340c2648733028623cc45a8741032d050e042829315be0da4211846710962292094c36307360eca06ac0251292248c3078d0308f210742d380d5128e2c242a687330d0e192c0e681290276050c5a28cf912861164297874f1b8e0da43a088091af6067471b41438286137445f88bb10fe23cc042821482872b4c59d804107f60854149836910fa371c6c48349077104a64a38923004a25241a680e300d224042758d4f0e9903562d380251292183c4918d0305f60bdc14580d502522d140b48942825308f43e4894307322b7c51583bd04e602fc1c2898c81ab0c0c3e4894315be35b43a081da816f2504001818d016e25fc06a410b883a120413a40d592a6252c3078b9909520f6a05bc97f01e6169c19c831d04fa2fdc17b89010a160c0c1fe8387065a028418b40a78b1a050c53e4003816e029c4a086c9027607240c680dd01aa000a05ec327085100ae06e87ef0fea009418e815119c614f42678705066a00ac24b849b02521c82001c003128e248c0a0854d153202f41b78162817b2a643e6800301ba0c7410e85ff077e401425484b102a20b44140800f017a15dc5f881c0814f250436480b7004a07240c680dd0f9a029c2f080dd1202251c071806912460d340a0841309aa2a6425884ab0fea2e24085859716cd072619c80dd06160c740e7800f12821b2418e87cd0aee09840e0c1dd075a250a0c6c025129102de05b8177804a02c2094c12902c1058e3bd87530e8a231446588c31176137459d899110ae07246fc40d588ca029a05cc30105f6029c1d585ae816f25fc36480b70171032613d820d118902de0b185a7016e03544a983ef02761f4c07984790f6600944a489411246183c77a80c902821ccc54c8cf91241032601289490f660784064416382c602e64a089430172193c50341638b4e02dc06a895301e600944a48901128e248c307817a81e700941fe838701e60f6a06ac21305f60ff41c383db065a03043c640b792fe02dc36440c98f6600944a489531282251c4918d410fa6108c450889b114e22ec26e8b3b0e4a340475880c9119502e64a18953004a252430789410b4e1ecc615822114562b744a383470e3e1d0440440b78a3e02dc06a85a70bc61ecc012894912a6250449189470c1e1f4c77a8741017102861fe838701420cd40398290827325244a98941082e250a034c901128e01a449140f399c60cd206ac31d06022fdc17b835b01a9038e4a48901128e2bcc49140d5863a0c0429d8bf6816f147c012831d06720ff41c383db066a) (q (ReplayFast.packedGroup 6 0xc22017c01706020c74007819f05e500a619f8301031e03746998025063a11dc10e831506120fdc2ff862f09520f3c3688d8d0a42077431585630aee16144c0895f0fbe04b200fc21b0791005e00180170052010c0178039004a25241d78953128a248c30e804d175e3db400f8947091628bc5b987e9040e07dc3ec8abf06920d143bd84ef0595007e273827f12962e6458587410fd2007c0cb88b5078d00be0218003002e00a401c8025129204ec1d78953128a248c0268f6d005e2f3c049894712ee09fc115808b129500be01c8025009a3db454d892302760ebc0428947012636c43ee802e8127120c7ef87331aca1d040e588330a3221ec4478a75042d021601c8025009a3db4273897704fe08ac4a5808b1b6201d423484750109022e24584830e6635943a081cb118a1dfc45d83d4808700a409c403982a601841a7402f8bd60072014c017000600a44a98025129235cc4a18743148900a60018017007200a4197897f00f500a600b8039005e254c3a1800308be08a41f0802d1a66009424e838307161c846c98eab0372049c62983a7001e176c07a84bf02c214bc37b8028807300bc00b800312a600e43a183e10452010c4a587b30e8229144a18a670116127421586651701022e03d822907c200b4699838307161c846c98eab18a60e9c007869b0edd010e09585cf1d421db201cc03912a500be00b80030086254c180802f08be1d0c11483e11a6612741c58d931d560e9c007819f00ae03d402ac2810c75010e4a987b3002e000c0128949035600e600b80030b2a1d0c03d4017804a02ac00b8952805f34cc18e84810809005e00b802f0006117c0128949120218740ef8039065e2c2c020ca73129500e601289490c3a000c02a8901040a00940ef894916163e840a2894b0c96041c7a88a7e805f000c00b802f0072117c6998901128e248c02080251292183c0248479161207f4399874d06d23382017c003002e117c6998219031a00bc020c17d065e1c5c1188025124614842f280670e8607ea017c60f04320c0427383af1202248c69f8743005e250c3ec87410e66022c07380410f022fcc2c282f70952065c14581331162227c12f8833058e051c1b480428117183c18084e714de322458584a9118a252c09988b505ee097c0cb828b187d010618080410432248c61e84e71a66039c045828b056a003c04984a90b02065c0998ce91162097c0a3885506d20b1a049c30108be34cc18e8b990b0a252c5ef856317ee04bc2e2864b097e11bc14a408b8602139c18e82f704a6252c26a856517322d64674402f851201044024017804a247c4a28017000600bc4a98039075e00944a480250c3a24044a3892303be29a40248adb1ad611440708aa1023e347c67d886e805f005c00189530fa61ecc01289491202277c4a18451005d005e012891f128a005c0018093012a08c43d980251292254c4808943128e1f4c04589230092019c2ff85c30bca293c61e8a690a420b5438e8a67013a029462187790eea0dec6a3880110062efc2238c2c815b1e641d483f902a1029602483b50482090c68f879106f6159c2c08d6b140502863d98c43044e027c6558ca8813b0b5427b87cf0ef2347a04ac02512a61d0c03bc68508a608c434685210bca01f403b81c3037e0cd401981810201024e00b800304620864049818d0602139c3d98d33004a0c744a989011246250c3e980670bfe170c2f28c3d149e148438e8041008e1d042b283f316162e6400f8ce88127254c22986850e86021634685210bca03042ab809c80ab038c01cc2b106720cac09b81eb07be13843cc8efd0682021200bc1770072015400b408b87be0e8202ac1770072000c5dc818d12a6183c02a4017831a005c4a94085848a3a4200bc60f002e03cc02ac9011246251c669817a80731ecc0128003060234cc18e80391292254c3e98017029e0104023c301063a252c5ef8bf7176a1d3c00782d9100101060cf8281026500e60bb818d12a60c043d98d33063a1f4c0a7802f86020c744a58bdf17ee0bdc5da874f1002192c4b8800f033e04cc14088ff1bb5005e3078a4f128500164b98077093a28c403986ef0cf5000e0018005002e006e03c8392802f009400b815c8033045c0814017800610e4002c005000625044a98017003235444a24019865e107401289491ae6250c22c8743015a41040fd4017800a00944a489530c3a250468187d3002e248c00d894716d2038454c87330e82025400c856517322c2c258819b071e230c02089b680331f4c30e802f01d206740d1819b003223142b385ef0cb620fc023837b0aa20292017c6070b1a2314258801880370c0427380250fa6252430e89411a060c746b989430e661d0405c894b0aca2e6458584a901d205c40cb8793116231c432c8832802f00144a98025129218747ca8025162225144a480f3128209f404a8900800b001400d8003004a25244a08953002e25144bf8169153603144a1801d0b8617941648520803b1f246b3876f0be9005e3a1800304620cbc20e81fb02960fac00e8017005e1a947bd815b031100be118832f0a1a1e7c39084610ff1007618e85c30bca148428582b9005d005e2ec832f0dce1a947a484610116155c1984005800a00940ae40058072006c68180031282254c4a38923002e04ec3a18025129211e43a080050886) (ReplayFast.packedGroup 6 0x365c0a28c3d1179022e042805f000a25241ef87d101162402048c3df00960e1c1fe8175047e3aa400783a90925022e10280e5168a032c4a1408580be1f4400283ff01b617242b7808480bf00142d3805f12022524181894080bf001402f85c907fe15bc03d831f01b6021630b85b9120101ee001892300e304fc4a0405f87fe036c2e4856f000a017c037c04b00ca0ff4099405f8c2e24047cb8205063e2d92026c5ff03fd00164a98743000a01342ec805f00f60cbc3e9800300f60cbc1f082310eaa2f942158c8f093a192c1b087210ef6049c2a2816503e206dc351405f9282000c002804d00be0afc057874f00de0cbc1188039003a116409e850e80df04fc001405f8e8609f449140559d6e000a026c953000a01543a184e700b208c4480894900ba01dc03389430bfe17ac3ec871d0e820134208845f065e04f428d404d800630f46478be50566076402f896301ce26d402687ce80bf196458580e7136d017600182bf12820fac01c813f0fc1016602280650ba62a0412b859d03ce166a02ac0050e86000c4918231008e017c1c383fd12823aec215844312860bc407f818b001d00164bf800480470f843e8812b16f6174402e8efb2015001600280230006001413e822907c201ec2ca841108be00f624e838305761c82011c27d00721f243be80c3033e015c02a401787f20792002c953002e008c002894314320ca2011c023000a005c4a9804709ce2404491803d1285013645b8196807b000c3da860f187a34fc3a0803d051a32240a380e7032e22c442a883100de090c14d403d8e6620cc46188b1117201340cb820f007a07f451d404d8006183c3da8a6f1732161407384d90f162c9c1e6404780960e1c1fe83df05d23aa41568b8108fa1f5a011c005002e008c4a98f09021a1f644a14023800a005c01c8953070e000c30787b507fa012c4a0890112860e6461e832d0266099c4e884a9034e2e6453785850a0a13ec4a580e70ac617042dd81070c960ef41dd8533053a10fa002c97f0009002642f82450006061442f851f00960024151800f1446016417582bd104a3d52004c1850a3e012c0928d17075605e41c69039104a1032002c0170afa00140488008800b254c00180170f6a15f401183eb1282248c002829712da0a4423e838b00e2127406d842b13622cba002c003002e008c1f5894112460a5c0578091000a097c163813f06c20822002c57d12e6011c00286470a8214f419a81510b2a0e2c244404787de11e42f180b101b63fa421182df0e3e2dc2011c38707fa010c02387c90045011e001804b02da1e8c01a8185008d005e00b8948808f10347a289d12071008e00183fd070e012c4b680230521010e1fe804b01a9008e15e9038802f005c4a980230e86095a01dc411059d008e3a18022805f148449384530d19008e0018065119e0ffc017894b0b6616dc2908123038a02b4007862b12861d6c2088158802f005c23c8023004a09e41ff85b30b6e06dc2908f4b0073000c4a08a43124500963648038804700940118039800625044808923129602cc14b80af0226061c72a8f870caa0d245d3403582461482017c0450b461e84015c3d71c3900a61ef839500960e1c1fe823f05d20954754800f055a1e6c755402580461b2200bc01712a5008e46783fe802f1d0c006c395009601141fe83d305de14842db88cf06bd002622983a50b620a2423f817903021c84038846d0201000e0018017004a25244a28031000e006a001c0030052005c0048025007200ec017802b006a32ec7ed823707c2250c006840f0a160132006c415004a25244a3803912460dbc7ed80dd1a660c743d987df004617f407087ed0c52148438e80431296159458585850952054412f800d0af607741cb8791081609240688320808700e4012812b0b9e3a8474e80c6806b2524491894712860dbc0238457081e1d3c6e3402b805e08742ff8477016e10e41f08d33128e15346f7894b025600ac3438ea10502192c00789710df23c32017c3e100720094180802f0086021411b85d91976022c02e855b046a144c01a8102811734cc18e8b81094a0e4415b83510e050216017833f007603746998025063a25244a1804708ae103c28586b90a4217c40af85f6808f18440a0816e8013005c001802907c200e4012818f045200ec0cc8047001225243d98923128e250c1b781410a9a326c651877b0ea61d142c48a03118a17fc59d88bb1bde1372004c0030052005c02383e1045206640c78009043a17fc4a38def07f200ac4a54047831e00944a48301007608a41f08d33063a0e4c4a184570fbe1ecc0a7894b008e015c5bd403b81ba34cc012831d074a388c22985008053009448f89450006005c06e8137005200ec01280e3087101360be85208077005c21c80290602009448081df0d6200ec4a48a150a62184458584a90a8a0c8a017c33f01ba34cc012831d087208741fb81291b1a0772014c017000600a4017818f01ba04dc0bf402f831e037409b821d0c5e165c004802f074e06c2004c21d0b2e18bc05b83931a66009400483a90a42133c0ee826d01a6035c0678c87092a06ec37b80bc805f003c140852108e609b2014c01708ee000c00b80dd026e0094699818f0052010c180818d005e0e9c15a8bb505ee27fc26a86c51cc21a14317892d1dee1fc2021c0dd001a)))) (q (q (ReplayFast.packedGroup 6 0x144a3854d01ba1f9429883930fea17fc2cb862f1cfe1a4406685210cae029c38e84ab14060d94087401992fe002400187bb0eaa218c002847912a6251c3e9860f0e8209a4399854d1dea230c3bd8a4b11320cf451d809f06fd00264a480090066000c0028009004600d44a3890112461e2438c84a9043a0bcc0438018806b000c05483df01ba00144a187df1e3615bc22a8be508560684007890b04c5008e4a48009004600ce001800509c638d478d40238046001400187bb12a6251c4808923069a1f4c2a68603191e195c3a08e0b0e6600fa014c0030fa2138c46780290b6616dc2908035038a02240074029919e000c3e8856f09c603ec0b5800f03063634044812f12e200d42fc80d88047002401683df0b2a00144a989471202153476a87430e6d00260048023000a25244a089470d9201ec014802f80061eec3aa88630a9a1dec7f987450e6a0dd40c88de48053000c2b785cb058a06cc00284e3043a021c1c383fd07820cd40fa807f0b3227aa011c009004600144a3890100be1582011c47b0011007e2788213001d002603d8003057e1eec002847912a625044a387d30eaa15345f2860300aa1d042ca877b089611244a187330e860d8444b809b19222ca401f8900800b001421c800508ee00240148003005e00b44a48923003e008c0f982290c220ec4348402f800a00cc00fc02d1246007c02189bc80530024002802908ee011c01780030f6a1d5443184e70d9225244a085a70ba218441388cf9077e112441f88bb09b224943a28a02808f011c03d404380061d54021404780060f94030804b04522a144c18361005e1d543da88630ef61cd43a285531186000c36489410ba23404138402f84fa01ea014c00508ee000c004834300f5002600280090871004e1d8877a8013001423b801300121444004802900060ebc3dd84790eaa218c017894b0ca61d6c34c8aa71afa2dac1a281d5089a1f6c64e88a8805f000c002821d008e17fc317859712961d6c6c083b1005d00a636480098b4e002448080570052001410e85ff00e2024449140298052015e001875500ae010c49140578fa200141ef80a9128604140d08ae705e2003a021c3b106de1dea014c00501ba08743178597006a0fdc01480030c02003c1d3821f0a8e28b2014c7d101ba3ff2004c01300061d5400280dd120225244a0807b06062b7402589430052002410e85ff0b2e0bc429088df024609940b684a9034a1b442c2858d03021e3c073845d081100a6025800505820874021862f0069004e0028013005200cc02b4071800608147d083670d21017e2ff821c80af000c480894b12460ec4329868f040a1d8a019c06501ba15bc13c83ff0fa218b431f80350a421e9c13680331b1900a603d8013800a004c36480a9003f000c4a5875b128500663168034802709dc4df8278800b254c014801900ae007c19b8003003e0cbc11b80050e8625044918039015e094422c874f17ea128c28781e90e410016001801f046e1764002804b07ca004a00cc029003e08dc002805700bd004e03084250026006202fc74304fa01ec356853e80af15f400f85d90e8610d2015c0030fa62f9464781d90e661d04072845112c500a600f802b005200144a480418c3a0cbc53c89011286114422c8040805700a4002802b0052007c00285a700061f4c75d87330e82323c0ec89011292077c4b1402b920220344a54029803e0e040028029005617fc3198056802f048c00b40578a4229e43a18943038a116446f89e68057007c2e9806500560012014c01f00520e0400280570bfe18cc00187d30a4204fc3f48be512821d0c20c842b0d1a250a02bc5d300ca00ae1e282f90f4215cc07e803303c900a600f8381000a00ac31980288057174c02283c505f21e842b980fd0696248a014c52104ee248a00fc01f12a50096001845f08223ba200fc01f004a001427380290056015c21084191296250c1d286ad03e640ec4e9865308d5015e4a481af1fd100ae1bb802b084210644de89428057185c5b4841116861f643a1814d128500a60018005003e3b7401284e7005200ac4a080031dba185c23c86c9015e015c4a589490aca2cbc2648cd71cf2267c502405780060a5c0578b450c2e2a2c3f48085139e0ef43c28787069225e43768ba70b5614ca015c2bf168a185c23c806506ee00ac02b894080570ddc032804508421b2401c8459110639d40158db680af000c14b80af16d22a2c4e783bd03ca0d240ea825f1cba2e9a014c92300be009200fc953004a001401480030f6a1744002805f00e20f8401187d1025625d41198a290f46363402b816701b600cc00f894880e3000c30b892300e20c7c4a08039015e11643a7852f0c963d6a042c0030f6a2d1430b87e915161e144a08003052e273c1de86ed0f62075426c844f115a22fa038c0710005017e3a1827c805317442b782c500520f8401187d10256363405d402980060ffc2b7834300ca00a418f80451cea0e7c01c4029808a185c5b48e7508420bd2012c95300be00140148479168a009448080031c22252c4a1864b0ca60e9420886488053001402f80291292240430b81df062100a6025800500be02143a18028810b24040018065040a3b544a589410a8a044c4ed811a80bf254c2d3800509ce017c1d780850116000c30b89011292248c3da80e5040a) (ReplayFast.packedGroup 6 0x2c32008c0010006005415f87e5000a1d0c4178017128e045404b81210e9e250401c82970022006200bc009008a01942eb82f9076e19ac2d98573002e148200ac7e512fe0014001800912460d0c40380c51aa2121c4a1876500ea004478d86ab047208941c480730b6615745bb4011801201142b785cb1aaa0b1433585b3003e1482006c13b0011002e00187850fb21ec455f4009800202ac005800d0012006c4a9400b8e86002a006c00b001a0044480400d801a004e3b18952801b240400581090009002e004800b0a1224040018005001a107c00580450f6a080c2458b030c160cf47d48fbd0e661d041f188c5106615fc67e81d903a22124427801501b601ac02781ad022217fc274894a80170034002820b0026254c480800b004e251c03789231a96331c634842b010e0874203862d0f19009e00280258416008e02f8b088027001400680a3120100364808003000a1ed43b18953001a002402c84e30dca15f44a3894b09ae24942938013004336c401b4013800a002c5408009045d00364808001000600143b1882f0012002c108800d1246341c6638db10856101c20489510a6d0036000800504221d8c4178009001a251c6fc864b0026250420881ef1b6218844e44013800600141088df90c960024062829f1286252c18f83d90f920ccc2f3401186360012004c003001224040028203084e37a422d895307c610f475d4009800202ac00489010afa1a040024009800202ac00180010ec6254c3e9800907da323c325801100b2138c4a3807b044631844a540118002000c3aa89451eda004c4914009800600043b189530fa600245408be5000a37cc20189410882233c219400980060004480876312a61f4c3aa861b129600141088df303c6250421d804b008a1f442b7839f005100164a28001800200240088337000200240028953065e0e4a002c00100220024001832f000a251c4a08021124600e414b80af08b21d3c53980198032252a010c74300060f944a0832f0f6a00841c383fd101e250c1cc83e5046e0cbc0298d730baa252200cc0030f6a135c16b825b07721944215878b0796143a008c00100461d0c00c80090002004401289230006240400289470f6a0cbc271804112921b944a584d7124a2d2c6a385510a92044432586b8804b117c1978387026a0f7c25240198006240400289470022000400487f712461c643a180248023000c002800100121ed419784e3128e24044a0801100822524372894b09ae044c1ac843700323b92008c00312822404002894700020024197823100ba248c013874307322044041846102e625240398011009a29a2012c00308be0cbc3fc83610e42310c286847104be143c17786e2803310ac31840098002008c00c800900021d0c3e982bf000a251c03d83e114ba250c015841900063184012402b80060afc03d83e1000a251c5f2842b18c2298401740198002008c0018009000a1f4c00c8c8f0cb2197400187b5128e240426b8e0d1a8e24945a588570a92230a00cc00300120afc3e98c8f0c963aec21580050e320acc3f2800109c611e44a3894b120225fc03d87d100322444118894900ee250c03384450bfe17942f58a69187a048c1da82dd0f320282004c0010012008e21c8952801300040048743046e10e400189230046254a004c00900061d54002894712462404772811312820f7c630402580061f4c3aa87b504d2323c30587330e82076456840098012000421c897e8013000c00080091296248c21c8953003208dc011cebb08561d4200cc003000210e44a987d3000a138c4808be5191e00ac215864b1292171c2b78f830b7a29544f78409055d00260c789530e86063c4a987d30462000c4918be508561f5c4a084430046250a000c00908ee0064004802d004a0002017c00304520f8401e402580060f84208845f12a61d0c0128943168a08a401e4001800a00044a989471202153476a40018006001401687190012006420883af09c6254c4a38901124601a41a687430a9a382c26b84a912961d04000802f0afa183c2f086870c9609ac2dd402f8092065445b88b510a6219c0368cb5107e07f45778149017e03b2000c0010ce22bbc56d8c4703fa3cfa016c005003200b41ef800908be254c4a389010a9a3b543a183fd070e12740f9822d08fa2c2452581570bfe252407d80628033002423b80188047220c1c383fd066a062c231401980060024002847912a6251c4a0854d003204ec011803912460fbc3a18e0b052e2c8c01786170d2207e442d8ba710de273c7c3839d20020472017c13b08f208a400e85ff0d2202643434023800a251c2a687430042185c53c8691128607cc22c87508043000c1c383fd07ca08a43a8846100b601cc17389d10551006600187b5000a251c2a689410012240476a829f12961d0c00c803912460d341f78e0b00920a5c5918ac91aa60b2c0108ba912310066004831f07fa0e1c00c8003066a0cb4039895108c2145200cc00900060e1c1fe831f000a126419a832d092201cc03e89510a5e134c25f82ff0a41002600c800900061eec3aa8863000a251c2a6877b004624040198043005e248c01689408067000c3aa8005128e15343bd8361043a17fc73f86910cae07cc04f803307c226f424e8c75128500ce0018479128201ec09f8751112e10ac19d82da8047)) (q (ReplayFast.packedGroup 4 0x2524000c0110012000c00080f101f2003c00a800506f224dc5d7895312fe122c6a883cf03ee25040e383e304de011401d4015802a004600880b4802b00240008937000a004e5d78953185e0062000c003001200442ea80450d2a005415f8013036a18d475c801705a613a42ce859f07a2295c00080790e32003c0c182870f3a05b4127824d0e5e151c1ae808d011e19841ee855f02aa0d52009c0150026000c00283790f6a00445408baf0906122c0e58c8b0bfe254c61784ad00161fa2009c015057e25fc00f400180020f9c0094015802a248c0018009002218d402286950baa16741438eb900f2167c1e88183036a0b4c00784e9000a069412e82e30a8e2f24516830d06e62a1c040401f8012000c00880450baa005c4f082d314ae1c6414c800e802b005400c8004802b0014004801112a625fc0628d5112862a0454d8d668027002400885d5008a2784274835280230054009801106de243c0024011802600440028953004a251c004804500ca175c1bb83f705a20db200ac0090006005400980050416248c1a18023128d00660288008802f00242eb82f8802b00444a940138026004600480030f6a004406d89370c2e0014105841f090a2c24245837d06d61de43a087331852245452981d11d1e38a47f84011802a00141bc8011083e) (q (ReplayFast.packedGroup 3 0x3a001c9530026002c3a18001001200140188a9b1eda248c008894b000600742f584f10029000e000800f001a000c0028007006236c44a187411aca28bc3998fdf19960a9c21889cb1c4a367449c82ca8017000c00780131246254c00287b5000e2ebc6a887390e82255c6458fdf03ee002a008c00f0012000400280310b9e001c18f8669172a00442ff85eb004200561fc87c908c6184a008c00f00020024001800500622a6c003831f0cd2173c00e86a3007204ac00885bf09c613f427c826a802700040048953000a00c415f897f100e004c1fe80c51536250c00e87c90bd6184c2788462802300242e787e2801f) (ReplayFast.packedGroup 0 0x5000e000400d8002800300040184007800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479467 : (runProg 6 (evenMask 217) (s2479467,get4 s2479467 0) p2479467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h44 h52 h54 h58 h60 h64 h90 h94 h120 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u118 := (R u54 Z2753 54)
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u56 := (R (R (R Z4030 u26 26) u90 90) u120 120)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479467 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3232 u64 64) u191 191),(R u1 Z5 1),(R u1 Z5 1)⟩,Z769,Z1485,Z2330⟩,⟨⟨(R Z296 u69 69),Z3488,(R Z296 u69 69),(R Z296 u69 69)⟩,Z909,Z1620,Z2439⟩,⟨⟨(R Z490 u90 90),(R (R Z3942 u26 26) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,Z1054,Z1854,Z2641⟩,⟨⟨Z631,Z4132,Z631,Z631⟩,Z1209,Z2126,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3293,(R u1 Z45 1),(R u1 Z45 1)⟩,Z790,Z1520,Z2351⟩,⟨⟨(R u7 Z343 7),Z3601,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z938 u3 3),(R Z1655 u94 94),Z2480⟩,⟨⟨Z520,Z3979,Z520,Z520⟩,(R Z1097 u150 150),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u54 (R u37 Z2708 37) 54)⟩,⟨Z668,(R u57 Z1254 57),Z2167,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z157,Z3327,Z157,Z157⟩,(R u1 Z819 1),Z1565,Z2373⟩,⟨⟨(R u1 Z392 1),Z3661,(R u1 Z392 1),(R u1 Z392 1)⟩,Z971,Z1752,(R u121 Z2523 121)⟩,⟨⟨Z551,(R (R Z4017 u26 26) u90 90),Z551,Z551⟩,(R u7 Z1143 7),(R u101 Z1940 101),(R u56 (R u54 Z2767 54) 56)⟩,⟨(R Z703 u94 94),(R Z1367 u155 155),Z2220,(R u57 Z3013 57)⟩⟩,⟨⟨⟨Z187,Z3413,Z187,Z187⟩,Z865,Z1588,(R Z2406 u39 39)⟩,⟨⟨Z447,Z3757,Z447,Z447⟩,Z1010,(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2593 u118 118)⟩,⟨⟨Z593,Z4057,Z593,Z593⟩,Z1182,(R (R Z2061 u103 103) u120 120),(R Z2832 u39 39)⟩,⟨(R u71 Z739 71),Z1426,(R Z2275 u124 124),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3236 u64 64) u191 191),(R u65 Z21 65),(R u65 Z21 65)⟩,Z773,(R (R Z1496 u94 94) u125 125),Z2336⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3496,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z916 u90 90),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2457 u44 44) u176 176)⟩,⟨⟨Z494,Z3960,Z494,Z494⟩,Z1062,Z1865,Z2645⟩,⟨⟨Z641,Z4139,Z641,Z641⟩,Z1220,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3311 u120 120) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,Z796,(R Z1526 u26 26),Z2358⟩,⟨⟨(R u71 Z362 71),Z3608,(R u71 Z362 71),(R u71 Z362 71)⟩,Z945,Z1712,Z2486⟩,⟨⟨Z526,Z3987,Z526,Z526⟩,Z1114,(R u54 (R u37 Z1908 37) 54),(R u37 Z2716 37)⟩,⟨(R Z674 u142 142),(R u121 Z1277 121),Z2185,(R u121 Z2977 121)⟩⟩,⟨⟨⟨Z161,Z3353,Z161,Z161⟩,(R u1 Z830 1),Z1571,Z2377⟩,⟨⟨(R u65 Z415 65),Z3668,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z1756,(R Z2537 u97 97)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z4025 u26 26) u90 90),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u7 Z1149 7),(R u56 Z2023 56),(R u54 Z2771 54)⟩,⟨(R u7 Z710 7),Z1379,Z2251,(R u121 Z3037 121)⟩⟩,⟨⟨⟨Z264,Z3422,Z264,Z264⟩,Z877,Z1592,Z2414⟩,⟨⟨Z458,Z3810,Z458,Z458⟩,Z1018,Z1819,(R (R Z2615 u52 52) u179 179)⟩,⟨⟨Z597,Z4063,Z597,Z597⟩,(R u56 Z1189 56),(R u57 Z2074 57),Z2850⟩,⟨(R u71 Z746 71),(R (R Z1443 u90 90) u124 124),(R u37 Z2290 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3247,Z35,Z35⟩,Z777,Z1503,Z2342⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3517,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z921,Z1639,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z500,Z3964,Z500,Z500⟩,(R Z1072 u69 69),Z1869,Z2683⟩,⟨⟨(R Z651 u69 69),Z4146,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1231 u120 120),Z2145,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3317,(R u65 Z68 65),(R u65 Z68 65)⟩,Z800,Z1556,Z2365⟩,⟨⟨(R u71 Z366 71),Z3632,(R u71 Z366 71),(R u71 Z366 71)⟩,Z952,Z1727,(R u57 Z2493 57)⟩,⟨⟨Z538,(R (R Z3999 u26 26) u90 90),Z538,Z538⟩,(R (R Z1126 u94 94) u118 118),(R u37 Z1912 37),(R u56 (R u54 Z2754 54) 56)⟩,⟨(R Z678 u142 142),Z1353,(R (R Z2194 u44 44) u171 171),Z2999⟩⟩,⟨⟨⟨Z178,Z3373,Z178,Z178⟩,(R u65 Z845 65),Z1579,Z2386⟩,⟨⟨(R u65 Z424 65),Z3696,(R u65 Z424 65),(R u65 Z424 65)⟩,Z998,(R Z1761 u97 97),Z2551⟩,⟨⟨Z575,(R (R Z4029 u26 26) u90 90),Z575,Z575⟩,(R u71 Z1165 71),(R u56 Z2030 56),(R u56 Z2807 56)⟩,⟨(R u7 Z719 7),Z1387,Z2258,(R u121 Z3041 121)⟩⟩,⟨⟨⟨Z285,Z3430,Z285,Z285⟩,Z887,Z1598,Z2424⟩,⟨⟨Z470,Z3820,Z470,Z470⟩,Z1022,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2621⟩,⟨⟨Z605,Z4072,Z605,Z605⟩,Z1196,(R u121 Z2096 121),(R (R Z2857 u103 103) u120 120)⟩,⟨Z754,Z1448,(R u101 Z2304 101),(R (R Z3207 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3259 u125 125),(R u1 Z39 1),(R u1 Z39 1)⟩,Z782,Z1510,Z2346⟩,⟨⟨(R u7 Z339 7),Z3546,(R u7 Z339 7),(R u7 Z339 7)⟩,Z928,Z1651,Z2472⟩,⟨⟨Z512,Z3973,Z512,Z512⟩,Z1076,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z657,Z4161,Z657,Z657⟩,(R u57 Z1248 57),Z2161,(R u121 Z2934 121)⟩⟩,⟨⟨⟨Z87,Z3322,Z87,Z87⟩,Z804,Z1560,Z2369⟩,⟨⟨(R u71 Z370 71),Z3644,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z964 u67 67),(R Z1735 u33 33),(R u57 Z2506 57)⟩,⟨⟨(R Z545 u67 67),Z4009,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u7 Z1132 7),(R u101 Z1933 101),(R u54 Z2762 54)⟩,⟨Z687,(R (R Z1363 u28 28) u155 155),Z2209,(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨Z183,Z3385,Z183,Z183⟩,(R u65 Z854 65),Z1583,Z2394⟩,⟨⟨Z436,Z3752,Z436,Z436⟩,Z1003,(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2589 u118 118)⟩,⟨⟨Z583,Z4038,Z583,Z583⟩,(R u71 Z1172 71),Z2052,(R u56 Z2815 56)⟩,⟨(R u7 Z725 7),Z1391,Z2267,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z291,Z3449,Z291,Z291⟩,Z897,Z1606,(R Z2433 u103 103)⟩,⟨⟨Z481,Z3854,Z481,Z481⟩,(R Z1047 u5 5),Z1845,Z2630⟩,⟨⟨(R Z625 u5 5),Z4108,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u56 Z1200 56),(R u121 Z2109 121),(R u56 (R u54 Z2875 54) 56)⟩,⟨Z762,(R Z1470 u157 157),(R u101 Z2317 101),Z3225⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3233 u64 64) u191 191),(R u1 Z6 1),(R u1 Z6 1)⟩,Z770,Z1487,Z2332⟩,⟨⟨(R u7 Z304 7),Z3489,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z911 u90 90),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2444⟩,⟨⟨(R Z491 u90 90),Z3944,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1056,Z1857,Z2642⟩,⟨⟨Z632,Z4133,Z632,Z632⟩,Z1210,Z2135,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3294,(R Z61 u130 130),(R Z61 u130 130)⟩,Z791,(R Z1521 u26 26),Z2353⟩,⟨⟨(R u7 Z344 7),Z3602,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z940 u3 3),(R Z1656 u94 94),Z2483⟩,⟨⟨Z522,(R (R Z3981 u26 26) u90 90),Z522,Z522⟩,Z1103,Z1905,(R u54 (R u37 Z2710 37) 54)⟩,⟨Z669,(R Z1256 u26 26),Z2168,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z158,Z3328,Z158,Z158⟩,(R u1 Z821 1),Z1566,Z2374⟩,⟨⟨(R u1 Z395 1),Z3663,(R u1 Z395 1),(R u1 Z395 1)⟩,Z976,Z1753,(R u121 Z2525 121)⟩,⟨⟨Z557,(R (R Z4018 u26 26) u90 90),Z557,Z557⟩,(R u7 Z1145 7),(R Z1957 u118 118),(R u56 (R u54 Z2768 54) 56)⟩,⟨(R Z704 u94 94),Z1372,Z2221,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3415,(R Z189 u67 67),(R Z189 u67 67)⟩,Z868,Z1589,(R Z2408 u39 39)⟩,⟨⟨Z451,Z3769,Z451,Z451⟩,Z1011,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2594⟩,⟨⟨Z594,Z4058,Z594,Z594⟩,Z1184,Z2064,Z2843⟩,⟨(R u71 Z740 71),Z1428,Z2276,(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3244,(R u65 Z22 65),(R u65 Z22 65)⟩,Z774,(R (R Z1497 u94 94) u125 125),Z2339⟩,⟨⟨(R u71 Z320 71),Z3500,(R u71 Z320 71),(R u71 Z320 71)⟩,Z917,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z496,Z3961,Z496,Z496⟩,Z1064,Z1866,Z2646⟩,⟨⟨Z644,Z4141,Z644,Z644⟩,Z1222,(R (R Z2142 u58 58) u170 170),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3312 u120 120) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,Z797,Z1553,Z2359⟩,⟨⟨(R u71 Z363 71),Z3610,(R u71 Z363 71),(R u71 Z363 71)⟩,Z947,Z1723,Z2487⟩,⟨⟨Z529,Z3990,Z529,Z529⟩,(R Z1123 u94 94),(R u37 Z1909 37),(R u101 Z2742 101)⟩,⟨(R Z675 u142 142),(R u121 Z1279 121),Z2188,(R u121 Z2978 121)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3357,(R Z162 u3 3),(R Z162 u3 3)⟩,(R Z833 u145 145),Z1572,Z2382⟩,⟨⟨(R u65 Z418 65),Z3670,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),Z1758,Z2541⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z4026 u26 26) u90 90),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R Z1151 u151 151),(R u56 Z2025 56),(R u54 Z2773 54)⟩,⟨(R u7 Z713 7),Z1381,Z2253,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3424,(R Z270 u5 5),(R Z270 u5 5)⟩,Z880,Z1594,Z2415⟩,⟨⟨(R Z461 u26 26),Z3811,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1019,Z1822,(R (R Z2616 u52 52) u179 179)⟩,⟨⟨Z598,Z4064,Z598,Z598⟩,(R u56 Z1191 56),(R u57 Z2076 57),(R (R Z2853 u103 103) u120 120)⟩,⟨(R u71 Z748 71),(R (R Z1444 u90 90) u124 124),(R u37 Z2291 37),Z3196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3256,(R u1 Z36 1),(R u1 Z36 1)⟩,Z778,Z1504,Z2343⟩,⟨⟨Z334,Z3521,Z334,Z334⟩,Z922,Z1641,Z2465⟩,⟨⟨Z503,Z3968,Z503,Z503⟩,(R Z1073 u69 69),Z1870,Z2689⟩,⟨⟨Z652,Z4152,Z652,Z652⟩,(R Z1233 u120 120),Z2148,(R u121 Z2930 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3318,(R u65 Z69 65),(R u65 Z69 65)⟩,Z801,Z1557,Z2366⟩,⟨⟨(R u71 Z367 71),Z3633,(R u71 Z367 71),(R u71 Z367 71)⟩,Z954,Z1728,(R u57 Z2497 57)⟩,⟨⟨(R Z540 u67 67),Z4001,(R Z540 u67 67),(R Z540 u67 67)⟩,(R (R Z1127 u94 94) u118 118),(R u54 (R u37 Z1913 37) 54),(R u56 (R u54 Z2755 54) 56)⟩,⟨Z680,Z1355,(R (R Z2195 u44 44) u171 171),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨Z179,Z3380,Z179,Z179⟩,(R u65 Z849 65),Z1580,Z2388⟩,⟨⟨(R u65 Z428 65),Z3742,(R u65 Z428 65),(R u65 Z428 65)⟩,Z999,(R Z1763 u97 97),(R u54 Z2560 54)⟩,⟨⟨Z577,(R (R Z4032 u26 26) u90 90),Z577,Z577⟩,(R u71 Z1167 71),(R u56 Z2031 56),(R u56 Z2808 56)⟩,⟨(R u7 Z720 7),Z1388,Z2260,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z287,Z3443,Z287,Z287⟩,(R Z889 u26 26),Z1600,Z2427⟩,⟨⟨Z473,Z3821,Z473,Z473⟩,Z1023,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2625⟩,⟨⟨Z609,Z4077,Z609,Z609⟩,(R u56 Z1197 56),(R u121 Z2100 121),(R u56 (R u54 Z2862 54) 56)⟩,⟨Z758,Z1451,(R u101 Z2307 101),(R (R (R Z3208 u94 94) u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3260 u125 125),(R u1 Z42 1),(R u1 Z42 1)⟩,Z785,Z1514,Z2347⟩,⟨⟨(R u7 Z340 7),Z3560,(R u7 Z340 7),(R u7 Z340 7)⟩,Z930,Z1652,Z2473⟩,⟨⟨(R Z514 u3 3),Z3974,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1087,(R u101 Z1891 101),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z658,Z4167,Z658,Z658⟩,(R u57 Z1250 57),Z2164,(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z141,Z3323,Z141,Z141⟩,Z809,Z1562,Z2370⟩,⟨⟨Z386,Z3645,Z386,Z386⟩,(R Z966 u67 67),(R Z1737 u33 33),(R Z2511 u33 33)⟩,⟨⟨Z546,Z4011,Z546,Z546⟩,(R u7 Z1135 7),(R u101 Z1935 101),(R u56 (R u54 Z2764 54) 56)⟩,⟨(R Z699 u94 94),(R (R Z1364 u28 28) u155 155),Z2217,(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z184,Z3386,Z184,Z184⟩,(R u65 Z856 65),Z1584,Z2398⟩,⟨⟨Z440,Z3753,Z440,Z440⟩,Z1006,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2590 u118 118)⟩,⟨⟨Z588,Z4042,Z588,Z588⟩,(R u71 Z1174 71),Z2055,Z2817⟩,⟨(R Z728 u143 143),Z1392,(R Z2270 u124 124),(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z292,Z3469,Z292,Z292⟩,Z902,Z1608,(R Z2434 u103 103)⟩,⟨⟨Z484,Z3866,Z484,Z484⟩,Z1050,Z1848,Z2632⟩,⟨⟨Z626,Z4109,Z626,Z626⟩,(R u56 Z1201 56),(R Z2112 u97 97),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨Z764,(R Z1471 u157 157),(R u101 Z2320 101),Z3226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3234 u64 64) u191 191),(R u1 Z15 1),(R u1 Z15 1)⟩,Z771,Z1490,Z2333⟩,⟨⟨(R u7 Z305 7),Z3491,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z912 u90 90),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2450⟩,⟨⟨(R Z492 u90 90),Z3958,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1058,Z1859,Z2643⟩,⟨⟨Z635,Z4135,Z635,Z635⟩,Z1213,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3300,(R u65 Z62 65),(R u65 Z62 65)⟩,Z794,(R Z1523 u26 26),Z2354⟩,⟨⟨(R Z360 u136 136),Z3603,(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z943 u3 3),Z1657,Z2484⟩,⟨⟨Z523,Z3982,Z523,Z523⟩,Z1105,(R u37 Z1906 37),(R u37 Z2712 37)⟩,⟨Z671,(R u121 Z1274 121),Z2169,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z159,Z3351,Z159,Z159⟩,(R u1 Z823 1),Z1568,Z2375⟩,⟨⟨(R u1 Z398 1),Z3665,(R u1 Z398 1),(R u1 Z398 1)⟩,Z982,Z1754,(R u121 Z2529 121)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z4019 u26 26) u90 90),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u7 Z1146 7),Z2011,(R u56 (R u54 Z2769 54) 56)⟩,⟨Z705,Z1373,Z2222,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3417,(R Z190 u67 67),(R Z190 u67 67)⟩,Z871,Z1590,Z2409⟩,⟨⟨Z453,Z3773,Z453,Z453⟩,Z1012,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2606⟩,⟨⟨Z595,Z4059,Z595,Z595⟩,(R u56 Z1186 56),(R u57 Z2067 57),Z2845⟩,⟨(R u71 Z742 71),Z1437,(R u37 Z2278 37),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3245,(R u65 Z31 65),(R u65 Z31 65)⟩,Z775,(R (R Z1498 u94 94) u125 125),Z2340⟩,⟨⟨(R u71 Z321 71),Z3501,(R u71 Z321 71),(R u71 Z321 71)⟩,Z918,Z1637,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z497,(R (R Z3962 u26 26) u90 90),Z497,Z497⟩,Z1067,Z1867,Z2676⟩,⟨⟨(R Z646 u69 69),Z4142,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1225,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3315 u120 120) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,Z798,Z1554,Z2361⟩,⟨⟨(R u71 Z364 71),Z3612,(R u71 Z364 71),(R u71 Z364 71)⟩,Z948,Z1724,Z2488⟩,⟨⟨Z531,Z3991,Z531,Z531⟩,(R (R Z1124 u94 94) u118 118),(R u37 Z1910 37),(R u101 Z2745 101)⟩,⟨(R Z676 u142 142),(R u121 Z1280 121),(R (R Z2191 u44 44) u171 171),(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3359,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u65 Z840 65),Z1574,Z2383⟩,⟨⟨(R u65 Z421 65),Z3689,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R Z1759 u97 97),(R u54 Z2547 54)⟩,⟨⟨Z573,(R (R Z4027 u26 26) u90 90),Z573,Z573⟩,(R u71 Z1161 71),(R u56 Z2028 56),(R u54 Z2778 54)⟩,⟨(R u7 Z714 7),Z1384,Z2254,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3425,(R Z272 u5 5),(R Z272 u5 5)⟩,Z883,Z1595,Z2418⟩,⟨⟨(R Z465 u26 26),Z3813,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1020,Z1825,(R (R Z2618 u52 52) u179 179)⟩,⟨⟨Z599,Z4070,Z599,Z599⟩,Z1193,(R u57 Z2080 57),(R (R Z2855 u103 103) u120 120)⟩,⟨(R u71 Z749 71),(R (R Z1446 u90 90) u124 124),(R u37 Z2294 37),(R (R Z3205 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3257,(R u1 Z37 1),(R u1 Z37 1)⟩,Z779,Z1508,Z2344⟩,⟨⟨(R u7 Z335 7),Z3524,(R u7 Z335 7),(R u7 Z335 7)⟩,Z924,Z1642,Z2467⟩,⟨⟨Z505,Z3971,Z505,Z505⟩,(R Z1074 u69 69),(R u37 Z1875 37),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z653,Z4156,Z653,Z653⟩,(R Z1234 u120 120),Z2152,(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3319,(R u65 Z70 65),(R u65 Z70 65)⟩,Z802,Z1558,Z2367⟩,⟨⟨(R u71 Z368 71),Z3635,(R u71 Z368 71),(R u71 Z368 71)⟩,Z958,Z1729,(R u57 Z2499 57)⟩,⟨⟨(R Z541 u67 67),Z4005,(R Z541 u67 67),(R Z541 u67 67)⟩,(R (R Z1128 u94 94) u118 118),(R u54 (R u37 Z1915 37) 54),(R u56 (R u54 Z2757 54) 56)⟩,⟨Z682,Z1358,Z2197,(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨Z181,Z3382,Z181,Z181⟩,(R u65 Z851 65),Z1581,Z2389⟩,⟨⟨(R u65 Z430 65),Z3746,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1001,Z1765,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z578,(R (R Z4033 u26 26) u90 90),Z578,Z578⟩,(R u71 Z1169 71),(R Z2033 u39 39),(R u56 Z2811 56)⟩,⟨(R u7 Z722 7),Z1389,Z2262,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z289,Z3445,Z289,Z289⟩,Z891,Z1603,(R Z2430 u103 103)⟩,⟨⟨Z477,Z3823,Z477,Z477⟩,Z1034,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2626⟩,⟨⟨(R Z620 u5 5),Z4078,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u56 Z1198 56),(R u121 Z2102 121),(R u56 (R u54 Z2863 54) 56)⟩,⟨Z759,(R Z1468 u157 157),(R u101 Z2311 101),(R (R (R Z3209 u94 94) u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3261 u125 125),(R u1 Z43 1),(R u1 Z43 1)⟩,Z787,Z1515,Z2348⟩,⟨⟨(R u7 Z341 7),Z3598,(R u7 Z341 7),(R u7 Z341 7)⟩,Z932,(R Z1653 u94 94),Z2475⟩,⟨⟨(R Z515 u3 3),Z3975,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u54 Z1089 54),(R u101 Z1892 101),Z2700⟩,⟨Z664,(R u57 Z1251 57),Z2165,(R u121 Z2937 121)⟩⟩,⟨⟨⟨Z155,Z3324,Z155,Z155⟩,Z811,Z1563,Z2371⟩,⟨⟨Z387,Z3647,Z387,Z387⟩,(R Z969 u67 67),Z1750,(R u121 Z2516 121)⟩,⟨⟨Z547,Z4015,Z547,Z547⟩,(R u7 Z1137 7),(R u101 Z1936 101),(R u56 (R u54 Z2765 54) 56)⟩,⟨(R Z701 u94 94),(R (R Z1365 u28 28) u155 155),Z2218,(R u57 Z3011 57)⟩⟩,⟨⟨⟨Z185,Z3388,Z185,Z185⟩,Z859,Z1585,Z2401⟩,⟨⟨Z441,Z3754,Z441,Z441⟩,Z1008,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2591⟩,⟨⟨Z591,Z4053,Z591,Z591⟩,(R u71 Z1175 71),(R (R Z2058 u103 103) u120 120),Z2821⟩,⟨(R u71 Z733 71),Z1393,(R Z2272 u124 124),(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z293,Z3470,Z293,Z293⟩,Z903,Z1609,Z2435⟩,⟨⟨(R Z487 u90 90),Z3868,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1051,Z1850,Z2633⟩,⟨⟨Z628,Z4112,Z628,Z628⟩,(R u56 Z1202 56),Z2117,(R u57 Z2919 57)⟩,⟨Z765,(R Z1472 u157 157),(R Z2325 u125 125),Z3227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z3235 u64 64) u191 191),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z772,(R (R Z1495 u94 94) u125 125),Z2335⟩,⟨⟨(R u7 Z314 7),Z3495,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z914 u90 90),(R (R Z1630 u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z493,Z3959,Z493,Z493⟩,Z1060,Z1861,Z2644⟩,⟨⟨Z637,Z4138,Z637,Z637⟩,Z1219,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3306,(R u65 Z63 65),(R u65 Z63 65)⟩,Z795,(R Z1525 u26 26),Z2356⟩,⟨⟨(R u71 Z361 71),Z3604,(R u71 Z361 71),(R u71 Z361 71)⟩,Z944,(R Z1658 u94 94),Z2485⟩,⟨⟨Z525,Z3983,Z525,Z525⟩,Z1108,(R u37 Z1907 37),(R u37 Z2714 37)⟩,⟨(R Z673 u142 142),(R u121 Z1276 121),Z2170,(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨⟨Z160,Z3352,Z160,Z160⟩,(R u1 Z827 1),Z1569,Z2376⟩,⟨⟨(R u1 Z401 1),Z3666,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),Z1755,(R u121 Z2532 121)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z4022 u26 26) u90 90),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u7 Z1148 7),Z2022,(R u54 Z2770 54)⟩,⟨(R u7 Z707 7),Z1378,Z2250,(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z247,Z3420,Z247,Z247⟩,Z876,Z1591,Z2411⟩,⟨⟨Z455,Z3774,Z455,Z455⟩,Z1017,Z1818,Z2613⟩,⟨⟨Z596,Z4060,Z596,Z596⟩,Z1187,(R u57 Z2070 57),Z2847⟩,⟨(R u71 Z745 71),(R (R Z1442 u90 90) u124 124),(R u37 Z2285 37),(R u54 Z3178 54)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3246,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z776,Z1502,Z2341⟩,⟨⟨(R u71 Z330 71),Z3505,(R u71 Z330 71),(R u71 Z330 71)⟩,Z919,Z1638,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z499,Z3963,Z499,Z499⟩,(R Z1070 u69 69),Z1868,Z2677⟩,⟨⟨(R Z647 u69 69),Z4145,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1230 u120 120),Z2144,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3316 u120 120) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,Z799,Z1555,Z2362⟩,⟨⟨(R u71 Z365 71),Z3613,(R u71 Z365 71),(R u71 Z365 71)⟩,Z950,Z1726,(R u57 Z2490 57)⟩,⟨⟨Z535,Z3997,Z535,Z535⟩,(R Z1125 u118 118),(R u54 (R u37 Z1911 37) 54),(R (R Z2748 u118 118) u125 125)⟩,⟨(R Z677 u142 142),Z1341,(R (R Z2193 u44 44) u171 171),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3372,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u65 Z843 65),Z1577,Z2385⟩,⟨⟨(R u65 Z422 65),Z3690,(R u65 Z422 65),(R u65 Z422 65)⟩,Z997,(R Z1760 u97 97),(R u54 Z2548 54)⟩,⟨⟨Z574,(R (R Z4028 u26 26) u90 90),Z574,Z574⟩,(R u71 Z1163 71),Z2029,Z2806⟩,⟨(R u7 Z716 7),Z1386,Z2256,(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z284,Z3427,Z284,Z284⟩,(R Z885 u26 26),Z1597,Z2420⟩,⟨⟨Z467,Z3814,Z467,Z467⟩,Z1021,Z1831,(R (R Z2619 u52 52) u179 179)⟩,⟨⟨Z602,Z4071,Z602,Z602⟩,(R u56 Z1195 56),(R u121 Z2093 121),(R (R Z2856 u103 103) u120 120)⟩,⟨(R u71 Z751 71),Z1447,(R Z2299 u173 173),(R (R (R Z3206 u94 94) u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3258 u125 125),(R u1 Z38 1),(R u1 Z38 1)⟩,Z780,Z1509,Z2345⟩,⟨⟨(R u7 Z336 7),Z3545,(R u7 Z336 7),(R u7 Z336 7)⟩,Z926,Z1650,Z2468⟩,⟨⟨Z509,Z3972,Z509,Z509⟩,(R Z1075 u69 69),(R u37 Z1885 37),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨Z656,Z4157,Z656,Z656⟩,Z1235,Z2158,(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3321,(R u65 Z71 65),(R u65 Z71 65)⟩,Z803,Z1559,Z2368⟩,⟨⟨(R u71 Z369 71),Z3641,(R u71 Z369 71),(R u71 Z369 71)⟩,Z961,Z1732,(R u57 Z2503 57)⟩,⟨⟨(R Z544 u67 67),Z4008,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1129,(R u101 Z1932 101),(R u54 Z2758 54)⟩,⟨Z685,(R (R Z1362 u28 28) u155 155),Z2203,(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨Z182,Z3384,Z182,Z182⟩,(R u65 Z853 65),Z1582,Z2392⟩,⟨⟨(R u65 Z431 65),Z3750,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1002,Z1773,(R Z2588 u118 118)⟩,⟨⟨Z579,Z4034,Z579,Z579⟩,(R u71 Z1171 71),Z2048,(R u56 Z2813 56)⟩,⟨(R u7 Z723 7),Z1390,Z2264,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z290,Z3446,Z290,Z290⟩,Z894,Z1604,(R Z2432 u103 103)⟩,⟨⟨Z479,Z3825,Z479,Z479⟩,(R Z1046 u5 5),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2627⟩,⟨⟨(R Z621 u5 5),Z4105,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1199,(R u121 Z2106 121),(R u56 Z2869 56)⟩,⟨Z761,(R Z1469 u157 157),(R u101 Z2313 101),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3263 u125 125),(R u1 Z44 1),(R u1 Z44 1)⟩,Z788,Z1516,Z2349⟩,⟨⟨(R u7 Z342 7),Z3599,(R u7 Z342 7),(R u7 Z342 7)⟩,Z935,(R Z1654 u94 94),Z2478⟩,⟨⟨(R Z519 u3 3),Z3978,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u54 Z1094 54),(R u101 Z1901 101),(R u54 (R u37 Z2703 37) 54)⟩,⟨Z665,(R u57 Z1253 57),Z2166,(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z156,Z3325,Z156,Z156⟩,(R u1 Z814 1),Z1564,Z2372⟩,⟨⟨(R u1 Z389 1),Z3651,(R u1 Z389 1),(R u1 Z389 1)⟩,Z970,Z1751,(R u121 Z2519 121)⟩,⟨⟨Z548,Z4016,Z548,Z548⟩,(R u7 Z1139 7),(R u101 Z1938 101),(R u56 (R u54 Z2766 54) 56)⟩,⟨(R Z702 u94 94),(R (R Z1366 u28 28) u155 155),Z2219,(R u57 Z3012 57)⟩⟩,⟨⟨⟨Z186,Z3390,Z186,Z186⟩,Z864,Z1586,(R Z2404 u39 39)⟩,⟨⟨Z444,Z3756,Z444,Z444⟩,Z1009,Z1799,(R Z2592 u118 118)⟩,⟨⟨Z592,Z4056,Z592,Z592⟩,Z1177,(R (R Z2060 u103 103) u120 120),Z2824⟩,⟨(R u71 Z736 71),Z1425,(R Z2274 u124 124),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3475,(R Z295 u69 69),(R Z295 u69 69)⟩,Z906,Z1614,Z2437⟩,⟨⟨(R Z489 u90 90),Z3939,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1053,Z1852,Z2639⟩,⟨⟨Z629,Z4113,Z629,Z629⟩,Z1203,Z2124,(R u57 Z2920 57)⟩,⟨Z768,(R Z1473 u157 157),Z2329,Z3231⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479467 ok2479467)
