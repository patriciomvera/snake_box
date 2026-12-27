import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1724140 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 909391) (lf 3506557) (lf 9518817198302440767492)) (node (lf 1237015) (lf 13134568226422340206660) (lf 15301640244) (lf 1237015)) (node (lf 102815948431523) (lf 8389615707) (lf 139653278580836) (lf 102815948431523)) (node (lf 4362592315) (lf 3195163) (lf 4362592315) (lf 4362592315))) (node (node (lf 73735) (lf 1531270608053633044) (lf 1106004) (lf 73735)) (node (lf 10478164982626875768844) (lf 57731273498697) (lf 647232) (lf 10478164982626875768844)) (node (lf 3154468903) (lf 1711438235534573660) (lf 3154468903) (lf 3154468903)) (node (lf 139650795946142) (lf 3506485) (lf 139650795946142) (lf 139650795946142))) (node (node (lf 1433745) (lf 68725987057749) (lf 647192) (lf 1433745)) (node (lf 2885984291) (lf 139104127639781) (lf 16913031292) (lf 2885984291)) (node (lf 11879686289) (lf 140204511576254) (lf 11879686289) (lf 11879686289)) (node (lf 1613893) (lf 3195211) (lf 1613893) (lf 1613893))) (node (node (lf 1812127763) (lf 70925010329693) (lf 139648446742556) (lf 1812127763)) (node (lf 15369347237) (lf 1007735) (lf 15436734566) (lf 15369347237)) (node (lf 169328347742228) (lf 3522821) (lf 169328347742228) (lf 169328347742228)) (node (lf 1925327) (lf 3514795) (lf 1925327) (lf 1925327)))) (node (node (node (lf 1597573) (lf 1958095) (lf 196615) (lf 1597573)) (node (lf 13745439023113) (lf 129757741859012) (lf 12482773050) (lf 13745439023113)) (node (lf 59926672416811) (lf 17114833147) (lf 59926672416811) (lf 59926672416811)) (node (lf 4362592303) (lf 3490077) (lf 4362592303) (lf 4362592303))) (node (node (lf 1368199) (lf 6241869851) (lf 16912449543) (lf 1368199)) (node (lf 12819112095) (lf 16040960235) (lf 15301640256) (lf 12819112095)) (node (lf 16040468655) (lf 16980590828) (lf 16040468655) (lf 16040468655)) (node (lf 1441222253865320496) (lf 3359035) (lf 1441222253865320496) (lf 1441222253865320496))) (node (node (lf 1187857) (lf 68725718556749) (lf 15301640216) (lf 1187857)) (node (lf 8338730055520019054755) (lf 16980484301) (lf 1695816) (lf 8338730055520019054755)) (node (lf 3557187619) (lf 70927023611969) (lf 3557187619) (lf 3557187619)) (node (lf 55531042021381) (lf 3342667) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 46732801122323) (lf 12987084341976450695200) (lf 11543412780) (lf 46732801122323)) (node (lf 6912598055) (lf 1007667) (lf 17047347326) (lf 6912598055)) (node (lf 1396180759832051750) (lf 3211535) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 7315497029) (lf 3309933) (lf 7315497029) (lf 7315497029)))) (node (node (node (lf 1597603) (lf 114912791199888) (lf 12482723847) (lf 1597603)) (node (lf 1269787) (lf 1892455) (lf 12482936890) (lf 1269787)) (node (lf 8707655931444491223180) (lf 17114816747) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 69823350956063) (lf 3227943) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 40133852274697) (lf 16846135515) (lf 10469212184) (lf 40133852274697)) (node (lf 53330676293663) (lf 59930565189677) (lf 589891) (lf 53330676293663)) (node (lf 16040583343) (lf 2089087) (lf 16040583343) (lf 16040583343)) (node (lf 565315) (lf 3375425) (lf 565315) (lf 565315))) (node (node (lf 14026940557) (lf 121510666272924) (lf 10469408796) (lf 14026940557)) (node (lf 29140078338053) (lf 17114718443) (lf 15435874376) (lf 29140078338053)) (node (lf 417811) (lf 3227907) (lf 417811) (lf 417811)) (node (lf 40136939708425) (lf 3424597) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 29138736029701) (lf 7181492323) (lf 524340) (lf 29138736029701)) (node (lf 1450151) (lf 2056371) (lf 16912449620) (lf 1450151)) (node (lf 11585104751532957909034) (lf 3326223) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15906513101) (lf 3449251) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 4630683653) (lf 1794259) (lf 1597575) (lf 4630683653)) (node (lf 102814874558611) (lf 108203214782563297027211302) (lf 139650460008506) (lf 102814874558611)) (node (lf 3288719403) (lf 16846119099) (lf 3288719403) (lf 3288719403)) (node (lf 96114251527134608856825886) (lf 3375413) (lf 96114251527134608856825886) (lf 96114251527134608856825886))) (node (node (lf 95118293082253) (lf 53332555817045) (lf 524312) (lf 95118293082253)) (node (lf 35736342700049) (lf 13429720636300764741676) (lf 786499) (lf 35736342700049)) (node (lf 1369121227842879504) (lf 115457138711701987074490430) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1614019) (lf 3522881) (lf 1614019) (lf 1614019))) (node (node (lf 14027202705) (lf 12913288357382577569822) (lf 10469629980) (lf 14027202705)) (node (lf 10773348923200854310916) (lf 15973843152) (lf 1695828) (lf 10773348923200854310916)) (node (lf 102266595197074) (lf 3326211) (lf 102266595197074) (lf 102266595197074)) (node (lf 12101532530700077006856) (lf 3277151) (lf 12101532530700077006856) (lf 12101532530700077006856))) (node (node (lf 46732801122309) (lf 15369789603) (lf 647220) (lf 46732801122309)) (node (lf 25841543503907) (lf 1040503) (lf 16912449632) (lf 25841543503907)) (node (lf 1126004372998078618) (lf 3375385) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832738445) (lf 3391869) (lf 14832738445) (lf 14832738445))))) (node (node (node (node (lf 1106053) (lf 1712335) (lf 3539325) (lf 1106053)) (node (lf 1677910035) (lf 13134568226422340206628) (lf 15435874356) (lf 1677910035)) (node (lf 129205167038635) (lf 8389615675) (lf 138553901154406) (lf 129205167038635)) (node (lf 35738356244527) (lf 3244315) (lf 35738356244527) (lf 35738356244527))) (node (node (lf 188423) (lf 1531274456545656852) (lf 786439) (lf 188423)) (node (lf 720662262378037388) (lf 7449976939) (lf 1695808) (lf 720662262378037388)) (node (lf 7449468971) (lf 1711436586065690716) (lf 7449468971) (lf 7449468971)) (node (lf 35738356162593) (lf 3522869) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 1695903) (lf 53332555767837) (lf 1695768) (lf 1695903)) (node (lf 6644097059) (lf 16980484325) (lf 17046683715) (lf 6644097059)) (node (lf 1450129) (lf 140203706269886) (lf 1450129) (lf 1450129)) (node (lf 55531042054213) (lf 3244363) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 7748434236364146507923) (lf 70925010313249) (lf 102266124582956) (lf 7748434236364146507923)) (node (lf 15369281669) (lf 974931) (lf 16912449615) (lf 15369281669)) (node (lf 4228177943) (lf 3547567) (lf 4228177943) (lf 4228177943)) (node (lf 1794243) (lf 3457381) (lf 1794243) (lf 1794243)))) (node (node (node (lf 1204359) (lf 1712209) (lf 1105944) (lf 1204359)) (node (lf 1261025489527685140) (lf 129757741858980) (lf 12482797626) (lf 1261025489527685140)) (node (lf 59926672416781) (lf 16980599019) (lf 59926672416781) (lf 59926672416781)) (node (lf 4362592287) (lf 3522845) (lf 4362592287) (lf 4362592287))) (node (node (lf 1630343) (lf 6376087579) (lf 16912539772) (lf 1630343)) (node (lf 12819095707) (lf 9224444023324234498218) (lf 15435874368) (lf 12819095707)) (node (lf 11745452199) (lf 16980590812) (lf 11745452199) (lf 11745452199)) (node (lf 1441222253865320480) (lf 3391803) (lf 1441222253865320480) (lf 1441222253865320480))) (node (node (lf 3288473609) (lf 68725718556701) (lf 15435874328) (lf 3288473609)) (node (lf 1351717) (lf 16980484269) (lf 688200) (lf 1351717)) (node (lf 3557187603) (lf 70926889394241) (lf 3557187603) (lf 3557187603)) (node (lf 112163408068740) (lf 3178833) (lf 112163408068740) (lf 112163408068740))) (node (node (lf 15944596496389) (lf 12987084341976450596896) (lf 11543511084) (lf 15944596496389)) (node (lf 10847144907794593103878) (lf 811091) (lf 786516) (lf 10847144907794593103878)) (node (lf 1396180759832051734) (lf 3244303) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 7315628109) (lf 3285391) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 873787397950718084) (lf 1728595) (lf 12483354682) (lf 873787397950718084)) (node (lf 10404368998033204142098) (lf 57731273252903) (lf 12483035194) (lf 10404368998033204142098)) (node (lf 1062946280693907596) (lf 17114816731) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 4228341791) (lf 3309867) (lf 4228341791) (lf 4228341791))) (node (node (lf 9740205138888510980100) (lf 14832853147) (lf 11543085080) (lf 9740205138888510980100)) (node (lf 35736342732825) (lf 68726792478765) (lf 1597512) (lf 35736342732825)) (node (lf 1450033) (lf 115457138711704186634747966) (lf 1450033) (lf 1450033)) (node (lf 581699) (lf 3408193) (lf 581699) (lf 581699))) (node (node (lf 14026940553) (lf 1826911) (lf 10469507100) (lf 14026940553)) (node (lf 55528894341157) (lf 17114718439) (lf 16912449608) (lf 55528894341157)) (node (lf 3959840803) (lf 3252619) (lf 3959840803) (lf 3959840803)) (node (lf 57729259986953) (lf 3473749) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 46730922074117) (lf 6913024035) (lf 548916) (lf 46730922074117)) (node (lf 1450149) (lf 1859795) (lf 17046683732) (lf 1450149)) (node (lf 11585104751532957909018) (lf 3195157) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832738501) (lf 3187075) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 4630814725) (lf 1728659) (lf 1105992) (lf 4630814725)) (node (lf 120409073885339) (lf 130857387704518) (lf 548928) (lf 120409073885339)) (node (lf 3288719399) (lf 2072701) (lf 3288719399) (lf 3288719399)) (node (lf 140200551866543) (lf 3391797) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 95118293049477) (lf 68725987057755) (lf 548888) (lf 95118293049477)) (node (lf 53328528744465) (lf 15906726117) (lf 1597536) (lf 53328528744465)) (node (lf 11879702701) (lf 115457101795695841518534718) (lf 11879702701) (lf 11879702701)) (node (lf 1630403) (lf 3547567) (lf 1630403) (lf 1630403))) (node (node (lf 1543675923) (lf 17114587355) (lf 10469670940) (lf 1543675923)) (node (lf 11611185315) (lf 15973843120) (lf 786511) (lf 11611185315)) (node (lf 169328347856932) (lf 3350935) (lf 169328347856932) (lf 169328347856932)) (node (lf 12175328519692063703106) (lf 3318163) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 83417800140907063963435012) (lf 15772475619) (lf 1695796) (lf 83417800140907063963435012)) (node (lf 32438613270563) (lf 974951) (lf 17046683744) (lf 32438613270563)) (node (lf 1126004372998013082) (lf 3408153) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 663631) (lf 3416479) (lf 663631) (lf 663631))))) (node (node (node (node (lf 1204357) (lf 1695943) (lf 3359103) (lf 1204357)) (node (lf 2080579607) (lf 13134550210374361710628) (lf 16912449588) (lf 2080579607)) (node (lf 1053944579064422562) (lf 8523833403) (lf 139653412798566) (lf 1053944579064422562)) (node (lf 35738356244511) (lf 3277083) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 319495) (lf 1827015) (lf 1106016) (lf 319495)) (node (lf 990879889489084556) (lf 7315742763) (lf 688192) (lf 990879889489084556)) (node (lf 7449468967) (lf 1711438235534458972) (lf 7449468967) (lf 7449468967)) (node (lf 70922862583841) (lf 3359031) (lf 70922862583841) (lf 70922862583841))) (node (node (lf 1695919) (lf 68725987057741) (lf 688152) (lf 1695919)) (node (lf 87650737709102135901454371) (lf 15906676941) (lf 17047249022) (lf 87650737709102135901454371)) (node (lf 434227) (lf 70927023841377) (lf 434227) (lf 434227)) (node (lf 46734143692805) (lf 3260747) (lf 46734143692805) (lf 46734143692805))) (node (node (lf 1220629) (lf 12987084341976450695248) (lf 11543248940) (lf 1220629)) (node (lf 1368103) (lf 974899) (lf 16913129596) (lf 1368103)) (node (lf 7986470935) (lf 3178761) (lf 7986470935) (lf 7986470935)) (node (lf 1053962173398220994) (lf 3539301) (lf 1053962173398220994) (lf 1053962173398220994)))) (node (node (node (lf 1335431) (lf 12396644407632502292496) (lf 425991) (lf 1335431)) (node (lf 1261025489527685128) (lf 125909249589412) (lf 12482838586) (lf 1261025489527685128)) (node (lf 130303739076749) (lf 16980599003) (lf 130303739076749) (lf 130303739076749)) (node (lf 8523358271) (lf 3359011) (lf 8523358271) (lf 8523358271))) (node (node (lf 1122313) (lf 14967087323) (lf 17046683655) (lf 1122313)) (node (lf 14966841503) (lf 1941613) (lf 16912449600) (lf 14966841503)) (node (lf 12819226795) (lf 139105000063196) (lf 12819226795) (lf 12819226795)) (node (lf 11806492703664705503264) (lf 3326271) (lf 11806492703664705503264) (lf 11806492703664705503264))) (node (node (lf 5435957257) (lf 139103053766813) (lf 16912449560) (lf 5435957257)) (node (lf 29140078338083) (lf 15906480301) (lf 786504) (lf 29140078338083)) (node (lf 483379) (lf 3162371) (lf 483379) (lf 483379)) (node (lf 12027628456416746422278) (lf 3375445) (lf 12027628456416746422278) (lf 12027628456416746422278))) (node (node (lf 29139004497941) (lf 12987084341976316379168) (lf 139649520484396) (lf 29139004497941)) (node (lf 1035923583015338118) (lf 679987) (lf 15301640276) (lf 1035923583015338118)) (node (lf 1396180759026647062) (lf 3260687) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 14027432133) (lf 3482023) (lf 14027432133) (lf 14027432133)))) (node (node (node (lf 2483101701) (lf 6107603027) (lf 524295) (lf 2483101701)) (node (lf 102815008792731) (lf 108203214782563847118798886) (lf 125356808634426) (lf 102815008792731)) (node (lf 1062944631225090188) (lf 17114816699) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8523341883) (lf 3178801) (lf 8523341883) (lf 8523341883))) (node (node (lf 9731907717) (lf 9224371956933029675162) (lf 426008) (lf 9731907717)) (node (lf 53328528777241) (lf 68726792429645) (lf 688195) (lf 53328528777241)) (node (lf 35737416622125) (lf 115457138711704186634616894) (lf 35737416622125) (lf 35737416622125)) (node (lf 680003) (lf 3440961) (lf 680003) (lf 680003))) (node (node (lf 11879587985) (lf 69825498701915) (lf 10469531676) (lf 11879587985)) (node (lf 55528357404677) (lf 17114718383) (lf 17046683720) (lf 55528357404677)) (node (lf 12550824099) (lf 3285391) (lf 12550824099) (lf 12550824099)) (node (lf 44535120437257) (lf 3490133) (lf 44535120437257) (lf 44535120437257))) (node (node (lf 46732801155093) (lf 15504023779) (lf 1597492) (lf 46732801155093)) (node (lf 96768164659336) (lf 1859763) (lf 15301640288) (lf 96768164659336)) (node (lf 855786745484361882) (lf 3211543) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15906480325) (lf 3219847) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 78582687194285503361908741) (lf 1531274456545771588) (lf 1695879) (lf 78582687194285503361908741)) (node (lf 1286173) (lf 130857387704486) (lf 1597504) (lf 1286173)) (node (lf 4228259887) (lf 70926889607261) (lf 4228259887) (lf 4228259887)) (node (lf 140200551866527) (lf 3424565) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 112711552966797) (lf 68725718605909) (lf 1597464) (lf 112711552966797)) (node (lf 53330676293657) (lf 16980484331) (lf 15302418532) (lf 53330676293657)) (node (lf 1450159) (lf 140204511707358) (lf 1450159) (lf 1450159)) (node (lf 1728707) (lf 3342663) (lf 1728707) (lf 1728707))) (node (node (lf 1812111379) (lf 140202699612319) (lf 10469769244) (lf 1812111379)) (node (lf 15369281699) (lf 15973613744) (lf 15301640271) (lf 15369281699)) (node (lf 169328347856916) (lf 3449251) (lf 169328347856916) (lf 169328347856916)) (node (lf 1679555) (lf 3408225) (lf 1679555) (lf 1679555))) (node (node (lf 10470203538) (lf 15504007331) (lf 688180) (lf 10470203538)) (node (lf 10994736874783114616866) (lf 8523849851) (lf 126459138850916) (lf 10994736874783114616866)) (node (lf 1126002723126591642) (lf 3490073) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 647239) (lf 3441021) (lf 647239) (lf 647239))))) (node (node (node (node (lf 1335429) (lf 1827023) (lf 3383707) (lf 1335429)) (node (lf 10256524826167014998022) (lf 13134568224772871192612) (lf 17046683700) (lf 10256524826167014998022)) (node (lf 1417261) (lf 8255266875) (lf 139654889193596) (lf 1417261)) (node (lf 69823350956091) (lf 3326235) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 581639) (lf 122059885166742) (lf 15301927012) (lf 581639)) (node (lf 2080595991) (lf 7449960491) (lf 786496) (lf 2080595991)) (node (lf 12819243183) (lf 139105000063196) (lf 12819243183) (lf 12819243183)) (node (lf 1441187619047604256) (lf 3408183) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 927837191354318982) (lf 68725987057693) (lf 786456) (lf 927837191354318982)) (node (lf 11476983971) (lf 15906676909) (lf 647240) (lf 11476983971)) (node (lf 3959857203) (lf 70927023841345) (lf 3959857203) (lf 3959857203)) (node (lf 55530236715013) (lf 3293515) (lf 55530236715013) (lf 55530236715013))) (node (node (lf 29138736029715) (lf 12986944728738600452128) (lf 13892943916) (lf 29138736029715)) (node (lf 6912532515) (lf 1007699) (lf 17046683727) (lf 6912532515)) (node (lf 1396149972701069334) (lf 3162383) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1679437) (lf 3359079) (lf 1679437) (lf 1679437)))) (node (node (node (lf 1597587) (lf 14027432081) (lf 1105972) (lf 1597587)) (node (lf 1261025489527668744) (lf 129757741613220) (lf 12482895930) (lf 1261025489527668744)) (node (lf 792728653582860428) (lf 16980598971) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 69823350956079) (lf 3178789) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 40133852209157) (lf 14832853203) (lf 17046757502) (lf 40133852209157)) (node (lf 35736342749209) (lf 68726792478821) (lf 17046683712) (lf 35736342749209)) (node (lf 12819226791) (lf 16980476124) (lf 12819226791) (lf 12819226791)) (node (lf 1441222253865205792) (lf 3350935) (lf 1441222253865205792) (lf 1441222253865205792))) (node (node (lf 5436219409) (lf 139103053652125) (lf 17046683672) (lf 5436219409)) (node (lf 55528894275619) (lf 1957999) (lf 15301640264) (lf 55528894275619)) (node (lf 417827) (lf 3195139) (lf 417827) (lf 417827)) (node (lf 1035941177349128326) (lf 3391829) (lf 1035941177349128326) (lf 1035941177349128326))) (node (node (lf 46731190542357) (lf 6913040483) (lf 12482723892) (lf 46731190542357)) (node (lf 1368229) (lf 2056419) (lf 15435874388) (lf 1368229)) (node (lf 1396180759831953430) (lf 3293455) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 14832771277) (lf 3252619) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 4630585349) (lf 5704933395) (lf 1105984) (lf 4630585349)) (node (lf 120407194837147) (lf 108203214755541699262988326) (lf 138550948364346) (lf 120407194837147)) (node (lf 1062946280693858444) (lf 16846250171) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 69823216705567) (lf 3309873) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 24740957888517) (lf 1810525) (lf 12482723864) (lf 24740957888517)) (node (lf 53330676293661) (lf 68726792233005) (lf 1597524) (lf 53330676293661)) (node (lf 35737416605713) (lf 115457138711704186097745982) (lf 35737416605713) (lf 35737416605713)) (node (lf 811075) (lf 3506497) (lf 811075) (lf 811075))) (node (node (lf 14027071633) (lf 69825498701855) (lf 10469572636) (lf 14027071633)) (node (lf 55528894275589) (lf 9372022478413690945710) (lf 688207) (lf 55528894275589)) (node (lf 12550824083) (lf 3293443) (lf 12550824083) (lf 12550824083)) (node (lf 12101424440460528091144) (lf 3539285) (lf 12101424440460528091144) (lf 12101424440460528091144))) (node (node (lf 46732801187861) (lf 15772459235) (lf 589876) (lf 46732801187861)) (node (lf 1400875) (lf 137454121795762) (lf 15435874400) (lf 1400875)) (node (lf 1126004372998078634) (lf 3277079) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906611405) (lf 3375485) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 13221798021) (lf 1531274456545771540) (lf 688135) (lf 13221798021)) (node (lf 10478164982626875818004) (lf 130857387475110) (lf 589888) (lf 10478164982626875818004)) (node (lf 7449485359) (lf 1711438235534573676) (lf 7449485359) (lf 7449485359)) (node (lf 105015844126878) (lf 3473717) (lf 105015844126878) (lf 105015844126878))) (node (node (lf 9961593105864873607174) (lf 53332555767885) (lf 589848) (lf 9961593105864873607174)) (node (lf 53330676293649) (lf 15906726061) (lf 16912449603) (lf 53330676293649)) (node (lf 1450157) (lf 140204511707326) (lf 1450157) (lf 1450157)) (node (lf 1859779) (lf 3490121) (lf 1859779) (lf 1859779))) (node (node (lf 3422724115) (lf 17114587295) (lf 126454307012636) (lf 3422724115)) (node (lf 11611185285) (lf 15839396016) (lf 15302516836) (lf 11611185285)) (node (lf 1387137825643986964) (lf 3514795) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794255) (lf 3490145) (lf 1794255) (lf 1794255))) (node (node (lf 10470203524) (lf 15772442787) (lf 786484) (lf 10470203524)) (node (lf 102816082665643) (lf 8389615723) (lf 138553766936676) (lf 102816082665643)) (node (lf 1564735) (lf 3522841) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 3473789) (lf 778319) (lf 778319))))))
set_option maxRecDepth 524288 in
private def p1724140 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x72a03ec53102b9001603e800500fd0eee03a83ba87cb034c2624285850a0f941d184c4897b02d4045403385860ca401984bb85de0a2225bc3cf084105e60c5815f816206aa0a8c14500ea15041b2815c803702f42ab401580e20054047837b0a1614340af801b0255005e06b815e802b005400b81508287055c04c8178827b050c09e44b38692149224ec145031a05aa0a8c53d02bd053e0a78151069d1266296832488eb159c169822506850fa6120851c8623136c23a4193829a02140c942b985a20c4419e41db8572076c1f44475884612e41e041b1836a06c410e4193832605aa1d5c4e50022002400783aa8887094c19a42b589b20ad217bc30d0616110c00482f6887b0c2c18683ee83fb0b0c26f82c9002200240fe43e186160c341c342f788860c2c18683e0837f02dc0d541bd837a06fc17b4197860a095c0cb442b828e0e4a213c2150472087a0cbc19706690ad600482b487df128c1f741918a3e061c0c8442185860c9a0c8c5310355063e0c7819104e110761f28284870f11ec1c3441b817a02cc22e441980de090c10f440784ea0a2a1fdc239047e0f2214bc26f052d0ebe1d7815e81f703ec13980c483fb003c0fe43f5842e087a1f9c47b065e0cac15e82c9061a0e1e008800f00120e1a1f7c011001e00241c6439380ea057207ec2ef06790006000839301f90e060498381010d0f86008800f07210ad600882b487b7094c1a043c7838a088a1dfc4b909b6108c1a94177820205dc00843bb828a0e3c0ae83af8a160e9a0f1c15702aa078a1d6c14902960d420bec15502f90e3e0a2816a869b05140b4410389b204040818009056b003c1b940d9869a0d441c783c3056a0362009c42500250eae21583ac8723102c1d5438d882e0e421c3c40f07190dce21084b683fb109c1c341e588360dca0ddc41d03c906ce10281ba804f07f40d9802683cb10640f2401180220792004c00903c9003e00781e4802712ec00943ad8982004a1d5c43d00250e4624e8012871b11d40094387897a004a1b9c4b30025078e0f18012837b06f400941dd83ba004a0dfc1bf002509661d7825886df0ebc1d6436b875e0e1a0edc3db03b500fe1ed803e80030f6c000436787de0e421a7c3f5069d0d861fa837286730fcc19c401d877600721acc3fb07550d5e1f083be818b101c06241db878e076a062c38d018900fe1b7803e86730d9c01f427186d600fa00ec361003900061ab800084b30d6400041b9804612620dbc1b704e100ce0dc83388043008401940eb804a03aa0e6c1ff04b1009e01381cc841b07ec10640878046021a16bc2090ac9072e0dc81ca8423080c10840ed805203b20e7c20905ad06ee0dd81ce87531424190417b82f600fa1a7c34f000102a620383a880ab0154054457187fa0c8a2a2c1410a8905de18b8176846308c4116834087c70f8c0ae41f983ee07e408943eb80920f02154c31705520cfa1b6c2c701c20a3a178c2fd064105ee1f5836c82eb05ec17881748adf0bf419a456d8412080c16e456b864215a6173821c8acf09d42af456584ea09dc16b456381b60404087456185fa0d1419a434d87e60d34000455f85a60a6a2aec15d0ab70d9410f4247848e0c821e4c3c903b5156628b81aa8aaf01d41cd4555846e0caa1cdc08f073605721f8c3f1064109c6138827307391506120821e8a130b9c10f44c5828a056a24cc08501060d4a1f6c14502bd0a060e1828087c70bb410f437f87da0f8a1b1c36306fd0da61b4803e879f0c2411084f287870f0c0ed437186e20f3a1eac237065d0a06137828084430c2426284e90a820b2411043c5817a022a1afc24308c10886184830b098a13a4243822100ee0f12110c3090616131427483c506120c3c24c8487028e05741d0835f07aa088428084fb04861354230c1c30445088618484c5061613a411083c588c2142419742218612121c1878499028e08840ad807707420d7c1ea82ef09f6090c14483558382088a110c2ef01960a2a095c0750441045e0ed83550789041601e8116818f04ac063810486fb0f841be433986720ca40f985408aa701d40b04551831a06a209ec13d008d153e0a3815a8a7f0bf418f4339865e0cac15e82c90a7d0cde19c82e1066d1536182817087e30ff41e8c3f107a1152e174832087130d7c1c4419b833606740234549858612a22a3c10102f9151609d80468a870c241954541861614fe18681e48a7b0d94110453b84ea0a220fac1f503e60c9a29cc309064d14de181832087ff0b9c19043ed87da0ffa054c1270152011a1c5c363071514d616583288a67038407a438186ea0fd41c045318a160eca25bc4b7002514be21084d9008d0e960458379874a101c1bc43c1807e076c1b483f5078114b628d81ae8a570edc1efc3e107bd14a613483f987f20fec1ee4405880e10121d1c36307450e6e1cd837187f60dea1b2c521074100ce01f803306ce0fcc1b2435b807e0d6c1b8410982e20c7c08481a88a4f0b1c1454525817a06aa291c35d07f914861af83d48a3f051c0ae451d817a06ac190851b876614661fd83f887cf101c1f345178762145620383a486a7000401f834f07ea0da21a8c00106a60d42289c3ed07c5144610c82268a1f05140ae43b986c60ee2286c3fb079d0e7600081db06a20fbc1e1435d86ba0e72285c3fb07351426126824f03c9) (ReplayFast.packedGroup 6 0x55c04c415d849e0f8204cc21b0131052610982e70886089a095c53505960c2c186832f049e004a08ac50b0a1a0f8a00fc1f3003d02c60588268803f06cc16181cb003e101a02fc2fd06920904190840307460fdc202815b02c2017c0a48079069e0d441b4818f04ae158204cc09900c503be004801102b9015619e82250535010e18984c08053010c01482fb089500a6021843901de01540218449087e00a42268445022a111a014c04306120b4c11d8029067a11bc080825b04f609f40f8812a82bb003c1c8405580860b8c1728275088e11140b2844d02ba090402a416581de09d4184846e82bb0b841a583a882b30c2419f415585b2016416d412b801e00241c8411585c20d2c12083f102290466058811880ab100c1fe83a307a2056c02a821c822b0b8c0e1821c81df010c17c844e811b02dc0c84013801e00240088012808b13ac02284f480870234171807505ca0e4c1d08521022a1504021812b0382133417d804509ee03bc27a411580860b9404682e300ea157411b81150a86056208ec25b0a21045602182e5011a0e4c17183a10a4201d42ae823702560704077854309fe011426940ef84ea0a34077816e811b010c17082e5094a135c20f84b502aa13ac26580bd02ea13c41a5811502ba056c0388067019605dc27680cf06a20abc20183b906c614ac0bc81ab023a0594046849482ef0d2c20382ad0632100c1dc81ab02fe11d20bac15500860c24169823b00520cf4080846f04b607c413d82b482df0b4c14e416785f613da0acc2fb0a05055617d84ee827b02f413581aa8087010c17c82e305ca0f3c27980750aaa157208ac0bd07420d741be83b507fa14ac0d5816501120236018808c8227038413a852680870be428382e309f60544279403d808600f2003c043000d043602181588067010c0194101808604f2004c0430011003e021800e8023010c00840dd8086066a023c043008d036e03a83c481570c3c1954095830e06aa02ac1c10a3901160e1812a8087010c101820905b1010e021813f0ad9010e02180f10ad9010e233809509ca0ab425180450086081c104856d00aa04cc0cf80ab068613a2055c347015502560ef81e103fa081427082ad08f6034c262839f0a260a0c2644055894602542b6813300aa02ae294851b0a7d02561a3805589d20c540d1403d849e0934008403984f203741454007800e003408080390226043402a80db0156045404a803c826314c4287410d82020432089c007001a040401c8175012a1514086c2cd0225001e006800703c6040401c801102fa0254296800d000e078c15f801081930d1c29f40a582de0b940b3403d83ee029201cc00d000e078c01e803902ed02ae00685450ac500e6080800d000e078c0aa803d007200440cd827f02fa0c5c05581a1019204c408682aa8a5b151408945258612142619481f706550c66170831e83c7026c18c81e30a8d127614782df03da08420f8c2dd03e20b6a094c129051105f618b817c81ff03fc08744138966104c1d8437986f205aa1f4c17f03020d0418a802085e70be424e402b85e60a22014c02900560a7a102c20504120a7a1bfc2a106fd0ebe1a583e882ef05540bb415386961422082c2cd020903ee0a980fa85030a8414041b3858614ea0d7c02b0365060e0d481af030602fc138416d828a01d41d7816c839f01040e744918ab20d32247c34b091b0904246428384de0a84141448b80de0d7a14bc2a1052d0abe15784de88df157c169822506790dfe120837f05010f0628685190ad50e1616a833e83470824103833c823302fc0d18171018204641a9430782f60e141e08093060e05ca208c071005e023a1d4c2410641091e1d0835d0a420ff41d4412f80ee01b4222412d85fa091a064c12d025e03220acc011001e00240dd815903790abe17f82af063d0f5615683d487ff047c08d8294865b033c1a84267849e0b241964105827e041211dc2d3067a02b419f404d812e08d2010c489092600840a2846e8043123c245841104ce125c01085250096013411d808908060e8c0ae846e8477099c24b834b086e02f40d583b307fe1242026c04d092102261a5818903160d6c19c8395011208ec12283c90272075617f82b3063d022619c839506420c9417f830107820adc09c404d886e01d423740218a4a10dc1338497091e14b41d883b3076e1454286851907be124c05e834b092209041ff83210a9609b4039808905c20b9c0b5804d043a06240c581d5004114b621b8267092e124c295c0bd069606ba294c3470aa114962498491086e11bc0a2801b09110ffe28c850d04820d2c1ff85408a3b032c1464509817a090413444df86420c7c0f5823b078513660b0815b00e20eb224ac36904e20d3c1d6806702b9123603a848d08060ff41d183d107c5123603a854b06420e4c173855a88c714a41904413880a15821fcc3f904c90dfe1bf8324874b0e941c7407d80fa12ca135c52b04d501fe03f828884cf10dc244849308de051413383cf031a12cc1d9850b07261242133c46f028a12242498437017a104c246849100ea0e4c00d83a1073e0df429083df0a260f140408463064e08dc10f84610446084c24a81c103aa0a24133827504a606cc1134463855a0b2c1618463092a0b5e06981c302560bac143412985be0b6409482d68983096c19e407f803e)) (q (ReplayFast.packedGroup 6 0x20c0a2801b017a14841cc83e703160624271842900ea00a421383e9067e096c16782d105a6134c1d58503082200c40f381b706b60ef401340cf8592093c29c406b8376003c03540bf830205fc009809506820cfc12d82d1090a14941c3409586120c5424b40138032004c243848f09f5005610781410129004e0c0818b0312008418a817f002a0ba4173801306960c7423f80750ab9004e18082ff06820cfc16882d5017e123c212825b04be004c02381e700920c4205fc253081e11e4206847308fe09040a983dd0a320f0412f8325008e07a41f5401583160624010831502fe02fc1a581a506820cfc23f8425059e0b5416984f704be011c024842309b60d6c1de803707420df41cc83e7028a01d4014839b0116058c041802705d609cc00a83be804f0a6414a81d3004d02fe010831502fe02fc2478037084a0d741fe8341067e0c7c16882d5055a096c12f8013008e083c06440bf88fe02f405f40c982020b7a05fc24107b6118a027c519009e14341908325078206c417f81e9022d013e180804e80ff01fc14540bb86a20eb4066815a813f05a40b580e901ce06e2048c091013d006617c8019017501f6059806d00f902ee198800108f902de158828681630adc15983c8815f0ce41e5820c814f038429340a58052000204ac2cd05bd024e1bc805e80d7002400881bc803b01ac0e3801c811b00a4248407d80520e9203dc02902d901de01483ba80d300a41c7406180520d3202fc0b300de022a02cc0f305bd00de0a28392803b00dc06a802f003a1072027c23d0641006600c8331000211fa00cc331000210d400c804f0909009601284508033006417e805880330c6c198818d003101660c683ae80330004226812d0031013e1a48033004a1204228818d08ee122c1eb83b902e900960ab81308003000421c84a7094a009425683450919009600084a50872009402f804f046e02ac02c405f804a000421c84a500ea154c1d081950a421224187805f046e02aa02fc49f044611840e084a90a9210840d98289051e04a40f7827701e608440e782da80b3065424440258002129c21c84a5082a126c2508025009e08dc121823f047202ac2448305028e10ac1cc83a10a2a02a41be854d02e603041dd81690106064c0908093060e0e0c24f80bb08220d42027c0cb00ea143c1d08521093e088c0e181c1095215241474045849e09341f740258002129421c84a700ea126c25080250aa60e641d080a9080a0df42908427008a08dc131824304c2022c0558489060a051c2a6817306760a9c053806100f5011621c8553074214841cc851500ea126c250821f04460bb40e0849f038a070c254854903660a2409484ab05de0eec0b480e901ce10840dc81ef00920842012c0010872129c2528075093612842a98399074202a42028521084e05141dd8081010a020c0228237048602ac244830502e615341998093054e0092022c49f043e088c2308149038212a42a4853b035d00060008045088a13ac278818d05fa0d2426b84b5083e12cc20983b107660954202850b0a320ccc06482f1054607ac1e483c309b2016406680d1009e096202cc3c303b6033c06b80d9009f0eb4033807c808b0004022804f09f2063403a850f05fa0d1c1cc835d080a0ed41fe8333035606a406482f1023e02e405781eb054608f4188404f800201140c6808c808b111c226818d06920904178840107be0ff41e8840307720fdc20282fd081210ec220856f0666095c0d48165009e047c02f836906720e5405281388003011422284eb017a0d240348021060a061c0a3809507620ecc1db80a9080a142c1ef854d0666048c15382cf00020b0c16c82db041601641368211046e07b425d8420800312d420f84ed0a3e153c06780d700ce034c000406989d6057422d806d031a01da00fc421003e06ca022c069088e0114235812b0a6a0b2c20d830f061a0c2c1978493002610ac0c3814707320d7405483b50a9a069c07b813303f10116019844700ea13d40698161073e144c1d08521099a01140e182eb04460f541434069831a01a4046c07500ef051403e4069831a01a4058843700ee10c429a82cb065e093c17b4077869204bc0464069886601dc05884370692102421d844100d101de1a4807681630d240588077086102c6187826706560ca412682bd01dd016e0a5805a814b0344066834e80f7024c012c36b07f500661a4824105e210041ef807b07fa0f440d8818d05fa0fdc202833302ee100c1dc8515004614a4027811f004a0da4176814f0a82006410e4077816e01da043c27705820a2a034c08700d100960b4802502d5021e1828145031a1454054840505e605cc0cb833500c208ac1c0406987320ec4287817900d204ea03dc2570161005e03c81c9002e0d94111405b80d20292027c0bf035a013c136401780f2005a012c177004a087c173816f06660ddc092817a804b05dc02d808706ea0ddc1b0817b00f6049400c802482ef08040ff833682770e641d8850f098a06a403c80cd026e04d41a940ff827603fa0bac1bf08a104b605b8349025905be10b808682cb01a41fa412d83560ecc28c812c82bb0c3c19585090652093415e82b482af05741f9413184ce0cac194824d057a0e1a052c2170ab900fe01f8397027101de03b8131035500962b483328047008c01280a48133) (ReplayFast.packedGroup 6 0x11842458237012e114a002c4a500ea12a42a4842100b2024c00280e3039500562388017066210e42528075094e051420a84a1093612b4120802b095200542328151006e045402d82e705d608541cc83a106ba0e9c29083fd044600a419181c103d20ab415980b1003e14ec1ce836f019612ac07380c501f201ec07d8061010a0662015c4a7094a12b41208471087201d40478460805301cc1e340258136028a00fc241051e0ab421c850f02a20d741738570802f02942574005894a01d411b811506f6001400f8025010212f422940058002093c2298005002d000601483cf0612000200fc43d064e0094002801e804b10f4193804504ee01fa00fc01f04a1005e05a84a5064e005c11b811506f6022c0408417007200ac144828f05ea032c07183ed03ba0e8403183890121007e119822f00720a2414782f501c6018c1c6401d803213cc009844e802f01d42524007803a001c1848534802b04fc07080a7058e044c13c82df093a014c02080ed0a65001e009802f09e212d420f84d7003a041c0168015000e00840c080170049001e0098007002f02f42754015869613aa003c01300ca00b4097845b09d60d2c0038315027e005400f808d0102039404c83730006037c01d810501ea03fc08780350206037429782190462005a00ac007062a05fc1f48143067e096c12f837305a20b542978015001100be00984f1002600b4287835d07fa0ed425a841f09ae13ac05e834b0a5606ac0bf818101120084024831506820cfc12f82d50a5d00b6009847c804b051c18181ab07620ecc054850b0a3205c40b9851f0a9e14dc18f80c1054a0174114807101b1008e29b85230a3d0076011802d002600fc234801301660c2426b84b5099611f40128029028a01b427781af005e13b41f280d304de0a8400e402f86120cc40178083045e08c4116822702fe020403e401d87320e8400e839b050a14541f3837d0062074404f808b02c60a5a01fc01308b500b600984690026008c18484d7096a11f40148145005a02f401f804709da0f941cc83a106ba14541be83b5034e04dc01284cb09de104404f404780260c2421080cf0586093415a808705a203cc16d403f861205fc0c0802101561424194824d05520ad2017c3090841008e011801308d1008e016801309e200fc1a580bd03560ec428a80230766142c00984d7096a11f403484c5008e02140668137026a00ba01fc01309ae107c25a847d007e011e1a580bd0a560ecc2858519098a143c0ea80cd01a2019c1a8825909be0c04058839d048a126201fc18b031204dc0448523098a0334017403d86060e9c28a83590a320ec4084402f898a034424a402d802613aa00fc1ab0a2e01a200dc0d70659005e12e804c8027006400b84c309ce10b40098487005201d401b814500ee0e641d0839f06ba021428a85210a260ed403080e509f602f4027801b034e141c016804b0266046c110827106b600fc26a8367005e03d428280eb0196007c061850108c2070c05b83fa804f011c06e8384802f005c00c80b901aa0884012c0af05a603c4021805503e20bd413d806a802f06bc012806f0166004c05f803d0052009c02f84cd0962131c26884cf0486051408a839b002e0ecc1d381a70096027a02fc06f00be13f427b835f011f0d9401b405f80de02cc0098095048604541bd805f011e1044018806f048604541d38037028a01841d0855d01ce03a429081b50372122c26e4095805212e426d8094804f0064110802500de027425b8083046e096c10c8115044e0dec013403d803202fc11081af004a01bc059809d0026103423c8477090611fc17d8243007a020c240826f06be0a841e683d707a60f9c1dc83630716144c0d3805f011e028414083ff010a00c4085803e810712dc1288059858607d40f78059051d00f612d8219007a089c20c8081010502fe01280db017e123c266802900de02cc009824b091e045425c84db09ee05141d3802f0735036e23f804f0909024e25b82c3051e08dc1aa408386e2017a01ec01304260bb41138081012500960128029002600f422a8459028a00dc1cc851500c2115c07280af08ba117c017801a807b009404180ef00320884126824f046e01d419480db057a00dc01e8009001e0e840f2852108c103be04180190442025e0558539019e0af408680430432096c11a82d50682025c0cf4025804a020a06dc2bd03f9020e04180d5890a02fe27c8029097e138c0098145006e006c1cc851500c2039426980af005e140a041c0830173004c027847f006e0e6428a806101ca02be169829f053a089407e40838026013c266847f02ce13dc25c84db084601d40a28077006e02140418399074214541ab8521005e01841cd80e701d202e41df81c5015d013e1a5804e815f088c12480af03b20a4c0eb4095806e05141cc839b0a2a00be018802f013d013e009804f03f607fc09e404f8026006405e8241075e06ac17482e106020ec41d983b70a2a013c1ef816b07b2054c04281cc804f020402f40138032009c0098507090e00dc1d0839f0a42144c04a82ad05960b0c26a846d05ae140204ac2210651009e05f8027003208840bf834102fe00dc1d080750a42096c0ac82d10a4a0cac19480110012003c11b81fd08c20792013c013004e060404a4027817e00dc1d0837d02fe004c27c80db02c6))) (q (q (ReplayFast.packedGroup 4 0x1600080270066004c1a5800d000a0c54017801900620ab412980070056111416e824104160fe419240058042009c0a6800103020014072800d008600cc009834b000e10d4078806100220b6c01e804f001100ce02280010066001c2224045861200040228031057a0b24020c25b001100ce0238001003e0c240298033001e034c15081c304de0a1201cc0bb0071004e226801309e1007e21f80130995004600681f080130044004400f808213b2004c00f0012007c1c84041809212a201ac035008101561b6804080a714d4020404f857e0102026c13f008100561a5801480970b1c020404980261122023c47108fa004c21a4045801a00ba020c43308d2004c2324039806e04dc09a8038807f06140af4037806e060a01dc037023100e6138803789ae110400984a0803b0074000403580a2014c08880c701e900c6006833c805f0cfc19e82db02aa02b40148127033d009e27584a70026111a001c003004d00b600180c88057000c08040298006037200fc01306e500160578004803308ec002400d85a60012005c291035d000e00680030016007c1c68019085d007e006800300160e34003840a800b112c00284aa802f091c2874015848214da002c019000e1412000c49f087211c425284a7002e01d41988015000200dc1d08521000a) (ReplayFast.packedGroup 3 0x3600182b9008e000400384450066007c01380130482016c21d8409000a0d2c0108303028e005401183f70806100403c80a907720e8c1ef803f0a9e032c006804d00220b7c105803504da084401d81ed006e015400d800e80230ab4025837f001d00361a5803f0071000e00080070066004c013844504820d2c129825f000600ac010801508020f7c132820b05be0b741688010800700341688011062a000412d825f0012000c107802c802300cc0008007088a001401380130696007c156837f001e0b14020400d862a00040198013004e001c222801f000a0d2c017833f055a06741bf802b001e07c415d80430011)) (q (ReplayFast.packedGroup 1 0xc15c800d062a0d040bf819d005200ac00b8065025e10c400882df055a0dfc192800f07ee0b1428a800900d2020408e4011841e015c02880250011) (ReplayFast.packedGroup 0 0x3a00140058001004e00cc009834b003e001c02384450482))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724140 : (runProg 5 (evenMask 217) (s1724140,get4 s1724140 0) p1724140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h43 h58 h84 h91 h94 h107 h120 h122 h123 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u124 (R u120 (R u84 Z2691 84) 120) 124)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u108 := (R (R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u124 (R u92 (R u84 Z1435 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1438 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1440 84) 92) 124)
  have u44 := (R u108 Z2223 108)
  have u106 := (R u124 (R u108 (R u107 Z2252 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2255 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2257 107) 108) 124)
  have good : Claims4 f s1724140 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 (R u7 Z1974 7) 37),Z3878,(R (R u1 Z18 1) u5 5)⟩,⟨Z493,(R Z2562 u58 58),(R Z4028 u90 90),Z493⟩,⟨Z1054,(R u57 Z3111 57),Z4157,Z1054⟩,⟨(R u27 Z1554 27),Z3443,(R u27 Z1554 27),(R u27 Z1554 27)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z2141 u44 44) u58 58),(R Z3922 u106 106),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z678 u30 30),Z2650,(R Z4068 u96 96),(R Z678 u30 30)⟩,⟨(R u7 Z1141 7),(R (R Z3181 u30 30) u58 58),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1604 u91 91) u96 96),Z3569,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩⟩,⟨⟨(R u71 Z321 71),Z2341,(R Z3949 u76 76),(R u71 Z321 71)⟩,⟨(R u1 Z817 1),Z2784,Z4100,(R u1 Z817 1)⟩,⟨(R u120 Z1224 120),(R (R Z3260 u123 123) u128 128),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1712,Z3663,Z1712,Z1712⟩⟩,⟨⟨(R u1 Z398 1),Z2438,Z3979,(R u1 Z398 1)⟩,⟨(R u84 Z903 84),(R u57 Z2919 57),Z4123,(R u84 Z903 84)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3338,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u101 Z1896 101),Z3763,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u101 (R u71 Z2000 71) 101),(R Z3895 u76 76),(R u65 Z23 65)⟩,⟨Z548,(R (R Z2588 u116 116) u122 122),(R Z4050 u96 96),Z548⟩,⟨Z1080,(R u121 Z3132 121),Z1080,Z1080⟩,⟨(R u27 Z1558 27),Z3456,(R u27 Z1558 27),(R u27 Z1558 27)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u37 Z2285 37),Z3935,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z739 71),(R u101 Z2729 101),(R Z4073 u96 96),(R u71 Z739 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z3206 u94 94) u122 122) u128 128),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1628 u28 28) u30 30),Z3589,(R (R Z1628 u28 28) u30 30),(R (R Z1628 u28 28) u30 30)⟩⟩,⟨⟨Z334,Z2346,(R Z3954 u76 76),Z334⟩,⟨Z859,(R u120 Z2793 120),(R Z4104 u100 100),Z859⟩,⟨(R u57 Z1244 57),Z3274,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1732,Z3670,Z1732,Z1732⟩⟩,⟨⟨Z450,(R Z2458 u44 44),(R Z4008 u106 106),Z450⟩,⟨(R u27 Z935 27),(R u57 Z2925 57),Z4131,(R u27 Z935 27)⟩,⟨(R (R u27 Z1363 27) u28 28),Z3384,(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨(R u37 Z1911 37),Z3816,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z2059 u100 100) u112 112),Z3907,(R u65 Z33 65)⟩,⟨Z599,Z2594,(R Z4056 u106 106),Z599⟩,⟨Z1125,(R u121 Z3142 121),Z1125,Z1125⟩,⟨Z1563,Z3501,Z1563,Z1563⟩⟩,⟨⟨Z159,(R u101 Z2310 101),(R Z3939 u76 76),Z159⟩,⟨Z768,Z2760,(R Z4079 u100 100),Z768⟩,⟨(R u71 Z1175 71),Z3211,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3614,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z2377 u106 106) u112 112),(R Z3962 u90 90),(R u71 Z364 71)⟩,⟨Z881,(R u120 Z2834 120),(R Z4109 u100 100),Z881⟩,⟨(R u57 (R u27 Z1251 27) 57),Z3321,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z1822,Z3710,Z1822,Z1822⟩⟩,⟨⟨Z454,(R u57 Z2499 57),(R (R Z4019 u90 90) u96 96),Z454⟩,⟨(R u92 (R u84 Z1001 84) 92),(R u121 Z2941 121),(R Z4138 u106 106),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R Z1469 u30 30),Z3390,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u101 Z1934 101),Z3861,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 (R u107 Z2102 107) 121),Z3914,(R u1 Z44 1)⟩,⟨Z631,Z2620,Z4064,Z631⟩,⟨(R u7 Z1132 7),(R u121 Z3150 121),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1577,Z3563,Z1577,Z1577⟩⟩,⟨⟨Z287,Z2330,(R (R Z3945 u76 76) u96 96),Z287⟩,⟨Z775,(R Z2776 u56 56),(R Z4089 u112 112),Z775⟩,⟨(R (R Z1205 u20 20) u56 56),Z3236,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3619,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u71 Z370 71),(R Z2408 u43 43),Z3969,(R u71 Z370 71)⟩,⟨(R Z887 u20 20),(R (R u120 (R Z2906 u116 116) 120) u128 128),(R Z4115 u106 106),(R Z887 u20 20)⟩,⟨(R (R Z1282 u90 90) u91 91),Z3327,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z1844 u44 44),Z3754,(R Z1844 u44 44),(R Z1844 u44 44)⟩⟩,⟨⟨Z460,(R u121 Z2523 121),(R Z4023 u90 90),Z460⟩,⟨Z1024,(R u57 (R u27 Z3012 27) 57),(R Z4151 u112 112),Z1024⟩,⟨(R Z1496 u94 94),Z3432,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u101 Z1940 101),Z3874,(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 (R u71 Z1988 71) 101),Z3879,(R u65 Z19 65)⟩,⟨(R u27 Z496 27),(R Z2563 u58 58),(R Z4029 u90 90),(R u27 Z496 27)⟩,⟨Z1058,(R u57 Z3112 57),Z4160,Z1058⟩,⟨Z1555,Z3445,Z1555,Z1555⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2143 u44 44) u58 58),(R Z3925 u112 112),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z699 u94 94),(R u37 Z2703 37),(R Z4069 u96 96),(R Z699 u94 94)⟩,⟨(R u7 Z1145 7),(R (R Z3183 u30 30) u58 58),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1614,Z3570,Z1614,Z1614⟩⟩,⟨⟨(R u71 Z331 71),Z2342,(R Z3950 u76 76),(R u71 Z331 71)⟩,⟨(R u1 Z827 1),(R u120 Z2790 120),Z4101,(R u1 Z827 1)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z3262 u123 123) u128 128),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z1726,Z3665,Z1726,Z1726⟩⟩,⟨⟨Z436,Z2451,Z4001,Z436⟩,⟨(R u84 Z906 84),(R u57 Z2921 57),Z4128,(R u84 Z906 84)⟩,⟨(R u27 Z1358 27),Z3339,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u101 Z1898 101),Z3780,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2011,(R Z3896 u76 76),(R u65 Z25 65)⟩,⟨(R (R Z569 u28 28) u44 44),(R (R Z2589 u116 116) u122 122),Z4051,(R (R Z569 u28 28) u44 44)⟩,⟨Z1092,(R u121 Z3136 121),Z1092,Z1092⟩,⟨(R u27 Z1559 27),Z3458,(R u27 Z1559 27),(R u27 Z1559 27)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u37 Z2291 37),Z3936,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z745 71),Z2748,(R Z4074 u96 96),(R u71 Z745 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z3207 u94 94) u122 122) u128 128),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1629 u28 28) u30 30),Z3591,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩⟩,⟨⟨(R u7 Z340 7),Z2348,(R Z3955 u76 76),(R u7 Z340 7)⟩,⟨Z864,(R u120 Z2794 120),(R (R Z4105 u100 100) u106 106),Z864⟩,⟨(R u57 Z1245 57),Z3280,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z1760 u100 100) u106 106),Z3689,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩⟩,⟨⟨Z451,(R Z2460 u44 44),(R Z4010 u112 112),Z451⟩,⟨(R Z940 u20 20),(R u57 Z2926 57),(R (R Z4133 u106 106) u112 112),(R Z940 u20 20)⟩,⟨(R (R u27 Z1364 27) u28 28),Z3385,(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨(R u37 Z1913 37),Z3823,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2064,Z3908,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z621 u5 5),Z2604,(R Z4058 u112 112),(R Z621 u5 5)⟩,⟨(R Z1126 u94 94),(R u121 Z3143 121),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u27 Z1565 27),Z3524,(R u27 Z1565 27),(R u27 Z1565 27)⟩⟩,⟨⟨(R Z164 u20 20),(R u101 Z2311 101),(R Z3941 u76 76),(R Z164 u20 20)⟩,⟨Z770,Z2762,(R Z4080 u100 100),Z770⟩,⟨Z1182,Z3233,Z1182,Z1182⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3615,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u71 Z367 71),Z2382,(R Z3965 u96 96),(R u71 Z367 71)⟩,⟨Z882,(R u120 Z2837 120),(R Z4112 u100 100),Z882⟩,⟨(R u57 Z1253 57),Z3322,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1828,Z3712,Z1828,Z1828⟩⟩,⟨⟨Z455,(R u57 Z2503 57),(R Z4020 u90 90),Z455⟩,⟨(R u92 (R u84 Z1007 84) 92),(R u121 Z2942 121),(R Z4139 u106 106),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R Z1470 u30 30),Z3413,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u101 Z1936 101),Z3866,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 (R u107 Z2106 107) 121),(R Z3916 u100 100),(R u1 Z45 1)⟩,⟨Z635,(R (R Z2641 u116 116) u123 123),(R Z4065 u96 96),Z635⟩,⟨(R u7 Z1135 7),Z3158,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1594,Z3564,Z1594,Z1594⟩⟩,⟨⟨Z290,Z2332,(R Z3946 u76 76),Z290⟩,⟨Z776,(R u120 Z2780 120),(R Z4090 u112 112),Z776⟩,⟨(R u84 Z1209 84),Z3237,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3620,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u1 Z389 1),(R u107 Z2420 107),(R Z3971 u106 106),(R u1 Z389 1)⟩,⟨(R u84 Z891 84),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R Z4118 u112 112),(R u84 Z891 84)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3328,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3756,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨Z461,(R u121 Z2525 121),(R Z4024 u90 90),Z461⟩,⟨Z1028,(R u57 (R u27 Z3014 27) 57),(R Z4152 u112 112),Z1028⟩,⟨(R Z1497 u94 94),Z3433,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z3875,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 (R u71 Z1997 71) 101),Z3880,(R u65 Z21 65)⟩,⟨(R u27 Z499 27),(R Z2565 u58 58),(R Z4032 u90 90),(R u27 Z499 27)⟩,⟨(R Z1075 u69 69),(R u57 Z3118 57),Z4161,(R Z1075 u69 69)⟩,⟨Z1556,Z3446,Z1556,Z1556⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u108 (R u107 Z2201 107) 108),(R Z3926 u112 112),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z702 u94 94),(R u37 Z2710 37),(R (R Z4070 u96 96) u106 106),(R Z702 u94 94)⟩,⟨(R u7 Z1148 7),(R (R Z3184 u30 30) u58 58),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1616,Z3572,Z1616,Z1616⟩⟩,⟨⟨(R u71 Z332 71),Z2343,(R (R Z3951 u76 76) u106 106),(R u71 Z332 71)⟩,⟨Z833,(R u120 Z2791 120),Z4102,Z833⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3267,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1727,Z3666,Z1727,Z1727⟩⟩,⟨⟨Z440,(R Z2456 u44 44),(R Z4002 u96 96),Z440⟩,⟨Z917,(R u57 Z2922 57),Z4129,Z917⟩,⟨(R u27 Z1360 27),Z3351,(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3783,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z2035 u56 56),(R Z3903 u90 90),(R u65 Z26 65)⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z2591 u116 116) u122 122),(R Z4053 u100 100),(R (R Z571 u28 28) u44 44)⟩,⟨Z1121,(R u121 Z3137 121),Z1121,Z1121⟩,⟨(R u27 Z1560 27),Z3477,(R u27 Z1560 27),(R u27 Z1560 27)⟩⟩,⟨⟨Z141,(R u101 Z2304 101),Z3937,Z141⟩,⟨(R u71 Z751 71),Z2753,(R Z4077 u96 96),(R u71 Z751 71)⟩,⟨(R u71 Z1169 71),(R (R Z3209 u94 94) u122 122),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1631 u28 28),Z3612,(R Z1631 u28 28),(R Z1631 u28 28)⟩⟩,⟨⟨(R u7 Z341 7),Z2365,(R Z3958 u76 76),(R u7 Z341 7)⟩,⟨Z869,(R u120 Z2795 120),(R (R Z4107 u100 100) u112 112),Z869⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3317,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z1787 u43 43),Z3707,(R Z1787 u43 43),(R Z1787 u43 43)⟩⟩,⟨⟨Z452,(R Z2461 u44 44),Z4016,Z452⟩,⟨(R Z969 u91 91),(R u57 Z2928 57),(R Z4134 u106 106),(R Z969 u91 91)⟩,⟨(R (R u27 Z1365 27) u28 28),Z3386,(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨(R u101 Z1932 101),Z3830,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z2070 57),(R Z3909 u96 96),(R u1 Z38 1)⟩,⟨Z628,Z2616,Z4059,Z628⟩,⟨(R Z1127 u94 94),(R u121 Z3144 121),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u27 Z1566 27),Z3545,(R u27 Z1566 27),(R u27 Z1566 27)⟩⟩,⟨⟨(R u84 Z179 84),Z2325,(R (R Z3942 u76 76) u90 90),(R u84 Z179 84)⟩,⟨Z771,Z2770,(R Z4085 u106 106),Z771⟩,⟨Z1184,Z3234,Z1184,Z1184⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3616,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u71 Z368 71),Z2385,Z3966,(R u71 Z368 71)⟩,⟨Z883,(R u120 Z2841 120),(R Z4113 u100 100),Z883⟩,⟨(R u121 Z1279 121),Z3324,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1831,Z3713,Z1831,Z1831⟩⟩,⟨⟨Z456,(R u121 Z2516 121),(R Z4021 u90 90),Z456⟩,⟨(R (R u84 Z1019 84) u116 116),(R u121 Z2943 121),(R Z4147 u112 112),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1494 u94 94),Z3424,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u101 Z1937 101),Z3868,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩,⟨⟨⟨Z61,(R (R Z2138 u44 44) u58 58),Z3920,Z61⟩,⟨Z652,(R (R Z2642 u116 116) u123 123),(R Z4066 u96 96),Z652⟩,⟨(R u7 Z1137 7),Z3161,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1595,Z3566,Z1595,Z1595⟩⟩,⟨⟨Z293,Z2335,(R Z3947 u76 76),Z293⟩,⟨Z777,(R u120 Z2781 120),Z4092,Z777⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z3258 u123 123) u128 128),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3651,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R u1 Z392 1),Z2424,(R Z3973 u112 112),(R u1 Z392 1)⟩,⟨(R u84 Z894 84),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4120,(R u84 Z894 84)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3333,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u101 Z1890 101),Z3759,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R u121 Z2529 121),(R (R Z4025 u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1046 u5 5),(R u57 Z3106 57),Z4153,(R Z1046 u5 5)⟩,⟨(R Z1498 u94 94),Z3437,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z3876,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u101 (R u71 Z1999 71) 101),Z3881,(R u65 Z22 65)⟩,⟨(R Z515 u43 43),(R Z2566 u58 58),(R Z4033 u90 90),(R Z515 u43 43)⟩,⟨Z1076,(R u57 Z3123 57),Z4167,Z1076⟩,⟨Z1557,Z3449,Z1557,Z1557⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u107 Z2222 107) u123 123),Z3928,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z716 7),(R u37 Z2716 37),(R (R Z4072 u96 96) u112 112),(R u7 Z716 7)⟩,⟨(R u71 Z1163 71),(R (R Z3205 u122 122) u128 128),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1627 u28 28) u30 30),Z3574,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2345,(R (R Z3953 u76 76) u112 112),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u65 Z849 65),(R u120 Z2792 120),(R Z4103 u100 100),(R u65 Z849 65)⟩,⟨(R u57 Z1242 57),Z3268,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1728,Z3668,Z1728,Z1728⟩⟩,⟨⟨Z443,(R Z2457 u44 44),Z4007,Z443⟩,⟨(R u27 Z932 27),(R u57 Z2924 57),Z4130,(R u27 Z932 27)⟩,⟨(R (R u27 Z1362 27) u28 28),Z3382,(R (R u27 Z1362 27) u28 28),(R (R u27 Z1362 27) u28 28)⟩,⟨Z1905,Z3784,Z1905,Z1905⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z2053 120),(R Z3904 u90 90),(R u65 Z32 65)⟩,⟨(R (R Z572 u28 28) u44 44),(R (R Z2593 u116 116) u122 122),Z4054,(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1123 u94 94),(R u121 Z3138 121),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1562,Z3488,Z1562,Z1562⟩⟩,⟨⟨Z156,(R u101 Z2307 101),Z3938,Z156⟩,⟨Z764,Z2758,(R Z4078 u96 96),Z764⟩,⟨(R u71 Z1172 71),(R (R (R Z3210 u94 94) u122 122) u128 128),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1632 u28 28) u30 30),Z3613,(R (R Z1632 u28 28) u30 30),(R (R Z1632 u28 28) u30 30)⟩⟩,⟨⟨(R u7 Z344 7),Z2375,(R Z3959 u76 76),(R u7 Z344 7)⟩,⟨Z873,Z2806,(R Z4108 u100 100),Z873⟩,⟨(R u57 (R u27 Z1250 27) 57),Z3319,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R Z1814 u100 100),Z3708,(R Z1814 u100 100),(R Z1814 u100 100)⟩⟩,⟨⟨Z453,(R u57 Z2490 57),(R Z4018 u90 90),Z453⟩,⟨(R u92 (R u84 Z998 84) 92),(R u121 Z2939 121),(R Z4135 u106 106),(R u92 (R u84 Z998 84) 92)⟩,⟨(R (R u27 Z1366 27) u28 28),Z3388,(R (R u27 Z1366 27) u28 28),(R (R u27 Z1366 27) u28 28)⟩,⟨(R u101 Z1933 101),Z3854,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z2074 57),(R Z3910 u96 96),(R u1 Z39 1)⟩,⟨Z629,Z2618,Z4063,Z629⟩,⟨(R Z1128 u94 94),(R u121 Z3149 121),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1569,Z3550,Z1569,Z1569⟩⟩,⟨⟨Z264,Z2329,(R Z3944 u76 76),Z264⟩,⟨Z774,Z2773,(R Z4086 u106 106),Z774⟩,⟨Z1196,Z3235,Z1196,Z1196⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3618,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R u71 Z369 71),Z2392,(R Z3968 u100 100),(R u71 Z369 71)⟩,⟨Z884,Z2858,(R Z4114 u106 106),Z884⟩,⟨(R u121 Z1280 121),Z3325,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z1840 u44 44),Z3715,(R Z1840 u44 44),(R Z1840 u44 44)⟩⟩,⟨⟨Z459,(R u121 Z2519 121),(R (R Z4022 u90 90) u100 100),Z459⟩,⟨Z1023,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4148 u112 112),Z1023⟩,⟨(R Z1495 u94 94),Z3427,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u101 Z1939 101),Z3873,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z2140 u44 44) u58 58),(R Z3921 u106 106),(R u65 Z71 65)⟩,⟨(R Z675 u30 30),(R (R Z2645 u116 116) u123 123),(R (R Z4067 u96 96) u100 100),(R Z675 u30 30)⟩,⟨(R u7 Z1139 7),(R (R Z3180 u30 30) u58 58),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1600 u91 91) u96 96),Z3568,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2340,(R (R Z3948 u76 76) u100 100),(R u7 (R Z317 u5 5) 7)⟩,⟨Z778,(R u120 Z2783 120),Z4099,Z778⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z3259 u123 123) u128 128),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3658,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R u1 Z395 1),(R u107 Z2427 107),Z3975,(R u1 Z395 1)⟩,⟨(R u84 Z902 84),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4121,(R u84 Z902 84)⟩,⟨(R (R Z1312 u28 28) u58 58),Z3337,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u101 Z1895 101),Z3762,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R u121 Z2532 121),(R (R Z4027 u90 90) u112 112),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1051,(R u57 Z3110 57),Z4156,Z1051⟩,⟨Z1553,Z3439,Z1553,Z1553⟩,⟨(R u37 (R u7 Z1973 7) 37),Z3877,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1724140 ok1724140)
