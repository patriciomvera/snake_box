import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (lf 286739) (lf 1499191) (lf 16980599003) (lf 15436636262)) (node (lf 14161207443) (lf 7047094341) (lf 3506487) (lf 14161207443)) (node (lf 14966595743) (lf 136354476007576) (lf 11275395112) (lf 14966595743)) (node (lf 128104447402149) (lf 131407277777063) (lf 16644374568) (lf 128104447402149))) (node (node (lf 13221568645) (lf 1126004372998078634) (lf 14093889002892771967038) (lf 2064463)) (node (lf 47830433718291) (lf 1925315) (lf 3244363) (lf 47830433718291)) (node (lf 106113677893777) (lf 139103322218701) (lf 15436144742) (lf 106113677893777)) (node (lf 1053944579064422562) (lf 1630363545496281130) (lf 12483723322) (lf 1053944579064422562))) (node (node (lf 684626317392527492) (lf 106115691372703) (lf 3211535) (lf 17047519358)) (node (lf 10330428900450345582600) (lf 1827023) (lf 3490145) (lf 10330428900450345582600)) (node (lf 99517413499043) (lf 1843297) (lf 126454038577176) (lf 99517413499043)) (node (lf 12819243183) (lf 1067481769849749676) (lf 126456051843126) (lf 12819243183))) (node (node (lf 1695903) (lf 12953452704) (lf 3391773) (lf 1695903)) (node (lf 1286173) (lf 188022797295638) (lf 3506545) (lf 1286173)) (node (lf 56628003282983) (lf 15772475619) (lf 126454307012636) (lf 56628003282983)) (node (lf 797232803100295312) (lf 13577299093589848621104) (lf 1695936) (lf 797232803100295312)))) (node (node (node (lf 1335429) (lf 11437260579666835849238) (lf 17114816699) (lf 2064579)) (node (lf 1946329107) (lf 1477237857751433224) (lf 3473723) (lf 1946329107)) (node (lf 12819095703) (lf 14832853203) (lf 12214919222) (lf 12819095703)) (node (lf 1044928033423917192) (lf 1071983720075411622) (lf 100067101294636) (lf 1044928033423917192))) (node (node (lf 13221798021) (lf 33539064438813) (lf 140204511576254) (lf 15302574166)) (node (lf 118209782145171) (lf 5436448837) (lf 3359063) (lf 118209782145171)) (node (lf 123708011454609) (lf 1826911) (lf 2064519) (lf 123708011454609)) (node (lf 90673421238059478307602444) (lf 16846282987) (lf 1695924) (lf 90673421238059478307602444))) (node (node (lf 112710479126669) (lf 105015911309487) (lf 3326223) (lf 2064632)) (node (lf 119307817394325) (lf 794705) (lf 3408231) (lf 119307817394325)) (node (lf 99517145063557) (lf 12987084341976450695200) (lf 92369446043676) (lf 99517145063557)) (node (lf 16040452263) (lf 8523735143) (lf 12886425658) (lf 16040452263))) (node (node (lf 82209907429036952849055752) (lf 1630403) (lf 3424553) (lf 82209907429036952849055752)) (node (lf 88521223397525) (lf 122610110881991) (lf 3187075) (lf 88521223397525)) (node (lf 8486285992611741450374) (lf 128108474425509) (lf 94569274638376) (lf 8486285992611741450374)) (node (lf 12148170899) (lf 2056403) (lf 15436611686) (lf 12148170899)))) (node (node (node (lf 1335443) (lf 104465887019158) (lf 16980590828) (lf 15033172047)) (node (lf 99516071190675) (lf 12175328519692063703106) (lf 3211591) (lf 99516071190675)) (node (lf 53328528793625) (lf 14698569883) (lf 1597575) (lf 53328528793625)) (node (lf 58827831877675) (lf 7047274537) (lf 13892943916) (lf 58827831877675))) (node (node (lf 1237127) (lf 34638576148511) (lf 3227907) (lf 139652339056726)) (node (lf 7896026202252887867526) (lf 15906611405) (lf 3490135) (lf 7896026202252887867526)) (node (lf 12013838499) (lf 53332690001951) (lf 12080840728) (lf 12013838499)) (node (lf 130303739076749) (lf 7315497005) (lf 15436513382) (lf 130303739076749))) (node (node (lf 647215) (lf 140200551833775) (lf 3375385) (lf 647215)) (node (lf 32437539397651) (lf 14698602707) (lf 3539303) (lf 32437539397651)) (node (lf 125906229502117) (lf 123709890961569) (lf 102265050841116) (lf 125906229502117)) (node (lf 26941055115281) (lf 1076488969238724782) (lf 15302344762) (lf 26941055115281))) (node (node (lf 11879587985) (lf 630853) (lf 3309867) (lf 11879587985)) (node (lf 990879889489084564) (lf 999917878962176150) (lf 3383707) (lf 990879889489084564)) (node (lf 22542605918217) (lf 1044961022799544484) (lf 12886278184) (lf 22542605918217)) (node (lf 12550824099) (lf 1728691) (lf 1597519) (lf 12550824099)))) (node (node (node (lf 1089541) (lf 34638576050203) (lf 2089087) (lf 15435874383)) (node (lf 99516339626117) (lf 1925325) (lf 3457353) (lf 99516339626117)) (node (lf 106113677910173) (lf 6510321693) (lf 15033491552) (lf 106113677910173)) (node (lf 102815948431523) (lf 136904835915945) (lf 16644407340) (lf 102815948431523))) (node (node (lf 2751537157) (lf 106115691405487) (lf 3449251) (lf 16913268832)) (node (lf 10330320810210796666888) (lf 778319) (lf 3375457) (lf 10330320810210796666888)) (node (lf 1351717) (lf 140202833862871) (lf 13087473688) (lf 1351717)) (node (lf 1433647) (lf 139104127590605) (lf 12886392886) (lf 1433647))) (node (node (lf 1695889) (lf 106115624206496) (lf 3490073) (lf 1695889)) (node (lf 120409073885339) (lf 6241689621) (lf 3375473) (lf 120409073885339)) (node (lf 1368103) (lf 1013430876934635680) (lf 13892812828) (lf 1368103)) (node (lf 106114751783081) (lf 8657936465) (lf 139650460008506) (lf 106114751783081))) (node (node (lf 10403094675) (lf 6912925767) (lf 3359031) (lf 10403094675)) (node (lf 4228112407) (lf 136904298930391) (lf 10201653272) (lf 4228112407)) (node (lf 89464347790445215167578120) (lf 1612349146718330918) (lf 13892911144) (lf 89464347790445215167578120)) (node (lf 12148162708) (lf 2040024) (lf 15033983072) (lf 12148162708))))) (node (node (node (node (lf 9518817198302440767492) (lf 1396149973103861798) (lf 16980598971) (lf 2031683)) (node (lf 12013756563) (lf 1477237857751449668) (lf 3522871) (lf 12013756563)) (node (lf 10671579287) (lf 6376087579) (lf 11543830572) (lf 10671579287)) (node (lf 128104984289445) (lf 1071984270166999238) (lf 16912810024) (lf 128104984289445))) (node (node (lf 11074117765) (lf 1126004372998078618) (lf 1720444884026638398) (lf 2064591)) (node (lf 30238650343447) (lf 1925339) (lf 3342667) (lf 30238650343447)) (node (lf 123708011454621) (lf 139103322218653) (lf 2031623) (lf 123708011454621)) (node (lf 1417261) (lf 16040960235) (lf 1573044) (lf 1417261))) (node (node (lf 24740957921293) (lf 140200686117047) (lf 3244303) (lf 16644882534)) (node (lf 88520954929301) (lf 1958095) (lf 3514795) (lf 88520954929301)) (node (lf 125905692565667) (lf 53332689952801) (lf 16644243480) (lf 125905692565667)) (node (lf 16040468655) (lf 1957999) (lf 16644489270) (lf 16040468655))) (node (node (lf 1695919) (lf 565315) (lf 3522845) (lf 1695919)) (node (lf 85835946946058649289785356) (lf 188022327394326) (lf 3539313) (lf 85835946946058649289785356)) (node (lf 56628540153895) (lf 15504007331) (lf 16644276252) (lf 56628540153895)) (node (lf 12282405043) (lf 13577380159482652917808) (lf 14362869846) (lf 12282405043)))) (node (node (node (lf 1597573) (lf 105015642841255) (lf 16846250171) (lf 17047249022)) (node (lf 1946361877) (lf 647245) (lf 3522875) (lf 1946361877)) (node (lf 14966841503) (lf 16846135515) (lf 12483354682) (lf 14966841503)) (node (lf 1044931881915941000) (lf 1908841) (lf 102266124582956) (lf 1044931881915941000))) (node (node (lf 188423) (lf 173726931189788) (lf 140203706269886) (lf 126458199326806)) (node (lf 118209782210711) (lf 15906513101) (lf 3408215) (lf 118209782210711)) (node (lf 8264866511433774596240) (lf 53332690034775) (lf 17046757502) (lf 8264866511433774596240)) (node (lf 97318390292645) (lf 9224444023324234498218) (lf 14362771542) (lf 97318390292645))) (node (node (lf 112711552966797) (lf 105015911309471) (lf 3457297) (lf 17047683198)) (node (lf 720660063086346376) (lf 6510223377) (lf 3424615) (lf 720660063086346376)) (node (lf 125906229469349) (lf 12987084341976316379168) (lf 94568469331996) (lf 125906229469349)) (node (lf 16040583343) (lf 8523735087) (lf 13087752250) (lf 16040583343))) (node (node (lf 11879456909) (lf 1728707) (lf 3457321) (lf 11879456909)) (node (lf 121506572230805) (lf 122610110881943) (lf 3219847) (lf 121506572230805)) (node (lf 8486322021408760414342) (lf 130307766132901) (lf 12080971816) (lf 8486322021408760414342)) (node (lf 12550856883) (lf 2056371) (lf 2031808) (lf 12550856883)))) (node (node (node (lf 1597587) (lf 100617260679318) (lf 16980590812) (lf 15034081376)) (node (lf 99516339626131) (lf 1695949) (lf 3342663) (lf 99516339626131)) (node (lf 18143888220177) (lf 1810525) (lf 1105999) (lf 18143888220177)) (node (lf 58827831861283) (lf 860201) (lf 117659287601196) (lf 58827831861283))) (node (node (lf 1368199) (lf 69823216705591) (lf 3252619) (lf 15302656096)) (node (lf 7896026205551422750854) (lf 15906480269) (lf 3539287) (lf 7896026205551422750854)) (node (lf 15235063971) (lf 69825498701855) (lf 100065759117336) (lf 15235063971)) (node (lf 1062946280693907596) (lf 139104127639781) (lf 2031796) (lf 1062946280693907596))) (node (node (lf 9961593105864873607174) (lf 140200551833759) (lf 3408153) (lf 9961593105864873607174)) (node (lf 50031738724379) (lf 14430134419) (lf 3391851) (lf 50031738724379)) (node (lf 125905692565637) (lf 1013431976714764448) (lf 12886179868) (lf 125905692565637)) (node (lf 3288703017) (lf 1144045712696787118) (lf 126456320278586) (lf 3288703017))) (node (node (lf 14027202705) (lf 565253) (lf 3375405) (lf 14027202705)) (node (lf 990879889489084556) (lf 972895731106496662) (lf 3408255) (lf 990879889489084556)) (node (lf 26940786663433) (lf 1062975421309026468) (lf 11274838056) (lf 26940786663433)) (node (lf 12550824083) (lf 137454121795762) (lf 1695939) (lf 12550824083)))) (node (node (node (lf 78582687194285503361908741) (lf 1414164371881812010) (lf 1720445434923434078) (lf 15436734566)) (node (lf 702645114753925252) (lf 1794255) (lf 3490121) (lf 702645114753925252)) (node (lf 106113677910169) (lf 53332555702301) (lf 1867783) (lf 106113677910169)) (node (lf 129205167055019) (lf 136904835899561) (lf 16912842796) (lf 129205167055019))) (node (node (lf 22541666230281) (lf 106115691405471) (lf 3482023) (lf 15436906598)) (node (lf 10330428900450345598996) (lf 909391) (lf 3408225) (lf 10330428900450345598996)) (node (lf 24741763391523) (lf 140202699612375) (lf 10201194520) (lf 24741763391523)) (node (lf 91277957943850287122169894) (lf 139104127590573) (lf 13087719478) (lf 91277957943850287122169894))) (node (node (lf 1302663) (lf 12953567408) (lf 3522841) (lf 1302663)) (node (lf 120409073868947) (lf 186923151294484) (lf 3441009) (lf 120409073868947)) (node (lf 30239321546787) (lf 15504023779) (lf 117658213859356) (lf 30239321546787)) (node (lf 106114751766697) (lf 8657707057) (lf 1572931) (lf 106114751766697))) (node (node (lf 12013707411) (lf 98531217821735768159698950) (lf 3408183) (lf 12013707411)) (node (lf 10805829787) (lf 136903762043033) (lf 10469212167) (lf 10805829787)) (node (lf 89464347826474012186542088) (lf 1612345848116068390) (lf 117659019165736) (lf 89464347826474012186542088)) (node (lf 99517749035156) (lf 16712007896) (lf 1867843) (lf 99517749035156))))) (node (node (node (node (lf 1106053) (lf 1396149973103861782) (lf 17114816747) (lf 2031811)) (node (lf 1220629) (lf 1477237857080344584) (lf 3359035) (lf 1220629)) (node (lf 12819095707) (lf 1558297154291458074) (lf 1474567) (lf 12819095707)) (node (lf 792726454291169416) (lf 1044962122311188646) (lf 139649252048936) (lf 792726454291169416))) (node (node (lf 11074183301) (lf 1126004372998013082) (lf 140204511707358) (lf 17046683727)) (node (lf 47830836387863) (lf 1053962173398220994) (lf 3375445) (lf 47830836387863)) (node (lf 106113677861009) (lf 139103053652125) (lf 2031751) (lf 106113677861009)) (node (lf 59926403915789) (lf 15906726115) (lf 1474627) (lf 59926403915789))) (node (node (lf 24740957888517) (lf 140200686117039) (lf 3260687) (lf 16913317990)) (node (lf 119307280507029) (lf 1712209) (lf 3539297) (lf 119307280507029)) (node (lf 125906229436579) (lf 12987084341976450695248) (lf 16912678936) (lf 125906229436579)) (node (lf 12819226795) (lf 7449960551) (lf 16912924726) (lf 12819226795))) (node (node (lf 927837191354318982) (lf 581699) (lf 3375401) (lf 927837191354318982)) (node (lf 85837127663781805736280084) (lf 122610110882003) (lf 3252619) (lf 85837127663781805736280084)) (node (lf 127005875364007) (lf 15772442787) (lf 16912711708) (lf 127005875364007)) (node (lf 12550840499) (lf 13577380158383141290032) (lf 15033958496) (lf 12550840499)))) (node (node (node (lf 1204359) (lf 105015642841239) (lf 16846119099) (lf 14362001487)) (node (lf 1677893637) (lf 745551) (lf 3178813) (lf 1677893637)) (node (lf 1318945) (lf 14832853147) (lf 1572871) (lf 1318945)) (node (lf 32438747504683) (lf 860263) (lf 12886310956) (lf 32438747504683))) (node (node (lf 581639) (lf 1564735) (lf 8658083937) (lf 16644751446)) (node (lf 6715326495144419672198) (lf 14832738501) (lf 3424599) (lf 6715326495144419672198)) (node (lf 11208532131) (lf 69825498701915) (lf 85772107743256) (lf 11208532131)) (node (lf 130303739125925) (lf 1941613) (lf 15033860192) (lf 130303739125925))) (node (node (lf 647185) (lf 140200551866543) (lf 3358995) (lf 17047715966)) (node (lf 972865490711134344) (lf 663569) (lf 3457383) (lf 972865490711134344)) (node (lf 125905424130181) (lf 123710025212121) (lf 12080873500) (lf 125905424130181)) (node (lf 1450033) (lf 140203773485287) (lf 13893058618) (lf 1450033))) (node (node (lf 10805715081) (lf 1859779) (lf 3506473) (lf 10805715081)) (node (lf 121506840682645) (lf 119311441649815) (lf 3416479) (lf 121506840682645)) (node (lf 8486322024707295297670) (lf 1062977070778040516) (lf 100066832859176) (lf 8486322024707295297670)) (node (lf 12282388643) (lf 1859795) (lf 2064576) (lf 12282388643)))) (node (node (node (lf 1597603) (lf 104465886920854) (lf 139105000063196) (lf 1867855)) (node (lf 99516339658901) (lf 1679555) (lf 3375433) (lf 99516339658901)) (node (lf 53328528777241) (lf 6510321755) (lf 1695879) (lf 53328528777241)) (node (lf 10994736874783114616866) (lf 136904835916005) (lf 15302230060) (lf 10994736874783114616866))) (node (node (lf 1630343) (lf 69823216705583) (lf 3350935) (lf 126458870415456)) (node (lf 1253401) (lf 663631) (lf 3359067) (lf 1253401)) (node (lf 15235080355) (lf 69825364451415) (lf 102264782405656) (lf 15235080355)) (node (lf 1062944631225090188) (lf 130307900350637) (lf 2064564) (lf 1062944631225090188))) (node (node (lf 1187975) (lf 9371810785588483047582) (lf 3424537) (lf 1187975)) (node (lf 10404368998033204142098) (lf 14698569875) (lf 3441003) (lf 10404368998033204142098)) (node (lf 125906229436549) (lf 1013431976714698912) (lf 10469531676) (lf 125906229436549)) (node (lf 3288702993) (lf 1144045712428351662) (lf 16644522042) (lf 3288702993))) (node (node (lf 1234000593027235859) (lf 112163408068740) (lf 3391789) (lf 1234000593027235859)) (node (lf 990879889489035404) (lf 999917878962077846) (lf 3441023) (lf 990879889489035404)) (node (lf 31338833174537) (lf 1892455) (lf 13087604776) (lf 31338833174537)) (node (lf 99517816152213) (lf 16712007896) (lf 14362894422) (lf 99517816152213)))) (node (node (node (lf 10000343173) (lf 1414164371881811994) (lf 1720445434923434046) (lf 2031695)) (node (lf 1237015) (lf 1925327) (lf 3539273) (lf 1237015)) (node (lf 123708011454623) (lf 139103322218715) (lf 1867911) (lf 123708011454623)) (node (lf 129205167022243) (lf 128108541542568) (lf 139649520484396) (lf 129205167022243))) (node (node (lf 2751602697) (lf 140200686117051) (lf 3547567) (lf 2031844)) (node (lf 10330428896601853558792) (lf 1712335) (lf 3440993) (lf 10330428896601853558792)) (node (lf 24741763391493) (lf 8265145767599913156766) (lf 13892780056) (lf 24741763391493)) (node (lf 11879702699) (lf 130307497500845) (lf 13893025846) (lf 11879702699))) (node (node (lf 1433735) (lf 12953567392) (lf 3277083) (lf 1433735)) (node (lf 981871590655615122) (lf 1761367) (lf 3457393) (lf 981871590655615122)) (node (lf 56627600613411) (lf 15772459235) (lf 123155772080156) (lf 56627600613411)) (node (lf 106114751766673) (lf 13577380159482921549904) (lf 1597632) (lf 106114751766673))) (node (node (lf 14161191059) (lf 963883583311200390) (lf 3424567) (lf 14161191059)) (node (lf 10805829783) (lf 136904298930329) (lf 10470088732) (lf 10805829783)) (node (lf 89464347826477860678582280) (lf 13208364209916567142438) (lf 15302197288) (lf 89464347826477860678582280)) (node (lf 99517749035156) (lf 17114833147) (lf 1867971) (lf 99517749035156))))) (node (node (node (node (lf 1204357) (lf 1396146674501730326) (lf 17114816731) (lf 2064451)) (node (lf 1677893651) (lf 1477237857751449608) (lf 3391803) (lf 1677893651)) (node (lf 14966579355) (lf 14967087323) (lf 1474695) (lf 14966579355)) (node (lf 1044931881915957412) (lf 1071984270166769830) (lf 12081004588) (lf 1044931881915957412))) (node (node (lf 13221666949) (lf 1126002723126591642) (lf 140204511707326) (lf 17047347326)) (node (lf 47832447000599) (lf 1679437) (lf 3391829) (lf 47832447000599)) (node (lf 123708011454617) (lf 1008927827197264028) (lf 2064391) (lf 123708011454617)) (node (lf 90673421238059478307651620) (lf 15906726059) (lf 1597620) (lf 90673421238059478307651620))) (node (node (lf 95118293082253) (lf 140200686117023) (lf 3293455) (lf 139653412798566)) (node (lf 88520954912905) (lf 6510223437) (lf 3359079) (lf 88520954912905)) (node (lf 99517413531813) (lf 12986944728738600452128) (lf 139648178307096) (lf 99517413531813)) (node (lf 12819226791) (lf 8523735147) (lf 139650191573046) (lf 12819226791))) (node (node (lf 1187857) (lf 1614019) (lf 3408169) (lf 1187857)) (node (lf 85837127663781805736230924) (lf 119311441748119) (lf 3449251) (lf 85837127663781805736230924)) (node (lf 6715398561535624495238) (lf 130307766132963) (lf 139648446742556) (lf 6715398561535624495238)) (node (lf 12148170915) (lf 2056419) (lf 1867968) (lf 12148170915)))) (node (node (node (lf 1335431) (lf 104465887019174) (lf 139105000063196) (lf 14362992726)) (node (lf 1946329093) (lf 876623) (lf 3547567) (lf 1946329093)) (node (lf 53328528793629) (lf 14967070875) (lf 1572999) (lf 53328528793629)) (node (lf 32438613270563) (lf 7047274537) (lf 13087637548) (lf 32438613270563))) (node (node (lf 1122439) (lf 34638576148527) (lf 3195139) (lf 16913186902)) (node (lf 7895918115861830975622) (lf 15906480325) (lf 3473751) (lf 7895918115861830975622)) (node (lf 11476967587) (lf 69825498701911) (lf 94568200896536) (lf 11476967587)) (node (lf 130304007577765) (lf 7315742765) (lf 1867956) (lf 130304007577765))) (node (node (lf 647199) (lf 140200551866527) (lf 3391763) (lf 647199)) (node (lf 32437673631771) (lf 6510223377) (lf 3506535) (lf 32437673631771)) (node (lf 99517413499013) (lf 123710025179297) (lf 100066027552796) (lf 99517413499013)) (node (lf 26941189365801) (lf 140203773452463) (lf 123157785346106) (lf 26941189365801))) (node (node (lf 11879456905) (lf 1613893) (lf 3522857) (lf 11879456905)) (node (lf 720662262378037388) (lf 999917878962176198) (lf 3359103) (lf 720662262378037388)) (node (lf 1384489) (lf 1062977070778040484) (lf 102265856147496) (lf 1384489)) (node (lf 12282388627) (lf 1859763) (lf 17047224446) (lf 12282388627)))) (node (node (node (lf 873787397950718084) (lf 31339772715033) (lf 16980476124) (lf 1867983)) (node (lf 99516071190661) (lf 1794253) (lf 3424585) (lf 99516071190661)) (node (lf 53328528744465) (lf 6510321741) (lf 14362402902) (lf 53328528744465)) (node (lf 102816082665643) (lf 128108608659625) (lf 126455380754476) (lf 102816082665643))) (node (node (lf 22541666164741) (lf 106115691405495) (lf 3391749) (lf 16644833376)) (node (lf 18143619768329) (lf 647239) (lf 3318163) (lf 18143619768329)) (node (lf 8338730055520019054755) (lf 69825364418591) (lf 12886147096) (lf 8338730055520019054755)) (node (lf 1062946280693858444) (lf 139104127639725) (lf 17047126142) (lf 1062946280693858444))) (node (node (lf 1302673) (lf 9371806279240076607646) (lf 3473689) (lf 1302673)) (node (lf 102815008792731) (lf 981902380672499858) (lf 3285391) (lf 102815008792731)) (node (lf 8412490009117514285188) (lf 1013431976446263456) (lf 13087506460) (lf 8412490009117514285188)) (node (lf 106114751783085) (lf 8657952817) (lf 16912957498) (lf 106114751783085))) (node (node (lf 10134659219) (lf 1630279) (lf 3522863) (lf 10134659219)) (node (lf 4228128799) (lf 999917328870719638) (lf 3473791) (lf 4228128799)) (node (lf 89464347826477860678582308) (lf 1612349146718330950) (lf 11274936360) (lf 89464347826477860678582308)) (node (lf 12148162724) (lf 2040040) (lf 15033172035) (lf 12148162724)))) (node (node (node (lf 11074084997) (lf 855786745484361882) (lf 1720445434923302974) (lf 2031823)) (node (lf 30238247673875) (lf 1794243) (lf 3195211) (lf 30238247673875)) (node (lf 106113677893785) (lf 139103053766813) (lf 15435874311) (lf 106113677893785)) (node (lf 1053937981860438178) (lf 7449960491) (lf 12215287862) (lf 1053937981860438178))) (node (node (lf 2751668233) (lf 106115691372719) (lf 3162383) (lf 2064612)) (node (lf 10330428900450345598984) (lf 1695943) (lf 3473761) (lf 10330428900450345598984)) (node (lf 99517145063587) (lf 9371954918371161129118) (lf 15302066200) (lf 99517145063587)) (node (lf 11879702695) (lf 139104127393965) (lf 15302311990) (lf 11879702695))) (node (node (lf 1433759) (lf 106115624206496) (lf 3375389) (lf 1433759)) (node (lf 981886983952621714) (lf 188022797295686) (lf 3482023) (lf 981886983952621714)) (node (lf 30239724216359) (lf 15369789603) (lf 15302098972) (lf 30239724216359)) (node (lf 106114751733905) (lf 13577380159482921549872) (lf 1572943) (lf 106114751733905))) (node (node (lf 10403111059) (lf 1035941177349128326) (lf 3473719) (lf 10403111059)) (node (lf 12819112095) (lf 123159866687640) (lf 11274616839) (lf 12819112095)) (node (lf 89464347826477860678565896) (lf 131407277777095) (lf 126455112319016) (lf 89464347826477860678565896)) (node (lf 12148048020) (lf 16980599019) (lf 15435874371) (lf 12148048020))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb6c1a48043008a098c15c821707ee104c12e838b09ca08b409d85bb0a2a1a32140c1150632022c10b850d0bb6177c01f86a508a2114c22b845b0caa1184253843b097a039c16d834b00860a0409d80e58d3a0392300c5390bc917f629c85e28bf3005400984e88beb063421945f3840614542f8c15b0d1917761d684168b7702f423c82488b4f09cc16d458f87ca11a623484da8aeb1a340af81cf02f904ee0ad813b02f5112615b84490059155e1ca835b055f0dc41b782af04e914e6209825d04c20ff428cc1c104ae015e02b81e08a2b057c10140b3820601fc05945138332035400a429f83e607c414f4503881a140c11140d783ae0774343806501ae087a287c30d081a143c288c1f1044d143e206829f0a0607cc113450381b60a7a27ec01309bd13c60068652802f146400b44ed8a5213b2275c4f909d513a629284e889cf142427344df8a1e137a26ec50709b9135628b84d489a7148426944cd89fa1332261c51d098512de29584b6896b140425a44b18a0612c224dc02704e90a9628a82a4891f144c2474269857e09a213fc2bf04fd099628a849a805b0adc132802c854b14441524015802a0a92005c00b0549004e00982a4802f17e400b44ed8c12005a275c539002d13a6302801689cf16ec00b44df8bba005a26ec5a7002d13562fa801689a7180400b44cd8aae005a261c5fd002d12de3058016896b15d400b44b18b1e005a24dc5f3002d123e2f88016853f0a7c00b426b84d6005a14ac295002d099e133801684db09b400b4053896e014a127c4eb049d000e2758002887f13a421f41bb891e06ea237c48f08dd125e2738496888f13b4223444389da110a00dc4ed0035121e27684868933130c25844778986126a034c4df00d1113e26f84dc889b137c266444b89be1262182c4f1060901d62788074874313541d0444789a60e82182c4b5060906ee23b81ba80eb113403a4443889e01d2034c44b00d1014e2238052887f10fc02944378886014a00dc4370035039611480e48ca7004c329468d80561ae2010c00b0041065e0f581968d1707ac108427b83ce1a32016c02d04f5092e161824a87ab079c345427584ce09d2020c02f008102be01880ae816700c405940ad806202b20b4c03302d10f4616183d082cf00cc0b3416d806605b219fc2c1067d0b5e13582d687a70b0c1e9433d85860f5213ec2c1067909a6134827c82d700cc0b5427f84d209fa058c0310161031e01780c68d2b03ac34a442f814e0b82112c22500a5000e21780028da3058c0bd448b891e122a242c4f109090656054821081ab102c110400181aa00040ca46cf87d610a2185c30b060e10a2361c5cd0d851b361d1842489af0cdc19a866c86af0f3421342bd85820af41ab444587920df2112c4d70889087e11283eb043d1b2e120823f00c91b261f484248d8f077c34246c586b60e0a361c50b00c90bc604e832905e11b0604f80bc8d7f0e3413c82830d7b0b7c2548494895b029c08a82e1069210e621c84ac85e70bcc17a82d1067d128e0ed825a818f01b400e80c700810a4625182908d7707940fe42cb85960a1a35cc0a3013e10ca35bc2f907f11ad6053820488d707740eb806488ab115427384bd0d5d116e2738454887b10f422d44418882014a083c10701bd10ee21d846a8ca70fac00880770ca6084c0e382108d6708b412e46a987d607da234c4e708d11a060a581f689cb0ff4272864a8cc3022c35244e587fa1904354860b0c4e14ac20083eb07d20fdc1cd839504fe0fe42f784e503ee07e434082ff0cc2054403b82f7067e1ac602b805f0216078412d468187d61a02357c2c906951ab605482128d5711ac26f84568d530ff42db469b80fe1a6a353c2fb07f11a9608a86a3807e0302350c2fd07f1012602480f28d3f0efc20b469d82be08bc101469b8206037a22cc4c308b100860a6818906de0dc4157802104e919661c982c9050d1396272865908020c7420944e5882e10441ff84e48d33058c10144a989e212a234bc1eb046e088a34ac079061a0372125c07103860192124c2330409065e0cb806501ae092c1114197832e092224fc3c907b9093e24f829084930924110424d849a093c03246938332089a343c2390d0d1a46197841e8d1f091412380648d1b05040fe468b828207da230c4ed08c1033609382fd01991a2612184268d0f08ec0324463887a118a342c1d900c91a0e09f81f6887310e425e468183ee07e4048866088eb13b423a467f83d202440fc467d8776104233dc1e503ed172e2e5850b002d19e60a581fe8cb30ecc32c4677872a0fd233ac3730ce70ab420b467183d207e2337c65508c911e623c84f108a119b60298291088213ac24f466b87fa1042334c39507ed130626184c08ccf13bc26c44cb89ce132a241c43d090513be27884ee8ccb078c108466388060fca330c14502aa005a32fc4f508fb139c23e465d89ea196e27384ac8cb30ee4152465782c60de2249c24308511126249843580a610d422441b7823a04a403241a1836e06cc09781a0898f13c4263465589e211e2329c01702d201dc1094651800e00440ab40e581ce039402280d1019e10ce0018053085e13ac2204431800610cc218464f85a20bda253c4ed094d139618e832105491286001829108621394250431b828e07da150c2a1002d0b1e163831b0695) (ReplayFast.packedGroup 6 0x12960f481e709d1128611986910cbe1ad2246c6cb04b90b5611986990cbe014a069c2d503d20fca039c0d300e511f62b0809309a511ee12e826103ba1a3a238c15103ed1176121821088a715740498099002d0f2e0f484e684bf18542fd851b0cd90816101825f0409030631180150016004c276403b8076044c060432d87fe100405143038606163218ac0930132172a182c1e303f109b6135826d07e501ce18a832d06090006000858300e61602024c579009101ce0398571079615aa08bc14f03fd01ce08b856a8093002c00a80130969000600080490c9217142da85ed0a8a10fc039864d0837090c12e407387f20fdc1c5863f0cd2106c3228565079200fc034863905f218bc13c807280d3045418c82c900d1106e0f1822503f205540a2809309d906be1168664809300040d780490b65069e1e4841a8093104c1ff861f080208bc2e181e3082e069c1dc85eb03f207dc01281570092004404d404983c6149430f8281025a083c10986cb0d360122224c66707bd10fe0e68260883b098412e824108d5027e2f0809e879f0e2430d408f8016023a0d7c001035e105c2098401076216ba0d7c3cf022f06bc20e407380e6045c1f1407384f2136426d84a9092e0b7c0398286886b0f2413c84d106ed10761fb81e3082e104c11281f907fe10041b580250782055c1598011025a026c109869b01e50f3e2cf85b9079706bc29c43b187720ecc051c5a901450e7e0f1817f02fa04e40ac81fb0426021404e80bc86b30e8c1e84353841e084c084834980ee02ba199c5bd002a002c00984e6862f12a422843118426071c096816880d301a41f142d989821382163c1e3028a055426f80a9058d0b3e0e9858c858f084410981c702d10b161ad839506dd098e0b4822b8022002404d422583c607da0afc383070a07241e94117858a0d54194841b01e3197416f40e583860f42041c4d909de1acc029407386520b141aa406989c213041a5405387921072000c0690a8a19242f685b500a6000432683f90a52188c100826104ba1a3c12381dd00d6166c03980f501e6026404984ed01be079c203831103ee04cc1f94053810a022c2b2808301ea008c0ff40018bae014c000863880a70fe410b82f90c5e029c28a40018bae10642f68201000200de0d182610a320972000c233042e1884303852700021a6432286690c7d000610b823302be120432a847d08b200dc27a8117083e0ccc21f8053044a1234238845d04560002034c20100d203c407242318016098a034c06904610a4620084128463187c209841707fe100411783b90c7908be00585f8834f187c0d342198c3e16640d3c5fd0979045e01d81170181056e01f815a806f0c6408a821702be114425284b9006e0b1c1a4834b08fa0cb427a841d078e0ccc167866c80d301a41e74075846208bc21b81a9034e011410c818f08621a3403a41a583a2010c0d4415b872605fa01bc341042e045401b4111801617da05bc1d302fd01a6034823308b501a61cf8069040214e2051c0150026002c26e4069873e116c03485e50b1a085c0e980a30d6a178c17c839306b20d4c2ee82c506520f94333841e814716340e9847f08fa113c27a841f06520d5416285f3082d01a622d858d0146177c2ed850d042e074c0af80688147104c05b84e4813f0054009800b09bd01a608886b50d320924101809f02b600fc1c982c901460a4421d844f00d205fc0d283e485230b2425f845709ee0d2c351841d062a0c5c04683c70941044623f84810896116416c40b7842e057c0e985df0bb614340888117086a0a4435a86990492114c22480b7027a0e4c32c817f068711bc24e429183a6177c2ed847f08fa113c27a841f083a0cb41a183c705220ec41c983e4873f06bc2d48417082617f41db83bf0802005400984dc835f105c20983eb060609840d781f68607104c2008417077e0edc2f085fd002a13f2051c03f042e09240518453089202341e5400188f611f424384f5043a086c20f841d06060e7c00043cb8182181432c415f82be0f2c101865f08390f3e10085370a7214f41e742818132024c27440f18b9a0a02041c0f103f2020c0f384ec8c0b112c22b42818bfa0a021e7c5fd079d18060f4809303f117f6209841707fe10041df800a85b3130416c45f78026005425842d9807e0e4c16486a305120b641a545f387260eb41f245f18caa1a6222ac1150632115433044bd8826105c1ff8401077e17e2230c6990cde05da229c233042e17cc12443cf8826105c1ff8401077e005400984ea8503104c20b83ff08020efc131c0150026172a047c0150026133201bc08b018202ec01b803b011e0c641a582db056a098c2f9408f8bee18442f94039807e196200dc08f008a09cc01c813d0035097e0af85f080e70394039822904be1592039c28101ca01cc2b2428181ca01cc12fc5390aa503962e485390bad01ce04582170502149c30386210bda00fc1fb838b01ca18e417c862f014e16ec05e864d08a2195425486b5040e10bc1168163065210ac12f864506aa0f3c03981e081cb00fc045821706320454352845108a6115c32a84610876039c09d804301c90a0604584bd0501145601f85ba897b085c01f80a70b76116e2728412850317f417c8601050200fc08a83190116085c060845108a6115c22d865508c2129c21d84bd01ce)) (q (ReplayFast.packedGroup 6 0x9341b28511081604140cb8255026e072c0d883aa84d3178c2f282690bdd1b261df83b700290ef61de80148d730bec037469d87fa0b2e20882b1082500f601e82ca8d2708cc101451583ca07e214fc0d9081a0a7c34943cb81c218041e581f90a2a0c5c2df43cb81c218041e5822102aa16fa1e5c1ff03ee079c28a4239833a1442110c1e70795066e205823903360882288c40b0a211646076826081ab0e9c06a451388020c7c209448d87da0db221ac38d08690b1e0a582c68657101c19540db801a036a03ac22900e9081610b820486570a8c24640a185720caa015c02b0141135e15c84d68a1705bc00044f183e2144a129c2530a15001e00384f081b7103406d41118b220442117c61f045d030620580c084ff00d413f4697876e1042141c2c9071a0a0a281c58505df085c0b182ee885f0b7c2d541f38472089c097819e838b0cbc21740db81b607cc00880070546140c0e282268a9b09e41c1c4a905c50d2e0f784e886630cc42d941a180960682162c3ff07661042134c2df0bd101fe11b840300fd06261c583f682bf0d6c1c1815f05320e8c162406f806a09a2020c06f00820622198c5af066217342b5433187ee168c2da833103d716c433485ae80ff07ac34b807f04210cc60b78375073a0f241c982c9085a1a74200832d07621b242a68115063201a41a586b9097208b419846c9864a105a34ec3c9072610b434e84d909de014c11686b900d215342098411063e0ec235cc1cd04b51a761c982c90d3a0f7232ec59f042e15aa16fc38d07920b7a00ec009003a162c013818b06e206fc1ad816c81530b4c05482f68743157c04c865c83230f140c883a08d6b17342f346b386820bfa305c3fd085210940e5860a8cbf0a6432f42d785ae0fca0ecc1d904b5182e30583d08d5b00c401982148d4b109c212810b04f91a761d684108d370034002800f09bd03ee0188033042502be07d825c80ff01fc057468383ce1a0a342c2330d21197e15183268cbb130c049855e8cb305240ff46098466014a0e2c1c5033d12b616182c10849061e18c84ac815f040c057406f830e01bc0c4455983de1ab2047c559011d0b7e13c832f05bd181630f83b3077208ba060c403081a030209bc1c5038e04da2fcc3bb0cd517ce15f82c105861b2417b45d98d321ad42a045d785920d122eac3ad0626105a2e7c24304ba096c285824a891b0c1c185848d0849172e13c837a8907127c0ed847b028e07dc0ff825b03ce031c122816d03090ce6116825a85df029c13c82e30966120c103410986720bbc17a83e905a602b4084842882cf071c0b34449814e09e4171438580a60f24224433189de014a157c39506b60e142f98009025a0aba195c331065619b22e4c3290bf1142e07e81010a15162e00e8025031115be164838d08f115761c68279050d142e3678210858b0b14285836c8aa30bb41c24519812a07e2285c02904e9127e1cc83f687c70b241c983e2891b09141e842df86ee133c24c82de88f310b424f41df83be123436581190d0a096a0efc12103be0982222c42d08a90c561038479017908c613c82de80f7175c2e8823100f616842e885d7088a197418a85510baa172c29a86590ade173c335860507ee19a42ec858b0716174c21681d3079201a203dc5d10bae15742d085d70802197c2e884450cba0c542ea85cb0cb2142c2e4841304620fdc1fc8669060e0c2428c827f07e60bfc03d86088cbf17442ea865f06ce0fda32fc3e70822175a2e5c5a10cba111404b80910b9519762d085d1062f079c0a281f681770b8418b80ba8cb317541fb839b0ba1194e1fe83f2888b168422285d08c231264267444583f207a40f3844503fd17361cd83f684631734308840107fe15741188321082d18462098411063a1572305c3a3082105fe0bf86ab017d12fe22584be8bf317e4212455d8b9a0ecc1dc823088af0d6c1c2444582aa172a217c6b50aba10ba131c26308ad10fe0a3867a873f009404d438183c6083a131c16f0702038405a863f072a19141cf84990bda16d435b862f04f20b8c04e80a70b8a078c3298665042608fc131439f8bda16d4267863f072a19141c0838b0d6e18bc13c839f08a212a4171809d014e10fc2e2439f8c5e11b4267808b07160e7c31f83950c8a18bc13c838b042e17140f1837b06ee05641e4860b041d10fe0f186650426090c0ac84450c990e7e01f86a3017a043421f80a7073e17121ebc37507390e0631c83810b8a0f5c22bc6110b050f5e045838b042e18fc1ca864502c6115401f86a508a2115c263843b02fa0f5c32b43818c7218441c0858286230c44332465383c613f43328213025a08fc0b44611873618fa1c0c319022a022c2da85ed03c600fc164838109721314277843d0172027431f8211072a08b412186450c9a10b402943a9898a10f43514381868e0d2c194842d0bda1934121842908560fac1d4820f070207241e8460b84861932304c2f70c0f1774219c0fd015902960f182128143029405084328c0b11c40a881ff07de07a40f38373004e172a2fcc3c306ed17de10b84a08be70e141c181c902cd177617b80ad021209722aec499090114e60fc81ff03d2079c0a881550961149e31a86b70c5514660f18395044a0c140aa8369013613c41f9447d8ac2026423e45158a9e026427344fd83c607ea25ec2170b71) (q (ReplayFast.packedGroup 6 0x86c06780d10be902c603b80b08187030c03b843282ef078c1884175876e175a0b9c2e900dd023604685a682e30e4422341678d6a12f42b8410f85e6059c1ab40038d4209a42f385ed021e1a842f283190005043e2a980950cfe0c5c1e781fe814b0f141bb4089838e0612001c6690b9a000a031c1e306920d4a001c60b0ae20b242f4838d06520d041fc83f705f60e742f185f7046209e435f807b096612ac25784a904e611bc225844d0972157401e834700c605d40b9800280c70ff41be83c3084e042c13e83070825000e13c850d0bbe176c10285b900c6154c087817102ee05640ae8161014a110404e800301120344221417182e20dea102c1630b95069614b82a3078101d60ad822908ca119c32a8475034a06a403a8045040909b626383c9071e195a135c155028a09aa07bc1e301f609b205fc0f7017d185e04c8093096d14f613f82f686930d240b442d7859610441d182a5854a14f209ac13500220b5a29ec0130a79042617c8108831f063c10d46138802004a113c40b044d1846006800509d50e9e09683528693078c1a9805f038e0d243324227874e089a2adc55b0a9e0bbc2b04249871a0e4c2bf414389de19540a182488b170f241c68376805300a4133455185fa09a229ec00b002a09b2256c35b041e11ea0c8c5810a8614f42d9414d875e064200ec14d0039018e03184ac84430d6c2a841fb83c60882020c097012213b2010c39b029601042c581fb004117de20185f68c1f0ee408845fd86421a7a2fbc4350cf517862b280930bc1111e01f817c828318040a081f703fe079c223458b8b1601022f9c27905c618441be439f873e16020a0c141028e04fc0a484b0828315a40a78141096917862f0856485030a042b140478b32158c02382808bc302642764447813212d20c9c193088d0c6e0f1831a8baf0efc04f45cf8806104a2dec325063e0d7a2d4c0970b2705540ff45918122025c25b41fb87de07ea2bcc67f002d15461cb8370883b10742ad410182020cfa29ec683079a07fc0fc81e9073d144619783b4822f025c08b44f180de0aba273c0950a2912b604a81ff0c02107a241c1630d2511ee0a2815509d111ae0a2815509a5115e308837a883f051420f443586d61042210c1e50cc5107e0aa84e6875703ac113435d86ba0eaa134c5eb04d20fe220ec2df0ac1101e16f8592877b0cbc1704269877a17ac17d8268879f055426f43bd877a17aa1e6c091012e13a21dec6b902be179a1dac42d0bad057e1ca815e873f04fc0a484e881f3090c35680f886bf002c00a835e86af10141ab415382a60dca1b2c125023601921b0c40706761092169c2d30ac50d7e00984ea86970ecc08843158016004c00a84c2861b0e5422b42f587fa109a15ec39904fd065615e819509d10bce1e68361071103e61fe80f885a70c7c192822e841f0b4c1f941c98392083a178c00b0026005426a42c38026002c00a80168583004c00a800b09a50afe1af83f2857b07b41a540f98b9e1a2205fc0f9017d0a7619d864e85370ff42094059875a19aa023c059008d0a4e02c86c683bf01640ef426580b2120a12ac05908f5088e02c841c80170164005401380b2004a103c0590bf907ce02c846a802b016400a41f180b21b2a0dbc0590d1d06d602c82f2836301640db40f580b21a1a032c05900c9037e07780f5061a037a0ccc3290841065e1cc83950af9061e2a8821282f7100c20a41058c520eec2c9405980b2187a06bc1e30d01016602c85cd0c2d016602c857881830bec17a405980b2187a056c1f30445018e04a830480c3025c0ff40598bc2041429e80590d6e183c06b85bd05de081a02cc1050a7a035c2de85a90c26018c03080590c1d023e0f0826080c3018c21681050a7a035c2d48197057e0a6c030829d05820a4c22a808f0c0202b417b83f103ee07e40128265062e185a031c1050a7a00fc1c980d70b7a16a40cb80610c4e12b41f581f100c6183c2f980ad00ee07e2031c0a702f60c5409c808503fd01660b7829b00c6016414e8293085a0cbc2fb818700f6023c33d81e50c0207e40da8623018207842c8841281af035c29e81058332095430940d785260a6c14e816f0b520fdc0d8808f020a189c06b8613085a065c22a41b1857e0b0c3008305044a0264132812d062e04cc1c4839c81af041431380d70b51065e15e853d042e17842de81b10b52065c30982bd0a7a178410b85bd01af00fc0b780d703c60fdc35b860f00c6016430d839d086a11c421e81e104c204340f1829b00c60a741498123011e022c05c809d04260c5c0b442bd832e184c0cc85e0832f065c2de82170a7a0956353860f04aa189c25683fd0c450a7e04a81fe832f16a415f82c1053e183c0548617060a089418b8196853f095431381050bc1095616f82078c36035e06b861682f7081c337817a81af0e5406b419985fa0662126c1510d7508260b1820883e30f9c15f82c302b2058c1e741b58282053c13241b3844a0e7c18241b18c4e041616082c30209066609382bc832f00941324105848610aa06bc2bf05861b12023c00f00120a7c0cc8047020a035c364863e81af003c0cc80470366035c02585ec82870bc420f404b88061042023c00f00120a7c025804709e104160a18105036904de1c9857c820b0ed41de40478332003c004829f03e2012c02380150d0e) (ReplayFast.packedGroup 6 0xfe431b86390b5a0bfc10181e1002e07dc11283eb07e207a41658327060e18cc01a80cd0c0e08ea00bc6370c720bfc1fb801703c2080c012809b00ee01f431983f7006a0dac11d866b060e040419f810b04b9005e10181e10cbe16b431c81f903fe0fac0f381e908220b2c00b836b029e0f02101c6390b5a18dc20b841307d608140fb41e18b5a18dc31c80e103c2080c20b820587ee0dac31942038c720c9418f82c307fe10441d9863283e716b433f8317002e164c2d680970af107c60c7800e836306c40f683f283c307fc0fb81e708a506fe35784bf007105de12e81bf01fa01c4010412580f2049408d808e800b00140bb4079800a01e20dbc00504d500a60028028824b001409240dd800a0d92068c0050525031600282648183001412a40bd800a088a047c00503e50196002826680bb0014150405b800a143a02ac005052900ce00281f0806300140db402f800a092a010c00500c9003e11480d0801b11bc21e803b007e081405e400580621a6c0078005001a0304275802f04ea149426180210d4e135426e800f000a003401980170a4a016c16f84b707f20034007800500aa07fc1b5866b09d90156002808f07de003c006805d00aa03240fa826106e607841dd84ec811f017402a81f908e2032404740c1800a003c00684dd000a003c00684b50a4a030401f8035072203740b1805500ba137c10b80c5096207840e9817d08ca195412d822d040503160078005001a11c41f5867d09d90306007800d000a130a019c525001e001400680c105f20bf426a84eb006212d406284c280431474019802081cb0dd4072410f821e0082031c37500c509261ba835884770dd429e422186ea156a10fc4ad00410876110802084370dd420e41df89e200820afc15f0041065e0cb8020830f061c01041dd8aae00820e2c3750655070e24f8020837b0dd4163400786ea001a0dac677004105960b2802083630d8c01041ab86fe00820d0c3950041067e1cb802082ff0e64010416986ea05a20b6c37507a105ae1ba816c82270e24010410986ea0cf207dc35b004103361ba827e806b19a401040338a4a00d4019830c805f147401783b90a51031629280dd040200d40b782ef055e148202dc3f70a4900be0178501006314942e6851c805f003c002800d09be016c06284f90a3a1494018802f019a106414c829700ba19a41fc83d105f61a942728528818b14740b7852501ba0804062851705de13c429040c581ba085c05a852500b605bc14c820100ba00d40078005001a042400b82af00420f4406280fb0d3208b417a852881f703740b18217053201740078005001a11fc240843b08b205c433081cd03a613340d084b0818b08f4062405b852e03ec292805b0a420e5428e40c187f2149202dc05b018213e202dc52b0a4a037402e805b00aa003c002800d042e0bbc28b811305f2005c21682d50d86012c29441138a4a0374177851700b600d401886b7036903ee02e829907a603ec14b8525006a00cc007838700420304308851d07ea149406e82ef0a2e00fc10b805b006a003c0028031001a0be400b833f05920bdc1f6848d06de09bc09c8289068603d2060c52b0a4a016c01a802f001e0014018800d019a005c19f82df0182145a07dc03500660e2c1c783870a4103d601f86d081bb141c284800503f603ea052c0a509ad03162048426815f0ff4249407984c209740ee80f4804316c401085e880eb029c1de402180f202bc31d808b018a170403a8635022a008409c81510296165c2bf81d3004f085c35186ab02b5008631d831703fe07dc1f781e909a6009c1b880dd03ee18ec18b83eb00ea18d405780e100f203140b58643004210b4322864708b60b2c195832680eb0d040578079016a01d411680c50b82022c089857f042e190c29380a7007e02f422886550bb1044e31d85cd0c85039e0f285150cf608ec34a8227015902ee08980e680f3150403c863a80eb18ec03a854100f319fc03c40758c8602bc045863b04ba043406285c10a4201d431a85270362029c12d85cd039a070c2bf8249042e00fc05d817f065204e4215867b0c8e16ec2e94075815e02d4070863b04ba01d41a0825b00e204ac02f85cd03c219f4322418183ca1a02010c0b5018a1704010857f01d3085c22a40dd8736190a057c63b0ac2086c300846a80f311ac18b821c80eb097406285c100f2174c1f581f903ee0fa4061825b015e191427283fd080208cc0c0854100ea158408c8123067e03a431a407584b60fac0fb80dd04b601e42e98645030215041ff84010582031427283fd0b820fac0fb81f9015e0734042813907d218642ff851f0afe067c19085fd082e165c1d68074833f150406285c10466030c31a810101d30714074418187d607e406483f90c8503a629e862a815f02bc2bf80dd83060fdc32140af842e190c2a080c907f101e61f581f903ee102c057801100f2087c12d81ab037a067a057c40d07d607dc0fc802509a604bc10f80af01d20972057c0af01b905de130825d04820a4a062c6430bd2078c0fb81f9004a0fdc1fc80c503be038404d8077042606040bb41df87ee078c0fc85210ac211f40ef8317073903160f181f703f219fc01280c509a61a0c0bb421d83fe025c269421b83fe07dc0f3847c840b04ec2ba4107861e041a092c26104b6049407a40d1843a)))) (q (q (ReplayFast.packedGroup 6 0x634033c0bd008900ae05b8193005500ce04e85a502b205740b08213042a07bc0f6803309ba019c00c802a814b00fc13c838d07920e0c17185f3092a12bc0b0855d050a113415482cd01490286102803d807216dc01e85310d4e10bc0f5403d80720cc42db40398b4600e41fe85b4807316d401c85310b5e00d435385ab07f208ec2e6838d0ad617e402280af04e20b140e982790b4a1414060849509b200f40508689084a167c194816308ae08c2050c27905920f0c0b683e106ee06e41d784cf0142126411840c184f212a426385c9046102be13c82c90d7e0a0c1948495084a02bc26383c30cae167a021c0c1008900e61fc85a3007207ec2cf85af006a010c133841a83f700e411185ab0b5e08042e681c90ad500e62d780390b9a15ac0e980450bf216d201cc0390ad617342d740398b5e00d414a85a303f616d426d8497007209e42d583fd0cd60ec4124833b048a10a214ac393059207ec1e183e1075a19ac2da41fb806a168c05a86b302de07ec2cf865d02c605c423286550d3208b417a85b483f71a2402183eb05d611720ecc3c907be014c0e6833881bb0a5406e824503b1013e2cf867f009e07dc20f85be809f0f2c1f581fb022e025c0ff8155009d0a5e093825c852b0974130824701a10a4e2e6857082b7163c0ad428f8806001c2e8428b8516170a13ac425084e091c13a41fd800e10420efc1b703f905e6003841282ef05dc12d40458b3616340228594809f10440bc8412808b16642e68599051e152c003804f008a15a414a8589042e104c01a841103be071414942958b320fdc0888586852711142ce428f800e1044209831f03bd044600384350449013e2cd828f0822166c14783ff0802013c088428f8b360a3c0038594851f16542cd81df04d6104a0efc3b30c1d07260b782dd05de077a022c0450b19042e0858128808b16642cd81c90b3a13940228595006a0a3c14d869d0cd60c7c1a5428f88261a740e2827e839301142cc852f0d4e16542038034811f173c02582b1011d011629782050b31010e121842908560fac20281c902d9003e0228043001d0a3616f862c81e309e41e480f108450a2e2d9858103c61a0431e401387720ecc009421b85be19020c7c21b0acd003e0c7800e84bf0b7c25b4129860e09d208ec1cb049100160028129023a034412d42538796153a107c1e9041d08de18b86010c2e164c25b42278c821734325420384ca103a0f9c42d08f2199c02941a7845a061a094c033025200120c3c25b04ba0474068407180e204aa0bcc2cb011f0f04151827e80630474094808f0062096a0afc24304a607ca062c31b018903f611b807904b603f40474083823a04a4010406f89ca19f2014c163007e03d40b8813b027a073c0e8802880bf1acc1fc4059844601ba02bc26b04ca027a02ac1e307e5006e0f28403044e02b433d40078036173400d805900ae0ff420083ff07d20fac1018155028a05440038571009207e41fc8035019a0152003c0570406054400d805902720ff41f583e70106000c16783930a6e00fc00381a102be0db413b806f04de0a1424e846f02b605e425e8159030e0fea003c01b09ca015c10181450106000c29b839302a20b3c0aa84df080601ec09c83eb00be16e400381f88107015c101814502a2055400d805909ca0ff420083ff07d20fac0fc803507f2105c0668055002604440e9808304fe08ec04d408387920954076842d0106069a02ac055009e19fc03b86b305ee1ac413e424f842e0b52101c01b00b2105c27283e7065a0ab4132836d034210bc35383310a6107c62168068834f10b41f1401b803617aa00ac01503e1003600a800c801f0054007402b802a00aa05bc0150cd9028e00a824e8077005421b4029802a1a3200dc5b300520e2c02b8151028a052c09c84e5080601ec23d85810b3219fc2a1803f0146170c10b80b70cfe150c10b840300f608cc1f581f9002a11b422c8465090a119c2918603010a0a0401d801a814700542c0867f0a8600fc291860307160fac182807705020844109822d0066056403381d302f2119423384850037006c0f8405f8466058c10b84608053015c0a2805908020ffc1f3836d005219cc009405987fe100402b836b0772004c1d883f708f5015e20083ff07ce1aa41d886750145013602f8056802b188400a804d0c3a014611183f8809f099420b4015802a18742e68614802b15dc027804d05260adc30e85df07ee1a9c29d83d70072125424b84ef09b60144216862509ca0052028c29305720aec15a81a707ba0164312404f87220a4a026c615009a183414982df0c4a13942ef80158cd6104c16583b3038a0052026c61d0c1a0134102853a809b0a4c147828d05160144027804d040615dc2e6825e85270a3c026805105160a34027825f006a18720f8c22903e103d61c880f481fb03fc07e428786820c02095c341025509fe1a0832684fb0d0419f4275868209f200bc355002d04a60948016823b047400b426b863a005a134c351002d049e093801684cf0d3c00b42658642005a12ac323002d092e1a6801684770bf400b422385f2005a091c123002d005600a80130016123a102c6a1002d080e15c82b7056a00fc1c886bd050d07ce047825a81fb03f434541e18ab208fc0b441b5836a1ae40af4101842e120a00bc5e5002e07cc31940178c6e) (ReplayFast.packedGroup 6 0xfe411d80730aa200ac216802d05f6024431482c904360cbc0e1857d026e074c04b807b009e12e426c83b50baa0f92027c32f085a12a427782e10d0a1a4404e81af009d02461fc802b0cfe08ec039842d05f606d400385cd062e05e41e4838d0822024418980ab09c213041648345065e16a426a40978096173c09283ad0626074c1f282d90689024616f857a81130b7c317407380e616da043c123005101ce32580730a8e022400140738c96021c320822700a20fdc01a863100e6044432640878bde192c04386410c9a0fdc272843503fd021e048864b0c82038405a864d07ee00d406683f908b613940888087082209fc359836706120c1c10780b105ed024601482370c81023e0268258811300b41138205011200a430084e7023e025414f82370a3204c40a38023003e03bc06f810301950226070802d0c9a0fdc2728411011e068c18b836b02b1021e00382ca805300a42b1407983ce0afa02ac0fb000e0894182805500fa06da022c1c702d500a603c808907ee0f5c2b283f907ee02442b38045085a02241e480790a920e3c2aa84fb007a063c0e983e305f61364271852d0caa10f42378029012e153a014c03f042e021c0144045840a1594028808900f2152402283f6812302242b280790a920fdc1fc80910476088c022c3d7008a025e088802a812315941fb807901120f5c1fe811d0079022601a855e80f317342af40138096036c00940738a06171a01dc03b0b0501be134841280cf173c073804a80b704d40b4404388260b2c162826b013d00c6060813b06e500b601680890062016c2a240318112019c1fc805703ea07a405e8031012e1a9c06484c309aa0774021825e80cf00b405e805703ee06b407a853f0122130a016c03100ae022405e80670742045418c806f010a10b4016807b02c203f42be85bf042e01e2016c0670062015c04480bd07420c64042811500de10b435784bb094e0b6c13884c5087a12e427780e10bf602d41fc86b305ba0fdc03980bf032e01e401f81bf042e02e413b802d0b7e027424881e30366084405180a9045a0f1c0cc40bf87ae014c11681ba80cf02d41fb80bd00ae00f4033406f816a02f402b83f7017e01bc32040bf81120fdc1fc80b5017a015c018804302be030c35980c5034202fc1d080e10c7e139404740c5816a015c05e83f7018a0f5c037c06f00cd031e11685f0818b02240628226817f0d840d5829c811317b401e85e680af05d402b407987521aba01dc5c500761512022c2210a5900ee177862e806300c401d80c10bcd00ee01d803103ee0fac02281ff07f208ec05e806707ed00c601d80310085019e2a282630bc100ee05e803b00af07e429c81ff03d203d4261403b80a20fe411d81050076015c2f6403b80ce00ec04480790b05022605f8187029e098404180c7011101e60ae814100f209ac132804880f3063420b8413013604f40ab8612807700ec02cc1510a8900ee111816f0076021401f805903ca01ec08985bf007a171202cc1ad00b20bbc2df4059835a00fc042805900f201ec2df8113842e029c2dd4059835a0164134808302ca096c0e381cb02260f9c209863e807702f401d4067844e17bc2c283f900a208ec31880bd0a8e06940e8803b83c6019c031803b06a507462e381c90c81069605e81f903fe07a407a84b680af0c0c02b815d87fe074208ec29b0d3a104413f81a3060e0c2c01a811d084902c605880c305da0b9c17585dc808b057402241a383460692018c0310089057e0af80448037068c00d40c5818a0112037c06f008903f607e8044809b068c0264125824a011208bc1170089039e0d180e683a31a5c022407980f201120e7c1a30ca107161268044815b068c05640db8346036a0ddc4a3008906b623880448327068c167418d840e01120bac27b008905960eb804482af0edc022414f83b601120a3c1a302ad04f61df804482770eec02240f5829e011205fc147008900ee0b280828053058c01f80f5005205c409d813d041207440e78431017e00ea043c0870d8105b60e5816c82c310fc022403d807a01120aec66b082609ac0ba41058c5e18a408281fc82b316440ff40ab875a0eec1ef81d3008901c62a1805b82b20b2c20983f700b614fc0d082c5038a0d7a02dc1590822104c02d85bd076614fa02dc3f702a201c42fb805a80e301c429985470a6a08cc0a883f70716056420883ad059207cc055408f88260b2c13f405b8cf6023c02585cf029e0efc0d6805b04fd0566003853e80e3150c03880ab806a14fa038c0cd0a7e150c1fb800707f205440bc82c50596104435985bd06be0d9c184830705ee0fcc29b80ab041a096c038825c82a70e9c03141518a7e05e4162826b04ca0d7a060c151008902f61ea8044815f145403d40a5806a179a050c26b04ca08ba03fc3170cfe0f3423d81fe807b001c33e4039800614da019c5b3005707ac2d785b5007216dc01e83f9044616ac13c802b046212bc226858a80570284298803d07f2088c2d585cd0ad60bbc2cf80390b6e168c03f85a1007e09e41c683c90b4a141419a8337014a00cc1be84d10992133c22684770aba0a1415482cd04de09cc265802b09ee02ba015c0a10a62141404e80390b6e0f242d2822d046a084405b802b07de07bc0f6814d075a13740a98044815f0f2402983d907b600ac0dc81bb0106)) (q (ReplayFast.packedGroup 6 0x203ec07f000101de088800080df02f4000406d858a0002003c007000101ae0cf800080d303ec0004035806a0002033c21d0001018e06b800080bf087c000405d88f6000202dc1c50001014e18b8000809f1814000401d803a0002026c5cd0001012e33c8000808b1a0400040438766000201cc155000100ae0a2800080530ee4000402786e60002012c14b0001008e019802d0c9205740508218801f008c00782968047049c14b8261009a07040714021806e1a0c14086710161007e183805a802f096c13080fd00490056049809900b9004606780730d4e042a000c0010b5d003e20180668003000431e4005818202da000c63f0bce00b40008005002e003c0e681d304b609842be80ff01c21a0c036801100be07a40fc801500fa01dc272840107ee0fe406f82bd05ee1aca008c2250089003e00881c3002e14fc0028001001e005427283f707920e2c0344015805a104c20882cb034603ba008c017000a0004016801f034600441f58014803f00b420883eb0021005e0028001001e179c01686a7005618a42be8319026e074c00b804b082217442728511009e12e200bc2c906320eb40d183e509c2130428884e5002b104c16580ee800b000400785e7005a00141f581e303d2079c1fb84110b7e0e8426183ad03fe196409c801f004615f40e980150a7e1a9c07c80cb016600a200ac38b042e0b240ad40058002003c2f3802d03f207dc04a80930742017c09681330afa074c00280a301ea03ac076831504ba09841ff8239009a070420883ad0746005c0c48014802f01cc1fc83f305ca04a200ac22d01c60e141fc835304260b9c0d84005805a179c0fb81f90126017c2be81d3012a14fc09c8085001e173c285810d020603f401080270b7e08fc05b4001801e179c10280050072021c08284130b9e0fac1fb8001030607da002c5e700a218a401682050a7e02440078015045a005c00881c3000a16fc224865b09ea010c029845a8087099418a805307fe0b5c03140178bce005411682050a7e01443148091001e0fac0f181e507ee0fe42098411059616fc2e8838b04d20eb418a82610746073403180a9012d00560168205030e097400883eb00de0fe2007c5e7005a010c0488205002a104c2e7841707d60ffc0fc831505560acc00b8011034e003a00bc0870126005c08380f2801f010c2f38015082602441ff8315054e0fac0fb813903f2021420b83ad07ee0a3c27280510c52081429f802d0bf6146c0088229038600140c180f10b7e098419a80a708920434041854d0966196c0dc845f08e6122c0a6800f011100561fc85e700860244132831507fe10441d18063040a14fc082808b06260144314802d0bf6146c134825d04c208b407385d1045201ac0268241038616fc22484b30956122c23184a7002901ae0e0802d01c603440f1801080c701cc12583f88087179c016842d09ca0fe420984110596068c18a80ef00860e941d18073019e009406680fd0252098410782e500d6041c1f9802903ce0e8202fc149027e130a021c1e50186035200ac08d002900e60438260804b03340648020802307dc0fc81cf004a026a001c5eb0b46000c0524009860a08940f181528007179c00180090525000e2f3838d007200b40018043021e004202dc07302da036a008c03f032616e405d816302fa11b422c866100c617b2001c00300bd00260b785e7002200e400185ed000e018c028805b0bc602fc00485b880b705bc01c80510bc602fc2dc81e309fa0fdc0aa814506d203dc1f980d30102199410980c500b5018e003817905960b14051809e80870a4c2f340118d6a0fe42b8810907ee17b402183d68013018c00880090135042608480030d66179c087c1bd0449042601c802d032616e405d816302e209b423240e181c204aa077c0e104fd026e070809a805303bc01440f381e600a2082c2550051040e08c802881d703ac0144099813200a2076c0ed005103f6090802881f3047c0144093812600a204ac095005103d6192802881b3036401440e38832095a06fc41904f9037620c810880e7109403940db885201ca067c42700e5033612380728193091403940c584a201ca061c23d00e503061218072801b085c006400f8452003a05fc2010391010e0038042817b0fc40ef4047805a011a05cc3ff017102ae01680aa8177059c2f540b987660d72044c0e30352033c04440b783c60e040bb821081630e7c0ff404583160614022817e805702c420c802b0c7902c606e8072802b003c05d8014815702f41e68117094a07e2054c03f0116044a051c31f005102761198142812309ac148405b8416016a024c26b04ca0bc201bc5810ae200b401b807307f20fdc2c184e50cd61a7414d80f901220474289804907660e941d18275084a0b940b9865307ae079c087409184d6092c3668048806f00dc18b857c8113075405b40378b0600dc2be83f7000e10d201bc5830122106401681f7044a07fc1f581e90ada0fe41fb8413096a006404c8029011210b413480368113024403d802d071608cc04484ff0ae6027400a8489090e113c27981d9032d02761c5802d03aa025e1c28196812300b428a867b004a024425a81470026160a048c67b0a2a079420c802b045604bc2c185cf08060eaa044c3ad0b0607f42be402b80e60fe417d823b005618fc04481b48057) (q (ReplayFast.packedGroup 5 0xcc009801b001a000400780c90016004c003841108260924008400f8066004c055800f0002008400d825b04ba001c01780ce802f00cc018867f00a61352009c0130b8a0004003841300da0b2c00f833280270034019801300b2003c0058037006a01441778007082601b402440138002004c00583f7008a001c20982cb003e03ba005c0010015004e00680130066003c01b81630002074c00b8019000e01c4036821702e2039423280c7019d0066029804109da178400c4013806600b401e400f80020134005c649000e1044013841280030004009800d0002002c0b78033015601f4018800f0cfe014c16f86a709a9004e00d8032801702d40198037009a0642000c00d079200cc00085c304a614cc2e2802d071a001c026806d059615b419981d303e20242000c00d006600a40b7816300020164011821703a605c42328655020201ec0f28035003a0094048801303f201b4005809a806b0034324805100750006006838f02c60f24019842d006a000401681d307c613642638378800300cc216854301d2000201ac00d071e058c3248545005a085c01f81d302fa11a41f14029806600dc01a804d005100d60068033006e020403d842d006a13dc227856f075a020c0198037009a1922023c20500f901161318544804f007c02740218236023a00fc00d0546007a00ac00d03c20652000c00d0042093c03d81e5008e009c027817b05a6066c06e8001033a00540574009801a018c00440358c120032013c1e505461034013400d806a0032020c1e9012607e2006c00d0b660154324403d807a1922006c00d005319240038091009e1042013c0d9015a19ea012c0070052080a00ec007020a104a00dc67f00a601040224019807207fa006c5c30c92006c0198025003a1604003860300d200f403e81d30822104c2a183ad009e0c24183808b01a601e403984e9078600641648393001a138c1f040258c92001c209806d05a5007600e80328037192400385c300d210b4019807d003a00942a18581042e074c14382c9072600fc22a801b00f61284316820f00ba009c1d6804f07ca0b4404e84d8804f001c20a802701ea09bc24d828900de027424a401b8bd60094025804f01b2006a025c07d0a8605ec18980f5009618b4288843900e9012e0f2800700d2083c02f842100de126c0134047808e016a022c1ff007213b2018c03900c1009603f8007082a01a401882ad0936015a00ec06b008a1a0c025802503d2007403280668087001c0214083800e1042021c02900860a92000c0b9000102060c0800080ab015400040138026000203cc079000100c6018800080ff04ec000403d807a) (ReplayFast.packedGroup 2 0x600cc0008005008d00060008033001200140288649000a00cc00081e3000e10440488042800b002c00080050065002e006800f00161a9c16f8016801f00cc000800b07ee01dc2a28263003200ca005c00d000200cc112828d00020804145816f006600ac01c801500b900060198013008e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 5 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h36 h42 h44 h56 h58 h60 h92 h94 h100 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u62 := (R u58 (R u57 (R u42 Z2952 42) 57) 58)
  have u50 := (R u58 (R u57 (R u42 Z2954 42) 57) 58)
  have u26 := (R u58 (R u57 (R u42 Z2956 42) 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1341,(R u121 Z3137 121),Z4094⟩,⟨(R u65 Z428 65),(R u36 Z1830 36),Z3578,(R u65 Z428 65)⟩,⟨(R u71 Z740 71),(R (R Z2275 u100 100) u106 106),Z3900,(R u71 Z740 71)⟩,⟨Z1000,Z2627,(R Z3996 u60 60),Z1000⟩⟩,⟨⟨(R u65 Z65 65),(R Z1495 u94 94),(R Z3236 u59 59),(R Z4128 u62 62)⟩,⟨Z497,(R u101 Z1899 101),Z3665,Z497⟩,⟨Z798,Z2369,Z3930,Z798⟩,⟨(R Z1075 u69 69),(R (R Z2722 u49 49) u61 61),(R Z4018 u26 26),(R Z1075 u69 69)⟩⟩,⟨⟨(R Z189 u100 100),Z1585,Z3384,(R Z4157 u50 50)⟩,⟨(R Z572 u44 44),(R u101 (R u71 Z1999 71) 101),Z3762,(R Z572 u44 44)⟩,⟨Z895,Z2435,Z3955,Z895⟩,⟨(R u71 Z1163 71),(R Z2802 u120 120),Z4045,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z1658 u92 92) u94 94) u128 128),Z3452,(R u71 Z331 71)⟩,⟨Z652,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3831,Z652⟩,⟨Z924,(R u121 Z2525 121),Z3975,Z924⟩,⟨(R Z1231 u120 120),(R u56 Z2882 56),(R Z4069 u32 32),(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1366 u59 59),(R u121 Z3144 121),(R Z4100 u62 62)⟩,⟨(R u42 Z447 42),(R (R u36 Z1844 36) u44 44),Z3594,(R u42 Z447 42)⟩,⟨(R u71 Z748 71),(R u101 Z2307 101),Z3906,(R u71 Z748 71)⟩,⟨(R Z1020 u92 92),(R Z2646 u123 123),Z4000,(R Z1020 u92 92)⟩⟩,⟨⟨(R u65 Z71 65),Z1508,(R (R Z3260 u123 123) u128 128),(R Z4141 u50 50)⟩,⟨Z535,(R u37 Z1906 37),Z3716,Z535⟩,⟨Z804,Z2382,(R Z3936 u62 62),Z804⟩,⟨Z1102,(R u101 Z2740 101),(R Z4024 u26 26),Z1102⟩⟩,⟨⟨Z288,Z1590,Z3390,(R (R Z4165 u60 60) u62 62)⟩,⟨Z585,(R u56 (R u36 Z2028 36) 56),Z3786,Z585⟩,⟨Z904,(R Z2458 u44 44),Z3960,Z904⟩,⟨(R u71 Z1174 71),(R u56 Z2811 56),(R Z4050 u32 32),(R u71 Z1174 71)⟩⟩,⟨⟨Z360,(R u101 (R u65 Z1698 65) 101),Z3510,Z360⟩,⟨Z679,Z2201,Z3866,Z679⟩,⟨Z966,Z2571,Z3980,Z966⟩,⟨(R u121 Z1271 121),(R u121 Z2940 121),(R Z4074 u32 32),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1390 u92 92) u123 123),(R (R (R Z3206 u94 94) u122 122) u128 128),Z4118⟩,⟨Z469,(R u37 (R Z1888 u5 5) 37),Z3644,Z469⟩,⟨Z765,(R u101 Z2320 101),Z3914,Z765⟩,⟨Z1032,(R u36 Z2657 36),Z4007,Z1032⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1565,Z3321,Z4146⟩,⟨Z543,(R u101 Z1939 101),Z3722,Z543⟩,⟨(R u65 Z845 65),Z2389,(R Z3942 u26 26),(R u65 Z845 65)⟩,⟨Z1121,(R u56 Z2769 56),(R Z4029 u26 26),Z1121⟩⟩,⟨⟨(R u7 Z316 7),Z1597,Z3432,(R u7 Z316 7)⟩,⟨Z605,(R u121 Z2102 121),Z3792,Z605⟩,⟨Z908,Z2474,Z3964,Z908⟩,⟨Z1194,(R Z2855 u120 120),(R Z4059 u50 50),Z1194⟩⟩,⟨⟨(R u71 Z368 71),(R u42 (R u36 Z1723 36) 42),Z3524,(R u71 Z368 71)⟩,⟨(R Z701 u94 94),(R Z2219 u123 123),Z3881,(R Z701 u94 94)⟩,⟨Z973,(R Z2591 u122 122),(R Z3984 u32 32),Z973⟩,⟨(R u121 Z1279 121),(R u121 Z2944 121),Z4083,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨Z35,Z1461,Z3211,Z4122⟩,⟨Z483,(R u101 Z1892 101),Z3656,Z483⟩,⟨Z787,(R u42 Z2342 42),Z3926,Z787⟩,⟨Z1054,Z2682,(R Z4014 u60 60),Z1054⟩⟩,⟨⟨(R u36 Z157 36),Z1581,Z3333,(R Z4151 u62 62)⟩,⟨(R Z568 u44 44),(R u37 (R u7 Z1973 7) 37),Z3758,(R Z568 u44 44)⟩,⟨Z864,Z2414,Z3947,Z864⟩,⟨Z1129,Z2796,(R Z4035 u32 32),Z1129⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1653 u92 92) u94 94),Z3437,(R u71 Z322 71)⟩,⟨Z635,(R u42 Z2135 42),Z3826,Z635⟩,⟨Z917,(R Z2487 u128 128),Z3970,Z917⟩,⟨Z1213,(R u56 Z2873 56),Z4064,Z1213⟩⟩,⟨⟨(R u65 Z418 65),(R u36 Z1773 36),Z3572,(R u65 Z418 65)⟩,⟨(R u7 Z722 7),Z2255,Z3896,(R u7 Z722 7)⟩,⟨Z993,(R (R Z2616 u49 49) u59 59),Z3989,Z993⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4090,(R (R (R Z1337 u92 92) u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1363 u25 25) u59 59),(R u121 Z3138 121),(R Z4097 u60 60)⟩,⟨(R u65 Z430 65),(R (R u36 Z1839 36) u44 44),Z3579,(R u65 Z430 65)⟩,⟨(R u71 Z742 71),(R u37 Z2291 37),Z3902,(R u71 Z742 71)⟩,⟨Z1009,(R Z2641 u123 123),(R Z3997 u62 62),Z1009⟩⟩,⟨⟨(R u65 Z67 65),(R Z1496 u94 94),(R (R Z3237 u59 59) u61 61),(R Z4129 u62 62)⟩,⟨Z499,(R u101 Z1901 101),Z3670,Z499⟩,⟨Z800,Z2371,(R Z3933 u60 60),Z800⟩,⟨Z1076,(R u101 Z2729 101),(R (R Z4019 u26 26) u32 32),Z1076⟩⟩,⟨⟨Z261,Z1586,Z3385,(R Z4159 u60 60)⟩,⟨Z573,(R u101 (R u71 Z2000 71) 101),Z3763,Z573⟩,⟨Z897,Z2444,(R Z3957 u60 60),Z897⟩,⟨(R u71 Z1165 71),Z2806,(R Z4047 u60 60),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z332 71),(R u37 (R u1 Z1666 1) 37),Z3458,(R u71 Z332 71)⟩,⟨Z673,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3832,Z673⟩,⟨Z926,(R u121 Z2529 121),(R Z3977 u60 60),Z926⟩,⟨(R u121 Z1265 121),(R u56 Z2884 56),(R Z4071 u32 32),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1378,(R u121 Z3149 121),Z4102⟩,⟨(R u42 Z453 42),(R u37 Z1873 37),Z3596,(R u42 Z453 42)⟩,⟨(R u71 Z751 71),(R u101 Z2310 101),Z3908,(R u71 Z751 71)⟩,⟨(R Z1022 u92 92),Z2647,Z4001,(R Z1022 u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1526 u26 26) u32 32) u62 62),(R (R Z3262 u123 123) u128 128),Z4142⟩,⟨Z538,(R u101 Z1934 101),Z3718,Z538⟩,⟨Z806,Z2383,Z3938,Z806⟩,⟨Z1103,Z2748,(R Z4026 u26 26),Z1103⟩⟩,⟨⟨Z293,Z1591,Z3395,(R Z4166 u60 60)⟩,⟨(R Z593 u92 92),(R u36 Z2029 36),Z3787,(R Z593 u92 92)⟩,⟨Z905,(R Z2461 u44 44),Z3961,Z905⟩,⟨(R u71 Z1175 71),(R u56 Z2815 56),Z4052,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z363 71),(R u101 (R u65 Z1703 65) 101),Z3512,(R u71 Z363 71)⟩,⟨Z685,Z2203,Z3868,Z685⟩,⟨Z967,Z2580,(R Z3981 u26 26),Z967⟩,⟨(R u121 Z1274 121),(R u121 Z2941 121),(R (R Z4076 u32 32) u60 60),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1391 u92 92) u123 123),(R (R (R Z3207 u94 94) u122 122) u128 128),Z4119⟩,⟨Z472,(R u101 Z1889 101),Z3651,Z472⟩,⟨Z769,Z2329,Z3919,Z769⟩,⟨Z1041,(R u56 (R u36 Z2666 36) 56),Z4009,Z1041⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1566,Z3322,(R Z4147 u50 50)⟩,⟨Z545,(R u101 Z1941 101),Z3724,Z545⟩,⟨(R u65 Z847 65),Z2392,Z3943,(R u65 Z847 65)⟩,⟨(R Z1126 u94 94),Z2784,(R (R Z4031 u26 26) u60 60),(R Z1126 u94 94)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1598,Z3433,(R u7 (R Z317 u5 5) 7)⟩,⟨Z609,(R u121 Z2106 121),Z3803,Z609⟩,⟨Z909,(R Z2484 u128 128),(R Z3965 u32 32),Z909⟩,⟨(R u56 Z1195 56),(R Z2856 u120 120),Z4060,(R u56 Z1195 56)⟩⟩,⟨⟨(R u71 Z370 71),(R u42 (R u36 Z1727 36) 42),Z3527,(R u71 Z370 71)⟩,⟨(R Z702 u94 94),(R Z2220 u123 123),Z3882,(R Z702 u94 94)⟩,⟨Z976,(R Z2592 u122 122),Z3985,Z976⟩,⟨(R u121 Z1280 121),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4084,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨Z61,(R (R Z1469 u25 25) u61 61),(R (R Z3232 u59 59) u61 61),Z4123⟩,⟨(R Z488 u106 106),(R u101 Z1895 101),Z3658,(R Z488 u106 106)⟩,⟨Z790,Z2344,(R Z3927 u50 50),Z790⟩,⟨Z1064,Z2688,(R Z4015 u62 62),Z1064⟩⟩,⟨⟨Z158,Z1582,Z3335,(R Z4153 u50 50)⟩,⟨(R Z569 u44 44),(R u37 (R u7 Z1974 7) 37),Z3759,(R Z569 u44 44)⟩,⟨Z865,Z2420,Z3949,Z865⟩,⟨Z1151,Z2797,Z4037,Z1151⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z1654 u92 92) u94 94) u128 128),Z3439,(R u71 Z327 71)⟩,⟨Z644,(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3828,Z644⟩,⟨Z919,(R u121 Z2516 121),Z3972,Z919⟩,⟨Z1219,(R u56 Z2879 56),(R Z4065 u32 32),Z1219⟩⟩,⟨⟨(R u65 Z421 65),Z1791,Z3574,(R u65 Z421 65)⟩,⟨(R u71 Z733 71),Z2259,Z3897,(R u71 Z733 71)⟩,⟨Z994,(R (R Z2618 u49 49) u59 59),Z3991,Z994⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4091 u50 50),(R (R Z1338 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1364 u25 25) u59 59),(R u121 Z3142 121),(R Z4098 u60 60)⟩,⟨Z440,(R (R u36 Z1842 36) u44 44),Z3589,Z440⟩,⟨(R u71 Z745 71),(R (R Z2299 u41 41) u61 61),(R Z3903 u26 26),(R u71 Z745 71)⟩,⟨(R Z1017 u92 92),(R Z2644 u123 123),Z3998,(R Z1017 u92 92)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1497 u94 94),(R (R Z3258 u123 123) u128 128),Z4130⟩,⟨Z500,(R u101 (R Z1904 u69 69) 101),Z3707,Z500⟩,⟨Z801,Z2375,(R Z3934 u60 60),Z801⟩,⟨Z1095,(R u101 Z2732 101),(R Z4020 u26 26),Z1095⟩⟩,⟨⟨Z264,Z1588,Z3386,(R Z4160 u62 62)⟩,⟨Z576,Z2011,Z3764,Z576⟩,⟨Z899,(R Z2456 u44 44),(R Z3958 u62 62),Z899⟩,⟨(R u71 Z1169 71),(R u56 Z2807 56),(R Z4048 u62 62),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 (R u1 Z1672 1) 37),Z3508,(R u71 (R Z333 u69 69) 71)⟩,⟨Z675,Z2197,Z3854,Z675⟩,⟨Z961,(R u121 Z2532 121),(R Z3978 u62 62),Z961⟩,⟨(R u121 Z1268 121),(R u56 Z2885 56),(R Z4072 u32 32),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1379,(R u121 Z3150 121),Z4116⟩,⟨(R u42 Z455 42),(R u37 Z1879 37),Z3598,(R u42 Z455 42)⟩,⟨Z758,(R u101 Z2311 101),(R Z3909 u32 32),Z758⟩,⟨Z1025,(R u56 (R u36 Z2653 36) 56),(R Z4002 u32 32),Z1025⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1553,(R u56 Z3272 56),(R Z4144 u60 60)⟩,⟨Z540,(R u101 Z1936 101),Z3719,Z540⟩,⟨(R u65 Z840 65),Z2385,Z3939,(R u65 Z840 65)⟩,⟨Z1109,Z2753,(R Z4027 u26 26),Z1109⟩⟩,⟨⟨(R u7 Z306 7),Z1594,Z3401,(R Z4167 u62 62)⟩,⟨(R Z597 u92 92),(R u56 (R u36 Z2030 36) 56),Z3789,(R Z597 u92 92)⟩,⟨Z906,Z2462,(R Z3962 u26 26),Z906⟩,⟨Z1182,Z2843,Z4055,Z1182⟩⟩,⟨⟨(R u71 Z365 71),(R u101 (R u65 Z1704 65) 101),Z3514,(R u71 Z365 71)⟩,⟨Z691,Z2205,Z3875,Z691⟩,⟨Z969,(R Z2588 u122 122),Z3982,Z969⟩,⟨(R u121 Z1276 121),(R u121 Z2942 121),(R (R Z4077 u32 32) u62 62),(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1392 u92 92) u123 123),(R (R Z3209 u94 94) u122 122),(R Z4120 u50 50)⟩,⟨Z478,(R u101 Z1890 101),Z3652,Z478⟩,⟨Z771,(R u42 Z2330 42),Z3920,Z771⟩,⟨(R Z1046 u5 5),Z2675,(R Z4011 u50 50),(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1568,Z3328,Z4148⟩,⟨Z546,(R u37 (R u7 Z1962 7) 37),Z3733,Z546⟩,⟨(R u65 Z853 65),Z2394,Z3944,(R u65 Z853 65)⟩,⟨(R Z1127 u94 94),Z2786,(R (R Z4032 u26 26) u62 62),(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 Z319 71),Z1604,Z3434,(R u71 Z319 71)⟩,⟨(R Z621 u5 5),(R u121 Z2109 121),Z3805,(R Z621 u5 5)⟩,⟨Z910,(R Z2485 u128 128),Z3966,Z910⟩,⟨(R u56 Z1198 56),(R Z2857 u120 120),(R Z4062 u60 60),(R u56 Z1198 56)⟩⟩,⟨⟨(R (R Z410 u25 25) u41 41),(R (R Z1760 u100 100) u106 106),Z3528,(R (R Z410 u25 25) u41 41)⟩,⟨(R Z704 u94 94),(R Z2221 u123 123),Z3883,(R Z704 u94 94)⟩,⟨Z978,Z2594,Z3986,Z978⟩,⟨Z1322,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4088,Z1322⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1470 u25 25) u61 61),(R (R Z3233 u59 59) u61 61),(R Z4126 u60 60)⟩,⟨Z493,(R u101 Z1896 101),Z3660,Z493⟩,⟨Z794,Z2358,(R Z3928 u50 50),Z794⟩,⟨Z1067,(R (R Z2696 u100 100) u120 120),Z4016,Z1067⟩⟩,⟨⟨(R u36 Z160 36),Z1583,Z3339,(R (R Z4155 u50 50) u60 60)⟩,⟨(R Z570 u44 44),(R u101 (R u71 Z1988 71) 101),Z3760,(R Z570 u44 44)⟩,⟨Z876,Z2430,Z3950,Z876⟩,⟨(R u71 Z1158 71),Z2798,Z4040,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z1655 u92 92) u94 94) u128 128),Z3446,(R u71 Z328 71)⟩,⟨(R Z647 u69 69),Z2170,Z3829,(R Z647 u69 69)⟩,⟨Z921,(R u121 Z2519 121),Z3973,Z921⟩,⟨Z1222,(R u56 Z2880 56),(R Z4066 u32 32),Z1222⟩⟩,⟨⟨(R u65 Z422 65),(R Z1813 u100 100),Z3575,(R u65 Z422 65)⟩,⟨(R u71 Z736 71),Z2268,Z3898,(R u71 Z736 71)⟩,⟨Z995,(R Z2619 u59 59),(R Z3993 u50 50),Z995⟩,⟨(R (R Z1339 u94 94) u122 122),(R u121 Z3132 121),(R Z4092 u50 50),(R (R Z1339 u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1365 u25 25) u59 59),(R u121 Z3143 121),(R Z4099 u62 62)⟩,⟨(R u42 Z444 42),(R (R u36 Z1843 36) u44 44),Z3591,(R u42 Z444 42)⟩,⟨(R u71 Z746 71),(R u101 Z2304 101),(R Z3904 u26 26),(R u71 Z746 71)⟩,⟨(R Z1018 u92 92),(R Z2645 u123 123),(R Z3999 u26 26),(R Z1018 u92 92)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1498 u94 94),(R (R Z3259 u123 123) u128 128),Z4131⟩,⟨Z503,Z1905,Z3708,Z503⟩,⟨Z803,(R Z2377 u106 106),(R Z3935 u62 62),Z803⟩,⟨Z1098,(R u101 Z2736 101),(R Z4021 u26 26),Z1098⟩⟩,⟨⟨Z287,Z1589,Z3388,Z4161⟩,⟨Z583,(R u56 Z2025 56),Z3784,Z583⟩,⟨Z901,(R Z2457 u44 44),Z3959,Z901⟩,⟨(R u71 Z1172 71),(R u56 Z2808 56),Z4049,(R u71 Z1172 71)⟩⟩,⟨⟨Z334,(R u101 (R u65 Z1692 65) 101),Z3509,Z334⟩,⟨Z678,Z2200,Z3861,Z678⟩,⟨Z964,Z2568,Z3979,Z964⟩,⟨(R u121 Z1270 121),(R u121 Z2939 121),(R (R Z4073 u32 32) u50 50),(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1389 u92 92) u123 123),(R (R Z3205 u122 122) u128 128),Z4117⟩,⟨(R u42 Z458 42),(R u37 Z1880 37),Z3620,(R u42 Z458 42)⟩,⟨Z762,(R u101 Z2317 101),(R Z3910 u32 32),Z762⟩,⟨Z1028,(R u56 Z2654 56),Z4004,Z1028⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1564,Z3319,(R Z4145 u62 62)⟩,⟨Z541,(R u101 Z1937 101),Z3721,Z541⟩,⟨(R u65 Z843 65),Z2388,Z3941,(R u65 Z843 65)⟩,⟨Z1115,(R u56 Z2757 56),(R (R Z4028 u26 26) u50 50),Z1115⟩⟩,⟨⟨(R u7 Z315 7),Z1595,Z3403,(R u7 Z315 7)⟩,⟨Z602,(R u56 Z2031 56),Z3791,Z602⟩,⟨Z907,Z2468,Z3963,Z907⟩,⟨Z1183,Z2850,Z4058,Z1183⟩⟩,⟨⟨(R u71 Z366 71),Z1712,Z3515,(R u71 Z366 71)⟩,⟨(R Z699 u94 94),(R Z2217 u123 123),Z3880,(R Z699 u94 94)⟩,⟨Z970,(R Z2589 u122 122),Z3983,Z970⟩,⟨(R u121 Z1277 121),(R u121 Z2943 121),(R Z4078 u32 32),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1402,(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z4121 u50 50)⟩,⟨Z480,(R u101 Z1891 101),Z3654,Z480⟩,⟨Z776,(R u42 Z2340 42),Z3924,Z776⟩,⟨Z1051,Z2677,Z4012,Z1051⟩⟩,⟨⟨Z155,Z1580,Z3330,(R Z4150 u60 60)⟩,⟨Z551,(R u37 (R u7 Z1971 7) 37),Z3756,Z551⟩,⟨Z859,Z2401,(R Z3945 u32 32),Z859⟩,⟨(R Z1128 u94 94),Z2788,(R Z4033 u26 26),(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 Z320 71),Z1605,Z3436,(R u71 Z320 71)⟩,⟨Z628,(R Z2112 u106 106),Z3823,Z628⟩,⟨Z913,(R Z2486 u128 128),Z3967,Z913⟩,⟨Z1210,(R u56 Z2868 56),(R Z4063 u62 62),Z1210⟩⟩,⟨⟨(R u65 Z415 65),Z1765,Z3543,(R u65 Z415 65)⟩,⟨(R u7 Z713 7),(R Z2222 u123 123),Z3884,(R u7 Z713 7)⟩,⟨Z992,(R (R Z2615 u49 49) u59 59),Z3988,Z992⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4089,(R (R (R Z1336 u92 92) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1494 u94 94),(R (R Z3234 u59 59) u61 61),(R Z4127 u60 60)⟩,⟨Z496,(R u101 Z1898 101),Z3663,Z496⟩,⟨Z796,Z2365,Z3929,Z796⟩,⟨(R Z1072 u69 69),(R u37 Z2716 37),(R Z4017 u26 26),(R Z1072 u69 69)⟩⟩,⟨⟨(R u36 Z161 36),Z1584,Z3382,(R (R Z4156 u50 50) u62 62)⟩,⟨(R Z571 u44 44),(R u101 (R u71 Z1997 71) 101),Z3761,(R Z571 u44 44)⟩,⟨Z892,Z2432,(R Z3954 u50 50),Z892⟩,⟨(R u71 Z1161 71),Z2799,(R Z4044 u50 50),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1657 u92 92) u128 128),Z3451,(R u71 Z330 71)⟩,⟨(R Z651 u69 69),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3830,(R Z651 u69 69)⟩,⟨Z922,(R u121 Z2523 121),(R Z3974 u50 50),Z922⟩,⟨Z1225,(R u56 Z2881 56),(R Z4068 u32 32),Z1225⟩⟩,⟨⟨(R u65 Z424 65),(R Z1814 u100 100),Z3577,(R u65 Z424 65)⟩,⟨(R u71 Z739 71),(R (R Z2271 u100 100) u106 106),Z3899,(R u71 Z739 71)⟩,⟨Z996,Z2626,Z3994,Z996⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R u121 Z3136 121),Z4093,(R (R (R Z1340 u92 92) u94 94) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2478474 ok2478474)
