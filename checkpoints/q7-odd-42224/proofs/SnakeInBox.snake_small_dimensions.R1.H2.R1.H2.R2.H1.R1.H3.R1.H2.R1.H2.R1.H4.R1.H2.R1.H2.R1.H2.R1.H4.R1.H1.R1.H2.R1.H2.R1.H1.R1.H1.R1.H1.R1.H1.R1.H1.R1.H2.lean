import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1570341 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3359091) (lf 141839281831940) (lf 141839281831940)) (lf 127005875364007) (lf 14027432133) (lf 9298240007368016167116)) (node (node (lf 14027071633) (lf 116560447045686) (lf 14027071633) (lf 14027071633)) (lf 7583834129) (lf 1540295949250248726) (lf 15571026104)) (node (lf 7969822190145161560200) (lf 35738222026781) (lf 69825498701855) (lf 3195149)) (node (lf 88521223381137) (lf 106115691389089) (lf 1071984270166999238) (lf 3424585))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (lf 1044928033423917192) (lf 53331750363153) (lf 140203773485287)) (node (node (lf 46731190542357) (lf 125357748158536) (lf 46731190542357) (lf 46731190542357)) (lf 34638441930791) (lf 16846135515) (lf 16980598971)) (node (lf 85837127663781805736280084) (lf 139101174472861) (lf 1585320401323032608) (lf 3244315)) (node (lf 2885984291) (lf 125908377215173) (lf 128108474212521) (lf 3473749))) (node (node (node (lf 92919001391241) (lf 138548935098396) (lf 92919001391241) (lf 92919001391241)) (lf 130303739125925) (lf 1728595) (lf 132507124990184)) (node (node (lf 3691241495) (lf 139653412798566) (lf 3691241495) (lf 3691241495)) (lf 855784546461073558) (lf 68725987057749) (lf 1139548160517701820)) (node (lf 86441664369572614550798358) (lf 69823216705591) (lf 7181475939) (lf 3244331)) (node (lf 55528088969251) (lf 44535120453701) (lf 16040943787) (lf 3408225))) (node (node (node (lf 148437157003280) (lf 131952938975276) (lf 148437157003280) (lf 148437157003280)) (lf 16040452267) (lf 1531270608053633044) (lf 2056403)) (node (lf 10330428900450345598996) (lf 94905178124558541550665770) (lf 139103322218709) (lf 140203706269886)) (node (lf 53328528777241) (lf 105015911309471) (lf 13134568224772871192612) (lf 3522875)) (node (lf 56627600613411) (lf 8560262142083443753096) (lf 110016824881924623630434348) (lf 3506535)))) (node (node (node (node (lf 10872832132) (lf 3539315) (lf 10872832132) (lf 10872832132)) (lf 1384489) (lf 15906480325) (lf 69826572574827)) (node (node (lf 82814444134824463330082835) (lf 131953610063926) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691405347) (lf 14564368537) (lf 8523849851)) (node (lf 10404368998033204142098) (lf 35738221912093) (lf 140202833862875) (lf 3260687)) (node (lf 123705863938193) (lf 106115624272032) (lf 1071983720075411622) (lf 3162443))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (lf 58827831861283) (lf 12396716473473078755344) (lf 1144046262788374702)) (node (node (lf 117108525670547) (lf 125358553464916) (lf 117108525670547) (lf 117108525670547)) (lf 93696104730989123407855654) (lf 14967070875) (lf 16846250171)) (node (lf 121506572230805) (lf 1564735) (lf 123710025179297) (lf 3490079)) (node (lf 6644097059) (lf 125908377182341) (lf 15638012073) (lf 3408215))) (node (node (node (lf 756688309946753156) (lf 109962437656616) (lf 756688309946753156) (lf 756688309946753156)) (lf 1062952877763674276) (lf 745555) (lf 1007735)) (node (lf 100066162565266) (lf 31339772715033) (lf 68725987057693) (lf 69826438225983)) (node (lf 10671579287) (lf 69823216672799) (lf 15504023779) (lf 3178801)) (node (lf 55528088969221) (lf 1477220814650114056) (lf 68727060930667) (lf 3514795))) (node (node (node (lf 11678236816) (lf 1572928) (lf 11678236816) (lf 11678236816)) (lf 1071961176664260774) (lf 121510330785989) (lf 1728691)) (node (lf 101715094462613) (lf 94905178124557991190806554) (lf 139103322218653) (lf 3252619)) (node (lf 35736342700049) (lf 140200551833775) (lf 1062977070778040484) (lf 3277119)) (node (lf 56628540137507) (lf 1925325) (lf 130307900350637) (lf 3457387)))) (node (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (lf 10920724715757726105608) (lf 15906480269) (lf 69826438324271)) (node (node (lf 12013723795) (lf 116561118134336) (lf 12013723795) (lf 12013723795)) (lf 11289668611578869858322) (lf 14564270233) (lf 8523833451)) (node (lf 120409073885339) (lf 106115557187757) (lf 139652943790238) (lf 3227925)) (node (lf 123708011454617) (lf 55530505183301) (lf 16175145191) (lf 3293515))) (node (node (node (lf 22541666230281) (lf 1245208) (lf 22541666230281) (lf 22541666230281)) (lf 102815948431523) (lf 132505178579089) (lf 7584211053)) (node (node (lf 954846693886673028) (lf 125359358771296) (lf 954846693886673028) (lf 954846693886673028)) (lf 105015777091751) (lf 1810525) (lf 1711436586065690716)) (node (lf 8117414155484147122316) (lf 69823350956091) (lf 1013431976714764496) (lf 3309861)) (node (lf 11476967587) (lf 1026937276964839556) (lf 7315742763) (lf 3539287))) (node (node (node (lf 9887797121270329483268) (lf 126455112319016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 385063) (lf 14698569875) (lf 1007715)) (node (lf 31337759301653) (lf 101717107875993) (lf 105180088500219139439820828) (lf 14093884496544365527102)) (node (lf 14966841503) (lf 106115691405471) (lf 15504007331) (lf 3408183)) (node (lf 95119098552453) (lf 119311039013063) (lf 68726792478765) (lf 3424613))) (node (node (node (lf 139273) (lf 1867876) (lf 139273) (lf 139273)) (lf 7583834159) (lf 990910679573217476) (lf 8523800631)) (node (lf 101715094446217) (lf 7010609527555859234970) (lf 139103053652125) (lf 3326211)) (node (lf 87046200935750735069642768) (lf 9371810785588483047582) (lf 1892455) (lf 3440961)) (node (lf 96218610196643) (lf 5436448837) (lf 132507057823917) (lf 3342703)))) (node (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (lf 128104447402121) (lf 62127843418185) (lf 132507192090855)) (node (node (lf 15944596496403) (lf 131954281152576) (lf 15944596496403) (lf 15944596496403)) (lf 12550824099) (lf 6376087579) (lf 8255135803)) (node (lf 18143888236565) (lf 139100906021037) (lf 1585320401457348688) (lf 3473689)) (node (lf 8265006124671624773776) (lf 55531042086981) (lf 16175145189) (lf 3342673))) (node (node (node (lf 9740205152083120300036) (lf 100066027552796) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1417261) (lf 132506252353681) (lf 132507192107241)) (node (node (lf 30238650343447) (lf 126459138850916) (lf 30238650343447) (lf 30238650343447)) (lf 855785096552530086) (lf 68725718605909) (lf 1711436585126035516)) (node (lf 6375612447) (lf 69823350956079) (lf 1013431976446263456) (lf 3408169)) (node (lf 15235080355) (lf 1638599) (lf 16040960235) (lf 3277151))) (node (node (node (lf 112710479126669) (lf 1409068) (lf 112710479126669) (lf 112710479126669)) (lf 7449468967) (lf 46734814781461) (lf 811059)) (node (lf 31338296188949) (lf 12953526425) (lf 139103053766869) (lf 140203773386943)) (node (lf 53328528793625) (lf 140200686117047) (lf 59930162274341) (lf 3522871)) (node (lf 1026915284316102818) (lf 7969930299079227113608) (lf 68727060930637) (lf 3359079))) (node (node (node (lf 663569) (lf 2080894) (lf 663569) (lf 663569)) (lf 7583834157) (lf 990910679573102740) (lf 15638143161)) (node (lf 6789122479188201341064) (lf 9224218816401005428890) (lf 6510338139) (lf 3514795)) (node (lf 123705863954589) (lf 4362592289) (lf 13208400238163494748198) (lf 3211591)) (node (lf 127005338443943) (lf 7315497029) (lf 139104127590605) (lf 3457393))))) (node (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (lf 819750800968704162) (lf 14832771277) (lf 8855504637150434525356)) (node (node (lf 936836693155217544) (lf 123157516910646) (lf 936836693155217544) (lf 936836693155217544)) (lf 11216124825265393434640) (lf 1540295950055555094) (lf 15571026104)) (node (lf 1269787) (lf 68723839311931) (lf 8523604059) (lf 3162383)) (node (lf 106113677893785) (lf 869299194305118368) (lf 1071984270166999206) (lf 3457353))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (lf 1044936279962468488) (lf 62127843385361) (lf 140203773452463)) (node (node (lf 46730922074117) (lf 131954818023496) (lf 46730922074117) (lf 46730922074117)) (lf 34638307680279) (lf 14832853147) (lf 17114816747)) (node (lf 85837127663781805736230924) (lf 139100905906333) (lf 123710025212121) (lf 3277083)) (node (lf 3422855203) (lf 125908377247941) (lf 16175145161) (lf 3490133))) (node (node (node (lf 110511187435657) (lf 1376296) (lf 110511187435657) (lf 110511187435657)) (lf 130303739125901) (lf 696403) (lf 132507124990160)) (node (node (lf 100615582834835) (lf 138554572243056) (lf 100615582834835) (lf 100615582834835)) (lf 1515577) (lf 53332555767837) (lf 139104060407996)) (node (lf 10805829783) (lf 69823216705583) (lf 6778806307) (lf 3260715)) (node (lf 55528357404707) (lf 44535120453641) (lf 9224444023324234498218) (lf 3440993))) (node (node (node (lf 1302673) (lf 138550008840236) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 1531274456545656852) (lf 2056371)) (node (lf 10330428896601853558792) (lf 94905178124558541550665754) (lf 123709890928797) (lf 3187075)) (node (lf 35736342732817) (lf 140200551866551) (lf 1603340847750348836) (lf 3195197)) (node (lf 30239724216359) (lf 876635) (lf 139104396091627) (lf 3539303)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 2751782949) (lf 13758931085) (lf 69826572574823)) (node (node (lf 10134659219) (lf 138550679928886) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 15101272265) (lf 8389615723)) (node (lf 102815008792731) (lf 68723839311917) (lf 140202833862815) (lf 3293455)) (node (lf 123708011454621) (lf 106115490054304) (lf 132506789404901) (lf 3195211))) (node (node (node (lf 22541666164741) (lf 3506559) (lf 22541666164741) (lf 22541666164741)) (lf 10994520702001000833058) (lf 132505178579145) (lf 1144045712696983726)) (node (node (lf 86321931657349) (lf 126458065109076) (lf 86321931657349) (lf 86321931657349)) (lf 93696104730989123407855638) (lf 14698569883) (lf 16846119099)) (node (lf 6936696433977169445004) (lf 35738356244535) (lf 123709890961617) (lf 3522847)) (node (lf 6644129827) (lf 1026937276964864197) (lf 8855486620552901755048) (lf 3424599))) (node (node (node (lf 900803498022609028) (lf 116559507521576) (lf 900803498022609028) (lf 900803498022609028)) (lf 1062952877763674252) (lf 679955) (lf 974947)) (node (lf 1253401) (lf 35737953443865) (lf 68725718556749) (lf 14093884496544902529118)) (node (lf 12819095707) (lf 96114251522628260181950494) (lf 15772459235) (lf 3309873)) (node (lf 10773096719422698307588) (lf 1477224663142154248) (lf 62129722712109) (lf 3539297))) (node (node (node (lf 1187857) (lf 1638472) (lf 1187857) (lf 1187857)) (lf 4362461229) (lf 117112149942421) (lf 137454121795762)) (node (lf 119307280507029) (lf 105015911211163) (lf 139103053717709) (lf 3260675)) (node (lf 53328528744465) (lf 140200551833759) (lf 1044961022799544484) (lf 3350935)) (node (lf 56628540203047) (lf 1925339) (lf 139104127639725) (lf 3309933)))) (node (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (lf 101716168335525) (lf 8707854109071898083468) (lf 69826438291503)) (node (node (lf 14161240211) (lf 123158187999296) (lf 14161240211) (lf 14161240211)) (lf 12550856883) (lf 1008925627771322520) (lf 8523833435)) (node (lf 981871590655615122) (lf 106115557187741) (lf 1843297) (lf 3375385)) (node (lf 123708011454609) (lf 55531042054213) (lf 132506789404873) (lf 3342667))) (node (node (node (lf 40133852274697) (lf 105563317338136) (lf 40133852274697) (lf 40133852274697)) (lf 129205167038635) (lf 132506252353737) (lf 7584211025)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 105015642841255) (lf 53332555817045) (lf 1711436586065690684)) (node (lf 8117414157133615890572) (lf 35738356211759) (lf 8302034753247350751392) (lf 3211559)) (node (lf 15235063971) (lf 1630279) (lf 7449960491) (lf 3359067))) (node (node (node (lf 86321394720901) (lf 131952670539816) (lf 86321394720901) (lf 86321394720901)) (lf 516143) (lf 119860996235410) (lf 1007699)) (node (lf 31338296188951) (lf 12416639145) (lf 123709890978005) (lf 14093884494345342271550)) (node (lf 1318945) (lf 140200686117051) (lf 15772442787) (lf 3424567)) (node (lf 125905692598437) (lf 128107132035271) (lf 68727060930661) (lf 3457381))) (node (node (node (lf 5435957257) (lf 1884262) (lf 5435957257) (lf 5435957257)) (lf 4362444841) (lf 990910679573217428) (lf 974951)) (node (lf 119309428007061) (lf 9224227824150620029098) (lf 9298167940976811344076) (lf 3350935)) (node (lf 87046201075363972919820304) (lf 1581121) (lf 61029808136231) (lf 3506497)) (node (lf 100616656707747) (lf 6241787981) (lf 139104396091597) (lf 3375473)))) (node (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (lf 101716168319113) (lf 62128917192781) (lf 140203907735787)) (node (node (lf 46730922074131) (lf 139650862661696) (lf 46730922074131) (lf 46730922074131)) (lf 12550824083) (lf 104576584825608357357961242) (lf 17114833147)) (node (lf 15944730714125) (lf 139100906021021) (lf 12986944728738600452128) (lf 3490073)) (node (lf 8265006124671624741008) (lf 55531042021381) (lf 132506789388457) (lf 3375445))) (node (node (node (lf 84122371432581) (lf 109961632350236) (lf 84122371432581) (lf 84122371432581)) (lf 4094009381) (lf 1080987069898653896) (lf 132507192107217)) (node (node (lf 2080579607) (lf 131956697071716) (lf 2080579607) (lf 2080579607)) (lf 855785096552530070) (lf 51133398294557) (lf 139105000063196)) (node (lf 4228112411) (lf 69823350956063) (lf 1013430876934635680) (lf 3457321)) (node (lf 8338730055520019054755) (lf 15436677319) (lf 15906726059) (lf 3318163))) (node (node (node (lf 112711552868493) (lf 102266124582956) (lf 112711552868493) (lf 112711552868493)) (lf 7449600047) (lf 51132995510293) (lf 679987)) (node (lf 31337759285257) (lf 12416524441) (lf 121510733455517) (lf 140204511707358)) (node (lf 53330676293663) (lf 140200686117039) (lf 1603340847750594628) (lf 3359035)) (node (lf 1026915284316102788) (lf 8560226109437932765320) (lf 68727060930605) (lf 3408231))) (node (node (node (lf 10805715085) (lf 102266795671606) (lf 10805715085) (lf 10805715085)) (lf 4362412049) (lf 6375923735) (lf 1900760)) (node (lf 7969714099905612644488) (lf 9224227823600260169882) (lf 69825498701915) (lf 3547567)) (node (lf 106113677910169) (lf 4362575905) (lf 13208400242012120989734) (lf 3227975)) (node (lf 127005875314855) (lf 5167947789) (lf 139104127590573) (lf 3482023))))) (node (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (lf 1035923583082487970) (lf 15906513101) (lf 1957999)) (node (node (lf 1543675923) (lf 125356540198966) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 15101272277) (lf 15571026104)) (node (lf 50031738724379) (lf 68723570860077) (lf 8523603999) (lf 3211535)) (node (lf 123705863938201) (lf 106115624304824) (lf 1044962122311188646) (lf 3490121))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (lf 1044936279962452104) (lf 62128917192721) (lf 1144046262788374758)) (node (node (lf 10182981046450943836164) (lf 138551887888456) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 34638307581975) (lf 14967070931) (lf 17114816731)) (node (lf 88521223397525) (lf 864795044787617948) (lf 123710025212113) (lf 3391773)) (node (lf 2886000675) (lf 117111747289221) (lf 16175145129) (lf 3539285))) (node (node (node (lf 110512261177481) (lf 100066832859176) (lf 110512261177481) (lf 110512261177481)) (lf 130303739076749) (lf 6107603027) (lf 132507124957392)) (node (node (lf 86871620378770) (lf 139654083887216) (lf 86871620378770) (lf 86871620378770)) (lf 35737953558569) (lf 68725987057741) (lf 2089087)) (node (lf 12819112095) (lf 69823216705567) (lf 7181492323) (lf 3309867)) (node (lf 24741763391493) (lf 44535120437257) (lf 1941613) (lf 3473761))) (node (node (node (lf 1433745) (lf 1490998) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 121510599237843) (lf 1859795)) (node (lf 10330428900450345598984) (lf 94905178124558541550600218) (lf 139103322218701) (lf 3195139)) (node (lf 53328528777233) (lf 140200551866543) (lf 130307766132901) (lf 3277117)) (node (lf 56628003282983) (lf 181426532859980) (lf 132507057873069) (lf 3391851)))) (node (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (lf 31338833174565) (lf 15906611405) (lf 69826572574767)) (node (node (lf 10403094675) (lf 139650191573046) (lf 10403094675) (lf 10403094675)) (lf 3959840803) (lf 123709622395033) (lf 8389615707)) (node (lf 120407194837147) (lf 68723839311901) (lf 140202699612319) (lf 3326223)) (node (lf 106113677861009) (lf 1613893) (lf 15638257893) (lf 3244363))) (node (node (node (lf 40133852209157) (lf 3539327) (lf 40133852209157) (lf 40133852209157)) (lf 10994736874783114616866) (lf 132506252353741) (lf 1974385)) (node (node (lf 117108525703317) (lf 131955623329876) (lf 117108525703317) (lf 117108525703317)) (lf 93696104703966975552176150) (lf 16846119067) (lf 2072701)) (node (lf 8117414157133615939732) (lf 35738356244527) (lf 123709890961569) (lf 3178785)) (node (lf 87650737709102135901454371) (lf 954875284611965060) (lf 1925227) (lf 3473751))) (node (node (node (lf 900812294115631236) (lf 123156577386536) (lf 900812294115631236) (lf 900812294115631236)) (lf 8707709974640019669132) (lf 14698586323) (lf 974931)) (node (lf 18143619768341) (lf 106115288719529) (lf 68725718556701) (lf 14093884496544902529086)) (node (lf 14966579355) (lf 106115691405495) (lf 15369789603) (lf 3195187)) (node (lf 95119098552483) (lf 1477224663142137864) (lf 68726792478821) (lf 3375461))) (node (node (node (lf 139277) (lf 1736788) (lf 139277) (lf 139277)) (lf 4362461225) (lf 121510599237829) (lf 8523800679)) (node (lf 119307817394327) (lf 138001528610971) (lf 121510330736797) (lf 3285391)) (node (lf 53330676293657) (lf 7084410014100092207262) (lf 1062975421309026468) (lf 3375425)) (node (lf 10846928735012546469922) (lf 15705260236) (lf 139104396091621) (lf 3211631)))) (node (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (lf 128104447402149) (lf 1712209) (lf 13503521126143666995246)) (node (node (lf 7748434236364146507923) (lf 125357211287616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388643) (lf 1794139) (lf 8523833403)) (node (lf 981886983952621714) (lf 139101174472891) (lf 53332690051153) (lf 3408153)) (node (lf 8264866511433774596240) (lf 46734143692805) (lf 15638257865) (lf 3178833))) (node (node (node (lf 40134926016521) (lf 94568469331996) (lf 40134926016521) (lf 40134926016521)) (lf 1053937981860438178) (lf 123709085524113) (lf 7584194641)) (node (node (lf 30238247673875) (lf 138553498501216) (lf 30238247673875) (lf 30238247673875)) (lf 105015642742935) (lf 68725987057755) (lf 1711436586065559612)) (node (lf 1302559) (lf 35738356211743) (lf 1013431976714764448) (lf 3227943)) (node (lf 11476983971) (lf 6912811079) (lf 7181459499) (lf 3277149))) (node (node (node (lf 95117487743109) (lf 138549740404776) (lf 95117487743109) (lf 95117487743109)) (lf 909359) (lf 1744981) (lf 1007667)) (node (lf 31337759301641) (lf 12416639129) (lf 139103322218715) (lf 115457101795695841518534718)) (node (lf 35736342749213) (lf 106115691372719) (lf 1053968771944571042) (lf 3473719)) (node (lf 125905424130181) (lf 128107132035269) (lf 62129722662989) (lf 3506533))) (node (node (node (lf 270353) (lf 1966192) (lf 270353) (lf 270353)) (lf 7583670313) (lf 972894631594852500) (lf 7986798647)) (node (lf 101715631349897) (lf 9224227824150620029082) (lf 8265136760400524181660) (lf 3449251)) (node (lf 88521357631641) (lf 4362592317) (lf 13208400242012121219142) (lf 3522881)) (node (lf 127004935774371) (lf 7315529805) (lf 139104396091565) (lf 3408241)))) (node (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (lf 828755251310133384) (lf 53331750395921) (lf 140203907735783)) (node (node (lf 46731190509587) (lf 116561655005256) (lf 46731190509587) (lf 46731190509587)) (lf 837769598262853778) (lf 14967087323) (lf 16980599019)) (node (lf 51129237069845) (lf 106115557073053) (lf 1585320401457348640) (lf 3522841)) (node (lf 8265006124671490523280) (lf 117111747322053) (lf 15638241481) (lf 3391829))) (node (node (node (lf 92918464454789) (lf 116558702215196) (lf 92918464454789) (lf 92918464454789)) (lf 90673421238057828838834188) (lf 1008921229187940496) (lf 132507192074449)) (node (node (lf 3691192343) (lf 138553766936676) (lf 3691192343) (lf 3691192343)) (lf 828762948696850582) (lf 68725718605853) (lf 139105000063164)) (node (lf 6375596059) (lf 34638576148527) (lf 1859683) (lf 3522857)) (node (lf 1351717) (lf 1884359) (lf 16040943843) (lf 3342687))) (node (node (node (lf 95118293049477) (lf 116559775957036) (lf 95118293049477) (lf 95118293049477)) (lf 11745452199) (lf 1531274456545771588) (lf 13651140118577370775602)) (node (lf 31338296188937) (lf 864792845495894168) (lf 139103053766813) (lf 140204511707326)) (node (lf 18143888220177) (lf 140200686117023) (lf 1603340847750594596) (lf 3391803)) (node (lf 1368103) (lf 8560262138234951729288) (lf 68726792429645) (lf 3424615))) (node (node (node (lf 10805715081) (lf 105565330604086) (lf 10805715081) (lf 10805715081)) (lf 7583834153) (lf 1540295950055653446) (lf 1900728)) (node (lf 7969822190145161576596) (lf 1548349) (lf 8523620447) (lf 3178761)) (node (lf 123705863954585) (lf 11806208975238779568160) (lf 131407277777063) (lf 3375433)) (node (lf 127005338427555) (lf 7315628109) (lf 130307497500845) (lf 3506545))))) (node (node (node (node (node (lf 1335443) (lf 3473779) (lf 1335443) (lf 1335443)) (lf 1035927981531652258) (lf 14832738501) (lf 62129856929895)) (node (node (lf 1812111379) (lf 126456051843126) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 14564368585) (lf 2056315)) (node (lf 50031738707987) (lf 68723570860061) (lf 12913288357932669026334) (lf 3244303)) (node (lf 106113677893777) (lf 106115624304800) (lf 1071984270166769830) (lf 3539273))) (node (node (node (lf 7231862348606289805445) (lf 3441023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 58827831877675) (lf 12396716465226405969936) (lf 1080995317913796782)) (node (node (lf 86321931657363) (lf 123159530176596) (lf 86321931657363) (lf 86321931657363)) (lf 93694038668630720082395158) (lf 16846151899) (lf 17114816699)) (node (lf 121506840682651) (lf 1135012671898730668) (lf 123710025179345) (lf 3522845)) (node (lf 3422871587) (lf 125907840311429) (lf 132506789159081) (lf 3359063))) (node (node (node (lf 110512261243017) (lf 105564391079976) (lf 110512261243017) (lf 110512261243017)) (lf 846771849111306380) (lf 5704933395) (lf 132506990739664)) (node (lf 100066162573463) (lf 35737953558553) (lf 53332555702301) (lf 69827243663455)) (node (lf 14966595743) (lf 69823216672815) (lf 6913024035) (lf 3375405)) (node (lf 55528357437477) (lf 1477224663142154308) (lf 62129722712165) (lf 3490145))) (node (node (node (lf 1433759) (lf 1523770) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 119311307530437) (lf 1859763)) (node (lf 10330428900450345582600) (lf 94905178115550791936065562) (lf 123709890863261) (lf 3227907)) (node (lf 53330676293661) (lf 140200551866527) (lf 1062977070778040516) (lf 3326269)) (node (lf 56628540153895) (lf 1794253) (lf 139104127639781) (lf 3441003)))) (node (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (lf 22542605918217) (lf 14832738445) (lf 69826438324327)) (node (node (lf 10403111059) (lf 109964048269376) (lf 10403111059) (lf 10403111059)) (lf 3959840787) (lf 15101272217) (lf 8389615675)) (node (lf 102814874558611) (lf 11658900734477227884572) (lf 123160269373598) (lf 3522835)) (node (lf 123705863905425) (lf 46734412161093) (lf 128108608659625) (lf 3260747))) (node (node (node (lf 40134925950981) (lf 92369177608216) (lf 40134925950981) (lf 40134925950981)) (lf 102816082665643) (lf 123709085556881) (lf 62129856946257)) (node (node (lf 117108525670533) (lf 138552693194836) (lf 117108525670533) (lf 117108525670533)) (lf 93696104730989123407757334) (lf 9224371956933029675162) (lf 68726792364093)) (node (lf 8117414157133615939724) (lf 35738356244511) (lf 123709622460577) (lf 3522851)) (node (lf 11208532131) (lf 1026932878649892996) (lf 7449976939) (lf 3490135))) (node (node (node (lf 900812294652502148) (lf 125355600674856) (lf 900812294652502148) (lf 900812294652502148)) (lf 1062952877763625100) (lf 14295916691) (lf 974899)) (node (lf 13745439023113) (lf 12953526455) (lf 68725718491165) (lf 14093884496544902398014)) (node (lf 14966579351) (lf 106115691405487) (lf 15772475619) (lf 3359031)) (node (lf 125905692565667) (lf 119310502125765) (lf 59930565189677) (lf 3391845))) (node (node (node (lf 2214731785) (lf 1835104) (lf 2214731785) (lf 2214731785)) (lf 7583686697) (lf 121510599237781) (lf 1040503)) (node (lf 119307280507017) (lf 102816351084699) (lf 139103053717661) (lf 3293443)) (node (lf 53330676293649) (lf 9371810785588751483038) (lf 1062977070777794724) (lf 3408193)) (node (lf 10847144907794660253730) (lf 1679437) (lf 132507057823949) (lf 3285391)))) (node (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (lf 101716168335497) (lf 53331750395977) (lf 13503584177088541573166)) (node (node (lf 1220629) (lf 126456722931776) (lf 1220629) (lf 1220629)) (lf 12282388627) (lf 6376104027) (lf 8255266875)) (node (lf 1286173) (lf 103916399599773) (lf 53332689952801) (lf 3424537)) (node (lf 8265006124671624773784) (lf 55530236715013) (lf 15638257833) (lf 3211601))) (node (node (node (lf 40134926082057) (lf 1277980) (lf 40134926082057) (lf 40134926082057)) (lf 1053944579064422562) (lf 132505178546321) (lf 1657386792662171728)) (node (node (lf 1677910035) (lf 139653010145376) (lf 1677910035) (lf 1677910035)) (lf 7010591510958326464662) (lf 53332555816989) (lf 14020088513050138345532)) (node (lf 4228128799) (lf 69823350956087) (lf 1013431976714698912) (lf 3375401)) (node (lf 12013854883) (lf 179227241021511) (lf 109412288176133265261609002) (lf 3211615))) (node (node (node (lf 95118293082253) (lf 139649252048936) (lf 95118293082253) (lf 95118293082253)) (lf 7449468971) (lf 51132995624981) (lf 811091)) (node (lf 18143619751945) (lf 12953526441) (lf 123709890977949) (lf 140204578824415)) (node (lf 35736342749209) (lf 106115691372703) (lf 1876069) (lf 3506487)) (node (lf 125905692565637) (lf 8560262142083443769540) (lf 62129722662957) (lf 3539301))) (node (node (node (lf 5436088337) (lf 2064508) (lf 5436088337) (lf 5436088337)) (lf 4362444817) (lf 990909030104334484) (lf 974903)) (node (lf 119309428072601) (lf 9224227824150619963546) (lf 1826911) (lf 3482023)) (node (lf 106113677910173) (lf 35738356260897) (lf 13208400242012121219110) (lf 3547567)) (node (lf 100617059377319) (lf 6241755205) (lf 132507057627309) (lf 3441009)))) (node (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (lf 1044936279962468516) (lf 62128917192777) (lf 140203907735727)) (node (node (lf 15944596496389) (lf 123158724870216) (lf 15944596496389) (lf 15944596496389)) (lf 1499191) (lf 14832853203) (lf 16980599003)) (node (lf 33537319477269) (lf 139101174472877) (lf 1585320401457250336) (lf 3195163)) (node (lf 2617548835) (lf 125907840344261) (lf 15638241449) (lf 3424597))) (node (node (node (lf 92919001325701) (lf 123155772080156) (lf 92919001325701) (lf 92919001325701)) (lf 103915460059301) (lf 1080987069898653840) (lf 1085498367919587536)) (node (node (lf 3691175955) (lf 138553901154406) (lf 3691175955) (lf 3691175955)) (lf 855785096552431766) (lf 53332555767885) (lf 139104999932092)) (node (lf 4228112407) (lf 34638576148511) (lf 6913040483) (lf 3195179)) (node (lf 24741763391523) (lf 1646665) (lf 16846282987) (lf 3375457))) (node (node (node (lf 112711552966797) (lf 125355869110316) (lf 112711552966797) (lf 112711552966797)) (lf 12819226795) (lf 1531274456545771540) (lf 2056419)) (node (lf 10330320810210796666888) (lf 1531963) (lf 123709890928845) (lf 140204511576254)) (node (lf 35736342732825) (lf 105015911309487) (lf 1603336999258325028) (lf 3506491)) (node (lf 30239321546787) (lf 8560262142083443769480) (lf 68726792429613) (lf 3457383))) (node (node (node (lf 14026940553) (lf 109963377180726) (lf 14026940553) (lf 14026940553)) (lf 7583637521) (lf 1540295950055653398) (lf 1769656)) (node (lf 7969822190145161576584) (lf 35738222026797) (lf 6510338079) (lf 3326217)) (node (lf 123708011454623) (lf 106115691421881) (lf 131407143526567) (lf 3408201)) (node (lf 127005875298467) (lf 7315496973) (lf 139104127393965) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p1570341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11642af4a6b8886117a534c6050c89299e1d98a5c94cb1914323840d14c716e41f64a618c0a1b3252fc40708060f5a1abc35706aa01a252ec38d07ad16fe37086df0cc616fc15c81fb0c4d296e1b4836b00d1296635a865308b9295e221848094ab152452242358b8208d2529c1d50ad129460e68231048d293e11881ba949b112427c847c94971a243674a4980ae06040994a4781661202522c61d0b01290e1e3847d0ed21df23d5c51d0deb1bd43d5496f8be61aea166c2cd12dd290633b888c947f285c3a780e4947b23ec39b4a3b8b4a1a0a51cc68f146f132435a47938f260f9247cca1711f20df2342c2d70d0928d62778472842f0aec10b82c0946710841e54967857a0aec13189669463289c4e086b4945f1f0c2904a2d88860e4c23089710ab528ae24885a9008e0f72514c5450a8e238a513c4c108bd289647c8a169447168c510c48b0d05287e329845e8dcf018438387031016203c373872d000202640b94a1d817202d44784a1b83ba0af2500c393140128664e0845e942f02f433b82aa942b0ed42bc47498e9201824bbc7d30ab525a60b085208fa725dc3e9471b92d21c6a38ec5d30d651c5e40687168df71bec38e47058e0a0182509c3b5142314fc2ba4a0f85b2240a506c2db1205282e1c683c8829b053408a473b8b2a19ea37bc6f70e7528260fd82b8940f162c2b449f1814227c2502c41f0a412476180891c8f1b1e341f2491d82be0df23cec91d0f39280e3e78738940314fc2ad49ff8d3621e24fec3930ac527ee0b680e093f3130c4f949f78abe195c23049f58726258a4f9c39308c527c60b089ec93df167433d49ed806e039a4f5c2d513d3123c33f49e7863e1b0a314c2650c511ed62d3864683e707cc15c478f8f6a1bb61f286ed0f1d279602f824e93c7078c19e82a893c31f2438d48e78cbe152c47386ba91e723cc38b49df883e0f2a4eec67503ce0aa2487c31d070a0e2c1ae890e93b7079c10849d991a21af420389a293af166433e47a789b2275a3b4c8230f4d076e149834d05e907660ec800503b50d2e030834b0e121fbc3b449d7889a11da4eac3a307d90ea60ea83a90ad5274e30c854f0b01274647b8812939f197c36e497d8d3625f23c4c43700d11b8e371878907c9273630589cb89fa1b424e4c53f0ab9271e34486b2934316e4314826704c20bca468c6c30d7e178c2f989a0833b19c419b860b11a1065e0cb806303391b4e221847e8da31b4c32486d0938b193c32a86ce9387099411149c190321e7e406879e937f19c41a082aa937b195435a49bb936601a4085836105e926ce11789b29373182c31b49b7821e25624dac78b07c926ce1af82f293630d941b38068935f08c417c4351869e0d424d6c4fd0d9d26ae18d86be93530d8c15d42b783ee0d7c15b49a785b616a44c949a58b4619ea4d1c69d13431a7c1f6499f89de0c8435f448d8866123429d499d925e204a4cdc35b06ba01a24ccc223035e08924a7c4c10a411f664a787d8932f0d3415d499583ee01a24c9c4910d05264614d82990011263e2a48566931b17ec2b44725902e1c924c5c5ed0ad126262e284b10d75261e2fa8646930b0dac15d49838812101c35d4981891e1a124bfc69b0d7525f630e86dc85f71a9c17d497b8d12177c35948fd91fa15e24bcc68f0d6925de3fd881a83e307340f8822092eb07cc14a82bc92e70d6436e435186a201a24b8c7d30ff61e824b7c1f712db0d5415f496b83e60a5415b49698f9220724b3c14500d11c9e37d87268f9f205c3e749658bea1af237ac6f50f85258e22184608e3f204438f49618a4224de49b879c92bf17ec35e495d8b3a1a022d0c1d30b42088239fc8110e7d256e21983de92b3113c04a47d1901a1f423a1c7ef0e85255e2c6867a92ab1b2c4a9c92f0f7d25460a68112929f208c3f9494d86821b3a3a7c74f10461c4a4a5c06107ca1c14408878a88cf1994233856a9293138c23949478b3219ea4a2c4ef0d7d250e34d86bc9283163433e493f8a3a24f63b987c78f921f1a49dc4890d0124e628e8815902a24de40b87c0926b241c3fa491f925e1fca410c91f10411f7640687dc8eb31bec3ac49338986059c28e49318f9a24be4118820925b1f744068826925713f428e4929904e1d4e4068752924f11fc492c827124720343d549218b8a1af248fc8230ed9247640b87149003197435a88011046204a48dc4cd0d692466400865c922f018401c8703101e1bf248ac4b10d611c3602b824e8de70184379870c9227015c034491189921472487c18700d11e8e2cc86f98be215a211bc6f90f4506c6127824b036208da485c16d12152436484837c92170df435a89098ede241e40b8814920b0b54481c4890cfd240621c853691ff114433548fd8f9a23ee41187d891f31db447bc8230e9d23d62d2867c91e720343b848f18002018437288110e0923be00086e98dd21b9a476c7fb0fa51dd637d877491d70d641b1832491d3205c3ce48e789aa239627283ec91c700041f286e710161e32470c4e10d75237e1118225035e081a46ec4390c891d26381880f0e91236e18b82eb0495236635188d78d4a0fb246ac18902f201a2469c31d03160e1a468c1e7058a15dc32c82a8919f19dc466c0bd0901232e26e88c989e20fb2060c0c109fe0cd4463c47f0cb60aaa25bc4b709f21472163c2c71061) (q (ReplayFast.packedGroup 6 0x130435a88190fa21e7c409839313e62e2c5c2845d0bba173432d864d088e11643c98b3103921bc25c9c5df16012e462c28581171f09941014b8d88c21e740714b8b8726156c32b845c971310cc245853a970f0b2c050815f13d92e1622284b916e61ad25c1c4f708f92e063d7875692ab255428c4b7b89821ac44098819103a1da43cf87c716f621e25bfc837063a21625bec74d0f41253e212816b129d2dee26084430cde13f4513847f019a14725bcc341050e2bdc4948a1696ef1e0440c4b7590d61654439490b8982242a19fc287068227744948af2867b0cfc19e86ee96e720643cf845c96e315045804b6f851a150c3944b6d851e111c3944b6b8d1e0c1c48d4b6984aa1e2a5b3c5410ab5278e14389e2969f0a1c05c8b4e96cb195c2bc4b638c361a8c36d4b618f1a150c47742e7851a0b9a4fbc7cf11d20e6c0e489f696bf0c0c4344b5d850e27725adc3410d991fae1a082e887cb0f943f54b59888a1172308c6110d992d5e0ac80b901c91e3e01b83c889a31e3c2684b5586b20aea5a9c4cb0bb21ac259ec54316792ad61548ab505552d462d9822c969f0cfc1554b4d813611825a5c4f70d9d2d260b6837c968f17b435d4b45885a14da0aec03102ba039a599c8750bda21c2430c5f51665217e43085ed10bd2d0e2ff85eb07d92d0619486dc967f0d241a38704967b07042ae4b3b8602059c1be4b398966147259bc3f307e2118a599c5fb1175126e24d87768977106c25f85188937117c1fb8460820b111408284bb1666126a59ac157065e0df2599c445092e117a0b9c72d02e52cc60e0854308b22462597c695068618343664b2d8c0a160a595c8290f0615d2594c5c50d752c9e1988af2964b0c7c1c54b23891627ba590c60b0cda1b2a58fc51f0c661b4258ec5c70a82157258dc4450966117a58cc05b03612476198891c962f13dc23f4b15859e0e2a589c2cf0cf92c4605b88ee961f0ce419d86ee961b14fc2af87d50f0a0ed41e44b0b939221ca584c3c90abe2c1e3e7877e960b17e42f383ec96071a5419889ac9603071c2ae408b8116031241fc16d02be20fa57fc44313f611fc57ec7690e251ff63e387fc95f70284261845e95f3098c1024af78d2a26b257ac5490b1a15a2579c69515d518a62c086290b092bc63658aef924a11f2576c4b3097e1e4a4d6c66f13592bae336860b0d992ba6377877b076d2b9e33a8ae583ce2b8e29f857895c30e4c4fb4adf8f02209a56ec5950b052b6e27d850112952b66018816b01cd2b5e16480e701c200c450e4ad580560842569c44708bd2b4639e8786959f0c7c55f4acd8bae27f2565c74d0e312b2613e8874958f106c4a54ac580021d141164ac38b2219f2517c92f0d9927c60b084c3145e27c2560c32b050e289448e4abf8d7e2af6361869d0d3e17fc1f64abb806e277a55ac1e315692ae650b876b06522ade27b86de956b077c50e4ab3872a118a558c7570f5e1202517c41f0e2e28ba557c1df037e0842556c58d0a9215ac2b4840907592a8e2c8867a951b19c415449bb8c4216024dac149011e03224acc31700ae091a411c66108e5205e13885c91295204621c8646901f0c5c386480d84621c841f6480b85362a341f64809886a020a403c6ab095d0bee149836305f520164018a970496102c23b4803881a102423b47fb82160d8417847f985260d8c3f7c6a705e51fa601e80828fcf0a6c4ac47e586a201a408582f08fbf0a6417c47c98cc211d23ddc24b0bca0fb23d9c31713751dae33b8aa28de31dac37847678ed61d9a37fc76b0dfd0f963dd83e480c31eec03040018f760002375c7ef0dd51cd640587348e23202c388477b90161dea148c81105211dde40889b48dcb2044372476390221d8a380c8110e011c0e4078702835b1ddc0d641418eee0502044c77701111cf63bb873c8e5720343954781901a1e02394c8170e511c2e40b870a8ebb205c3ae47078f921c1a3d7c7c90f5d1e163e487848e1f1fec38747918ff61fe23c1c7fb0fbd1d363fd87828937208c24d465d900e1972397c8090cb91cae402865c8e53200c32e45b78fce16da387c7e90b6d1c2e3f285b689371ecc24d43e58f220f92148c74d052106b639781ac82831cac0a047078e520502044c70f0111018638580608e071c0c03046ef8e0e0182000c6ef00011bae37580008de31bc400049bb852626ea060c677018126ce14989b2856f0a4c15b49bf850e26fa555c2d711e908d613082349553182c553c53f0aed2a961ac83889547110c05e847e8e131c2403046e58dca0002550c39307912a7e07880828ec31ddc3b0475b90461d6a54ec4050105246641189188fdb08c417947218d520bca374c10900021ba4390478b87ca18543c588110fd92a6e17582469533198c36f44a18942127436f4a97881a103c1254a958b7e1b7c0fb866305712a4e50c86b495230a4c18b8a8c951f0a4c546c6a904660bca545c403081a190a544c5f10add2a1e35485b90db929be1898a6e950b1414281894a9507116422e472d8e5a0182540c519078211f2396c703101e1cb253fc1d30add29f646d812a94f7188436e4a7983ce182c2bd49cf8d121ad2384c7ef0e110bde30e89cf14890bc617b866305e129de25084a305e929d602b812a94e717dc3214a71862229be1a983868b27164c30e864494db266c1c344598cae) (ReplayFast.packedGroup 6 0x182c0ee8926991f174c6478cc497a7182c3378aa717a61f74059882705760ca44e64bc7978e1b4a1c1c38304d205da666c6df09ee31f2665c28710cd33261ad861f0db9331e52d82b8998b174c4e44bdb97b6147265bc5d30d1232da661c8e914d53306436886f10e2174c5bd4cb78d6219b465b4cbf858e21a265ec5a9058619f265dc06913360e240a386de9973191c32282650b7218aa0cac195071132de305881311f62a9a5e9c4fd0c162a9c3f087dd0f5e209c5e9847e858f0b1c4324cb582da0b2c4f6414982920312659c5090d4a1b7a4e8c287060627744e886b4809b013407f4cb181fa006407f4caf803a0ec2656c4cd14d532ae2648938995324dc28c4bd5804a00225a5c5970d012bc61da866f09fa2f54328865715e112be2208653169612ba0ddc25f04c606ea653c5fb1285321664282ac994b1a2c2e686b29947118432b855a9943107c28c4b618a822d8262bc4bd18ad327e32a86b2993b188c1ad86dc993709541288576830f13c42f986c082ef061c0bb80688f13164c64c878897b312742508bd90db529562c58a549933187436d81510db901be039806f0a3d325e5b2847c821b04342574c9593ba079c32c85768ba31a2c2e886b295b7172456d4c938036012a648c18b0715323e3e989c6991b183c4a54c8b8df6039240bc2810bb2205a373c3b5090505ce373809f02e532260f181df11e12e565ca80e4990f121433d4c85841e038a641c38d00520f72640c675017a0ed464084810cb6195c1568bad0af1320633a87b10f5a1d643c182ad0cb215e263fc59118e92f8e1648be298fb05b463dc4c10a3929965d0870480fb122c21983d707be0074024807d171214e424e8a6498f305b44d680e518ef1bec4164c758c3a0bdc52285870aa2098c1014c738cb61202638c6cf12a61472637c5cd0382238a636c6cd12520aba635c675017a0ed452b4c6981c6319e04d80a30dc931962f285f707d9318e19a833305921d6439e82110392070413d8a1d0e0a2e841564c61815a11e262fc92f15d531763b48a56960f156c58383c6989b1a345268c4d0d69316e0de821e98b3167c3404c578d1a1ad262ac7db18a723a422e4c518b321a0a60fc60b183d313e3588c4d920e1ea260bcc170a31312e27f84f9129531263c187a0988f0b4c47a4c45890e2692621c4e30a692616331814f1309310633186a30d4a0aec15c850f018a1b84003857d040a16943134a998286051c54c4c3f830e0d5c1c24c3d85a630ee2cf867c98730b4c5ef4c37812e040261ac4490a0619bc30583b515e130ce19c833b129530b62d48c2c985f17246174c3184e2205c4a58c2f8d161aca616c4870d0130ae3068609129528c622184c1146124e649c86b4985324bc52548f386fa23cc0724c27883e26e2612c0a9184702bc004491182c22442610c5970b0d2df65be83cc97b72f6c3e0470d8b3e074c112870d0ade00740254c1f95d624b42bd4c1d876a0f2a60dc7c71502117260cc6b1102a146260bc6f508f92846336860b1421284e337860b14253056525892509052ee62d18bb895332a6415d4c139766120a608c6c10cbe15a2607c41f0a3d303657586510ae9302e3198ac70d221b325f3c7570ea61ebc4138be6981324f428f492785720af419480b3124e1b422f3c54907d2179c603caf517c32f842b34bfd8bf62ff2602c4bf071e12ec49bc93708b9286e1428a1a97f31a445fc4c03888611f2600c3c70aea2ffe47d877c97fb074c57a4bfb816603fa5fcc69312951d8e3828763061d2fde0de8bf5805208725f9c47d17e3195c2ba4bef89b211ca563c425158d2fb605e8a170cb611fa5f5c5990ace10043234be996921db43b4892f17cf11fc32989ac97cb0ecc2414be38cb6193455a4be1804a0eb25ebc53f17ad2f7e2cb867c97bb13dc36d49fb890e1cea3cec79d13f5216e55f885a97b723a422f47d98fb215d25ecc35b0c4d2f5e3d487ad0f9e1d343c1855f0792083c2bc4bd58aea1f843ee87af104e11f45e9c65316612ef626e84f117792f460c3838a979b2f345e7c6bf0d861a7c5824bcd89ba13c458283ed0d3a1af25e5c6310ab92f26221845f08fa2f1e47487a8978b13741f64bc38bc60fb24b8c97108b92f060af845f177f1e7407048e58d861a7c34e88e4977b1a741f64bbb890a19fa57ec47f15fa03825dcc48b0cf52ede34d866a976b05840704b9f876a2e7a4ecc5ed0d7a276432f856697671ebc3f047c58e9a1f125d8c5490b09262e2cd898a975f0cd45c0c15b06f92dae1818866943302842668a1916d528b613182650db91fb614c87ec932f0a6c08782f48e03285c5c0876a877719ec2c885a3077518be167867e82770e4c29f8673076a28b44b1879b0f4223ec3a685750c5e0f1a090c293132d01460908123027601443808704975b1e0c3aa4bab80460eba3e4c7c9080e208a5d4c02b013e039a5d3c6550d992dc62e78b70974b112422588e2974702ec05b88f097430a2414586e4973f19d45cf86590cae27745c0847c973f19d40f382c50af21f8c3f087590f5e277432d847c973b10c45394b9b874215ac332847497331eac3b54b978d96247e48f8636972b1c5c3e1463f876a19cc1e483cb071a10542b3863f0a7a18142ba4b8b863a0e1a40dcb930bbe23b440d86b2966319bc27e86ca926b1acc49a863688b3))) (q (ReplayFast.packedGroup 6 0x2fc63b488fb17e212020fdc1fb0b1d33a61c9846099c70d3414982b89833247c3684bb1815200222c7c58f1761301e20f86890ba630625cbc6890ba6131425a8c2b172d076e1a686a103b527e62a485810c520fa42dc8c06938730f44384355938627e41aa8ce3108533965ef887299c7237c4a1435585860d5433e4b838faa25863e38c0e86ab0b2c43489f913860b0c1aa896110e2174c67184c9106e09d45c1496192c227e2671c689083e306627e8c18997713044364b7d96fa11725c1cb7f187e0e2a4b0c58d12c12c6627e8c0e86ab0b2c43489c3058621dc65d869d13461a8413a8b8310b20d541ab831f0bfe2c6265dc2c30596270c4fc886910ee237c439894110e2107c13a8859063e2c9435f86bd187e10342f5883707da1bd426c886c997324bc4d64bdb8b8a175c5ed41db862a0a4c0ed808f0575324e19084f10d85317619086bf0d7a2fde26e8b04970709d45c1838497b71af45c1c31f10b127e64e182c313f221ac42182cb10d22854243886d0cde110c589859d16ea21c4305853f124e0a1414988670d2a2f6a50ac2c30cfd27e665e886a938723ac65e886b058619f4475859712c3237c43948eb90ca0b2442148df8c162bc237ac16109862584315c0a113f116fe2a881f50b0516f6210851e8b6f0c5c08781308a5f1bd4241446f8a7e285206dc0db188e32fa232c391072e238a06fc53f072631ac06f855e859b0e4c2af421f89fa26b4329847c81b7169406a8cbd05861a0c5ef8c4701b6087c3208645080a10f40328464843f0b34323846f00ca099410f446f8c560fa421e846580fe237a166c5b90c7618ac65c8065043f270c649821e81bb1a2436540db81b6087c111801b0096019446e84390c5616e432340db997214bc21c838904c6081c002804b1331035606a82c311ea21d206ac2c3187621c406d8cbf01aa036c161867f059a12142e98bdf106232f4435887310de14fc33983b5083e2fdc3ec860501ba2d7c43386a706c61b7206ec53f0ce621bc20f85d3076a1f6430286b30d0e194c36d80dd17050b3665e886b1062035443685d305862f7c166887281b70354161867f17be20c465e8ce30ba6036c242886d10e621ac166ca010ce604ec1da87cd01a2317206dcce310d6036c43742278c0e089c2db40db8ba60b0c5ef80db059a20dc17e841f0ba60b0c18988670d1e1acc4398673076a2fda166c2c30ba6036c41b838b070a0d6c0bb40db99c20bf4183886706a60e1206ac2c3187621c406d887701aa32fa0cbc393083e2df44f940d58d360b0c33f8bdf106232f443588730a7e19cc1da819709ee16fc166886f0926107c23786bb0b8a0374241847d01aa1df43bf8b0711f61f3c1c883970aea15e44e48607033e2e9206ec86f083e13dc3d687690e9a1efc60e80dd181d065e65e8831058618b44358bdf10e60ed4339853f0d3619fc36f86db06d2296c30286270aea0fa42de85b90fb61f8435d86bd11d21e143d784650cd60a5414b8009007a035452b886d090a13bc21d88eb032e015404140d581aa034460e813b083e21b4296c48510dd1196258844108ca120443680d108bd0b3665e8831058618b44358bdf10e60ed4339853f0d3619fc61d84f70b7e21bc20f82cd03ba15e43f087850f5e307406a8482859b1a6c29682cc8b7f13dc1da8673090a148c43686bb0886171423e80df14010b3624982cd0a1d14b61b58ce4859b0f9c1f584d90f4e1aec1d7860303a2007410e41958a52149c04140df8f5e1f5206dc2c30c5a20c465e82cd032a0d6c1ae887705862f7c61d852d0d360b0c33f8321063e16fc437886510d621cc41b841f0a7e19d406f80d101b60ed460e877d0ed223ec65d40df90b2175c437816110e619d429f869b0c5a33a4500886d076a037c3f085750c0a1b6c28783e707d6136430186ba81bf02f41da85d70cea107c31689e10f0a1ebc06f83c7119e120c016839109ee272436d81c30c4e16b45d24ce98cea14fc3e6876911f60ed405e8cbb8aea2f76241860517b916fe242886d10d621cc41b80a102750656161867f0b7e0e141c488770d360c8436f8529032916fe36285bf13fe21da2dfc62d05862f7c36f86dd0c4e0fac2dc85bf10ed310633a83b5017a304c2ba45bf858619fc35d85230a1e018c65d42cd859a310433f85bf059b019c1668cd719cf0a5c06245bf86b216fc2948aa4832b0194033819499cb053c15f4c4186b219f41c48a9918820d641c48a990b7e2f7c4b9862707d6143a671c2c3187621c2670c41f1029250e61c88728fb31f6431b452d8d362f7c33f88f512861afc1c58385081a14b40a28ce117b20fb2670c3eb0b72143c36d4cdf8db605442874bf78a7e204c40c88fb0f021f442bc83cb198a07745fb4cdb8982336c5004a5991d2241c52c47e7821e1f9a66ec4ed09b60fb266dc7d30d71336623a8473080e0eba40ac1610992148440a86b899af07dc1b482b899ab2ecc24041f3852a07ca5b2cb650901334e2e28566860b21cc662887082930c1442c408f811e0522660ccc110e93346245886e999f2094142872897b71ca44128b3097a719b419c86130d992f1e0b384c317b5034e33784fd01a5036605084cd1525034e2218bd301b2034c5e38a2692f70c2c4bd4bd3898214743df87c10ed223a436980d114d50ec620483b0924f110c33984fd17a6) (q (ReplayFast.packedGroup 6 0x170c17c814b048a073c52881f1037a03f41d183290a220f4c1f0884d109e2154429885710a206cc4988cc487c3012c2438a150096121c00289af053221241ce866104620c5c17985c305f2052c12281cf14a207c407e83a30a220f4c01483290aa60d340de887910ee21d434483e103662bac45943e1905a209439e87cf10e6084466281e711090f4e2718532874701fc1f040fd862e012c243839d053208c433082f3048a03f412585c503e206bc3328a51000a26bc2e188490746105420283ed0b720f4c2c483e1101211a22cac92f036511a619484690b070d4c1ec455390ea11ae13e886888d321e423488b5118622fc27e860b183111a64378689135a20a43c88873137221d21f0c35107b317a443443d387a6160c1de43a387c20f642ca83bc83e30c5c0258487073a0a64118866105e6091412340fd88d611a4099404b84620c5c14c804b090a0e8c33082f3048a294418b8005135e08c414c804b090a0e8c33082f3048a073c2e186650aa607c407e41cf839e022c126455389c612141b283630cfe235409980ad06a60b720f8c2310532092c12381af04cd03f62d58c8680970a641188005135e0c5c02580ad09120e8c332866105e60be412285c303e2092c123808b037a06bc48289b50ff626c41a98a49030213b407e80fb07da0b0c01485530bd2224c44c888f10fa211c44b841f076a2b423fdc48904ce16ac33d45c3853208c418b82f3048a00144d787ba809708c400289af062e012c406805f0f76170a3efc33710c9170e02583170fda08c41788661000a26bc40685c310d2017c52885e99592210a2e1c805024a0e1a2b2c8c50366230a23bc80307d906ce34489ac811717a4690404b848a0a641188005135e0c5c02581f1009e092c12387bb0b8a15940d781b30b56154c1f684ed0812170c202806500c6020c0bb808b04ce0d8c65f83b90b1218140a9884310ea21ac437841f0c6e1ffc37d827d106621f405e8d0081170a6433086a7073a11dc1b8867901160af22e1c3511362099c176812f028a066a133c9a104cd154e2dc826787721622122c231000a26bc18b829900be015c1f683511362154c3ef86a902961ecc1b881bb04ce09142e141f1846200144d7831705320734528895900be0fb42a987df03762112025c231000a26bc18b87fb039a29444ac805f00960fb40f887df108b052c03447fb846200144d78317108a1fe43fd834d06be01a402b89590f7606bc0d983b90b0a345c564889b91262264447889b11be225a422c005009e08c44d783170cfa0b741c0835100ae092c3dd88450105212600289af062e1a842778b430d812116202843a8f77092c2fb87ba905f21344248855108a214441784fd076a02f460a4d218bfa0fb268bc84d1092345c428439d800a26bc14c83a3073a0fb42a986a90cd5336643a8aeb10e5153643788770d1221c42b18cb90f9904a6238812908e90e8e1188005135e0c5c14c8d2119b2073c2a681bb1a460e8c1f685e90fbe09340a589129a4715340e784710ada13b42f483ec99b308c400289af062e3364691847109da04a43ef83ec9a4708c418b8005075e1024205824a9a4308c400289af062e2034276805f08e210241254d1f8ba6158a1cec39d09da11c20fec1af036a07f44ac87e49a3b12441dc4d1b8d36103635e840d0d7d346632486b2806b00d45194d1790a6237c42b4a8d86822a324d7c31702221aac4c889ae93ef028c4fb4ad381362b4a3f7c3530fdd345627489ff0d7d344e3538cc89a23191420286409a1f0174127425b8d9e096c3654d0d82d600c407247df8d521f7a685c22f048d3426355811105e91c862dd8720830f1af40c384dd178530a65a48c290ed9341e2ee894a9a0b1a2465289c70d6a1774681c4b51295340601b80e499ff13240b38cfd89fa31c2396c4cd08862a4a101c5870b02197c2a88973193a080a0b8c72d02e133ee194832b0dbe1a9c4334cf98a7e19c40f385790fc61f743ac882719e327144ee4a4f853215440e68a4e98c7079c33a803718c6079c33a80370eb21cf44ee82af13b60a240e4827b04da2872596c1dd165932563c283c6990b123c16d8a3a900f04444034c3f93fe136435d4bc181422f02386c31d0e19274633789d097d717bc5f54b9f858a2e7a5ecc03319e12a063528bd88ef7130434486b5102624bc5988769088619bc27e847d10321e7c22e881d0f8e2a044d6825b0da604fc28e851900ee1bbc3bd83b707e21c0c3ca860b084d30c61408c3097d30b246424ab585922ad2386c2d70e19274627e8be88c9b0b144e844af8c9a12ba10fc66f043d2f661f58bd8986b0c7461f48c78cee231a5f6c67717d91a6633a8c94820b1a640824bf18ce62fc254cc69318691f9618987e4901b0a644064a39860e28e21b5c36b153133ae2fb89e480fb168c03e4b858d1a2e12532c2c919d5281e0658cbe937715245034861860621da42fc86110bd153e2a789ba9013015c404402b806200ac5324cf7942e1d643974bc1899a2f02568c9db15a20f2a67ac53f08860ed41c98579189331242304cf398a61dfa678c42102d60f2c565cacb01c933be11982f88d0b167c3424ced8bd61af25dac0bd17692746347832b13a133ae0f38c809143137c1f6424191be21aa089c8df1141015602a8003004a006c11f824105ea020c20981270225) (ReplayFast.packedGroup 6 0xc2441b4be789ba04b208ac115029604aa12ec2c105e609741024bd189fa2eae0b3830d195520d61be827302ce20d22dec323119905960b285bc82c709ec587415582aa058c3774b8186762e02594c4fd18052a0e43b830b10b10bfe43382ff10b127ce1c987cf11d22a0c4f94b1582b6147249bcb6b10ed22f627e84430ef6210445288bd02ce130c1c989370a3922be4578b0b8d1233fa57bc4fd15ee24943694b018fa6158a568cad105a22f7a568c2d510d22b0c2f44abf90b209d443a4a9f90da21ac4218877158621d42a8841f10e20e4c13a8ca910b212c455f4a978726314a4fcc443104a20ac47487af183515462c689f881db03b42a84a2f814e28ba410cb3b10422c0a2a8c18112cd07fe2a881fe81f719bc43c403b815600ec0c080fa94f71a8c53d4a8d8052025c07c4a77831a05ec03448b78cde22da528c77f078d26360e9898c949f06040344a4986321af2520c69b0db928de2778c60945f02ac00441ff83fe16120ccc0650331285627b86e0940719b4338888693bf19bc52049c18b221a0a4dccca516d1230633788c0936b0d8c14982c0828704b4098814300f6066a4d7c4dd0d7d17e627285f8935313ac2fcc5f912fd0e9627683a493070a4c4d44959816603924a2c6a7052619aa423c4c1108d24c630f806891fb30d458a48d38c7225ca466c9ff1289229e45384e9107922662588898918b04fc07248c18ce6230245cc0b3116b077419482be9163023c17a48998b8a25fa449c69b0db52236594855c90af19cc42b487d89c2213a431c4b108f111b623685670a960fb242fc16d18120df242bc677110d1be617b861d0562161a324c1d30a921be2251c649146d0456095813309460452429c5fd074d0e9605783a508f10e9e0eb83a70add214653b83ec804711c40118472909f11c4239898317552126476855a908f11ac513484580fe088a253c4a70cd5175e32585d7160120ce1c68cd29037280c2af480d90be218c2f888c290131a8436048058a3a0fcc28f47ff85260af23fdc59705b624ea3f7c4fd17cd1cc616986808c9f1cd458741cb8022245a000c0010e62072a312c3b508f9170e2ec86b88b133224156458387e6252a2a9c1e71551153622184fd178d13ce1c985d308ba11ae4e086b0870702cc24143818616206a1a7c16f0de50c160f381f085db074468742af850e2a32134c53f076a23f4500421780520394059821684971ddc13582770e0908c614580b50559073616b81cc83eb13a435f41278636049a0e7c24110dd044e45c8113116107361898bd106a20e1207ec48b077103c620f863681d3073402140b187aa210a021c317046207d402182ed01fa03c419487ed0d0e0fa43fc86250702012c00289af039e0a641238a97035e0ae41608269016204cc46a8231048e06f412585c510ea03a465d886e81d31ac440c87d1060902c6002800701d202c207ec5f7049503c618b81f504620bb452887f900860fa41c08005135e073c31280f1055e03f20fec5d310e103f642180fd03fa21d2078c34d01e103f644b80fd11310bb602183e907020c5c00289af046207d40e7829905da1fbc12582470b8a17dc0de862501e20ca41a7888909e622121a7c87110ea21cc43c860b139219d43448a2f0f9903c6118831703ea091c0d780430496101454b804b000a001c1c182690fca05dc041813301e202c2176c34f062e07d4176434f88d6010c18b823103ea092c2fb887480870c5c11881f50086092a176ca511085010e0fa823100860abe18b81bd048d010e157886905da00144d785c5062e07d4118880d06520e040e782990fde010c1a74533898232da279c887111a33143448c5f0f990d3e4388b0b0f9a24bc43988790d122baa176c005135e0fb42f28874855f00144d783ed0bca21d418b81f514a20a9e13e884283fb0dcc07e887283e30abc32782a6839b0c5c11881f5048e0734021c1f110860a6411881f5062e00144d781cf009607c43dd8043069e092c0fe87ef0aa2001c64888d305b20d440588133025612c417689a115ba013c041866b082a1104438886d106221ac01b839316f9010e18b823105321fbc1c080430d1221e2021c00504620c5c0fa89af0f7621d41a7804b000a001c118831703ea26bc1c086ad09e604cc058824b008610141c3838b153e0d42021c34f009600140038231062e07d44d783810d5a13cc09980b10f76092c2e281fd0aa20fb440685b906a2010c0418add0875010e01480430b120ecc43785330efe277c4354533920e32ec35844f3952e13ca1a7c317000a26bc11881f50f76073c02582990fde0e040c5818302ee0d3c3f68687198220c2234c2d9016107360fa81cd062e00144d782310f760f621f0c7d10ab90f5643482c510c90f4e1678ce2870300144d78381168621da1d1c44311990e7632c864b05510e0643b8317048b1a8435e41f5800a26bc18b805f048a20320f8c1f5149d03f607e8878824f1a844a240fd8d122bac412827d0f9e331444a404b853208c400289af062e21240258487073a198417982f9065209140a581cf14a207c40de824b0b8a27ec07e8127024a11e41c6867f0cf60e041d183d50a2214c42a68878874726c41b1818105b903f61188299062e012c243839d0cc20bcc1228a510b86160c00289af053221240258487073a1984118831705e6)))) (q (q (ReplayFast.packedGroup 6 0x220432a89dc83fb20dc43684fd03f922063058aeb0aee24b434c41fd910220f419b816503fa22d443b84c11496209441588e90f5e1f1c43988750b22110c448851908ba2ca420a8a66916b0b1419b8571056e0ef43cd87bf10ee21d426084431122146422e85a3082a2972457c695055e24a436741fd866e05940ce887710e61a242608a4b104a241c4ab81fd0d6122b64ab88729157197442c88c910e922a65de88d0910313f444045778ea6209c3aa878303ce15dc575489d904e3362440c83d058a0cdc0b2888110ce0a1c34a86cf105a1d644ee889784fa222e4398aa310e9220618d86a1030e17a242ec3b90755067619b860b0da220b441487590f060672420c29b021e33bc1f6483d803e219241dc1e7154d20e60f382ae8e972e9c15445e180f20184605874b05050b460e482d087cb01cc29043c187ca17820b2c48902c90e0e0f3846e82cb0594437434f823a117210fc59913b1059643488430706007c2488165043e0f0419b82c5069d0f06445868917a10d3e44088af02ce130c1b788a509fa110c4998b9f18e21efc3e086910d2624bc47486d1069e11721b7c30d112d087e41c883d108220ec19b856482cb0f5468e8491106e1f7c4408167116a227427e8b9f11560eac454885d0eda1dbc3b988f70ed224bc3e787c7018226b410f89c502ca147c1b78651078207242af485d82ce2cec1be886704e609f417e86a110ba259445648b5906a1dcc3e388a389fa24ca41ac16716760df443382fd0d4220d444dc9650bd122060b3888110fe130c27e84430a3a31c43df87c10d221a4c3b4892f11d22ca4368845d076a0d3e13e838f16d1056e0ad834e912f24344e7438389120e0a44ac021075d0e0e1c1886e90931abc22e43839086007c1c1886909222194424886d11230cdc435856510ed0eae2c683aa9093219468e849110da2124446c32310f709cc42c48498d5a0cdc27e844310d62e7c54f88728fff2b0c2a84383870621ba363c11117cd06be2c28581035e2e3a1c1c01f0922347433c88690706210a203c31b030f061c35f438390da0e0c3ef83ab10d6101c2b2827310ee19761918858880f1594438840710ed159627e84c113f206ca203c4070cbe1a7431488cb11a1101e1c9844309fa1afc35e84b10b8a27e422e89ad07d31e843288848875715245c88585000a06bc55643838fbe219427e8873173e21aa1b7c2a9055602fc64443278c0a0c060ee858685a30e6c2af42b791ee24bc67842b5866e0cc443d42b3906e2eac43b4285815a28d20fbc5a703ed088e0208872843b1da41c188b4843311bc1da8c12842b0c6442c4175815a05d20fbc43707bd007e00f81d585aa19fa0e7c4ab08a5058e581886682ab09b40aa816306f906d61808866833314fc5c9417589de0c8c41186c082270a4c0da40f989f62ce200fc01f10f103be5ff83c8803f007c43740eb88860e4c6248a1281871e0c32e401f98360b44568801f01d625d44348873091212445178102803f12242488c1b05a22b4400f80b3018603bc07c8897111e226c44884fd076a16943698999044608943d6800903ba07543c18ae3112903e656880f902ea21ca07ccad110e6007c07780c3016612242488c1b05a22b4427e80f9113a237c1da88ad090616943d68999044608943c1800903ba075423788a881f313f4059849105a21b4c3d689230f06209c5818867052603e415c81dd0cfa167c2d281130a7e249c2bc83b5114503e616880b309fa1b4c49188271606219c3d487cf01de124419482b5139a088c4d686510d0e167c2d281130aca228c1c9855b0636248200fc86918362b4400f887301f205d62448491020721ac436883709fa30d207cc2d1052e0af40fb8c5f01f2086433e4041848221d200fcc1b05a225d45688009007e21cc00f8c1b05a203e4020810305760a144338695091230ec438853f16062094394844310d9040e0a2819906dd03b618088368083306c16880f9003e25d456882930ffe259c03d80410012122424880ed004e08942cf85a507560f9c1f484530aaa19ac35081cf117a22b2076c489092206f40ea887110d621b441b84430157130c4b8404180120bf424484910082009c112859f0756101c204824f10122a0a020c2150cf9007e568887318360b444ba8c5318360b444ba82b70156219c020849115a203e40a980ed02ea0a1433189950d8e0acc2cf85a5043a044c004853f037a0cc434a81d1003e13f45818c71105a209425887610f9e0b8c0818131111a0c9a089c113117502ae168800905fe00fc05581d103ee087215bc2d100820adc4b5836100d1317e0208c5e916b24bc45a4bab8d122eaa45ac76911f611f432986570d9e22d42bc40ab807e02ac02080f918bf05d4034496b85a201044b5899502ea03e4629c03f00110106020818101f1293e0ba8a4e932b265415f46c78566088a2bbc6510d8e15da4b8c53f072625c42af4c35876a059c26187ab1651306e60d886e919325942fa869d0d3e23243614c1b95a221e4439884305aa1244244886b048221b427e8443076a21d423e89d7182b21b44388c0987262f5a57cc2930ffe2be415d416f8d1213f44e78939189a20740ad816f0f8e252c20b851894931a84524483d891220f212ec37d04f605c20dac1b504b929d60878a7500d106d616081b505e520d641a88591807) (q (ReplayFast.packedGroup 6 0x210a446c01f111a21dc418889110ee130434487c1120e0dd435a489189fa31f2446c01f106205b443b84c10d1233f2162c99d0d610a16162828490c7107c37a43e587ca109e3b987c702da203c21343e58ee21dcc38b87c707ca039a009c01304fa30ac1c7803890b708a4385480f8a020b1463887c10f2f23a450f44278a4203e43b6876f0ee224bc474871701ce118c50f8b37084d1d9e5d08ab48e931afc350885a884f0f141fb84268d8f01c407246118d2a1a44349830f0ece1e4a213c4270f2e1e543bb87030d221842131c6c7003e21bc3a4884304c6005419b833110ca219c169831911ea1d8e1b88858802b0bf4421816d0ec620dc00a887506aa228c49e837c802b130c050816d0c5a036c1be876f0ee21dcc39288e90e2e1f1c091801508c51d8e17e8843063619741b8816d01b61d841be42638e92210c00f826306520cdc198886510ce0b4c14983f58d4222c415d426390de1b1c3a4884300e621d41aa83f5106e028426188a30f7e1f2c3e0892f0eea23a4131846305020e343b1887115f62c6c1cc865307ed1d8e2cf85fb14fd0fd643786c70e92210c03988750ec612c425f84b307ea1efc3e0892f0f9e09c413c8281110221641fb85010d8219443688bcb10e10fd643786c70e92210c0398763096612fc258811710ea05b441e887107ea219c57b80bb101d0fd6437887506aa05b435682df10121714431876d0ede1da449787cf139213f4221847f135a147c36880bb0d2218341fa486382da2d241fe8279104a0c3c3e78765163a1bb241ec84310ea1b0441ac27910b1203e13883fd0502252c41287cf16391ffe27e886e8ff7250c43246c183a61b023b1c11710ea0d540b686ad0ec61efc3e587c1125e1dd43e78279050221640b182df0a9a14043688c710c1618c432888730aba2ff4438476382da24aa2a6cb4904e209e43b14073830e153200ac01500e50ff614083fc8e931b1c4378749111a15323ccc0a105961c5438b872511d21dc4091846306fa09b413d801507f609cc02847618eda24bc0b147498d8e21bc390854d906e02842a647218412061c2f446ff8ee61f1c49541879152061a363c01f106101ce231852101ce01cc59b83c5084e00e437f87988d83167c2fd8c108c070fdc01c86910dc61bf22f0c6a113550fde36683f70d9d16ee03780e48aef16642f885690cbe101a1b7c4cd06dd101e40787b284cf1a84203419b8222099c0988057033509262f58233049115962d4873085071d24141441b897e106c290443f84e222021fec2711102140458f43f78a0230aa1f1cbf9129630ac2a0870a848713c42ff86c0828b0444133813100ae090c0cd814505e10a1614286cc87ab2fd407343a587ee0ff42b1424b85b631620adcbaf0495007e00f887882070c9c36640c38c1623ec4978c0c803f007c437404b8a7e030a023c44d17dd007e00f804b05b630b43fd82db0446169449d401f90da21a4025810310ee1304344801f02b620f419b82db09fa110c2b281b318e220940a988e910d6289c0238c3682b712444488864820721b4434883d066e012c16d810302b620f419b804b05b60f545a583bd106e0b6c51d831b074a219c02385a914562bdc1ef80b3080210fc0c080fe87ab0b6c24883a5906e21ac32e831b02c620ac3d78b29076a21cc561837184f221d20adc83d066e012c16d815b0207040c51d8b4b10ea21cc4e689531145040e261811709223474081886b10e6110c45187ff0f822a5c438415b907a0cdc02582db02b628ec5a58873106e21d41de822309fa273402385a9145620ac1ef87af080210fc369818117f5056e19b82db0922347441b886b02b61a1c4d6882b0f5e2ca41da8ce482b7110c27e886b030e21d4111841f0b2e1ffc4388c05072632a413884b109661b042e28c190c0a18242c087930a7a056c5c1855a858b140458a42858a4209542f0426390b2098c41b426786361b1a131c16706120df20cec2c5066e0672025c04b10dd06762bb819c82eb20ac41487af0f0605d2126c9bd13b907f614d866a82eb0ed464b416589fa3282025c8690096210a0a5c8130d69012e00f83d50296007c0258865066e05943b6892f036621da0b2c33710ee107441b404b8296007c432833710ee012c2ca876c809705940a5801f03fa219419b88770d12045c139804b10ce0c0c1368b8104f60a1c19b816309fa1c1441688af0e3e1cfc3ac876103be26fc17082e3017e05d2025c68910b206cc412890700960c5c056826308e611d425884ed09b6337435886a904661714420800900ba0094126426380960c5c05686690cc21134227822d00120e9402e83ed04660be446d82470b8a009443186b0845b012c18b86690cc21134227800905e60e9411983ec82eb04241f1822c8297210c00f83d503fa059400f814b10ce0ad40ba8821106d05d6142844d04e621645a181748297219427e8337029618543b682b7112d052e43286a1050a28dc277831b106a1994334844d030e1b0443a8b05134210240ce860310e61c842dd82f902960dc41318add04cd20d61428175089a2d0a30ac835106d10760b3830d06f90fd656386150f161fc420e86f287830fd41e041fd83fa21a245ac39319e60f1a440cc2b17f21b320fec84302ca07f441e84fd10da2b2426182c5066e059c5518873056e1efc28e45778aee) (ReplayFast.packedGroup 6 0x70c1fb8599002221ac2b782fd061a2dac54188370aee03a42f881d70012160c1af8361102201a22c1c2931a12191c216880a8adf16640088873076a00dc34483a7106e15bc13988590be2191c32084150c0a0f2c56f86cc8adf1664194833110ce0a4c13988590be20c5c54886471a1210b41f6454d8b8a271a1fbc87310d60e065328864838702740e1886a826b0e4c22183b507921dfc47487cf0269070e0e1887284bb00dc3b6877d102609ec59a826d079a273c6528582838721c41c980370a7e1a2422a8443076a30541e48a570efa1dfc47d892f123227dc2378bd3034e09ec5d141bf82be02841fb819a813b00442f48455070202742b78b2310b902762f483810b3200442cd88731062123c62882d510ca02742a6886a813b079c418868901a200442898b9f09ee140c04e8837030a14d4258887b0b6e097435a409d876a066c0e181bf10260e541c7809d11f628a42bc43818bd200441c085911062123c33d454d8a9a16dc541454d802210cc41880d10a26153441b825d030a273c2588b888a9b133416243818bd2166c344801101a21534439883110ca21c429f82b7070221642db837d0b4e054c4358b890b4610cc25882c48b6f0bf41868b6b106e03a40c28a2f087e135c273842707da0024119805d0f75169e06882b70022144c1c98689076a0df413681c319f209ec0b8c13902e1166e19b854d10c915be418848f05aa27022a6c011095f27ac41843a782be13343cc8b8684bb204c40f892f0eea097452542018ece1c12046c0e90526080415888d51a122a441f684e700be17f41d3843f025e0234004445791aa04ba228c0fd0aa110fe0748133025a01740878008884f135c27383fd90821aa41f6425d84da0df409c825c856f0cdc3b688f711f60adc182847b15c90fde38d80e086df057c1b742e9891625720f6c909033503c632781ec81a303c416580cb05860dcc503884301b632f443a886b17be30f44398871076a04ec50980d105d21f821fac5d307261acc40c879f0fa2328a1f2c4e50d750d3e2ad8ca30cb2195c1a782e28387110c0e1430f92f6177c40c87d114010ba63d78a56850b166c2f688e70acd098e21683ac849323ec29f8ae31436246211dc4cb1509072e2478c58838b25ec2ef81c71601070e2668b73033506fe186872c8343169c4ad419b861a246a0a2c4430c49050e2f688e7131504d64248a0081f312e435a40f190620b0c4f48010812b174c5004073876a295c5d9857a80230044437406f8812009a01cc1690e09005647b892f055e2cb43664013821e050c2db809500be1984228884080230dcc362801f111a20c40b6856f10ee098c0df81c5002a01cc43a801303961db43b88773125e1c5c3e380f9083603c40738011007213f4037403987ee10fc34885010dc6303c37e803881e30dcc362801f106205b4446856f04c621dc0df81c5002a01cc43a801303961dcc3e380f1084a1ffc28f40f186e61b1400f88310146026c0b6888d0ade098c43b81bf038a005403988750026072c3b687730f8e24ac258841b01f224bc1fb869115da1bc40e1883d10e1004e3628373003e15bc43b8831038a210c13181bf002a01cc43a888d10b204d40a288670d2a004c25884b3097e1b04438869502da09c414083f7105a20a437d879101c2039c00880bb129630ac48b85c701e1004e0b6880f0025051609a86c506e62164131801f106222342b78877037e0714421801500e621d41f2883702da0b7c3508243028a12c425984bf10121b042e285eb10e20fb4088819b0eda1dbc3b8892f11d21c5c25780e708c200441c982810c05066e5a48271061e1844140876507ee1d0c37688250c12150438581a1045505160b6880f04760a042a641358d8a0dcc42c8263003e20c4446856f10ee06fc0e28843002a01cc43a83e502da025c04d80a3026a219c34a8145096212cc25f84570d8221c40008b6f0f8220941fe41458d2a05b463884fb0a020a0404d82710e0a1c7c6338109051a0684174875f0eba1f1c4128284826b1b141b98263003e20c4446856f10ee06fc0e2801500e621d41f288370d42090c09a84b1101217ac0a283ec826b15bc362837310ee098c00f8831111a06fc0e2801500e621d41f288370d42090c0b681bd05021bfc16f8837111a20c443b83730a9a04d412483ed09ba066a1f2c16d0142130c451880f0f821e5c00941c586e61b1400f82630ade21dc0df888d1062071441b83e50cba0c6c0e588670eda1a5465c43e58d8a0dcc2b78877003e20c44468263037e07143908836838b082408b80a10986185413d8426837f22344188331066e219c43281bf10860b4c47a8875038a0c6441a41c5866e219442182d30662219c149832907e906fe1988867067205b41f282fd06360c6441b88590142130c3cc81c5037e2b645d180e087cb09cc19888670d42082444d8858847705b41f241cb84762d22009c16d050209c438186fd18e213ec0e587bf0f961f0449786fb11d21b34073801308c5072e0b6828104e2281420d83fd105a1bec0e580e68adf1b141b984c10d12007c418816d0ef633f2010c5f10b3215bc4f2824f00420eb2448cceb1a120fb23bdc3750ef52236448883084c71b141b98263111922be128825518d90b1634486450c8e18142e282c50d9922a649289c491230d54165887501b6))) (q (ReplayFast.packedGroup 6 0x19ec43280fd066e02f4221813510ce1a540e240d798ce00e43638704819f004400080d7019e06940d3cbb910d50696008808d019e311c0688865017a31ac3d887a90eb223a44df89f510ce0284148419f850e33da067c0d10022033c221853f10ea21940d28695033d069619b887519ee0a1c0cfc867026b09e4081c215051903be2d48a2081d726fc43340cf80220234030886b076a110c1c9887501de284c07580cf19a9035e008808d01ae023409a810310d504d64d388308207004425783b510ca21d419b83930a7e182c0618c010f9a18d4500400190e2000443b4043888627d40d2879a8003010c09a8011011a250c4398865066e067c34485a50c5a08240688bb910d60ee422180bd0726040c3b585030a0a070c0d3822b0f361f344fa845d0136028c26586af16c2158467b8289000108ae47b892f03e21b340ee86051841069e19b868901a2069c3b6876f11ee24bc4838a5903e21b3465284cb04b1069e19b868906fa22bc13141358086069c43283370022023429f819f0d1208240688bb910d6110c06f830f034633dc09a8289051600b400041a7988e02320d2c3b50ed2291c124419f811a004406bcc851061010e43a8043126e21c40d28877011a082407880d705a6067a0d2c877011a082400880f1030b20c4439848f05b62d2a021c871008621da030c48b0ac9010e02182df011a082406886890ba60614169834f01ae0c2c432833706be20b441288290eb2241c5a986b109720a0413881a700c202e415581f10cb20a240f787330e7e1ddc115870e80c301841f1874504560a240d282a8834f1824615877701721ccc0d382aa86bf035c4328337069e0c2c2e986890d9a292c304860d06be2d4c1408a848073055c01c435f8c1a0234104881310321e043cf87d1050218cc1b0850506bd0d861c989fd079a156c651802d0a86026c00040d7869e174c34480d1138e204c40f8819125e1dd43c087df0d9a0df430686330502055c06b835f8ed2219457483a2869f174c344808d0022182c29f8865066e2bac41288290f9e1e0c3c88a010ab6284431b886b071a0ecc20a85a909160f5a0c2c043030a067e672808c830b174c344808d041203442b8853f01e20dd466c837b105a209441486fb0f9e241c3c18cc50ab61ac455481bd08b607741ea4043811a010c080c2db1061010e43b808d002200fc046801110e62d2c2478830807f08242b880f105fa0c345418831106e123c0218185145e040421f803f084e0022078c60b0ba61a244e38c8f10260a0413888fb125e2aa4366819f066e03c206bc39307ea035c1e642ff8ba62dac359425d95d624b4509408d908600440468b2300220234245845515920d7c1dd825c84af268c2ff82fe820b2dd433d408d8022023422a810506c217a2082c2570bd221ac008808d10e21144433810501da0bf40c341058022114443383310d2a18b435682731156216441b83a7072600dc1b9811701422e1c19287130e2a1c6411c875b11d21f3c3a68461020a0d3c1e6865b078216c4170445187261a84147883701422e1c38a88e90f9e118c4c48ca287ef0bf41478c03051903be43a8a13076a03ba1b0c5990bda239c2b48567004a2fac1d642578bd20044418848f128e0234008848f154621cc008836110d60044438825704e60bf442c83a78bea23944b2425783ce0cdc06883930a7e09cc42c85f51492219c34a8287055e1d443aa875d0f9e2db43c182e11402157c168883b04ae16c40e08ac486c327ac43242e588a2255a162c865091e22b40ce8874851b216416f86a114921d2420685eb05190a4641b828f89d21782146c4d507d90236046887684c705a4141425d8866122c2d18a2307ae0f7c07a8caf14be2e2211dc10f025d02360468842838b0a1c4df8cf70ea614f44138a610b01070e05e83370d1225ec457827710261bbc47b8735142e069e0f8828903dd068e19b868901a231ac3d887a912461dd4483882706fa271c4e78a4b0d9a2f4c03a85af0475027649489be811b00442f48bb90bd202740e185910196004404682fd061a2dac5418837034603f433d41a38b220dcc0d1859107ee071432f81a70cf907164d987b311aa10e402b8083058a013c00c84b1087d069e14985810b0a18641588360811b16440658373011a068e16e867c811b16441dc886b0d12004422a867b034615242c085850c0a02343668825120e09cc4e388590b8a1e8c323898f03ae098a046c5910cfa0e9c41b833110ce09cc42c83170119068e22183b9053e21ac1d38837006e16442b88689002218b40688871072607145c2885907ee068c433825d0eb624bc52586cd0a0a18142c3858103ba14f42b7828f051a069c0e489f70e7208420d3c8ef0dd21d04172825716a1068e1c981c510b22e1422183a7106e00dc344862d01a20b7c29580bb016e069c3ba81a304f60df4136856f019a150454984cb1295069e3c3882d079211ec52541a38e7a09ec13687050522068c0d382108a570c5c0688011171a025c295876f0ee2296438b84b101ca054c21f452b862e0df40a9843f096214ac162456f8d121ca4400872b104a132c40c89b90d990fde194833110ce0a4c18b8a9106c334241f685f7085a191a081c7b112461d64413810303e1096612c878a8387027406580110bd2070c1afc48b077601f20e1c09d0bd2) (q (ReplayFast.packedGroup 6 0x824344886b10ca00dc53281cf10e621bc0b785e8849705541818867003e0b2c344834f0cde092c437816d09fa21ac01b8375036631c463c8825098a1abc25a80bb0f9e2cf4136827b1746252c1cb8b66858b293425a87aa856f19e432242af8a3e1f141e5421d8ae219bc10e8af90e262562125c30d05fa1214541883701d2138c1158661089e00244d980af11aa0962115c4e31292008e0118bb082ab092c0aa834f003e0dcc1dc82af056e1a241b98843140e21944398337017a05bc115887510261c72157c2af003e0dcc15bca07056721944378337017a2742157c4850746210c43a82578b4a19ea125c15504960d7c439424b874605e643a8c47108505564358155003e0d3c0bc803705961a241258865039e21ba125c87302de2b220bcc155069e05e400f866f07720b2c41b8873049606f40e38859159216444e9816f10de13f461483290662219c14983171121092e33782cb0d1209f443a816f10de05b427e8c29127209b413d833b098a12d46828c33103217342a083e082f309f408b887510e605bc43784fd056505be2428aa282ab21ac00f834f02aa19b4165817910de13f40b78c2882f300dc336853f0d12115428983b5049605e435986b50ab217741e482570ef9092e1da81c1039205e43598ca518ae15642ee878d174a2f5c47780b7090105e640988fb0416067a0aac15510d61a2433682cb076a21bc0b684fd15e20a3461489390c1e13141d64155890a21ac01b85130a7e115436283b502aa20dc271824b055e095c3be88130796329420a84d10a7614c424a81790a21095e336876911f6095c2ba860f09a10abe1c885dd07e62c1a12bc497089211f2125c3b50a7e19b43448383139e0e341c8881308e21da4497844117a609ec23e8503049505561da80370a7e0b2c0af826d04f6055425e84cf04961c4c39b8ba901ca08440f08ba2849719b447d892f0aea183c5428c33149505560af803705961a241c189cf072e204c40f88fb0eea1bec0cf815501ca078458841cf866e02f463c419d86de21b20c2c0bd11ee073c19381f08207182c2ba403f8a92162c4dd856703fe2f5200fc6c506e620c41dd803f049600fc1a7801f106103d633086a90d562754238401f8d8a0dcc191801f10860eec4828947058901d64a38874807f0d3c4188871141a1b141b98323003e00fc43b83bb108601d444b40f185fa0fdc36182570d7d01d61b986c50646007c48280b11086219427083bb03ce067443a80cf00ea219c15787550f0607dc4358a230b46123421980f507bd01d61398102807f1ab403a820905b632140c288750cda03c401f8b6a80eb0dcc36283bb1086225c42189eb10ca0cdc1b980b10ce20adc1398859033a21d42db827b04da144c622886b03ee0ed43ed8cf9120e140c2828075139e3294267894a869f0d3c43643bb891e03ec00f416f86720ed457883bb0c1e13140b743bb876a2bc4146860f075b09ec61943a78eba0b8a1d1c66d01e10e0e29f855f0fa61ad21bdc5dd0ab50dbe000866d0ce21fea1b0c2cb1085073e33888f7125e2e9c50b403194ae039401b803115d1024e04981ce86bf30e4421434f80020c8e36280fa83c719541554171925e23dc30681e30e9501d61be807502e10c3e1648c6280ab0f9c02a42698ce609a2113c5cb044d0676336819c85d319d441d42e58d36267a16fc403080a1b0a0b7c66f02dd08ae338822a8523280c417405580c60152147c67719ed0a3625a8c4c850b19b460f42638cde2c2a12cc317087d01ce3398072818719b406141758ce605d210cc6730431090e18b8a74844f1a5c113421b86622082109c66f165107de33b8382839719b42a941c58ce633d20d3c58d0bcd069618b842683470c8c12141458ce605120d0c04503ed067e339846e82870c5c1fe4135861a128a07ec31f194d03462ab880c819f03f41dd408d88162252010cba1055500460af80a101c10006008808d0002008409a862d019e050c439888b128203f4109858e819f033c008808d000204d462380210b3e034443b887310ca1a2405e89410c92255c19b8a8301fa163c11582131026153457a41358042000400886c508aa071443983bf05c9035e3558009132223fa04ec5fb11ce2632010c571011a00042cf85570022115404e862d077a00845998143050a239c5298beb075a122c511821b03410086008809d034e00440468001013a034443b8c851062311c432833706de20dc22a83bf03460bf454181d300410276046800101a2004406b8c3d033e21d443280bd026a219c04e8b26833f167c0cf40eb8eb203aa0cfc101130220c206bc011011a00040cf81a50ae2167c06883bd0396096443b886510d61a2405e848b19b220b441586fb0eb21ebc50b81f10ed60a240f5850501ae20b437d80bd04c6320c0714263904a23a44b14259834a1f7a0e5c10105d221aa0d2c06110d5022e0458568833f033c0cf87df0ae221dc432868918d6249466c419f811a30f400040cf811a04040008011039620c2000c00110e1021e2fa8a4880030044000808d01a2033c0e281a5190a311c4188865066e02f42218249106e061c14782fd10ce1a5414389bf033e1c043a885430a0614143ae88e905c627d404380a30dd109260af80a1177e27d20e2c86b10e6070e245873a834b0044068808d030a21d443985971872) (ReplayFast.packedGroup 6 0x21d419486dd1966186c43282b306520ccc19a826712950ace1f783ec85231694323421b90ce086c148833310c9086e3538373019632fc1948377061a0c2c43a883710ca066c0c48cfb0dba32cc27b8443017a19dc30d83ed15fa139c10d429185220cd4432429190ce1a9c43a837301960ca400082b305220b740cd806b13ae088e111887085670ca443386a700020a4435985c50533066c2d2881085230ca436f84f704c60d2c133c06b0335098e40987690ed5092e21684e70495097e2f785990c7d0976084822905cd092e37085370c3e23520d4c8d509ce24020cdc6df0dba142c49840e789522542038c64b03520ab2006c4cd0142066c40f88190df61c9c3cf80e70246118c038800d07f601420cdc4cd0142066c35c8a1f0f4a1bec39380e7024601c400683ff00a106fe0df86531781088e07c8ca51296132c2ee86b8843f241c07c86b50d72296434583f90dd9087626585c281f31a3407c421b812e20dc12c885883ff2d842af411182de2d842af8c6f0ab5035e355811101d2199433480d71a120be402e825f08ad073e1868876833b2f842b4416f89722d620b1ca2f04b101260508bc6802702f4009400180020d3c02484870b5219ea009c4fd00250126000834f188a17a200dc4870b3a0e841ee83d700fe012400d80191735055643382730429011e3b6876f11ee241c4de8a16803f20dc18b885880271fbc50b88a917d9000600081550026007c0b18047033a05bc10f8c4705fa0aca0c2c41f10bd05be0b7859f033a21ac1dc887510de21940ff816d030a1efc0e7416f87720b4c0fd88f503fd011e00081630b3e321c023416380020554009801f02de086c4338163033a21bc5bc886482c70b4c47a887510d621bc0b6816312a6073a10dc6a10436311c133819d106e0acc18482fd12ca216210dc3b903fe21ac43a8c390b2e0674437816d09fa303c3df818510c907fe111886e833b032c446886e82df011c00081550026007c242867f05860b4c0d9819d10ce095c0b7419d890a095c0ce41b38b2e19ea0b7c69502de06cc43f416f82de1a543a9889c83672224442825d110d0676242867f05a61a8443e84410cf6165c432886b10ea1b1407d80bd10e221cc1da8cd51425011e0ce800182aa004c00f81b310ce21ac42185e9000218b41b0886f043604d40784001806e17a431686c501f600041b0886d008e057c13980f1915620da023c4e10d2a011c078837c808f1384242876d0ee224bc38b86cf01ce13dc04b8531008e208c2168bc311c106ce1a785e90d4206cc20686bd0d7e178c0fec4d907d9073e58c886e836704d410a41758be62f0a0aac0130662219c0aa833706521b1407d800110da2194169829311ea28241118bbb10dd055609a86a110b2085444d413584e6210a07ac4b9088a2a4a042c05f08ad00d61c885dd07922ddc35940178e061e54214401390ee055400f80f500260dcc61e8a0710de1b144ef868910ca0cdc05e84fd049626b2009c0f502aa007c009895710860b2c344886f02da021427e89ad10d621cc416882b006e0ed40ba86fb0f0a31e41e4803503ca07844f680171745021619c833b10de05b436288c110d621cc01b8084802703d41a78155003e004c433884306060b2c198886f0ec22d22009c3b90026029406587df026a0a42052c58d0a9216040d78b910ad215ac2338299014904d600987df056e1a2409a84fd135a20b441587590f5e2fb44324135913e220c53288b2814b16e433586ab13a9021627e83b5058a0abc57884170842323201fc5450ae9004e14983b90d12032c3628373036616342a481ff0b02181404280a510de05b441b836110d603ec42189cb09fa20b46148c7104fa1bec17e8a83096221d465a85f1012e004c01f40a58d121b140af830d03fa0df43b6876f125e241c3668135116d021614984550d12073c437816d106e0d844358843006e13f4598882d10561bec3e38cb501ca147c04b8085016610845878711014a002c4db8008839f21bc34484fd1662254c48841b38d8a23040d9821d06c221bc4358223108621cc0b6803709fa30a40e78a82843b06cc41f8837061a07f41be876d0b2a21ba0fec2cb04c621320d9c6c5118221bc0b6886b108621cc01b84fd076a2bc416282af0c1e105c0d940f5869e12140aa801f06e608742cf8731140e03d44338b6b056a2194338848502de23dc3a9876d104e24741be8a4b106e054c27b8c4282df0a1c50b40f581ea0c341638a8281eb12142cf873110ca19c419b80f506e6281c344832710e615240b783a910ea0c8c3b6892f0d9a18142df8009089e07f2191c33706450c9e242859f0e6221941b98a07064e01d20bcc0bd02f10c9e19b868915d620b43ba832386fa09e40af8859058f20dc115c31704550056338801482f323dc3b48178856f0dcc503421d869e055424289470bd103d635486ab114203d2011c02308e5073e07484fd076a2bc4157821d0c0a105415b40af815e04ca0d9c421186505560aa8876811b04cc046847882ab0554438417998e6285a0aac34f003e05541818867039e0c3417e80cb0d8a03ec4218a83106e05e443282c7066e02f4115886f09fa06cc125c7ef124a2fb2115c0e9090a138c115844f045a002405781d100ba2a6c0984179908621ac3448179187221cc1ba825c839f0d3c00f824b0596))))) (q (q (q (ReplayFast.packedGroup 6 0x88c1b9813f10ca144c006886b10ea02f401c815706fa23cc3b6876f005a23dc4838a17185e087407c81c4807304f40b4800104e21bcc04987bd04c6141c3468038827b00341be813d0edd04fe0678c7f0b4a187409f82f71842237432f81f9136232641b6411386e6032c08980f50447122c33d867f0b520b72089c11310ca088c006886b10e621d4635837d0f52055c09ec9070125044e08980f590ca03d44374113801a00044328513106e21ac4398a65027a210c43385a50d4e00741b289b111aa044c36c88dc84471db43b4886b18d621ca0f9c5a30cf903360a984430ce60ed40a28481079613dc066841514d612c429b413d8cee04f20e2c28b0512238a0d5c9dd175a2b9a0d0cacb079104f63478443017a0a1c1558701051e1d443ae88e905c204f41714195993e285a089c11302bb135c480413d893204f42da81ab0a0e1edc633849a807303d4140803881eb00340b6890b06fa19545124039817a00340008813103e23dc3ba8a1703e20df4144815704a200e43798c670f7a03d428341138db6186c1f684e7168903be30d83ec8127087407c8c30801b0004006887880df1b7c520806f03e6023c0a7831905f60314003823480df1b7c5208293130626d40f982d303420c6407782350afe024a008c195024a01ba006c0d9000200344ff801105fa0ca40f94051935e06e45204011801a044c432800113fe110c194845501961b7c27b801110de05b402481c5106e02842f4897d00a221cc059867315f901460e2800d01961154089886500220124421886f02da0ca400089ff0dbe29041b9897d0c3603bc14a829705260024433800b065a01442fa85f3064a0fb424e86be80a30ca443788370986028422184550d7a25fc19284a109ea08e41f780510f4a2bea028c6fb0e4e057402841c5801a032c22a811310ca0044024884304fa210c13988aa80b317cc278897e80930b4c33e867f0b52124a008c00d02262194194800113fe1b7c27b84431966016443a8223106e057c050804900222bf438a867311d21f3c4398a6b14f630e425883ed10861aec2fc85ff10e2175c42c4049801a0ca40898865000227fc36f84f700b2088c41b80a1016601242f441b99a360712077c6df03720b02024cc3905a603bc61e8873057e21ac0248870844721d400089ff03ea086e13c865c80b332cc520845512fa2ee4623861b10e621ac42183ed028a00dc02c4113801a0ca41958867043621bc05e8677000227fc36f84f715fe028441b831b0bc21374089421b817a00044ff86df09ee1dac3d886fb002220dc18d81f483e71b7435f84a1081a071653186bc837f17041308626837328b410281a1800e06e433584a508a5066e222845e801b003443b41139a361af454383ec801b00040068878809307740e2400d8d5a012435389370d461a94343800d10de219c1f6816d09820cb419783ef12721ad44098819103a1d6c3cf87c715a6148403c8443146213e4384870518962864633872304b9036606580d880930034194886f02da130402483030d1e099a024c21b0652219c02488750bd20a4c06580d505a60aec059808f037e0bd413c801e8093086c4338293001a21bc22183290dbe1b7427b861d18fa012443987bf0ce61da436980b305760b4c421811304e6007a0cac05b05da10143f4406f80ae00f40e8806f13c9024e17d8093128901f603282d319ae339c4ca400d84360ca4065807d001a036606a836080fb1ab417e830d16d62a0c41b86a7052626cc3d98a8f01d2015c4cb8d0911aa0fb400484e7085e096400c808280b30ed433987ad182a1d343c1825e803b32cc06586df0dba066c27b861d0c3621cc1de83ed0ce6007441b80a1099a2f241da886b00fa122c0d0401d8336045c273818900b1003610d8329001a198c00e862d0bd20b4c61e8a0900c20ae4438887310d607742e98268803b32cc35183ed0d0e21d4623842d1086110c06c883704961b5c00e413f8b22291200ec2730c8617dc42c400d86f20074194821b0dba04fc347886710ea0ca41298279001a065209fc01d0652110c10d86dd0c0a1b7c06580d9106e07cc129813e83e70ca422180d9003a086c36e832f10ce0656149887504f217a442c801f05a628244d98a8f0c4d04fe285887504f20a042f4885905a630f40f9822310e2204c47d813f052e19fc00480c50a52149c02e87e9132904fe50482b910e607743398aa6803b0ca436f84f70dba32cc30d861d07da21cc00e815302be20dc2738059971221ac0a287a90f5a1f3c3a680590b8a17bc500887080b31b7430e8873076a066c659861b07da20dc02c84e708720a642098843071a1e3a00ec32904361b7430e88730ce632cc30d83ed033610e403586df053e000400e868f032a04fc129834a832b13dc0df86d3106e1ec40c484e700b21bec29d80e50052065200ec6dd0c3a21cc659861b07da066c21c84430dbe13dc06580d9106e06242738059171214ec43581450f52241c35985c5032a0a64209801d009d086e10d832b10c9086e10d886510ce1a9c19486df09ee21bc0b684c117310ace27b8cfa84cf2adc49c421b8436219c353826706ea21943468329066a1b7c27b8263043a30c2133c37504cd01c66338ba100e21ca2133c21b10ce219419483350d4e1b7c27b826301f2205c359421b90ce1a9c10d868b0d1a) (q (ReplayFast.packedGroup 6 0x49c045828706561aec1b98843013a21bc0b680bd142e1d5c13c89e110ea038407285a5188a01642f1809700520fb43d3844d075e009c0018005004a0a741108bb7145a15541b6897c813b1a6c0658485044606cc427886b10ae21cc22080bd142e0ed4558408b8d361aec2ab8279166501be34d8b4680a3219442c8051150621dc0b6806f06fa1db43b788f7120e015404288710bbe0652042c37102da0df43b68c450772295403dc86b10e60ed407c406f80aa003e1b880bd0cee0cac43386a7066a0ccc194816d188a33ec36e84f70c3a003c2e8867710d621cc1da828d09061ec43b487750f7e20140ad400f82da204c40f881d0ed21bec3e3848301c2039428f8277001e0f0c48b4051906a014202fc4f70c0a310202ac00d10d90146006837301960124425884d05ba2eea024c00d008b21b44378875090a095a006c00110f20364006403d922606c2013c50d021900460088842803b12fc259845b03fd005e098807b025900360068017003a00f400089ff002e0bf435f84b108aa0dcc065806f004e088c4378865106e028404e403d81da219a013c00113fe005c17e83f710de21ac41b830910b225944af887510c621c200ec00d000227fc00b82fd0d7e07d426e80510372337a008c0e9132e0bcc68482f5001208bc11983ed0216017403482ed080a10243f48125004d003643b8017126e1a9c0e78a83003a0bf441b80e9001a0a4c1b187b31522265c68482f507da002400885e8801b21d413e886510ea00341b980cb108602f433b8045077e088c437816d09820a045cc80d109fe028c01e88f701f207c401087790e0a07ac1db403d82da1c4c01e80e4808b19dc05e801710ea073c41b8a83126e0bf4006886b008a21bc0b684c1140a0a045cc80d10f7e13fc05188f700420612022c0e9008a012402a800903a2017468588d5048e093c1198601080a139c3f485370a1601a202ac6a7021e06944cb814306ca0212024c0e90b3e074c045854b07da139c02f88531a16002446a823a808b142426b80d7100d00f61388916803b21dc00b89370d4e073c54182fd106e03a400e829306c61fe43d98a911a12265c1f68009086217dc02a8406803b0dcc0658865003a21bc260803d10860b7433e81f313ae1644435887110e6033c01b8393061e026c05187870f4a1f5c1e68417022100f6437816d10ca005c5418937039e20dc07486a708aa032c2d2867b09262e6427b86db0dbe187c30e89b1040e0ef40228437027a168411083db03a20ec2013c03d03a2009a00ec01710ca073c41b89370d4e0dcc0658223003a04fc435804910e604d6532884281a31e7453540cf898205b4006827b13da1c4c38a88f711d2289c231839517c5005e000801710f1024e3be83c880c3299443540499362062421c83650b4a0a4446e85b90db206a40ae83ec802f036403080170196115406780490bd1005e00b85a300c2033c0498c470002210c43b89ff01a103c64748afa81a309cc42c85f50d761904323861b080610dc1f68a5b0941005e03080cf0196115400b8c470926251c09a40cf80c2005c050815f001a21bc1be87710e2e2ed443240cd927e0df204ecbb519861c52030c01708aa02740308c390386033407883b9026a070c0d38549128216342fc8585056232cc1f640cd819e0332030c06101a217a2078c0a102be00340ab819d01e222920cec27d170e230c0b4c71511d2044a030c0d1013a005c61e806102d221aa0c2c2710e0905a6050887510e604ec43840d1813a005c6238bb901a204d643580a110862e1c38a88e913ea21c2068cbb9013a11542cc80d10bda17e40ce40d18b32311c00b884310d618b45c380370e261c5438c88fb11d21d341398113117e034431f4113814232b204ec0cb06e6088c09a8113002e17a4432816910ea167c04e8834826b000408989ff002e11545dc8135030a17b42cc819d91ce06720c2c86502d302f4435824910e1044e00b8877022621920abc85501e313341be80f10f2e1dba09ec4370f6904d62f983e48227110c05e8bc081e307b41be401781b2005a037c36300dd005e41b8001002e27fc006811310de05b4078837d0ee61f1c09a84b109ba147427b86db043606e209ac0f1106e000400b89ff02ad03c609e801701e221d46238134827b044c437816d106e000400b89ff001a219409e837d0eda1dcc47b87c70836055c25884f109ba0a0428e83ed09ee16b436d8621017a312c43981eb03e1055e10d86be827b005c41b8875022621bc0c3831b10ce2194143816d001a23e2089c017106e000468a865d04f213a44bf887500b2178c1f685091126187c31d88d50a6d03e633b8178807313dc0c2401790ee00e400b8093801a21bc0b6890b06fa1a1c347877310ce1f1c1b18ccc802f00e400b8875012621cc61c82a6812721d4049876f0f9e17a461e806110e20254435409390ea00341be81570bd2024c61e8061103221c443587d10129005e06780cd188e210c00b8872819b164437c867c802f110c5dc886b006e144c0008017076a19cc3b6876f0ee21da447489070e2e1e040a2848101f203341e480bb13da141c22d821f0f71005e5dc886b006e18b4289800d00020df413d815704da1bcc3de83b5002e1df43bf8769120e051407c8506802f0f241e5838f002d03d627b814480730dcc065811301ea) (ReplayFast.packedGroup 6 0x15444394233875621ca117cac310e508ae53d8872844b1be44394203840621ca111cc9d10e508862b88a80843f15c41de421d8f1221ca10dcc7510e5085e3148872840f27ec439420594aa21ca0ffcb9110e507e657a887283eb153c43941ef8b2621ca0f6c57d10e5078e311887283af188443941d38ae216aa0e8c58d10e507162b88204838715c431341b98b0e21ca0dac58510e506c630e88728357152443941a98b2221ca0d3c94110e506961c984c109e60fa422e41a186a61a9c36e419d82d616ea0cac03f150906260eb856c830b0c7c676417998562cc203ec06700f905c616d8c3a82d313044bc4045985601120afc2cf11f9057635083150d7d056e16c811a82af1664589414d85b224ea0a1c68d096a1ac20a0c34702e104fe34a894c815f1f4409b405d80ba02ba09ec0d5001d04de2e9855a826312a40a6410f821e1b5432b8aee824b283c436404d99620132091c5910c3a080a08ec3b50355046e2d18992822b11942af410f96561b52086c31f12c9042e34d86be81f321dc183883681e3198434f869d08ed03be34a8b5a813f14fc0f3809e81db0ca401040e18a7e0e4c40d89da81af00cc0b580e481a3067c51e821080bf166402f8946819f0a1c5a78588803b27dc3e788e913e62b8404d801c818f028c55940c18886011c0788714813f1cbc3ac82ac813b1664544409982d2011a047c4c10ce21a2427e8443002602f45cc876b06920d1c0b587b10f521c143ac88e9144e022e0518070810b2d04182407b92ee1ac2036ca5914a1016613f826f1295015634585cd0d61014e35382f3037e1b72028c4fd0905012618a8244807f181c01f400380060d4c4cd80530229011e0508bb4808b1b2c368825317f100a61958b5c804f04dc46240118832108c440400f90860044007802900aa1b142de804510ce20dc0da815f008e0b4c61e8c39177630b4438887310de21ac339853f076a009c20f86050fb215d42ea85c704e20a043f08c4b12c1011e36285bd106e2b0443240458d360c645248d1b0d7e17ac0fe4029801e004402a86c510ea022c2fa898712fe30fc320840301dd008e3d887e317e5005e14980e9062e2a4401184ed10a100464218055001e00441698bbb185a23d400b886710c221dc43788750d1e05b4014832906fa1dbc483871d138500a634782d311ea21d45dd886f185a21ac20f816d187a21c417f85d3103a24d43e38605142a303a012c58110e5005e16980cb0d4e0a4c1b1898300b221dc437886b10ea023c41b883f05f60bd418684c9047e005c50282250f961bec10b401180aa00444338877126e01ea008c06d012e0154007800d01961a9c4328877017a004441b815f061a027c0128329008a21bc2648028808b144c64380450b3e01444384025861a21941b9804910de13240128029808e1072012c4c902be19dc0078333010a121c43583b9005221d42d286df05ee13dc439851d076a00943df4085866a0ccc186815f017a003c12b8875002e00a443580850ba621c40e98b9a810b132440a86b9084a207c48b8c8a80530c3400b8ce10b8a17642e985c910e2074c2b48af5050214f443986311896310200bc5a90b3e00a2008c6a701d20c5c00883671362031c02b8017048e07443f38008802f0c5c11982eb19ba005a036c05510ee01b40428329001e08e4006836506ce2194034806b017a02644378045190e08ac2cf883710e2057c18680518ba6014204cc0bd0cee05b407087130e2a1c6447b876902f2241c3c88a17118e03040f88655051213e412882830dde205c39a86b103de14542b9863680db0154036808590ce2dac03dc07b10ca21bc195828702da23e203dc68f190e12140d985a50b52167c438886510ea174c195807b10261aca036c055001e08e41b986a710ca004441b815f061a01244378bb509921c4c38a871711ee1da439289070ee21f0c06081230d72107425b806d0666205c141404990ca032c6438485044606cc2cf886b10e60124438401181d20c5c4cb80850132004400481d100ba04c41778246805321c4014886a813303a418b899719ba002411981d100ba091a042c0e9062e265c61140598d4e0a4c1b18983062e22c2024c53f00b100e61cb802d0341003e4218039001d009e34d80268053174c670400f801e210a012c0bd0ed203e41598482801f20d40078025106e21644328055009221d4184808b0cf6121c1dc808502be1b1434d80bd10d621c404e87130e8e1efc3e68bb501ca025c04f8099005200cc067826b01a221cc30e89d30b0e190468886450db607742e283ed082a13dc0f884950f4e146c3ab838d098e04743838b671295034604c809f017a19dc29f83b5190207740f482210de223bc0de87f10dde13fc2418c410f62185c0a085cf0b66046c11e40cf86520ccc19a8cfb12fa1c1427b88730dca07a410c409d90d602f41dc88f70ed2027403d81f10c3a0c0204ec677065233ec4be84f70dce21ca045c5a510e902162cf867b10ea017e4d486c50bda01bc61f846c801f20d443b88590092017c4328085061a05b402a80bd001e01442ef8870810b0c3402a800f0109017e012883680b31b7402f86de80a30df43b6876f11ee241c68c81e30d6500e66238762804f290436d83290071009642c8843004a0b4c47a8370804b2164432805100aa049c433869b09de))) (q (ReplayFast.packedGroup 6 0x21c2015c1e70cea0ab41828289068e0d2459f802b18d1014e33f82d7108621d4082862f10ca0b6441882c300a621dc03287cf00aa21e44ff80cf01cf09d442c40cf863e061468d86bf04420fb202ac1e703961f8c37d87590e7a20e4197827510ce216410a86a102ba06142068bdb07da137415b84d9106e21b40b080a1167a09bc56b405390ea19fc16b8843020a0b0c317886504ea21642e9853f0cea0b64418805510da01943e789070ab60e340678867062221d42e98053029621e2029c08506a61b7c36e8053037e19a414d82f10252039a067c9070d1e0a1c3948441122a11c2042c6ad0cc21a1c35386a308e2219c2588cdd01f21ada032c1e70cea1d443ed87390462072c13f832f010a21e202ac8750cfe0b5c4218105058618bc432827503ce19d416c883110d6019465b805510f21d4439c823104fe0cbc042c085017a1a9c067886680cb081c0328878810b1d443ed82e90c0a02f40424065896213042668181106e2dfc032818b14d901562e987cf120e23a456986b10d1a015210bc5d30886050c3a887a9119e2ae41db865505121de463388468287130447487cf120e2b4c0a18054803720c400d876b10d9052e0e587dd104e182c3448b310295081e0f3853302950766164803707260efc1dc8443017a06d45c681dd0146026c0f8875111d21f3c22e84cb022106ee16b867c802b0d5400a4151876a14fc1c98339055104c6259845c825f186c0a88b62822f06c432040f182fa0b12054c11710da02a4078886909de0c840ae82d7059e061c4668867108621944358875067e081a08bc86d01520b0c078c67f090e14b4447832101e102a643680a9064221a2054c3bf015221a4078c12f119a03c461283b90082045a097c4ef11a103c627786c301e2267a08bc4ef133e1984361869d0d3e0fb420484710be6198c32f8bcf05ca091c10b81d90cf20e2c1c281bb02ed02a643481170316034c17a86610d3a1a7c1f684ef0d860b7c401841105a602a4098812e86a31b6c36e835d05cd0d2e2648968830305fc16582c5052206020a8c6dd02a20b9a129c657088e0dec08841f983160e2a013c253006e09ec013834a835f06ac0128217035e16e40fc425f845e06a412f821a832f130c0508196869f0b5c51d431b84120efc53288ad047314b411c42659812051427b86db0c0a30042ba851518a9052e0f385d30d12072c65b88fb0fba12c43f98827063501b61da84c100da0e541c780070295083e1ac86df0dc2198c35181c304ca0ae205fc20f1541001e33b876911f6001c5268579017e28a2017c3b503ce19dc221845d0f361e843b488fb000e1d345268579017e0f1c1e485470a8a105c01788e28677136434f844d109d0ce644c8b0686630d641988972859b1a94173429987d6070a061c3b50c161b5441588290f5e1e0c23e86570205024e1da80c30125090e29f82cc82fb063c0be806883030a6403440a78d4e0c5c053899713620d941b3818104850bd635082f50d7d0cde22580bf08fd0cd61908836837307741528be503710a8e32d82a308fd05ee53b817b03c6088c1ad83318d4a0b9c37042d185fa0e2a154c443076a22d2010cba100420aa405a81df0dc9015602a8b3d0d6219442ad82d10732238a197c1c915a90cb61da881310321da43c0879f14ae307453580b315190c9e13386ba8187182c47d8bf1018622e42bd43258dba0a7452d43238c36190a18dc60b164218dc18cc4f7082a0b1a0c9c60b123e2bca0bfc17f032601a2187c3331295071615f82950389057e18e815e8583062c16082d286170c441c5838503260d42184ccd1077101fe03f82e0860f0794625402d876a107c3c287af183a1204241802d089613fc47841fb877207ea181c22d10d10c0625284a685ff12ac256866a85f70a0413e82c681030b2c04082c681a7099c35f40cf8592033a021c6730085023e069808e813f19d404f410f8ce6043a0a0c6710281008e3398022802719dc00942f98ce61892028c66f00a101f61b4807c820719b408142f7859e2a9209ec0cb027903be33880ee827f19c409f42f584ce229a179c51309e90bbe289849285db144c21e42eb8a2610ea173c5130a1d0b8629c886e85a714dc43742cb8a6a21ba163c53110dd0b1629d886e831f063c4374193832621ba0bec17d10dd05fe0bf886e8583135c43742b789aa21ba15ac4d310dd06460c8886e856714a443742b1885e21ba14ec43910dd0a6621a886e8527149443742918a1621ba141c50910dd0a06216886e84fb137c437427989ce21ba13bc4e510dd09c6271886e84d713a443742698a4621ba133c4e110dd098e247886e8317062c437406380ce018c3f2426194de344c0bb41ed83da0ae212fc2070771089620b84c50a4100561a080148437089410d425d8356074458981ae84b31e8432888ed026d0946248895c8097110c02581f6849713342358112827b082409e4249838e2b32123c2d719c908b616b8c3a802f08b400b4245940a1f1455d410f8d2a0d0c309810e806700cc51940078ed223ec5b24005800a001c234423f835607442b541a58c3e0d6c370407b89820e4c2e981a50ca6195c03d41bf8ae206fa029c57100a5048e0918872836706cc43940a5814a21ca00ac01510e508f64e9887284772a8c43941fb83f621ca0d7c1af10e508e642e8872846b) (q (ReplayFast.packedGroup 6 0x2994418405b80a600dc436867b047614fc53283b50ce62194317886904e6216402d86a30d4a0fb414082fb0bee1b5c321405b80de032404083ed04fa0a0417d812905221b74302861f0aea01a43f0805b0f0a282c209408185060ad40408a5b0dbd032630d8325019101be31c86db0506319202fc8770d36017c2ab806f01c221b42968c45064e0cec0ba40e190ee017c037869b05860034434810d059e216443281c70156014c11d803701c102ae1048cd1061221ac532812280df21dc16180e910d6014c243886d001a21a416788650182047202fc69b0c5a21c45998599128e017c4ec806f10da0034434837f06421b7c250864704d2100c17940298052210c16d88f4805318b443b869b015621a40958871166616644a389d713b2045c320849105860b54302886b10ca19cc1da81e7005215ea095c2090aae00ec073849109123474435886d025606a410d822e8257110c1c9853f076a19cc13240ab90ee1a6c0ad8a0f1992043416c886b10da29dc42c89d7045e0e2c221887101ce0c840e380ab106d03a643b869b020a210c01b80e910da0034434810d10b2071c00e877f15420ecc09182430faa08dc315811d906e0c840c34105955603c609e886881d321dc34d80e910d2041407884eb12dd0416104825f0d361b1461f8a6510ca234c58940e990ee1a6c36280e901e230fc2fa887a81e304bc1f640e9800221e4275897f0bfe21ea069c55701a621a4000887901ce20c409e82a681cf098c01d40d390ee034c131852d106221b4221839301ce12c413582b704ee117441b89a307da1e840508bdb030a23b409d856310b2091c0e3884281cf034c296886d0886098c418887701ce33a409d87a1048e23b44218249159e2162073c097014220dc190818b02661afc36184111345034e43b80e701a60412058c0b11085034e133831f13ce17fc4d180d281cf21dc43680f1023a042c35f86c310f2268c07485ff01ce210a08ec877063e041642c80b104ea210a078c557007620c41c98877096209ac15b8277106e268c1f680a117b6061423188590f4223b450082490366210a008c03b1062014c0748843006e0004434862f11d621c4432867101e218343048105023a04ac52585050a06052c00883cd0efa09fc47b82008257174c41688250eb21f3c09b856304160e7208ec87110620e4c4368391071a174c01b811d0a0a140c02c411d8d1219c45258c7702550416078860d10e2174c43286890ce2000441883410d92219c08287130e2a1c643b487cf120e1bdc59e86b1023a12c40aa838d072621b40b1c471088211fa0aac87110ca1b2433881370cae11fa0a5c03703920e5c68f87d50f0a18cc1e6412b817a038c04b847508f211042588c4f08fd04164328329106200dc43480bd01ca054c09540f190e2174c4328671000220c407887170ea61f44082412b84ea0e1c1888858823b0a9413f832f1439041659e8037017a038c0728105142e07c432c820b0ab904161a3834904fe05ca078c68910321fdc41386b10c6e1b2c258831881d3000443480b185ae19fa01dc1d5007502b642c815f106d012e33a804a814f110c1c9845d04b213ca01dc03b10ca21c402980ad0476029c43c867b04ae19fc42182c305b221a405880e910ce0a1c195811c81d3079c43b827310b214fc35386dd0dbe181431c863d0c3e186c27b82e90fc61f6c3f0873d0f9e1ebc3e380e90fda03c40958105106e293c0b14105839e0412095c4b109420fb4207824f037a08442af83c50a3103c627b817d05060b141f6814504fa21b2074c6a70dba1814174887704e60bf400f80e901e204163ed89070fc61dd4264841d04f62ebc35c8ca518ae0ccc68340e98dba181417487e10f5e1f6c48387e30eea1b7c27b887709420fb41f7814510da09f420e827b175e329462b830e816319fc161887904ae210c33d8871047629044ff86050c720ba435e80298fc61d640148154815b032c33f82d902020f6201dc0cb10e200ec43b867f05b2040443485e910ca014c194867f05860b6443480cb0202210c11d811d050e219c043887a814f0004053403b8076029e43482d90cfd00ee194886510e2014c1b9800110f200ec05388750476095c33d8843016202b41398859020a04a414e80e882530b1c06486d9050629cc1f64105820a18f414082930db62d8c46b41058192041424e86d915160fb2082c32905c2063c074c9b110ce0a1c08e40c98bca0c8a056c00110f20ca406485c50bbe216405684b10c9a219c4d88129083a0df441b801f02a603a402b88db145e04aa056c0c90bbe21640008879065202b4326886706ca26c40828837083a04a63b6876f11ee241c126410581d20c5c5278057145e04ca056c4c1099221b441b80ad08f20e340fb83b5173e1f8428a8c94819314fc00088790652336c43680c90962132441b80ad08f20e341da8b9f0a2a2c1a064c3290c9a1ae44338813103e20644d888f711f61dd43e8806b13ba0ba45d789c9167a0a2c12a870503921b92053c67f0c5a032c08085e88077000443c86ad16d60c3454189b106ce00ea029c86b00a621a40008879014e26942f440a78b5204f40808680807720dc05380e90012032401d405390d626940294065858602f4221808f013221e441b8cc904c2219c3478287013e087202acba1167d014e435805313de) (ReplayFast.packedGroup 6 0x1c0d08867003621c400b800d000e21d416480bd050e027c13a86870d1e21640678876803700340d08867108619cc22180cb0b3a19f458982c310ca02f40f38287055a1d443ab87af0036006427b889310ed006648388e909821a3c394845d0d6214f44194003801a001c43a802510e208b4421827510b200a441b815f10ca2994013800d005220dc0038875004a21c4116884304ea2dfc42c815f10ca0efc065813503c6075c0bb838714e2266c1ae803d00ae17f41758083009e00640014029800e21d40128871001a08b4421827510b203f443b8037083e05841a584c90f8609143c083b3079a0e341da801f845a007a012c00d000e21d420f83bf0196155c0128247108600dc13a8859005218140f181d7005a21b401a8837007221dc34d831f0d7e346c0fe40398ba60d2c3fe8636806b0b9418e8cdd02ee0e1c02e8a7113360d74027803d00ae2a74300402d90b201ec0cb8877106e2dfc34d81a3178a1afa014c025004f001c43a800d048e210c13a8859006e0efc1dc82030cf2009c014886511d602f4016832906b60d4c4878867106e0a1c0b08a3e805b1b8416686dc804b001c2ab800d077e14fc1da8673004a1d5c3f0857519361814016884303a607dc5898864805b0034065800710ea0b5c06a802710ca02f40168153071200be194835319960aaa016c0bd17b200e401684f709fe1b840768704805b14bc607402986ba1b840a38388804f0bdc1b58330804b0ed400680cb000e21d43c28abb10860b5c06a802510ca01f410782f706d60cc414c82e6804b0ed43c280330ce6320405e81e903d600b200fc25d047d005e43282cf12e60cc44c2820e801f06ac0e88024801b001c434813d0bd1001e0038947007620c4006834f01e10036003867f000e251c01d800f10e2016c16180531062210c00f886905ba09cc42c8029001a1314017400d90d20034436829f02da1ab4362803510ce0d8c00b86df106e13dc0e78911019a1f2c37d8026806b05b43478b5f12721ad427b881f0dbe1dd41948b48805f001c029894710e200ec4188037001e016c11d801f10d205b41618029009609cc42c800d10da1ab425a84c9106e005c4338937005e09b401a401786c6005a025c3b5019100d64a5816d006e1734652881f10321bec3e880e501322722017c16d006e2cd43b8871701760392014c00d10da1ab434386a70d461a94433893707da0fbc3e48097196a1c5438b89070ee21ad4652826d166a09ec681401f800e014c11d894700760202007c007128e00ec418867f04ae017c4214007800e275c438800f10d2007c435802f10ee00a434d88f51062332442180e902fe02ac17b8864805f001c0078869045e275c438801f10d614fc01780351062012c43688f50a5a210c5328673076a21941c4838506d60cc4302861f0aea05dc3ed88370f9e241c0cc8859062228e4433404b801e21a40258aab1085012e22a8035003e0bbc4358007001e21a411783b50ce6275c4388393106229945eb8865028a0bdc27b81a502fd00d600389d7003e21ac11788710912098c43684c10726110c33983b512e2117447a879b0f42210c47d874d017e2b8a017c00713ae007c435800f10d208bc438835906a62194433868f050e00d44188125009600ba01ac00f10d20d64432801f10d6001c11788f50269007e00381f2801f001c1178007003e21ac007802f91ea210a00fc48702360192007c00713ae21c40078831001a21b429680e904f603640b68037076a14fc068887b0d5a29944328037076a14fc33986630d0e1a9c35186a510ce24dc1f6828d006a007c47d857515c618140ee8b9d198d007e3b6881304da2cd4652894a801f001c4eb887100521224131812b0d5a21b434386a7126e1162003c2c30cf20184434800f1062040401484910912347407b80f305aa098c421886b10da086c43284c1088619d40f383b5005e19341c68393071e0e544338871000e1a9c39b87bf013a0f142908c1702ce13dc41b86df04e626c442c801f00ae17c453e409d93b606f4139809d10b1003e03088690cf20b0c0658105001a003c16e886d00be14b4243886b04f621a40b6800f020a0034436825f076a00dc07086410c0a19cc0848647082a0f2c3be878111f61f0c2ba857b044a15141834109806e0ed40b682af082a191a070c87b006e0ed40b685f70be217941f688710d4a14fc06480d181c202640688b0903c207941cb8ba2813307040e4809881c319cc07287130ed22f745f84099816e23bc04c40c980d6108452d8ab7055d026605d826d0ddd0196436800d10610186167886505b220c4555884300ca121c030825e80cb0b6441882cf10ca02f433b8aab108602ac032887100be19e4161886d05de13042218099106e0984433868f050e032410f81e7055a1d443ab875d11d21ca44f087af14d61174569853d0a8e343400d80a3071a1bac47784f909fe159c391833d021217c40a482e2819308140d883d10c89019616c883100be0b3c43282c3019221ac243886d088602f403286870d4e1a8c352886707da0a1c215809f03dd032616c8209077e032412f82ee81930b64040c831059e0e0202dc83100b614b433c8cd106120414436886b0436210c006806f94ca21a4167886480b70b0c418805b1086003c1a7886880b708ec418805b001a21a4167886500a6)))) (q (q (ReplayFast.packedGroup 6 0x334427e80fb10d20b3c5898b750b4614fc43a8927199e2c82018c05310d6121c4368029106233440018879000221a4344808f16f621942e988750b462c4a017c3930d12174c27986b10cae02bc40c4007872623a43e789f7000d00b601b839316fa0f343bf88e90f9e27dc1294025806e0e4c25884cb099a20dc0c582c5082a0f343bf88e90f9e27dc1298b4d0221005e01b83930efa005c1e684b1099a105441b818b0589005e1c9879b0f9a031c003c25308b9000e0018831002e21a40038875004a0a9c013c2db19c900960018831002e21a40038027004a00ea013c00710ea000c4188029002e21a42448263083e009c012886d02a221c2014c86b0922014a013c01710d2000c4188007004e21b450685e8804f001c43a8877002e21a4001883100f621c4012c1710bd1005e0018831000e21d416c8a0f10da005c1168251034e210c33f886b04c6107c22183b50ce6009434386a70d36219c43b84c1182e13dc107886503ce01b407c818305a10096001883105b2005c0d3867304a221ac1da8a0f10da110c00388750cfe098c20f802510ee130460b84f70dbe266c1a9818d10ce0b441968168804b005c003822d108603f455f40198f5e051200bc0031062283c43682d9000e21d4438803b01ce1244435807b0726107c22188770d3605440bd82471086003422e87a111da09245928858801b12c426183350d7d000e0018053077e00340038875002e21b4317867f10ca0b0c16b80bd0cee210c01b8a65115a21c400c85d3005200c4138818b058a0b2c20a8283004a241c01a802d06fe00bc3a78026806b1a8c042840107d900c653280370cee02f441b803101c6039404b8119023e00d4115802d0d4a1f241f6403586520d4c01788670ea20a1c34783a6805b088c11586df005a0a44141806905620fb2018c5d314ca00dc33b80bd0e261c5438c88f70ed21f3c483874d005e00c41e6838d010a1b7c01684f70526058a018c8370ba61ab420a8423083200b434386a7010a219c1c680f9169e278c5b386b7097a252a016c22b04461b7c0bf8283058a09f41f6402990e200dc20f801f005220dc0b08b95069500a620f88710ba60efc01289070052009c26d8cdd0d46075c1a84029883e1c4c38c88f70e9a1e441e68637071a1814042802f0db9009e07180e5012e054c04640258ea21c543bf802f01c60f341158097071a337423c401f8ba60bf4670827516fd0066001800d00a6005c31788650cfe0b5c4218a65115a21c401b8677017a0b0c43683bf000e21d443b80d30d360cec1728351106e075c0b083ed01ca346c275871306fe213c3b486df08822c5a00bc00300a6003400388750886005c43280bd003222b44388393004a0b0c16b8843006e2e340508837003e21dc0698321083e042c2588b7c803f01ec00d801e804b000c33f401f8ea2003a00cc01710ca000c029800d14ca02c200bc0030c5e0032001c00d000e000c00b8865059e00640d3801f041d0066006801710ca0d64167800319a221ac296886d000e21d443880d300361ea43bf8019108600dc55083b5004a1b8436f867d0cc607b2012c00d002e2194001801f85660bda00cc94301ea2a5200bc00319a221ac296886d001a032c0038875053e006443880d300361d4400b80d511d5006e1c9844311d21f3c4fa845d02de04dc051809b09962d8200cc29f045a0c6c421401780063344435852d10da00340038875002e299463588430f5208b43e7809510e1005e0068003053e3344435852d10da0c240038875048e210c1198871001f0e4c33b80bd088600dc5c680a30136028441b818b000a1e6c3d287a10ed21bec3a688ed08fe03941e681370272108c32c8588800b0e4c221845d0962132c08887cd0faa1da43c2847f079a13dc20a82d28007000c435848710da110c00b8b750032219405e8677000a0ecc1e788cf0f621ea43b486fb0eb223a448387bf0036210c475800f1a1a1a1c353869b10ce21dc5a789e3144e022c382401b848e0032007c8650cee02f45ba8443001a001c43a884311d6011c6868837005e1b7c27b822b003621dc10b800f10e1006e19080290215003e01781ab0ace171400788770982289c3588c7b15a6028c32a81590b11003e1908bcf09422c12002c86516ea21b4435800d03ea006c11681a70356003c00f88eb036a07fc0f1839f000a0fb40db88d901820bfc3358301106e127c36f817706fe04b200dcb7503ea219433b80bd10da0034003887510e2006c43b869b03762f6c42188eb040618140168867050e00943d880271571009605e86fb0eb23434012402d86a60c540ae80299a3612841f6402788861d543ab879113c21ebc31b847f0a2e09bc27f8030804b0a1c33b80bd169e278c1568ab90e0a07740ef87b10f5206d463386fb0f9e14f45f4855c803719dc5ba8443001a001c43a85d30cfa0b0c16b8843042e050c13f86a70ea21ea44338b4f13c62ba446740199626003200bc00310d6121c006821f002e16a40dd40178ce621b4221800d0196001c42180170c0a06fc00d886511d602f40f380c1106e006443386a706a60c4c03182f10dbe12a41734019850e0ab43a887550f062a9c438859d003221dc34d8c5c80370b3c1ac820f0dae006c17383eb038628b44b682b90122031200dc35900ce053c0e28b54802f210c4368443001a) (q (ReplayFast.packedGroup 6 0x20c4014800310f2182c336801d10ee1a240048843187a219463580bd0f62248c0398759104e03bc36682a1001d002600188790032141401480151062007443b8a99076a1a24305866d000221a401b8a65003e09fc43280b3059e024c090800b071a0e3c1ca8867050a15ec3ed87dd0011006600e8877000621e4344802916420064415401d802a20c4014800310f2182c336800110d20ed4221801d108600dc5328865059e076c4338695004e0be401180c3021e1eb41a2874d0f0630741e4857b020600fc1f88423072a0784005865912961c143728c67020e0222013c029002a20c400e884314ca21940018879000221a416781db10ce00dc1da860b0cda140c282801f001615ec3ed87e10f061e1460e83c907e2108c1c683950fba00244148af28013005441880b7145202cc00188790d2a000443482cf0c160ca41a182bb1296009c3338297052a089c2e2800903122162013c94b10b62e8a005c0b303ba07840f282bd057e0a5c14a8357001201ac0058ba2803f00dc1da860b0cda2fc452b80730efa1eb40f28c1d07921e0c1f8842303290076001887900020c0a00ac029000621e4305866d000221a400683bf05b2039c13181910d0618bc2cf8865076a210c0f38a790fc21ebc507886d00e6051405984f701fe01fc026400d8c5a00a41df800310f20104006800310f20004434801510620b6401481a7120621c403d886c801b000c43c800110d2005441882d90052107c1df8877048213f401381a71206210c438886d072609d4221885919520c7c2588abd0019005600188790052107c0008869005e20dc018801d10860b5c00a88770642091c1c283290326171435e8c931345005600e8843000621e40188695005e20dc00f886d019600a41df800110d2130403d887100561ac4483801f10da1304001887900621a54000886900520efc065802f106e0074421807b10e200ac35888130b3e1fd461381ab002a07ec432402b8b8a176c3868858803b000c43c80310d2a007c4368029083e18b41df8037003a130403d887100560ecc11a866d0c16255401e83cd071e011c3e087f5129e309c1378ada808f130420f866d0c16255427d8501120e1ac42e48058807b130434a877d0efe1e0449789070f862cbc5a986b1129e2b6a015c4c1157609143bf878102b2241c3e18b530d6232842e484fb00b100760178837000621e4000886910ee0c8400e8bcd10e100760148037000621e40188695005e20dc00f886d06aa107c0008869072609d41e688590efa1e1c3bf815f11ee1d6c49786fb003a27dc43280ef00562d5c0e0813f050e050430480b5158a13ec37487ea8063007c4368867000621e41aa803d0062219201ec00310f20004434802f106e0c4c167834d070900be00f886d000621e41aa8029083e00044f886f510860c0c438401f800621e41aa8029083e0efc000886908aa03ec12084fd005e219416781a7048e21c44218037003e219c34a803d10ee011c41b81610a3e1efc3e5892f0df61cf412d86cf01ca2ea419480b3057e077413f821103822e8a023c15f015100f60018879000221a401483bf048200bc432824710860b3c0d38871180e09d426480ac803f000c43c800110d200a41df8241005e21941238843059e069c43880cb069a076c1c2801f10ed00be001887906aa02f45bc8867000621e4014841f0c5a19c414f83bf000221a41dc8241002613f41238349108600bc01b8871007a1c4c38c87170ed224bc3a687c308fe0f34607865308920e440b58178807b00a40018879000221a41238843006e107c06b80e502c220dc0938877172e301a017c1d1035d00ae01b867101ae038c5ab80a3013632240f880550559003e0078866800f00a401b800310f2001c016802f0e2a21d4072823b00ee00aa007c02908aa000c43c8671053e0efc000886908860ee4018803508fe31ac27b82470466210c438803707262e340508837001e21dc01cc26b02b9003e0018879000221a422a8029077e0ee4123829f0466210c01b844310e20e4c5c680a1106e062c04d80a30ce2003c00288750f4206a43a6823d079a105416982c104f20fb201ac00310f200044348031005219c414f87b10f521bec474803510ee044c41b818b039a210c01b831b01c621c4051809b000900d60018879000221a4014804902ba0adc1358b05106e21c405089f4806300a40018879000221a427e808f0ed621dc3d88769062a057437d87bf0962011c0b28837030e21d2014c00310f20004434886b00a600a42438cd1106221b427e803110e200d4432808f017a1dac43b87b10df61d6401c8047137e20dc433815d17ee012201cccbd11d500d6435803110e21674001887900022c4c43440318052000c43c800110d200c443b80350d2a219c01c8865059e076a01cc00310f20004434803110ee00d434a8867062a014c435848710da3344343800d0d221a4c22184fd005220c405e876b0f621ea43b486fb11d21efc57d845d106e0e640c3877710ea0d54009819d167d00d6018887700a621ac243886d08863344001887909fa03ec0148831000221a401a8865017a1dac3d887a90ed2248c37d875911d21efc4138afb106e0c840c3887506aa004c25d8b31033a096c1a48b3f0c121bcc4a58aed0262066c1cd8070806b000c43c800100a621ac243886d0886) (ReplayFast.packedGroup 5 0x372005c859001221d4003823b0a5a000c43c800110d208bc16c883103522c4c43282c302a6058441b8b8b0652004a003c00910ea00a40018879000221a400a85a510860064418800b000e21b4296862f0701001e0048875002a1694421801110e2005c0e38006802f00a4008887107260064418800910ea00542d28843006e2c32003c00910ea000c43c800110d2216400c88310052002c00a85a51086004443881c9000e028400b830b10ce299434a804310c9005e00c88310052002443a80150b4a210c0018879000201ba003c00910ea000c43c800110d221640088871001600a400a85a510860064418866d106e2dfc0c5815f030e07e41c3886511d621dc33c8329002e009447b88fb005a001c34c80210172184c03c8704801700644188029001221d400a85a5108600dc00888710a7e000c43c866d000221a427e8a65076a2194167801b05f22934028865b089602cc05d800b0242067c43387e30fc2043c3c2803307921bcc382839707221e4c3728229038206b200dc00310f200044348029003220c40048875002a16944218a6510ca004443887ad0f06067c0ee83d310ce1a5433683b50a7e15d430282cf001600dc3a683cb082a248c41387a90f9e1ec437d86430b8a006c072820d1391006e0a98389065226b200cc00910ea00542d28843000621e4336801110e200a4073803b091221b41da8c090425005600888710a7e00a400188790cda002443a800110d2005441880e7029a21b427e83b50726110c1098a430f5a10543c18a690ae900560048875000621e4000886916262194014801110e2032c00a8a6510860b5c1a780db0a5a320443681dd18b6037a00ac00910ea000c43c800110d22c4c432801110e214fc01483bf09fa299405e8c411086086430282d703ba1914688884505d900460018879001221d400088691556000c43c800110d2002443a801110620b644eb4011800621e40008869001221d40ab88eb0196210c00a801110ca00a41df8a6507720bbc0528b7910cd005600480748023002443a8947000621e40008869001221d40ab88650052098c296883110da0c6c05e884301b6091c635800d8f6200d4075400980520efc0018879000221a40068009048e00440d388ad059e08e2008c029000621e40008869001a0024123884310e2039c06988310d12174c01b80110a5a03ec43680a704960e4c00d84b1099612e441b87a90efe20940c583cd082a108c16984f70da602ec0224009801a00a40018879002a20c4004887101a60044296886d1426006c3ed4009802a20c4014800310f20004434800d001221b4296862f10ca1a1409a4009802a))) (q (ReplayFast.packedGroup 3 0x23a40024013888602f434a8287068226fc147875116c223a43e783a508b900360048875000621e40008869000e06a45898865045e0b6441880bd00160b0c006400b8052000c43c800110d2002443a8007048e210c11782d9106200dc0d48b1310ca19c4161823b002221c4436852d09fa02f4005801501ca054c0b0883700262de4194886706260e1a00ac1c70e261c5438c87690f9e1bdc19b847f155e195c2248b710229002e0048875000621e40008869000e06a45898865045e0b64418823b017a14b427e8029048e210c01b86710586216400580e50e2623dc3b4892f137e2fb443382a3010e0ab443b81b90c0a) (q (ReplayFast.packedGroup 2 0xb0c05e8443171a028c04d80a1106e00343b58503000a1a54143834100260a3c0e3853d16fe07640c38876800b002443a80070476000c43c800110d208bc16c8029077e002c22a82ef10620b0c0088871048e210c01b81a91626219405e839308862e3405088370316026c051867110ce003c01c875110ee) (ReplayFast.packedGroup 1 0x520044438800b0726000c43c800110d2002443a8007048e210c11782d9106200dc0d48b1310ca))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h24 h26 h44 h52 h58 h60 h64 h90 h107 h122 h123 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u88 := (R u24 Z1182 24)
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
  have u43 := (R (R (R Z4026 u26 26) u90 90) u107 107)
  have u124 := (R (R (R Z4031 u26 26) u60 60) u90 90)
  have good : Claims4 f s1570341 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3833,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z961,(R u101 Z1932 101),Z2800⟩,⟨⟨(R u71 Z369 71),Z4041,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u24 Z1202 24),(R (R u43 Z2194 43) u44 44),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z598,Z1503,Z2392,Z3373⟩,⟨Z795,Z1638,(R Z2641 u123 123),Z3654⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1019 u88 88),Z2029,Z2843⟩,⟨⟨Z453,Z4108,Z453,Z453⟩,Z1346,(R u101 Z2310 101),(R u121 Z3138 121)⟩,⟨Z675,Z1542,(R (R Z2461 u44 44) u64 64),Z3445⟩,⟨(R u1 Z817 1),Z1752,Z2689,Z3712⟩⟩,⟨⟨⟨Z184,Z3978,Z184,Z184⟩,Z1109,Z2064,(R (R Z2907 u88 88) u128 128)⟩,⟨⟨(R u43 Z512 43),Z4161,(R u43 Z512 43),(R u43 Z512 43)⟩,(R Z1393 u123 123),Z2341,(R Z3209 u122 122)⟩,⟨Z728,Z1566,(R u57 Z2493 57),Z3521⟩,⟨Z868,Z1819,(R u101 Z2742 101),Z3759⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4013,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u71 Z1171 71),(R (R Z2141 u44 44) u58 58),(R u121 Z2940 121)⟩,⟨(R Z569 u44 44),Z1469,Z2367,(R (R Z3262 u123 123) u128 128)⟩,⟨Z771,Z1591,(R Z2566 u58 58),Z3596⟩,⟨Z921,Z1870,Z2777,Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3841,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z970,(R u101 Z1937 101),Z2808⟩,⟨⟨Z410,Z4046,Z410,Z410⟩,(R u57 Z1250 57),(R u124 Z2265 124),(R u57 Z3106 57)⟩,⟨(R Z621 u5 5),Z1514,Z2411,Z3386⟩,⟨Z799,(R (R Z1657 u88 88) u128 128),(R Z2646 u123 123),Z3661⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,Z1041,(R Z2035 u39 39),(R Z2856 u103 103)⟩,⟨⟨Z473,Z4134,Z473,Z473⟩,Z1363,(R u101 Z2317 101),(R u121 Z3149 121)⟩,⟨Z685,Z1553,Z2468,Z3465⟩,⟨(R u1 Z827 1),Z1758,(R u124 Z2693 124),Z3718⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3987,(R Z188 u67 67),(R Z188 u67 67)⟩,(R Z1124 u88 88),(R u57 (R u43 Z2076 43) 57),(R u57 Z2919 57)⟩,⟨(R (R Z545 u67 67) u107 107),Z1402,Z2345,Z3231⟩,⟨(R u71 Z742 71),Z1572,(R u121 Z2516 121),Z3545⟩,⟨Z880,(R (R Z1842 u44 44) u52 52),Z2755,Z3763⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z4019 u26 26) u90 90),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1177 u88 88),Z2148,(R u121 Z2944 121)⟩,⟨Z575,Z1473,Z2371,Z3322⟩,⟨Z775,Z1597,(R Z2589 u122 122),Z3610⟩,⟨Z932,(R u101 Z1892 101),Z2786,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z994 u52 52),(R u101 Z1941 101),Z2821⟩,⟨⟨(R u65 Z427 65),Z4070,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1256 u26 26),(R u124 Z2269 124),(R u57 Z3116 57)⟩,⟨Z635,Z1528,(R (R Z2434 u103 103) u107 107),Z3415⟩,⟨Z803,Z1724,(R u124 Z2678 124),Z3668⟩⟩,⟨⟨⟨Z158,(R (R Z3942 u26 26) u90 90),Z158,Z158⟩,Z1054,Z2053,(R u24 Z2863 24)⟩,⟨⟨(R Z490 u90 90),Z4147,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1372,Z2329,(R (R Z3179 u58 58) u64 64)⟩,⟨Z703,Z1557,(R Z2482 u128 128),Z3495⟩,⟨(R u65 Z843 65),(R Z1763 u97 97),(R u37 Z2710 37),Z3724⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3994,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u24 (R u7 Z1135 7) 24),(R u121 Z2109 121),(R u57 Z2923 57)⟩,⟨Z549,Z1428,Z2351,(R Z3235 u64 64)⟩,⟨(R u71 Z751 71),Z1582,(R u121 Z2529 121),Z3574⟩,⟨Z902,Z1849,Z2762,Z3778⟩⟩,⟨⟨⟨(R u24 (R u7 Z340 7) 24),(R (R Z4028 u26 26) u90 90),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,(R u24 Z1191 24),(R Z2164 u122 122),(R u57 Z3012 57)⟩,⟨Z586,Z1494,Z2375,Z3327⟩,⟨Z780,Z1604,Z2594,Z3616⟩,⟨Z944,(R u37 Z1906 37),Z2792,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1006,Z2023,Z2833⟩,⟨⟨Z441,Z4075,Z441,Z441⟩,(R u121 Z1279 121),(R u37 Z2291 37),(R u57 Z3124 57)⟩,⟨Z653,Z1535,(R (R Z2456 u44 44) u64 64),Z3436⟩,⟨Z808,Z1729,(R u124 Z2684 124),Z3696⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3963,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1076,Z2057,Z2886⟩,⟨⟨Z499,Z4153,Z499,Z499⟩,(R Z1389 u123 123),Z2335,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u7 Z714 7),Z1562,(R Z2486 u128 128),Z3509⟩,⟨(R u65 Z853 65),(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R u101 Z2729 101),Z3754⟩⟩,⟨⟨⟨Z288,(R (R Z3999 u26 26) u90 90),Z288,Z288⟩,(R u7 Z1148 7),Z2126,(R u57 Z2927 57)⟩,⟨Z558,(R u124 Z1439 124),Z2361,Z3257⟩,⟨Z765,Z1586,Z2560,Z3579⟩,⟨(R Z912 u90 90),Z1866,Z2767,Z3784⟩⟩,⟨⟨⟨(R u24 (R u7 Z344 7) 24),(R (R Z4033 u26 26) u90 90),(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,(R u24 Z1197 24),(R Z2169 u122 122),(R u124 Z3098 124)⟩,⟨Z593,Z1498,(R u43 Z2383 43),Z3337⟩,⟨Z788,(R u24 Z1614 24),(R Z2618 u52 52),Z3644⟩,⟨Z950,(R u37 Z1911 37),Z2796,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z964 u67 67),(R u101 Z1933 101),Z2802⟩,⟨⟨(R Z386 u88 88),Z4043,(R Z386 u88 88),(R Z386 u88 88)⟩,(R u24 Z1205 24),(R (R u43 Z2195 43) u44 44),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨Z599,Z1504,(R u43 Z2394 43),Z3382⟩,⟨Z796,(R Z1653 u88 88),(R Z2642 u123 123),Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1021 u88 88),Z2030,Z2850⟩,⟨⟨Z455,Z4110,Z455,Z455⟩,Z1353,(R u101 Z2311 101),(R u121 Z3142 121)⟩,⟨Z678,Z1546,Z2462,Z3446⟩,⟨(R u1 Z819 1),Z1755,(R u124 Z2690 124),Z3713⟩⟩,⟨⟨⟨Z185,(R (R Z3981 u26 26) u90 90),Z185,Z185⟩,Z1112,(R u57 (R u43 Z2067 43) 57),(R (R Z2909 u88 88) u128 128)⟩,⟨⟨Z522,Z4163,Z522,Z522⟩,Z1394,Z2342,(R (R Z3210 u122 122) u128 128)⟩,⟨(R u71 Z736 71),Z1568,(R u57 Z2497 57),Z3522⟩,⟨Z871,Z1825,Z2748,Z3760⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4015,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1172 71),(R (R Z2143 u44 44) u58 58),(R u121 Z2941 121)⟩,⟨(R Z570 u44 44),Z1470,Z2368,Z3318⟩,⟨Z772,Z1592,(R (R Z2567 u52 52) u58 58),Z3599⟩,⟨Z922,(R u37 Z1885 37),Z2781,Z3792⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,(R u24 Z971 24),(R u101 Z1938 101),Z2811⟩,⟨⟨(R u65 Z415 65),Z4048,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1251 57),(R u124 Z2266 124),(R u57 Z3110 57)⟩,⟨Z628,Z1515,Z2418,Z3388⟩,⟨Z800,(R (R Z1658 u88 88) u128 128),Z2674,Z3663⟩⟩,⟨⟨⟨Z155,Z3885,Z155,Z155⟩,(R Z1044 u5 5),Z2049,(R Z2858 u103 103)⟩,⟨⟨Z477,Z4135,Z477,Z477⟩,Z1364,(R u101 Z2320 101),(R u121 Z3150 121)⟩,⟨Z699,Z1554,Z2472,Z3467⟩,⟨(R u1 Z830 1),(R Z1759 u97 97),Z2696,Z3719⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3990,(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z1126 u88 88),(R u57 (R u43 Z2080 43) 57),(R u57 Z2920 57)⟩,⟨Z546,Z1411,Z2346,(R Z3232 u64 64)⟩,⟨(R u71 Z745 71),Z1579,(R u121 Z2519 121),Z3550⟩,⟨(R Z885 u26 26),(R (R Z1843 u44 44) u52 52),Z2757,Z3764⟩⟩,⟨⟨⟨Z334,(R (R Z4022 u26 26) u90 90),Z334,Z334⟩,(R u24 Z1184 24),Z2152,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z576,Z1487,Z2372,Z3323⟩,⟨Z776,Z1598,(R Z2591 u122 122),Z3613⟩,⟨Z935,(R u101 Z1901 101),Z2788,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,Z998,Z1957,Z2824⟩,⟨⟨(R u65 Z431 65),Z4072,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1274 121),(R Z2271 u107 107),(R u57 Z3117 57)⟩,⟨(R Z647 u69 69),Z1529,Z2435,Z3432⟩,⟨Z804,Z1726,Z2679,Z3670⟩⟩,⟨⟨⟨Z159,Z3945,Z159,Z159⟩,Z1058,Z2054,(R u24 Z2869 24)⟩,⟨⟨Z493,Z4148,Z493,Z493⟩,Z1378,Z2330,(R (R Z3180 u58 58) u64 64)⟩,⟨Z704,Z1558,Z2483,Z3500⟩,⟨(R u65 Z847 65),Z1765,(R u37 Z2716 37),Z3733⟩⟩,⟨⟨⟨Z284,Z3995,Z284,Z284⟩,(R u24 (R u7 Z1137 7) 24),(R (R Z2112 u97 97) u107 107),(R u57 Z2924 57)⟩,⟨Z552,(R u124 Z1429 124),Z2356,(R Z3236 u64 64)⟩,⟨Z758,Z1583,(R u121 Z2532 121),Z3575⟩,⟨Z903,Z1850,Z2764,Z3780⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z4029 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u24 Z1193 24),(R Z2166 u122 122),(R u57 (R u43 Z3013 43) 57)⟩,⟨Z588,Z1495,Z2376,Z3328⟩,⟨Z782,Z1606,Z2613,Z3618⟩,⟨Z945,(R u37 Z1907 37),Z2793,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1010,Z2025,Z2834⟩,⟨⟨Z444,Z4078,Z444,Z444⟩,(R u121 Z1280 121),Z2299,(R u121 Z3132 121)⟩,⟨Z657,Z1536,(R Z2457 u44 44),Z3437⟩,⟨Z809,Z1732,Z2686,Z3707⟩⟩,⟨⟨⟨Z178,Z3968,Z178,Z178⟩,(R u24 Z1087 24),(R Z2058 u103 103),Z2888⟩,⟨⟨(R u43 Z500 43),Z4154,(R u43 Z500 43),(R u43 Z500 43)⟩,(R Z1390 u123 123),Z2336,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u7 Z719 7),Z1563,(R Z2487 u128 128),Z3512⟩,⟨Z859,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u101 Z2736 101),Z3756⟩⟩,⟨⟨⟨Z289,Z4001,Z289,Z289⟩,(R u7 Z1149 7),Z2135,(R u57 Z2928 57)⟩,⟨Z560,(R u124 Z1440 124),Z2362,(R (R Z3258 u123 123) u128 128)⟩,⟨Z768,Z1588,(R (R Z2562 u52 52) u58 58),Z3589⟩,⟨(R Z916 u90 90),Z1867,Z2768,Z3786⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4034,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u24 Z1199 24),(R u43 Z2188 43),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨Z594,Z1499,Z2385,Z3339⟩,⟨Z790,(R u24 Z1620 24),(R Z2619 u52 52),Z3645⟩,⟨Z952,(R u37 Z1912 37),Z2797,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z966 u67 67),(R u101 Z1934 101),Z2806⟩,⟨⟨(R u1 Z389 1),Z4044,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1235,(R u124 Z2261 124),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨Z609,Z1509,(R u43 Z2401 43),Z3384⟩,⟨Z797,(R (R Z1654 u88 88) u128 128),(R Z2644 u123 123),Z3658⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1022 u88 88),Z2031,(R Z2853 u103 103)⟩,⟨⟨(R Z465 u26 26),Z4112,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1358,(R u101 Z2313 101),(R u121 Z3143 121)⟩,⟨Z679,(R Z1547 u90 90),Z2463,Z3452⟩,⟨(R u1 Z823 1),Z1756,(R u124 Z2691 124),Z3715⟩⟩,⟨⟨⟨Z186,Z3982,Z186,Z186⟩,Z1121,(R u57 Z2070 57),(R (R Z2910 u88 88) u128 128)⟩,⟨⟨(R (R Z541 u67 67) u107 107),Z4164,(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,Z1399,Z2343,Z3211⟩,⟨(R u71 Z739 71),Z1569,(R u57 Z2499 57),Z3524⟩,⟨Z876,Z1831,Z2753,Z3761⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4017 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),Z2144,(R u121 Z2942 121)⟩,⟨(R Z571 u44 44),Z1471,Z2369,Z3319⟩,⟨Z773,Z1594,Z2580,Z3602⟩,⟨Z924,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2783,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,Z972,(R u101 Z1939 101),Z2815⟩,⟨⟨(R u65 Z418 65),Z4049,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1253 57),Z2267,(R u57 Z3111 57)⟩,⟨Z629,Z1516,Z2424,Z3390⟩,⟨Z801,Z1712,(R u124 Z2675 124),Z3665⟩⟩,⟨⟨⟨Z156,Z3886,Z156,Z156⟩,(R Z1046 u5 5),Z2051,Z2859⟩,⟨⟨Z479,Z4136,Z479,Z479⟩,Z1365,(R u101 Z2322 101),Z3158⟩,⟨Z701,Z1555,Z2474,Z3469⟩,⟨Z833,(R Z1760 u97 97),Z2700,Z3721⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3992,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1127,(R u121 Z2096 121),(R u57 Z2921 57)⟩,⟨Z547,Z1425,Z2348,(R Z3233 u64 64)⟩,⟨(R u71 Z746 71),Z1580,(R u121 Z2523 121),Z3555⟩,⟨Z891,(R (R Z1844 u44 44) u52 52),Z2758,Z3775⟩⟩,⟨⟨⟨(R u24 (R u7 Z337 7) 24),(R (R Z4025 u26 26) u90 90),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,(R u24 Z1187 24),Z2154,(R u57 Z3010 57)⟩,⟨Z579,Z1489,Z2373,Z3324⟩,⟨Z777,Z1600,(R Z2592 u122 122),Z3614⟩,⟨(R Z938 u3 3),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2790,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1000,Z2011,(R Z2829 u39 39)⟩,⟨⟨Z436,Z4073,Z436,Z436⟩,(R u121 Z1276 121),Z2276,(R u57 Z3118 57)⟩,⟨(R Z651 u69 69),Z1530,Z2437,Z3433⟩,⟨Z806,Z1727,(R u124 Z2681 124),Z3689⟩⟩,⟨⟨⟨Z160,Z3961,Z160,Z160⟩,(R Z1072 u69 69),Z2055,(R u24 Z2875 24)⟩,⟨⟨Z496,Z4151,Z496,Z496⟩,Z1384,Z2332,(R (R Z3181 u58 58) u64 64)⟩,⟨Z705,Z1559,(R Z2484 u128 128),Z3501⟩,⟨(R u65 Z849 65),(R u43 Z1773 43),(R u37 Z2719 37),Z3746⟩⟩,⟨⟨⟨Z285,Z3997,Z285,Z285⟩,(R u24 (R u7 Z1139 7) 24),Z2117,(R u57 Z2925 57)⟩,⟨Z554,(R u124 Z1430 124),Z2358,Z3237⟩,⟨Z761,Z1584,(R Z2537 u97 97),Z3577⟩,⟨Z906,Z1856,Z2765,Z3782⟩⟩,⟨⟨⟨(R u24 (R u7 Z342 7) 24),(R (R Z4030 u26 26) u90 90),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,(R u24 Z1195 24),(R Z2167 u122 122),(R u57 Z3014 57)⟩,⟨Z589,Z1496,Z2377,Z3333⟩,⟨Z785,(R u24 Z1608 24),(R Z2615 u52 52),Z3619⟩,⟨Z947,(R u37 Z1908 37),Z2794,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1017 u88 88),Z2026,Z2837⟩,⟨⟨Z447,Z4105,Z447,Z447⟩,(R Z1282 u90 90),(R u101 Z2304 101),(R u121 Z3136 121)⟩,⟨Z659,Z1540,(R (R Z2458 u44 44) u64 64),Z3439⟩,⟨Z810,Z1749,(R u124 Z2687 124),Z3708⟩⟩,⟨⟨⟨Z179,Z3971,Z179,Z179⟩,Z1101,(R Z2059 u103 103),Z2891⟩,⟨⟨(R u43 Z503 43),Z4156,(R u43 Z503 43),(R u43 Z503 43)⟩,(R Z1391 u123 123),Z2339,(R (R Z3206 u122 122) u128 128)⟩,⟨(R u7 Z720 7),Z1564,Z2488,Z3515⟩,⟨Z864,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R u101 Z2738 101),Z3757⟩⟩,⟨⟨⟨Z290,Z4008,Z290,Z290⟩,(R u71 Z1167 71),(R (R Z2138 u44 44) u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨Z563,(R Z1441 u90 90),Z2365,(R (R Z3259 u123 123) u128 128)⟩,⟨Z769,Z1589,(R (R Z2563 u52 52) u58 58),Z3591⟩,⟨Z917,Z1868,Z2770,Z3787⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4035,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u24 Z1200 24),(R (R u43 Z2191 43) u44 44),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨Z595,Z1500,(R u43 Z2388 43),Z3351⟩,⟨Z791,(R Z1629 u64 64),Z2627,Z3652⟩,⟨Z956,(R u37 Z1913 37),Z2798,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3839,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z969 u67 67),(R u101 Z1936 101),Z2807⟩,⟨⟨(R u1 Z392 1),Z4045,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1248 57),(R u124 Z2263 124),Z3105⟩,⟨Z618,Z1510,(R Z2406 u39 39),Z3385⟩,⟨Z798,(R (R Z1656 u88 88) u128 128),(R Z2645 u123 123),Z3660⟩⟩,⟨⟨⟨Z87,Z3883,Z87,Z87⟩,Z1032,(R Z2034 u39 39),(R Z2855 u103 103)⟩,⟨⟨Z467,Z4133,Z467,Z467⟩,Z1362,(R u101 Z2316 101),(R u121 Z3144 121)⟩,⟨Z682,(R Z1548 u90 90),Z2466,Z3458⟩,⟨(R u1 Z825 1),Z1757,Z2692,Z3716⟩⟩,⟨⟨⟨Z187,Z3984,Z187,Z187⟩,(R Z1123 u88 88),(R u57 Z2074 57),(R (R Z2911 u88 88) u128 128)⟩,⟨(R (R Z544 u67 67) u107 107),Z1400,Z2344,Z3225⟩,⟨(R u71 Z740 71),Z1571,(R u57 Z2503 57),Z3527⟩,⟨Z877,(R (R Z1839 u44 44) u52 52),Z2754,Z3762⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4018 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1175 71),Z2145,(R u121 Z2943 121)⟩,⟨(R Z572 u44 44),Z1472,Z2370,Z3321⟩,⟨Z774,Z1595,(R Z2588 u122 122),Z3604⟩,⟨Z926,(R u101 Z1891 101),Z2784,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,Z973,(R u101 Z1940 101),Z2817⟩,⟨⟨(R u65 Z424 65),Z4067,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1254 57),(R u124 Z2268 124),(R u57 Z3112 57)⟩,⟨Z631,(R Z1525 u26 26),(R (R Z2430 u103 103) u107 107),Z3410⟩,⟨Z802,Z1723,Z2677,Z3666⟩⟩,⟨⟨⟨Z157,Z3940,Z157,Z157⟩,Z1051,Z2052,Z2862⟩,⟨⟨Z484,Z4138,Z484,Z484⟩,Z1366,Z2325,Z3178⟩,⟨Z702,Z1556,Z2479,Z3486⟩,⟨(R u65 Z840 65),(R Z1761 u97 97),(R u37 Z2703 37),Z3722⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3993,(R Z191 u67 67),(R Z191 u67 67)⟩,(R Z1128 u88 88),(R u121 Z2100 121),(R u57 Z2922 57)⟩,⟨Z548,(R u124 Z1427 124),Z2349,(R Z3234 u64 64)⟩,⟨(R u71 Z749 71),Z1581,(R u121 Z2525 121),Z3572⟩,⟨Z897,Z1846,Z2760,Z3776⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z4027 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u24 Z1189 24),Z2156,(R u57 (R u43 Z3011 43) 57)⟩,⟨Z581,Z1490,Z2374,Z3325⟩,⟨Z778,Z1603,(R Z2593 u122 122),Z3615⟩,⟨(R Z940 u3 3),Z1905,Z2791,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1004,Z2022,(R Z2830 u39 39)⟩,⟨⟨Z440,Z4074,Z440,Z440⟩,(R u121 Z1277 121),(R u37 Z2278 37),(R u57 Z3123 57)⟩,⟨Z652,Z1534,Z2444,Z3434⟩,⟨Z807,Z1728,(R u124 Z2682 124),Z3690⟩⟩,⟨⟨⟨Z161,(R (R Z3962 u26 26) u90 90),Z161,Z161⟩,(R Z1075 u69 69),Z2056,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u43 Z497 43),Z4152,(R u43 Z497 43),(R u43 Z497 43)⟩,Z1388,Z2333,(R Z3183 u58 58)⟩,⟨(R u7 Z713 7),Z1560,(R Z2485 u128 128),Z3508⟩,⟨(R u65 Z851 65),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2722,Z3752⟩⟩,⟨⟨⟨Z287,Z3998,Z287,Z287⟩,(R u7 Z1145 7),Z2124,(R u57 Z2926 57)⟩,⟨Z557,(R u124 Z1438 124),Z2359,Z3251⟩,⟨Z764,Z1585,Z2541,Z3578⟩,⟨Z909,Z1865,Z2766,Z3783⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z4032 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u24 Z1196 24),(R Z2168 u122 122),(R u57 (R u43 Z3015 43) 57)⟩,⟨Z591,Z1497,Z2382,Z3335⟩,⟨Z787,Z1609,(R Z2616 u52 52),Z3620⟩,⟨Z948,(R u37 Z1910 37),Z2795,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1018 u88 88),Z2028,Z2841⟩,⟨⟨Z451,Z4107,Z451,Z451⟩,Z1341,(R u101 Z2307 101),(R u121 Z3137 121)⟩,⟨Z664,Z1541,(R (R Z2460 u44 44) u64 64),Z3443⟩,⟨(R u1 Z814 1),Z1750,(R u124 Z2688 124),Z3710⟩⟩,⟨⟨⟨Z181,Z3973,Z181,Z181⟩,Z1107,(R Z2061 u103 103),(R Z2906 u128 128)⟩,⟨⟨(R u43 Z509 43),Z4160,(R u43 Z509 43),(R u43 Z509 43)⟩,(R Z1392 u123 123),Z2340,(R (R Z3207 u122 122) u128 128)⟩,⟨(R u7 Z722 7),Z1565,(R u57 Z2490 57),Z3519⟩,⟨Z865,Z1818,(R u101 Z2740 101),Z3758⟩⟩,⟨⟨⟨Z293,Z4011,Z293,Z293⟩,(R u71 Z1169 71),(R (R Z2140 u44 44) u58 58),(R u121 Z2939 121)⟩,⟨(R Z568 u44 44),Z1447,Z2366,(R (R Z3260 u123 123) u128 128)⟩,⟨Z770,Z1590,(R (R Z2565 u52 52) u58 58),Z3595⟩,⟨Z919,Z1869,Z2771,Z3789⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4038,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u24 Z1201 24),(R (R u43 Z2193 43) u44 44),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨Z597,Z1502,(R u43 Z2389 43),Z3359⟩,⟨Z794,Z1633,Z2633,Z3653⟩,⟨Z958,(R u37 Z1915 37),Z2799,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1570341 ok1570341)
