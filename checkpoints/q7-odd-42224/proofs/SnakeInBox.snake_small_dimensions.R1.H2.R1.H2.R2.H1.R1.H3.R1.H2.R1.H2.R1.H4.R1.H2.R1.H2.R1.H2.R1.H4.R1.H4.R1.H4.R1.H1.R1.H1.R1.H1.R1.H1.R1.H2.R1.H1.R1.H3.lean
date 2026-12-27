import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2482595 : Store4 := (node (node (node (node (node (lf 1204357) (lf 129204227498147) (lf 6107603027) (lf 508967238281003088)) (node (lf 99516071190675) (lf 3959873587) (lf 68725718491165) (lf 3211553)) (node (lf 33537319477269) (lf 33538661785629) (lf 7181492323) (lf 138548666662936)) (node (lf 1315106070263595045) (lf 15436792007) (lf 1080992018976014504) (lf 131953610063926))) (node (node (lf 92919001325701) (lf 95119232770189) (lf 120960574849172) (lf 811091)) (node (lf 7822230218758660702340) (lf 64875347238962) (lf 121510330736797) (lf 3162443)) (node (lf 990879889489035404) (lf 106115691372703) (lf 1062977070777794724) (lf 139648446742556)) (node (lf 125906229436549) (lf 128107132035269) (lf 68727060930661) (lf 123158187999296))) (node (node (lf 95118293049477) (lf 16040452267) (lf 123709622509769) (lf 2072795)) (node (lf 262169) (lf 106115288703145) (lf 140202833862875) (lf 3219847)) (node (lf 53330676293657) (lf 35738289045536) (lf 57731273498697) (lf 100067101294636)) (node (lf 819750800968704162) (lf 6241787981) (lf 132507057823949) (lf 125358553464916))) (node (node (lf 11879587985) (lf 132503030849705) (lf 1810651) (lf 2089087)) (node (lf 6789122479188201341064) (lf 104466155389082) (lf 53332622835744) (lf 2064508)) (node (lf 123705863905425) (lf 117111747322053) (lf 62129453998121) (lf 116560312827956)) (node (lf 128104984289445) (lf 62128917192777) (lf 1648379043718709350) (lf 126459138850916)))) (node (node (node (lf 9463472261) (lf 1053937981860438178) (lf 46734814781461) (lf 132507192107217)) (node (lf 117110136283283) (lf 32988906012708) (lf 139103322218715) (lf 3309861)) (node (lf 88521223397525) (lf 95507501207548606221221916) (lf 59930430971941) (lf 98966515908636)) (node (lf 99517413499043) (lf 6979977289) (lf 495455339820105770) (lf 109963645616186))) (node (node (lf 110511187435657) (lf 792728653582860428) (lf 64877494984786) (lf 1040503)) (node (lf 100615985504407) (lf 855785096552431766) (lf 8265136760400524181660) (lf 3293515)) (node (lf 14966595743) (lf 105015911309487) (lf 64878166204514) (lf 102265856147496)) (node (lf 8412526037914533249156) (lf 8560262142083443769540) (lf 62129722466349) (lf 138551351017536))) (node (node (lf 918828891648401540) (lf 8781505959783715651750) (lf 123709622493337) (lf 2089147)) (node (lf 101715094462613) (lf 833265998702641304) (lf 140202833862815) (lf 1409068)) (node (lf 106113677910173) (lf 869299194036617376) (lf 62129454243881) (lf 116559775957036)) (node (lf 1384489) (lf 14027432133) (lf 132507057627309) (lf 139652204838996))) (node (node (lf 10134659219) (lf 132503030833321) (lf 1794203) (lf 69826907979838)) (node (lf 7969822190145161576584) (lf 68723839311931) (lf 123710025179297) (lf 94568200896536)) (node (lf 8265006124671624773776) (lf 117111478853765) (lf 128108608659625) (lf 126455917625396)) (node (lf 8560118009301034123428) (lf 132505178579145) (lf 132507192058031) (lf 131956831289446)))) (node (node (node (lf 10000375941) (lf 33538393350181) (lf 46734747664404) (lf 1085498367919587504)) (node (lf 99516071190661) (lf 32988905898004) (lf 139103053766813) (lf 3211569)) (node (lf 121506572230805) (lf 69823350956091) (lf 468429893160960036) (lf 109961632350236)) (node (lf 95119098552453) (lf 128106595147973) (lf 1958123) (lf 125356808634426))) (node (node (lf 900803498022609028) (lf 1062944631225090188) (lf 122060287959238) (lf 8523800679)) (node (lf 118209782210711) (lf 855785096552431766) (lf 9298167940976408625308) (lf 3195229)) (node (lf 12819095703) (lf 140200551833759) (lf 130857454854342) (lf 117659019165736)) (node (lf 127004935774371) (lf 8560262142083443769480) (lf 110016382146554406048989228) (lf 123158724870216))) (node (node (lf 1433759) (lf 62126769446957) (lf 977398781112287384) (lf 2072701)) (node (lf 119307817394327) (lf 34638710399027) (lf 1144037465621479582) (lf 1572928)) (node (lf 123708011454623) (lf 869299194036617376) (lf 7584161893) (lf 126455380754476)) (node (lf 6979715113) (lf 14832738501) (lf 139104127393965) (lf 131955757547606))) (node (node (lf 1220629) (lf 106114751733905) (lf 68725718605909) (lf 17114587327)) (node (lf 102815008792731) (lf 68723570860077) (lf 1013431976714764496) (lf 105563317338136)) (node (lf 93469629776035) (lf 125907840311429) (lf 132506789388489) (lf 102266795671606)) (node (lf 8560118009301034107016) (lf 132506252353737) (lf 1144046262788374758) (lf 139654083887216)))) (node (node (node (lf 13221666949) (lf 2213825486369090469900) (lf 121510330671253) (lf 1085497268139327664)) (node (lf 117108525670533) (lf 12148048020) (lf 139103322218701) (lf 3277117)) (node (lf 8117288054694580748428) (lf 106115691405487) (lf 129757943210148) (lf 125354795368476)) (node (lf 125905424130181) (lf 128107668906183) (lf 68727060930667) (lf 139650460008506))) (node (node (lf 86321394720901) (lf 12819243183) (lf 122060220711062) (lf 7986798647)) (node (lf 963870386419851410) (lf 101717107974297) (lf 69825364451415) (lf 3309933)) (node (lf 1318945) (lf 35738356260913) (lf 130857387475110) (lf 131952670539816)) (node (lf 100617059360931) (lf 1925325) (lf 139104127639781) (lf 138551887888456))) (node (node (lf 14026940557) (lf 97318524526761) (lf 6376104027) (lf 8389361724)) (node (lf 119307280490633) (lf 279256166205571098) (lf 53332689952801) (lf 1835104)) (node (lf 106113677893777) (lf 55531042054213) (lf 7047258153) (lf 100067638165556)) (node (lf 97318121824393) (lf 14832738445) (lf 9298240007367613317292) (lf 126458870415456))) (node (node (lf 46732801187861) (lf 7084346957107568115856) (lf 68725987057741) (lf 3285391)) (node (lf 981886983952629915) (lf 68723839311925) (lf 1013431976446263456) (lf 123155503644696)) (node (lf 55528894308389) (lf 1026937276964839556) (lf 1080992019110461640) (lf 117659958689846)) (node (lf 163834346553387) (lf 1008921229187940496) (lf 1974385) (lf 163834346553387))))) (node (node (node (node (lf 1335429) (lf 129205167038635) (lf 6107619411) (lf 508967238281003056)) (node (lf 117108257235091) (lf 1482805) (lf 105180088500219139439820828) (lf 3277089)) (node (lf 51129505521685) (lf 68723570810925) (lf 1876069) (lf 139648178307096)) (node (lf 95119098552483) (lf 1646665) (lf 7449976939) (lf 138550679928886))) (node (node (lf 110511187370117) (lf 130303739125901) (lf 990910679573102740) (lf 811059)) (node (lf 7822230220957683957892) (lf 7919296562) (lf 139103053717661) (lf 3195211)) (node (lf 10805829787) (lf 140200686117047) (lf 1892455) (lf 94569274638376)) (node (lf 6641602578041397330052) (lf 114912455598217) (lf 62129722662957) (lf 125357211287616))) (node (node (lf 112710479093893) (lf 12819226791) (lf 123709622509721) (lf 2072763)) (node (lf 2147688468) (lf 106115288703129) (lf 123710025195679) (lf 1245208)) (node (lf 1297089471455658008) (lf 35738154827808) (lf 57731273498665) (lf 102266124582956)) (node (lf 1035923583082487970) (lf 6241755205) (lf 132507057823917) (lf 126458065109076))) (node (node (lf 14027071633) (lf 132504104607919) (lf 14832853147) (lf 69826438225983)) (node (lf 7969714099905612644488) (lf 35738222026805) (lf 53332488618016) (lf 2080894)) (node (lf 123708011454617) (lf 125907840344261) (lf 7047028777) (lf 117659824472116)) (node (lf 101716168319113) (lf 1513271052884082760) (lf 132507192090855) (lf 131956697071716)))) (node (node (node (lf 10000343173) (lf 1053944579064430763) (lf 51132995510293) (lf 132507191877809)) (node (lf 86321931657349) (lf 32988906012692) (lf 123709890977949) (lf 3244331)) (node (lf 88521223397517) (lf 95509714830349899919622172) (lf 59930162274341) (lf 100066027552796)) (node (lf 125905692565667) (lf 57179973951556) (lf 16040960235) (lf 116560715481146))) (node (node (lf 110512261177481) (lf 1062946280693907620) (lf 7919558738) (lf 974951)) (node (lf 118209782161559) (lf 104465954168998) (lf 9298167940976811344028) (lf 3342667)) (node (lf 10671579287) (lf 105015911309471) (lf 64878568865895) (lf 105564391079976)) (node (lf 8412526040113556504708) (lf 7969930299079227113608) (lf 68726792429645) (lf 139650862661696))) (node (node (lf 918828892453707908) (lf 1450033) (lf 119311307448473) (lf 1925307)) (node (lf 119307280507029) (lf 864792845495894168) (lf 140202699579551) (lf 1474612)) (node (lf 123705863954589) (lf 106115624272048) (lf 7047274569) (lf 117659287601196)) (node (lf 3221561380) (lf 14832771277) (lf 139104127590605) (lf 123159664394326))) (node (node (lf 10403094675) (lf 106114751766673) (lf 1810525) (lf 69826371108926)) (node (lf 7969822190145161560200) (lf 33539064504365) (lf 123710025113761) (lf 98966247473176)) (node (lf 11208532131) (lf 125907571875973) (lf 132506789404873) (lf 131953475846196)) (node (lf 8560081976655523119240) (lf 132506252353741) (lf 140203907735727) (lf 138553901154406)))) (node (node (node (lf 11074117765) (lf 59926672416805) (lf 50583239688212) (lf 8892402629997261095088)) (node (lf 117108257235077) (lf 12349513892) (lf 123709890928845) (lf 3260721)) (node (lf 121506840682645) (lf 69823350956087) (lf 486445941139210276) (lf 116558702215196)) (node (lf 125905692598437) (lf 110514274869385) (lf 16040943787) (lf 126456320278586))) (node (node (lf 900812294115631236) (lf 1062946280693858444) (lf 999917878962077846) (lf 8523800663)) (node (lf 819742003801809042) (lf 104465886920854) (lf 1826911) (lf 3277149)) (node (lf 14966579351) (lf 9371810785588751483038) (lf 130857454854310) (lf 123156577386536)) (node (lf 100617059377319) (lf 8560262142083443753096) (lf 132507057873125) (lf 125357748158536))) (node (node (lf 11678236816) (lf 62126769446953) (lf 1008925627905540248) (lf 68726792364093)) (node (lf 119309428007063) (lf 34638710399003) (lf 1144036915530088606) (lf 1638472)) (node (lf 88521223381137) (lf 106115221553312) (lf 62129454227529) (lf 131952938975276)) (node (lf 57177826205732) (lf 15906480325) (lf 9298240007368016167116) (lf 138552827412566))) (node (node (lf 29139004497941) (lf 132504104607913) (lf 68725718605853) (lf 140203773386943)) (node (lf 102814874558611) (lf 68723570860061) (lf 8302034753247350751392) (lf 109961363914776)) (node (lf 1351717) (lf 125908377182341) (lf 132506789388457) (lf 105565330604086)) (node (lf 1400875) (lf 123709085524113) (lf 1080995317913796782) (lf 139654889193596)))) (node (node (node (lf 13221798021) (lf 3984766962290204639244) (lf 120960776315076) (lf 974947)) (node (lf 117110136348821) (lf 101167217803412) (lf 123709890863261) (lf 3350935)) (node (lf 990879889489084564) (lf 106115691405471) (lf 1062977070777794724) (lf 126454307012636)) (node (lf 99517413499013) (lf 119310502125705) (lf 68726792478821) (lf 109964048269376))) (node (node (lf 95118293082253) (lf 16040468655) (lf 123709622509781) (lf 7986667575)) (node (lf 1253401) (lf 106115288719529) (lf 1576312652513886294) (lf 3211631)) (node (lf 35736342732825) (lf 35738356162593) (lf 1908841) (lf 138549740404776)) (node (lf 127005338427555) (lf 1925339) (lf 130307900350637) (lf 139651399532616))) (node (node (lf 10805715081) (lf 106114751783085) (lf 6241869907) (lf 68726725247036)) (node (lf 119309428007061) (lf 105015911211163) (lf 53332555735073) (lf 1867876)) (node (lf 123705863938193) (lf 55531042086981) (lf 57731139051561) (lf 102266661453876)) (node (lf 101716168335497) (lf 15906480269) (lf 1957999) (lf 131956428636256))) (node (node (lf 1243022086335823893) (lf 8855301943827497287824) (lf 68725987057693) (lf 3350935)) (node (lf 981886983952621714) (lf 35738221912093) (lf 1013430876934635680) (lf 125354526933016)) (node (lf 55528894341157) (lf 127008023060679) (lf 1080992019110461608) (lf 123157516910646)) (node (lf 96218878664867) (lf 1080978823225868432) (lf 62129856946257) (lf 96218878664867))))) (node (node (node (node (lf 1335443) (lf 102816082649251) (lf 1744981) (lf 508967238012370992)) (node (lf 99516339626131) (lf 29140480991253) (lf 105181121531399715726917660) (lf 3326241)) (node (lf 51131384602653) (lf 68723570810909) (lf 59930162520133) (lf 92369446043676)) (node (lf 99517145063587) (lf 57179973951556) (lf 7315742819) (lf 139650191573046))) (node (node (lf 110512261111941) (lf 97318390243469) (lf 1761367) (lf 679987)) (node (lf 100615582834835) (lf 7919353911) (lf 139103053652125) (lf 3244363)) (node (lf 10805829783) (lf 140200686117039) (lf 531485236149411938) (lf 98967321215016)) (node (lf 8412526040113757855906) (lf 128107668906181) (lf 68727060930637) (lf 126456722931776))) (node (node (lf 112711552966797) (lf 16040452263) (lf 119311441666201) (lf 2089195)) (node (lf 88520954929301) (lf 101716973658265) (lf 140202833862871) (lf 1277980)) (node (lf 1297089473536073756) (lf 106115691389105) (lf 7584161895) (lf 105564659515436)) (node (lf 1035927981531660455) (lf 7315497029) (lf 139104396091597) (lf 131955623329876))) (node (node (lf 14027202705) (lf 106114751766697) (lf 1827035) (lf 69826908110942)) (node (lf 7969822190145161576596) (lf 35738222026797) (lf 123710025212113) (lf 85772107743256)) (node (lf 123708011454609) (lf 112713432342661) (lf 132506789404901) (lf 123157382692916)) (node (lf 128105521160357) (lf 1513271053890756684) (lf 140203907735787) (lf 138553766936676)))) (node (node (node (lf 11074084997) (lf 1053944579064422562) (lf 50583239802948) (lf 132506789224625)) (node (lf 99516339658901) (lf 29140413874196) (lf 139103053766869) (lf 3260715)) (node (lf 121506840682651) (lf 1564735) (lf 486445941139456068) (lf 102265050841116)) (node (lf 125906229436579) (lf 114912455614661) (lf 1941739) (lf 117660227125306))) (node (node (lf 110512261243017) (lf 8707655931444491223180) (lf 7919616087) (lf 974935)) (node (lf 100615985488019) (lf 104465954168982) (lf 9298167940976811278492) (lf 3178833)) (node (lf 12819095707) (lf 140200551866551) (lf 131407277777063) (lf 109962437656616)) (node (lf 8412526040113757855876) (lf 8560226109437932765320) (lf 68726792429613) (lf 116561655005256))) (node (node (lf 1302673) (lf 35737416605737) (lf 123709622395033) (lf 1794235)) (node (lf 88520954929289) (lf 864792845361676440) (lf 1144037465621479638) (lf 1490998)) (node (lf 106113677910169) (lf 106115624272032) (lf 7047274537) (lf 123156845821996)) (node (lf 57177826205732) (lf 15906513101) (lf 139104127590573) (lf 125358687682646))) (node (node (lf 10403111059) (lf 132504104607917) (lf 53332555817045) (lf 17114718431)) (node (lf 1269787) (lf 33539064504349) (lf 123709890961617) (lf 100065759117336)) (node (lf 11476967587) (lf 125908377247941) (lf 132506789404841) (lf 138550545711156)) (node (lf 8560118005452542083208) (lf 123709085556881) (lf 140203773485287) (lf 139653412798566)))) (node (node (node (lf 13221601413) (lf 59927477755949) (lf 121510599237781) (lf 1085498367919390896)) (node (lf 117110136316053) (lf 12349513876) (lf 139103322218709) (lf 3326257)) (node (lf 121506572181645) (lf 69823216705591) (lf 130307766132901) (lf 117658213859356)) (node (lf 99517145063557) (lf 128107132035271) (lf 1941613) (lf 131953878499386))) (node (node (lf 900812294652502148) (lf 11879702699) (lf 122060287959190) (lf 8523800631)) (node (lf 963857191877664914) (lf 106115288719541) (lf 69825498701915) (lf 3211615)) (node (lf 14966841503) (lf 9371806279240076607646) (lf 1071984270166769830) (lf 125355600674856)) (node (lf 127005338443943) (lf 181426532859980) (lf 139104396091627) (lf 126457259802696))) (node (node (lf 9731940489) (lf 1369155862660481064) (lf 1008925627771322520) (lf 8389492828)) (node (lf 88520954912905) (lf 279256166205636650) (lf 1843297) (lf 1736788)) (node (lf 106113677893785) (lf 1613893) (lf 62129454227497) (lf 138550008840236)) (node (lf 92919941079177) (lf 13758931085) (lf 9298240007368016167084) (lf 139652339056726))) (node (node (lf 46731190542357) (lf 132503030800529) (lf 68725987057749) (lf 140203706269886)) (node (lf 120407060603027) (lf 35738221977645) (lf 1013431976714764448) (lf 116558433779736)) (node (lf 29140078370853) (lf 954875284611965060) (lf 128108474212521) (lf 109963377180726)) (node (lf 163831125213227) (lf 132505178546321) (lf 1144046262788374702) (lf 163831125213227)))) (node (node (node (lf 7231862348606289805445) (lf 97318390292645) (lf 120960776315028) (lf 974931)) (node (lf 117110136283269) (lf 1499191) (lf 139103322218653) (lf 3178821)) (node (lf 990879889489084556) (lf 140200686117051) (lf 127558718357668) (lf 131951865233436)) (node (lf 125906229502117) (lf 128106595147913) (lf 59930565189677) (lf 116561118134336))) (node (node (lf 112710479126669) (lf 11745452199) (lf 119311441764553) (lf 2089213)) (node (lf 2147688468) (lf 106115288719513) (lf 1576329145255452762) (lf 3285391)) (node (lf 53328528777241) (lf 35738289143856) (lf 62129454243941) (lf 139649252048936)) (node (lf 127005875298467) (lf 15705260236) (lf 139104127639725) (lf 117661971955796))) (node (node (lf 11879456905) (lf 132503030849709) (lf 423388948615282714) (lf 68726725247036)) (node (lf 119309428072601) (lf 12819325083) (lf 53332622934096) (lf 1884262)) (node (lf 123708011454621) (lf 1459212463857270853) (lf 7584161865) (lf 105565196386356)) (node (lf 101716705222821) (lf 8707854109071898083468) (lf 69826572574827) (lf 138553498501216))) (node (node (lf 1243039678521868309) (lf 3691421747) (lf 68725718556749) (lf 3227925)) (node (lf 1286173) (lf 68723839311917) (lf 6913040483) (lf 126454038577176)) (node (lf 1315079681447624741) (lf 14362935495) (lf 1049465172316979368) (lf 125356540198966)) (node (lf 102816082665643) (lf 1080987069898653840) (lf 62129856946225) (lf 102816082665643))))) (node (node (node (node (lf 10872832132) (lf 129205167022243) (lf 51132995624981) (lf 508966138500743216)) (node (lf 117108525670547) (lf 33538661720085) (lf 123709890978005) (lf 3227941)) (node (lf 51131384569877) (lf 68723570745373) (lf 59930162520101) (lf 94568469331996)) (node (lf 125905424130211) (lf 6979919940) (lf 7315742763) (lf 105565599039546))) (node (node (lf 92919001391241) (lf 130304007577765) (lf 64877494984786) (lf 64877763379250)) (node (lf 118207768879251) (lf 105015642742935) (lf 9298167940976811344076) (lf 3260747)) (node (lf 12819112095) (lf 140200686117023) (lf 531485236149411938) (lf 100066832859176)) (node (lf 8412490009117514285188) (lf 128107668971721) (lf 68727060930605) (lf 131954281152576))) (node (node (lf 918820095555379332) (lf 16040583343) (lf 123709622493385) (lf 2089179)) (node (lf 84122774184073) (lf 106115288604825) (lf 123710025162911) (lf 1376296)) (node (lf 88521357631641) (lf 106115288670369) (lf 62129454243913) (lf 109962706092076)) (node (lf 1035927981531652258) (lf 7315628109) (lf 139104396091565) (lf 138552693194836))) (node (node (lf 7674638256168252833928) (lf 97318390276241) (lf 14967070875) (lf 69826908110910)) (node (lf 7969822186296669536392) (lf 35738222026781) (lf 123710025179345) (lf 92369177608216)) (node (lf 7084274890716363292816) (lf 125908377215173) (lf 128108608659657) (lf 125356405981236)) (node (lf 6789194545579406164104) (lf 123709085556937) (lf 140203907735783) (lf 139653278580836)))) (node (node (node (lf 13221568645) (lf 1417261) (lf 50583239802900) (lf 1085498367919587536)) (node (lf 117108525703317) (lf 270245118056103956) (lf 121510733455517) (lf 3326251)) (node (lf 86322065875085) (lf 35738356244535) (lf 486445941139456036) (lf 105563585773596)) (node (lf 99517413531813) (lf 119310502125765) (lf 15906726059) (lf 123157785346106))) (node (node (lf 756688309946753156) (lf 1062946280693907596) (lf 119311441649815) (lf 974903)) (node (lf 118209782145171) (lf 101167352037526) (lf 9298154428528259072156) (lf 3211601)) (node (lf 14966579355) (lf 140200551833775) (lf 131407143297191) (lf 116559507521576)) (node (lf 100616656707747) (lf 8560262138234951729288) (lf 68726792233005) (lf 117661166649416))) (node (node (lf 1433745) (lf 62125695672361) (lf 1008925627905638600) (lf 1144052859522465978)) (node (lf 101715631349911) (lf 1531963) (lf 1008928926708973726) (lf 1523770)) (node (lf 123705863954585) (lf 106115624206496) (lf 57731273269289) (lf 125355869110316)) (node (lf 6979657764) (lf 14027432077) (lf 130307497500845) (lf 126458199326806))) (node (node (lf 84672462880915) (lf 132503030833297) (lf 68725987057755) (lf 17114718399)) (node (lf 87421711769747) (lf 68723570860085) (lf 123709622460577) (lf 102264782405656)) (node (lf 11476983971) (lf 117111747289221) (lf 128108608430249) (lf 139650057355316)) (node (lf 8560118009301034123400) (lf 132505178579089) (lf 140203773452463) (lf 138554572243056)))) (node (node (node (lf 11074183301) (lf 59927477723173) (lf 119311307415701) (lf 1085498367650955440)) (node (lf 99516339626117) (lf 101167217803412) (lf 123709890928797) (lf 3244349)) (node (lf 720662262378037388) (lf 106115691405495) (lf 129757943210180) (lf 123155772080156)) (node (lf 125906229469349) (lf 114912455614601) (lf 62129722712165) (lf 138550948364346))) (node (node (lf 1155085) (lf 11879702695) (lf 118761685827734) (lf 7986798679)) (node (lf 963870386419859607) (lf 101717107974313) (lf 69825498701911) (lf 3318163)) (node (lf 8191210140627843104918) (lf 1581121) (lf 127558852591782) (lf 126455112319016)) (node (lf 127005875314855) (lf 1794253) (lf 132507057873069) (lf 131954818023496))) (node (node (lf 10805715085) (lf 1369155863667154988) (lf 1794139) (lf 8389492796)) (node (lf 101715094446217) (lf 279256166205636634) (lf 53332690051105) (lf 1753174)) (node (lf 123705863938201) (lf 55530505183301) (lf 7047258185) (lf 139649520484396)) (node (lf 128104447402149) (lf 15906611405) (lf 9298240007368015970476) (lf 125359358771296))) (node (node (lf 46732801155093) (lf 132504104607889) (lf 53332555767837) (lf 3187075)) (node (lf 120409073885339) (lf 35738221977629) (lf 1013431976714698912) (lf 117657945423896)) (node (lf 55528357437477) (lf 1026932878649892996) (lf 132506789159081) (lf 116560447045686)) (node (lf 163834346438699) (lf 132506252353681) (lf 1144045712696983726) (lf 163834346438699)))) (node (node (node (lf 84122371432581) (lf 97318390292621) (lf 118761551593620) (lf 974899)) (node (lf 6641530511650192507012) (lf 64875347238962) (lf 139103053717709) (lf 3195205)) (node (lf 990878240020267148) (lf 106115691372719) (lf 129757741613220) (lf 138548935098396)) (node (lf 125905692565637) (lf 119311039013061) (lf 68726792478765) (lf 117660629778496))) (node (node (lf 112711552868493) (lf 12819226795) (lf 119311441764505) (lf 2072811)) (node (lf 204820) (lf 101717107875993) (lf 123710025195735) (lf 3252619)) (node (lf 53330676293661) (lf 35738289143840) (lf 7047274597) (lf 98967589650476)) (node (lf 127005875364007) (lf 5436448837) (lf 139104396091621) (lf 123159530176596))) (node (node (lf 14026940553) (lf 106114751783081) (lf 14967087323) (lf 16980476124)) (node (lf 119309428007049) (lf 12550758555) (lf 53332622934048) (lf 1966192)) (node (lf 106113677861009) (lf 1459221260487196741) (lf 7584161833) (lf 109963242962996)) (node (lf 97318121808009) (lf 1712209) (lf 69826572574823) (lf 139653010145376))) (node (node (lf 86321931657363) (lf 3959857203) (lf 68725718556701) (lf 3326229)) (node (lf 18143888236565) (lf 68723839311901) (lf 7181475939) (lf 131951596797976)) (node (lf 1315106069726691365) (lf 15436677319) (lf 1080992019110232232) (lf 126456051843126)) (node (lf 102815948431523) (lf 5839167571) (lf 62129856716849) (lf 102815948431523))))))
set_option maxRecDepth 524288 in
private def p2482595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2876132834a81ab016c00580d50061286e03c8a1993d60a2a50bc47b0cb12856160829a942701cc14546ab8d560ed2508c0770515283e2c58616941b05e4505c55503a528262ca865c940f09fc171828a940b09f415141db855a076c1594897855e0ab41218896873710d41cd843894070bbc32c4a0185d2195a4ffc077018527f604589fb80fe001a4fcc02d075d27de23a840e93eb0dec29849f384fa25624f8c179114127be177881c93570d644d549ed851a27ae312840e90db06bc43649e98c760a8218dc31b13cf03c417049e582b222724f1c26b04b6014a4f0c5db0c29277e03880c293bb01c414549db849a0d0a4ecc0950529275e04d829493ab0d541c349d3826a134a4e8c41b01b610824e7c4fb0792106a4e6c63d0dc5272e09780fa9393029c03749c7836e0aaa4e2c13f0685270e310850e93830ffc20749bf832e26f616082929377067414c49b98aca14624dbc075132d26d61f084e2936702bc15749b185ce26b24d7c62f0f091a9635283b4935b04ec19f49ab89fa14324d4c0ab086d269e1ac85530a2525d60368974934b01e44d1c4771339268628886210821267e1ac8888933b0d64209499b81560ab24ccc30d0555265e09e80c2932b0d54209499382aa04824c8c62b0fd9263e05582bf055926360b9828c931715a428c498980ee10424c3c3db024126161398618930703340f348dd889a2372407c8db0c7e203a4c0c1af055525fe1b6851e92fb0b9419e46a78d6619e61da86790d4d25ee022823292f30d8421e841a92ef08f40b7820c92eb04ac07d497386d614724b8c2eb04fe20b24b7c941033207b428c851d07a6003c1ba488f8332223a421c14f108525b62b0896b87c20e224b4c0ab055d203631f880c92cf0dec2b3853692cb169c32b49638a8607324b0c54f039d257e48c895d87a2236a4adc48d084106b603b8290834b069400181ac92b30c0c144495787ae163c1de495582be09c44a9c2c706a125461618292929f168432b494d833207b24a5c06100a525260cf818b000d251e1b6841a928b0d9c2b3851c92870db41de494183320dcc28e493f8bce185c4928327099219d249ec363077924ee41384f69273178c2984937897e10c249ac0a900a524ce09c833e926305cc144492f84c2014a496c5b30a2d24ae049841e9253008c1b483ae901f203c493c3610835249613b826300a5248e2da89218b8a0ef2350c0610476014a33bc6770d420ed248fc0ab1159247613f82e30511246e27e850e9233197c46cc5b50b8a236248bc12f08ce134248ac3ff0851244e0a38052922301dc487c28b0c4a1042486c61f0cd123b613288ec921718d4484c3150541241e0fe88ee920b11ac2104903848607ba453c2c1114d24061b3851691ff177c30048fd83fa014a47dc0f300dd23e60ff82e091ef1a8c1da48f5832e0a62479c2e50f2d23c63b882eb0e8123be078805291db060c0f348eb811e23a6251841c91cf03dc1de48e58c8619243f948e386560ab233dc67b0d55227618c889c91c312dc33448bf824e22fa2c3c25900a5086e19682ac843306cc19482a883f3086410d858703f1237e14a8293010a200246ec3e709f5236e31f88d98c820ef246bc49d02ae23561f8844d09f5234e17a82e30e852346192832700a5233e0f7816b03e1233618b82ac919706cc02948c985f20d0a463c1ff0455231613081ee91870bd417c8754918309a40c981f0917f08fc02948bd830e07b245dc189053122e60c48292916f16fc28c48b584d2171c30c48b3831e09a40f848b186620ab2457c1b703d922b61bd8436915716b432b48a9800e020c20f48a784ca063c0f848a586ce1472451c1af055d228613e828c913f13f429f8510913b0c6c029489b8366225244cc239112f049c0294895863e0aa2449c25f036607ba448c25f00a5223e0c38006835707c40f7816b035522360c282929117197c31f880e91130ffc20848878b8609b41f88618910b0dec29b4883811201ba440c081052921fe132818f0582079a43ec87d04ca09a43d3487d8e8a09cc3a9487b8896020c0734879858a0b1c3ae487787e20ec243ac083000d1a3635e868c90e71d9c2b8876a90e30b0c162872a8b7316e4428486f8d821a8a436c2ab055e04c405a486b892e1072434c5bd101d219e24a841c90cb022414a48638112001a430c13f09bd217e2b4853290bb177c301485b82760d0a42cc18d0342001a42bc08910ab0274003485389661992428c5cb0779213e24d848b077921362ca86569097020c20e4849883a106c0418019000d211628e88450a31211e23f8658908b0f4c1ba484382c2014a420c54d0f6920fe140830f054120f604d8298907718e429388398c460a8a41bc281054520d62358654906700ec1194831829a057c029482f88f6137a416c175051120ae0bd8288905305bc0e3482782a20594029482589fa149a411c27d053d20862e1819d0a31207e0bc8288903b09fc145481b846608bc0b6820c9033124c1de481782820cfa40ac3f709ed204e160834a834f000400281a6902309f4145480f891a127c1de480d891212641de480b85020a82404c2db045d201e3228647077920160ad814b00a5200e0ae834e900306143ffc195000d1ff62b681b703dd1fee311829e8ff302040034491892212941de47f786ce106a3fac185000d) (ReplayFast.packedGroup 6 0x246a485c281121523062b988c091270aec44948878ae2221a414c23d10512bce191835095e3177c41249f9898a13d216dc2db120f0c1442342db85b61b12253c37b13f10b6e57586d10506101408682db120e129c1a74aef80ee27ba253c31f064229b401d811d024201ac05080fb0006005c1dd84a695db01dc51a490795d60b6c368810d080a0a0c18b890695d723e43664ae9897621be1da886f0d69129e106822885b71b4425382da95cf177c33342db8da20b6c1a74ae58ab2157c3f14201840208aa16dc6d1021a0c3457282db0d9d2b9613f82ef13de2b8e038811b01da0b5a570c35907092b7e177865690131564351c3590a251a4e177828a85b7227401d8a2705b60474038807f011605cc404859515be2b8457186a300760b6c572803b05b605cc349828d0f02188c4a4855f0a1e1df2572c17311421c9a571c17311421dea570c47513d92b7e51880069133018444c4add8556033c1594adb859a0aaa569c6230a1d2b2e05782ac920f192c4838adb008a08841de80f705c1241e5698acb120d2b6e090811d002e03cc0504ad9896619a256bc50f15ab188c1464acb808a2b2a483c9070242047411480f701e6163c05083bd00160f340334ad3845625ec1018ad18c9a0ef2305c4c909ee182c33a4acf8b2a08c2566c26f04ba014a565c22305c203dc5484907823a241c1144ac786aa1032520c20102e11aee2e785bb07791a8e01d8a2707ee13ec06c80668bc30ed42f086a30d821aea35ec44d07e213ca349c03b144e0b6c038817311410b6e08e82db04511a0e34986bd0d050436520810d0d9100460138a5101d60f64008804a957309c412f8ab895430524029410d821a2a82560c0b10559255e1eb83d9045d04364ab810c957702ac219495788d6280c42786ce894f0af41a9431b805a03aa0d4c46b1405043636881a9021a11ac55a825b04d61944202805308d60c6c2308957043a129c1e8851f0db62a062d0865482231b9c0bc86fa821b1b44088846b021a2ad20d4c6d1022211ac0d48a8104da2b02540c1110da206a4328840508d62aec5638a030f2a1ca432a859515962a0415e834895971e3c328840508d61bbc03b89ed13ee104c0b9817907fe0d544bd87910f1a129c290845f0ae215941bf845508612b261e583d70c292b1e23584050ca20aec1a481391502280c4ff86ee95772aec53644af80ee27b20d4c651080a118425383d907ae0f44235810d04da099412d826b0e72014c0a480f10636045c10e80710a3e27b4089c1790fc504363288405062e118425383d708d60a0c4bd817302260d2415d810d00e227b2086c113094e0f641eb822f12f605b41e5810d158e06a42578232956f170c29044af801a12ba551c30505de1c32088c11108d623e455b846b1546213e325884e957b192c3c3467b88121032088c11114821b22255c3b50cf61a12089c1590226043208ac5e70c2104462358a030d9e1b44328840509560a0c0888265022a2af4164826b04b62ae60298149069904563288405150209ac12d84ab15922ae2088c6d10222194420284ab022a0a0c564810d02b200ec1a48461022e0b2425380f314620f5c4bd8191000d04463688651080a12ac08a8a8115920444230803b094e045c1e580f3095e007c1eb800703fe08ba564cabb11392b1e08b823301e62522562c5c30a35292e1828a4a954311ac55086c495870c1432c4ac194061e5255fc26505920d3234ec6770d392af62358abb113a2ad255dc651080a12ac027815904d600ec08a811708c6129c1dc83d71012206a55cc05301e20b840ff821f13fa045a55bca030ee12ad650186ce955b0b241a9410d89562ab4086814900a607f4170411588d601c408a89ed02e608cc559c5950ca926be31489ae956309b41a748f98c5e2812088c4ab155a01fc088808b11f2001a556c461155a2abe1eb84a6955b12ac23084a707b2045c483822e955718b43178778955309b41a94aa78b921852257c06707b200ec2574aa58ad6179c30b4aa38e162a861828a1a953f05e448d4a9d82720d3a54dc0fd095d2a662f285b70c292a5e13e881e952b0dec2184a9387fe1032548c64b0779102631084090a21146e0c9851a951f176c30b4a8d804e2a2e536834895130ab415580a911952a1e1ff8a72950b06cc1554a838c2e18641eb858b07792a060aa8163095529fe235865894fb15142ae87b494f70c3453cc5db0ccd29de098805294eb117c21849918c522642539c4b7085129c61e883cb075129be2ed885294db0c8418f805294d716b432d4a6984fa0a22526c565149a24fa533c27d1059299624d83bc94c7213c38248419082158c2a587368dfb14ec37385630a9a1bcc37e8a6187e224fa420c8410e59297e492834e912309c44484a5d81520ab252dc32f0662014a52cc0ab01d1295e138835294ab13240294a53858e0d4a528c02700cd293e2f283bc949b0fac4034a4b80f20a2a524c573148f16cc28c4a4594061ca2521c5c1100d29062358a38947f169c36f4a3d87fe10aa51dc3e10c0d28e61818658946f18bc15144b18ae2145a255c4b1076e12aa4a6c025129928d630f828a9467066428c4a31830607fc1144a2f83fe05c2516c0f3023528ae13a8a29805607ba513c03b02a60482512c30d053d288e01681ee944311d432a4a1f8bce14c244dc2bb1135)) (q (ReplayFast.packedGroup 6 0x1e8a22ec7e30f6e11743f4450585d20bc43d1879b0f4a1e9c3a285c308bb06745c7418183021b3a203c4ff16410b4e01d812083031b0c36a818117822e345df818183021b0a168c30d062a182c38141f788f61c4a0c0c6d5171a07dc347859503020ed416880bf00e2101c32c82f10d1201c41da865905e20b4c22e8837173111765d8829d173a2e545da8b870fad0b4e1da865905e214140388bb10f0a16c41698b95176620dc22e478580e22ec41e2840d0c4a2e145c8450580e2160c3c285050c4a2e4222ec70b176a11743a046898c3a2b1c344440780e20ed419b847508e211f42038a4d0b3e0512526ca4d0b621e162c185850a0a189c1408b9b0ef9141615a8b9516620d3222ecb7702410b461da80bf0d1e16542d6807116fe16ac2cd86df172e196419b845d08022d9c206850506b2189c3c282d10cd212cc36c8b6f0da52d9e2d6840105a610345ca86e30a0a189c140870b0e8204841368b66972f1874314862f0c562ee42068b950efe0d643ba87410bce15ac136861096ff16ac2cd847508e21a0619b81458d621a040a280c0876b0bcc42341818b2a16642d085a70b4a02fc1da807100ea0604200840d06aa1a2436286c90db62e9c5d146898c5e2ee45c1877d0e82067428f43b58b4e16942d0859908e2060614183b50d1206040e74a4d8c522e543bdc62f0c5626bc3be87810ef629343bf4785972a2e5c3138281172a1e0438587410f0a1dec3ba8ab1064a2dfc5b74b95856a2e0c1a9875704da1fc2347c655017e01c42058b950d1d2e9631085288d1f1954205807108ea195c17982f10d8a1b2436d8387174e2e5c5d241f7971a07dc5e6865883ef07dc36882d9849a07420fbcb8d179e1b44364865308fa11c423f8bd3017e01c4362811b01da1aac060868f03a207dc19d82d897a7166c05f807113761b6a5e8c4750db12f3e5c68657179b0ba43684bcb84da0b6a5e4c007008204825e3c1bd0a652f160ce8292978702c40294bc196ca1b2a5dfc2ef0d952ef617482ef0eb92eee18a86668d7305cc0e745b18b620ed435c445d8d561a5412b81d085a712d422e82d30cd12ee631489af0e421d5c5d3cba702412ede03880be976b2ed43a78b9d0e812ed61368349056a2e665cc877c97671f9c4dd875697631d4c4dd87e2975f10042064bad8c520c443334ba780760ad45368ba69757092c30146a78bba199a241c6a709052ea619182ac974f0a6c1128348974b0bc40388ba397362e425d0c47d173f169432a4b9d856a2d3414981a1033a063400380850e0d2e6e1408b99853206743a04b978c5e2aac4d7877b16e61dd25cacb4d0a1a188c5c9c61b17230a8c36649958b2a194c4ca851e971f159c28c4b8d930e1b1a5c5c2510e452e261ff862d08552e1e1868a6d0cd212cc40a4b85856a2cce1a98b330699182e1a7860b12492e0e19182b506992e0626284f696ff1324260805300762c1a5bec24d0ea9261e4c386e096f701141ee4b798082001a4c3c9870da92dde01d88d096eb0c4412982e30679261e36189870c7e19041de865f160a17142e587430f2a1e445a5c24f02ee2c0e2af81cc930f2d2c4e680bf00ea01dc365865f00e22c0c31f8641124225f44c383bd0b8a1e9a5b9c44113f117362e385cc96e318b448a4b6f87e213da57ec24d15f92db63a985bf0e9d2d2e4e68b4b017d261e5a6890b077a261c3854b4b80ee1b2c2af80710cbe2d2c31f8641053205cc3688b4d03a6093c48583bd0ba21d025b5c24b069d2da6582874496cf00ec468834e96cb09fc5084b63961e1cfa5b0c62f0eb12d7e0bc828c96bb05e456b4b5b856a0a4a5acc27f05c60b5a5abc2e7027e0cfa5aac08516a7025c003497d862225f25a5c55f00e22d2a5a8c90b0d992d3e0a080c0969b0ad414a4b4b84a60a645a4c17303990efe1e083bf082517362e687e2968f094c1a046b38cf21acc2424b41968212ea5a2c24b03992d0e35a84ba9683100422c840e967f01dc5034b3d96761b2a22ec40108da12d422e4b3b80ee02fa59cc19b05352cde1888668966b0c445734b3386422492598c30d0ccd2cbe2ef86310cc9165e2cb84ff0a1d12c61b184b0965b0d8c2b3851693630c444d84b2b86a60d3419089e296530f241de4b2789fa150c2874b2587c619dc3564b2386222382590c1770a1d2c7e12181c2963b0d541c248e18c662382573c63115cd2c6e3728085000d2c6631c8543162f13f429449a18ab60d644d04b158b8e197a589c56103a524864908752962318fc3208850961f17442de83bc961b168c4d34b0b800e2c260428294960f048408e808501f525f6126897c960b197c581c63f0c8217441de4b01849e181a57fcaff0e0e0b943864aff85ce0bec3a14afd82ee074a57dc7d70ab21cca57cc12b00da02e22c3c3f70c31099e133858694bb0c5c15e834914ba278a4a9c26512a5272604189c895ef279c4ab822f07aa10824f3c3d707a6108247bc0f106560b8238cc25b04d61afa360c7350b421ce235fc89d13ce014a35bc70502f21c6234dc5b7077918ee31d89148d2b1a6c34a468f8d361a3a342c69b0d0919fe34d867e876b1adc1da46878d7e1a1a33ec6bf0cf91ac636088f68d531b04358469f8d821a7a1dac6a907692a2615f8a8895eb0bf44b249cf8926273a515c5771455146e2b4851a9253112c494491b8a7e) (ReplayFast.packedGroup 6 0x4f423d84e298e306cc19782aa98df07a400681ee98db06440f84c6b80d210825d2cba508550096012836b075931a60db82ae98cf319c3b682eb0ea9319e17782f10e7d04ae036812a98cb09c45364c57862e0aac0d981af18ae099413886bf0c960822631c5df0b4214f43014c61804a317e0cc81f098bb0f341fe4c5b911a001a62cc2fd1155315e550834898ab0d241248aa098a7218c20e4c518b42313e27e853d0a1d313601681f0805700ac0f841198116010c08c4c4b8b7e257c28f412b825602d2624c533073214e2433c43b10cd003e0078006988f06f41574c45806603a2621c0e5001603a2620cad3051d270623f89c094c3156c5304c3f85c60cfa61ec1e900ba07b261dc07900e61bd261cc30505ee1ea261bc2f9186b094c19e4c338c520c4c3344c318246252a617c4750caa26543e54c2d847e090c0b84c2b831a0a4a614c2c31101309e2db8200984b166c32b4c238b5a05ec5698958984305ec60fc5511799188620886210a1930761f084dc983709c412f8a6d00a60ac605482b09833029443d4c17815610fc21b4c1588f62b0a609c15f14d930462398658981f11ac32f486990d21d0a606c2f7181711dc50d48af857e22ba3a6c37b0e9930260498006980f0afc05480e8980b0afc3fe4c0381d6049407343c58a22143c1e2835c980301c41484bff8042001a5fec1b7057e0aaa5fdc623103d2fe614486230a212fde0bc8512904315944104aa182b22a825fac5e313e92fce13982c103d12fc62f1853297df259c34489f497db0c0c4df875a97d7065c1494be98aca287a52ac6150cea0fdc52a4be7974a109a4f5c9eb05412f96134861097c7167c32b414182820d0a25ec6b509792f862358bbe97a70a2c5e9865897bf05cc28e42a38c4a0a8a5eec6230a512f6e189863510452f66237865897af196432b83c708de1a925eac07305212f4e0388bcf88d610725e6cad305112a7e2d08a9e978304941564a6186b229825dfc35508412ee62cc8656976b0f842a388fe9767021c04c8006905f04f4417494992921d0a5d8c435055e090c09a833295e314f43188af0975b066c0034ba7812a0a5a5d1c2fd06792e760de82b2973705cc14c40b3886e10c4099806901652e661c980e2972f02440034b95896613825b3cb670a2d2e1e046829497071884292400f8126107c00780e6891b123420e4b7f86d224aa5bbc6190c1e08ec2fb4b6f80e6265a593c179164d2d9e00d837491b323644454b6582b2295a598c24f1625298603b8a609643203432f4b0b812621d22dcc5b90a3d21a64458869160921b615b886c95f716fc4af851695ab094c5894ac7832e2852553cb110cbd22de2b988b6925f0be4174875a8e070ba438140a381d2039c0a980a284eb09d44974a73831e0a4a530c17915aa05e42884a4d824a02ca49fc3f1076524f620d841d00320dda49bc49307d613ea484c487098213d2443c41f07a21072429c0730f0b0bb4145459d857a29b415582ad037e24d2203c59d080d0fbe15c82ae840f081c0b8426f84de0fbc553477b812a0a623a6c4c508611c0e17c82fd05fe1d6c3a1870d0526066c0c48b0a8dfb18cc25b86648d1f18cc2144689848a0702340c4710cb1182e58587068b672d4c3854505810a0a621c6c25310b50b461ff863314e509e62ef86310a4d05160a286ce830317042d983bc828b06045c681450daa1b0c2af86df0abe15342b185590a760b441c686db0a0a09e45b286570ebe1da43b2859507e2183c27b893f0bb612cc332876e84f314ec314862d0ef609e429d868f0646182a282c2f105de1cfc3af88870ec90e365df87ca85a32ef45e042798fbe18a431689910f761f541f8844106f614c449b83a90bc624f20a2c6d5171a06042af85630ab214ec13c81450df61bcc37f88210dd20bc45c286ed0c5e1f2c37c86fd16de0b4456c8702828b157c2a685630ab214ec0a28909071a14143c28689149a0ed432b865908e211f43a6859f0d011d363a387570e9a16c45b7858310a52936314862d14991e1629d8b830f0a0bc432b859514c221043ec83f116de182c339860e94c3179c28c85330c22063413181c08f0b1d1c3a88a610e9914163d98afb170a0fc45b7877d09f612cc220863b0f990e3623a87850a0a28842ca865905e21d1c3a885e70a2e287c1c6860e921314ec136834f06a60c3415a88210f661f843be89090c5e2bec1f88b6f127e185c2598b210fcd24263f0877d0c5e28842ca86110bb6179c33387e68f0b11d428286590d130bc41798757173a18a43a08281121114163a7845d85e219620a2c33708ba1d4c17887cb0ea60bc41da86570cb216bc2cf8471028911763f187e90f6e083c0ce845d0a3a16542dd85cf06aa28843ed8bb100e222243e883bd08820dec49b4279971a06042ac85630a9a157c28286890cb2157c36f84750f0a16542b1853b04f22b1c3cd87ab0f420fc45b78a6f8c5229bc3074b218bb61992563c6c912fa1b8a13cc5950a9a14ec36c86dd0bce14cc307861107ee08dc13c4a4d8fbe1eec3ea83f1088213ea3e5c4750cb11ec65a786d08f0b15642b1854d0abe141432b468f8f961ec43ec837b143d1a262ac85630a9a157c282853b041e196432b847508e211f42ca845d0d12208434785b10fce160c5d6468f8a761ecc3f08afb07e2179c30746899042))) (q (q (ReplayFast.packedGroup 6 0x338c13c88870d8e20f457b8cc70212208c0b88173045e1654572820f01fa31243b384d90c921dba26cc30d0c52318c3ae865504a60d042358607027219a41ef84d9096613dc3b24c638c520c3416783370caa195c18486690cce1a6422c85dd19a20f0c33c4c498c9a07fc66d8ce304f2221c3638af7198e0424411817102e608bc2ca8ae513ca195423586d1062e22740ac812100e22284146877d0c4633d257bc10919b6226466e482382120c3413c888719b61b1c41e864d03fe338c0b581bd0452092c57b8c490efa18bc4114c498ab205e40e64af78eb20a9631782a4821309e44438cdb0d8e190c41e864d03fe338c54882e10c921284078810902d606ec0de8229046230c438c8acd0b2a0f344f38071074a2bdc3b787590eba1dac32a831318662d1c25984d7162713dc36c4af798c6195c0bc82f90f450e963b687e513e21e0a084c1ff05c203c43268a91094209e44438cdb0d8e190c41e8ce302e205cc084876d0fca156457b8719159a0e940908071011e228416682ab0f052bde3b6822f15ee16540388ad6821307fc13c817102e60b843268a91110e336c363883d19c633dc3b38b13198e2bdc3b5810919e61d74505c25314152c4e3b3855901e2092c566876b0b42180c58985db1892333a67bc83d0c9a07fc66d8ce304f205c40b98a9109420b844438cf915ee01c4047810919e633da67cc2e101e21c6456683a5024201c40478cf7859a0aac631c29111420be43b943a58d420424299841d08420e942c048878362221a360c719159a1cac36089e585f2195a13cc643107a07fc32689e515220b84022897f01e209e413387250e6a318c567873a98c719344f28a91008a07fc17080f104ce09e44bf86430452331c593c17319d92b3e38c8acd0e561ce42adc2f9129d099e1338a3084f307fc4f282e101e21934548897f008a190c41e855b00e2023c0848cf3164e09e43f0876918c61e9213cc83d13ca1934548897f0c8601140ff82e101e2156c038808f039204246798b27059a192413c87670f461f9c17c8549055605ac567865684f320f44f2864d152225fc321804503fe0b84078855b00e2023c0848cf3164e192413c87ab0ede318e17c8179052109e641e89e50c9a2a444bf8643008a07fc17080f10ab601c404781c9021233cc59382cd0c9209e4155816b0452092c5668c630dbd09e627e854d19ea2b3413c8ce699eb08bc114859502e6143a593c1ff0fca1fac3b6817903920b34450878305562c9c0b58ace8ab70114250812113ce108457b813904620d541b0824b0e322b340b9855b19ea1f9444f87ea99eb33d444f8cd10fd133d63b388c90f4533ce0ff82e101e2278c1a749e599b6190c4f28cdd85ba3372089c73902261daa678c7350e72313c39b4cef99d61e9a674c76b11421e0266ccae719e9279632681ff19b6338c41e889919b208a4663817313ca04e41868cf1065a33a4392873b0e5633bc3934ce999e633a43b587a70f0233be17c8a6899d333bc6798b4719d133c609c830d19da33cc67887f119eb1eac61b876e99e71ea45a387ee99e333b436f8ae719df2d1c3d24ced8e6a1cec39c8c510e6d33ae67487a499cf1fc43b58ce70f4d33a63ae8a9f0f45339e5ed878099cb1ce439e8ae70e6d338e0c586bb046133863b582530e49337e4b1876892ff062c2e7897e96271dac3af8b130e493376326811d0c9612841de4cdb8c9a335a66cc64d1462335e0228a90907b062441e4cd58ed62b9c3b445498ece1df45ed87a28a7b14f466a87e10a921f8a66ac5430aaa1fa229ec7350e7214f439b455b8ab615542b087b28ab71f8c2ad87b699a70be41484cd18b42144a667c3610942106a666c3690132107a2fdc4b50cca17ec26e4ccb86320b82664c617079a1842663c5d9045d33161ac8620998711d42094cc1831a0a6265fc041046532f62ac81ce997704b407d4a7786a60d3411c805d14ed28b60408157145932e63f383130ef932de64082ab02e208fc1994bad857a0ab2517c1891759221e0c18a2e8d37221c65945d98b921a6a2eac5d50772176213cc54904f12e0e31b8b82804b06640124c578576315a55cc2bb15712a7e2a48a9e92df0bdc5ea486d800a21b24a6c94d12dd32d6222891e991f0aec6474bef85e6285a5f6c2f117d92f061988bc09357159c5f7485384fe214a100c5bb040115062a089aa98c315d463044b18b8212c2490cb0f12412fd62b58bf496db17345b64cb38c962b42100c18b040132c6090811b008203cc003493f889a24fa0b7c16f038532be12981cc995b02440ca82969957016c0194ca980be00ba653c367083d32961f08384994711d4650c2f90cb131761e483fa8a8f151c5c1cb83085500962ba836b004a31742904c9f836e325264ec2710055326e1ac841099330c5c155439988720e6421a4c97836e22162b78884929b15d44a64b65810e001a55ccab916ca29b264ac5690a6d324e18688e0992311ac4ce4c8f912606cc12f8c8f001a07a2647c04f0062224a560ca6d1582014a61ecc3d006207b2646c1b306520aaa645c4a50cbd2ae655c834a9913177c37e4c87815e10e2642c0f3023d320e2a08b1697af30945eb4c81855e04c41554c7f80320dd263ec7010dd60be43784c7b8b4605ec6274c798942123c1de4c77883e0d542864c75883e10741e8837698e7) (ReplayFast.packedGroup 6 0xc341dc86490be2035c13c81090452255c0b5818905560acc12487ed024220140ff822f0b2a1d943ce8a210f411d960ff8229031208bc2ca86550eca11d44f287608ecb07fc1148189045e16544f287648fdb000c00280c901411afe56685c9045d152666d81ff05ba23dc133864919660ee413c81090c9a338c2f880d70a9206241148231049616541eb83cd10461afc3f187c50fd21fc43188a210fb61fb409c83408d7f1afc3f387c913220d0409c87ed11b91afe57387e10f8626441a08a2102721fb43ec45498ca2152467686bf10471e943d58ae70f4d1afe56d86de8a9305cc08982290a9230dc66c40d7862e035a16eccb3077209e432681ff19b6338c16e87190c9228c4117822912ae16542e48173031217c406b889d02b2048403886bf0f02334c3be46bf99e21afc45087668d7f27c43b58c4f0ed1035e0ff8cdb0e3208a40c4816b196608bc1e689570212000c0028c5504921afc55080670242035c05042dd996607fc66d82dd1046258c44c8b270306099c11880f115ed2c9e16e86c692c707fc518822f0b923122411c2dd196609e4328864d03fe336c67182e10c9203c4133872b0e4e1cf41898549045e08a42e48b268a932b3467242dd83fe07242a48823038a0b74170864901e205c4566818919cd208e2a48cb304f219340ff8cdb19c608bc11485c902e606243d388230ed50b762a481c9196619340ff8cdb19c6092c44c8cb905ba08c41eb85c902421f8c3f4808d0226258a16ec899049609e432681ff19b6338c0b9818905ba04742358cdf0f46258c3d24cdf9942337a65cc899049615246598109000619340ff8cdb19c6001465c823102e606240508cf3022e03c45664cb9861a172465c4549839215240c483a50531071611b81c48a9319340ff8cdb19c633ac66c8b030a9205e43ac86490ede0c4c57345498a9219243f34ceb8c9a07fc66d8ce304f233dc117859519d6094c4f28cde99ef19340ff8cdb19c609e41258cdf19ee1e8c54f87a499ef09e466d864d03fe338c1258cdf0bf2208a679c7e912c61f8a66fccdf0ecd33660b982290e321e8c0bc875c99a731443bf4cb9854a1e02624c30d0c92339261bcb03186e2b9c3b74b038fc205e43b44adb866e336461b876891bb28843ef47ed89ee13ec25984d30cd211043e487ed0a821eea26ccccf110e336c0ff84d904f61b0611d86c084f708a40b8823704f5136632681ff19b608ec05a8ccf110e2a441eb84d904521b060c486ca89b3089c0308121054a1d641d2c293011a0b2a11dc0b5199e09e432681ff19b6338c1d284d902e605e43d182f90476192465c44d983fe193466d8ce304f202d426c86c110470be453487810ab61df2360cccf0da1136666782790212336c0ff864d198e192c56683bd01e217241708231113205cc08b811d00e2334c086879c874b221c363423b8452092c19e40b5910e09e432681ff19b6338c47b80b509b21b040ff88f7016a2b34125864d19b6338c0de817102e608ec58187e2847713640ff88f7016a2b340de81710212193466d8ce302e6333c13c823b0f8a1e9c17c8ae517f60a4428883958816196211dc2790c9a07fc66d81bd02e202d4113823b11ee2b34324864b0b420ef41d28bc70a720e441ca883507b9136611d81ff11ee02d456681090c9a336c67181bd02e206240b98649199e221c13c820f01fa1d9c3b587610e4a1dbc2d0855509b219545108a91055611ac3b282cd02ae237211dc1ff11ee02d4566864d19b6338c4438581178e08ec41140cf8ece31243b540b583fe06f40b88189199e221c3268cdb19c6331c05a80cf06fa16045e38823048e2e7415580ab0599033e05a81ff19b619340de8887198e338c2c08536816b19340ff81bd02e206244438cdb198e333c05a837b0a72208c1238cb515b502d66798cf703fe06f40b8818911ee042466d8003000a02d419482dd00a6047c0a980a0816b06f40028b9d0556033c05a4cf783fe193467b4cf383fe19346798cf792ae2a42679c00303fe06f40b8818919b60424002811d0242028416e8ce9837a2e7406482aa999f042466d81ff000619340028719045206246678ce914ba2a440508957024133a60ff8cdb021209e4443871904520624667833719d21cbc16d872499d333a467981ff19b61934671810904f21c641148189199e05cc1178595066e083c16780fd19ee1d9c3b085550caa195c238847d06121a642cb867899ef228416d877699d333cc32681ff0e32336c1148189198e05cc6744cf383fe336c13c8719199e33ca67ac72f021a1c92679c071024211ac559822e99bb1cbc2ac87c0999f07fc38c8cdb045206240848279027205740aa8ccf0eca1efc4ff86f8999f08bc2ca8c6394421b52624c7610b42269c3af4af787ae047241ec05d005d0a7e311861b053d208e32586490be90e9611d85f484f3193413c83a5161e17643f743a584f219340ff8cdb19c608c411781890306190c39d87ef159a03c447b82e1074a2264038811684f319340ff8cdb104620f42af824b169209e241ec27903061b1a13cc64d03fe336c13c8230904708bc13ccb0f0dc1042632186e10c9a07fc66d8ce304f2221c363883d15ee331c084822f0b2a2b94186852310461dac3f18c490c521954334866719ea2fdc22c84ff07861782624c6490fe1208e32681ff19b6)) (q (ReplayFast.packedGroup 6 0x44c3df87c7077a3054389878b05de187c4b882890352195c3a48173029216544f1897a87c7259c59681bf155e2a840a241139a22192431e862b0c3e044c1e284dd07c62a8c30d8c150db1186e35b828887c7344431e81130c920f8a1e2c3c50fd5137668881130c9218f41f184dd0e2e214c3c744dd8c922a8c68d869e87c71e5c676871e8227344431583e302261f842ac861a82270f8c68886490c3e207c08987d715ca1e3a089c6490e9a044c482861b09ba334a30dc61b02f22d7c288807106aa1084250880699a7241432487910fc61ecc17786af12e2179c32b83550e9e16541c5826d07be1852482c5630ab21eca089ccd3120a044a669c62d0c3e1f343c68ae582f2287e1778288920b18b42af8cd30f9a1e4421e82ef1a01207e688863d0dc10f8e68886470c8a192431e862b12860f8c3f586af0f250f8e68886450c8e250c324863d07c6207c357878e903f02ec683869f8c8a191c4a1864909ba1a7c3578795103e1e22357c9ef140601c4482469f8a76346428b85c1077913764b686d287c7250c07e8797077a30dc2108099010e001c4bf89710ea906a63c581a902890f163ec8c150e35044e141861b0c3e0e0c21e837b143e10c457287e3022612cc14483c50a1e1a7c2d586530d5e0f8c26e4d078c5a32a468d82ef0c921e323c2c7850f2d33b61768d0692b7256c1de4cd38c3633b2666c36d0b9e148250fc37b143d1e9613b83f515051d3630f874d0e561e9439780771a521d345f4cd11152b18f439d47a58e9a3334688862d0e6210ec395863d0e760be4680474d999a34443a687a516761e723d2c62d0f3e131431587a5087610c41bd879b0ac602fc03880730e1e125c6698386907b110454a481f830234b23a6cb3b199a344405d8d2f107a0be43a68d25103e131417c862f0c5625bc3e187770f5a179c2b186751a1619143238a5b0e9209bc1de481f8c5a18ac30f8be9103d349631687d10f8a25be21d8d008e9b0be4316862b0e9a0fc44b784c5088229fc278496f8c5a0a0c30f8d31103f207c3e6474d8fa21f143a687e8907b34bc317862d0c56333468880bb050620f431e87c70fa61f9421d817912de191461b8cce8e9b111c3a6483d907a2fa4262863d0f8e1e0c3f587ef087615942f384350cea0a9c2994be986fa1f3c5f487d0907b34c42208d25107a34cc3f74d259a4a1f0a699c441092a1fda698c7bd0fa2111c41e4d2f84a62a962af81d0907b0d9c1f8857107660ea441e8381098a33c420f8435001601a404f483d928a2a94006883c9a5b179c2b2860f1a570f7c1c44d2985f20a2a693c179123934963de87c506f62fa250fc56b143d348e1b48422999b1ec436c4ca986ce159c21e837b075e0ea46668ca89a43250c2104d1f85f20b8c472c8e50f2d347653f8cb89a37159c42689009a33158c2af87b69a2f17141f4860e9a2b0bd44ed4d1386c20ef2688c6290dc5343e30f8cfc94c31cec3dc87e514c21f1a681c07106aa340a686c1930a3933ee0b98cfa9a1705d4684c24d0399341e30f8a129a0b19141de4d0388d6108a680c61f17a533fe03980c299fb28443e34cfb8b2a146267cc61f051205e436d4cf784a60d0a679c193109a1462678c497197133be2e1890099db05e42d0850e99d71c9c3be8ca10eed339e48b843499cb01141148957002e0482671c8c30f520c0c3a24cdf8b9e067c1b8852099b330e438f82f90e1d334e1aa8422929b15a44a64c3d8836006420e494d911e253461e4ccf8c3e1074038828c997f0bbc4a74cb9887a1fda5afc61f16bd32860bc861f18f301dc1464c4f8fc6313c3db4c558aaa143a627ca610f8931265b687550b861fba61fc367084530de3e38c790e3d0f1630d83c497bf0c4461f49898c3a187c03b8989051a0d545ef4c31861e0cf2593c079140d2c0e00d837695ef099416d4add8b42288256dc03103cd2b3e2d2865c9463025c020811e92c71694240865c91ef0b0c4ec4009822e002401948dd84fe1e12464c08d0a912286020808b0241217609c8b8c904705cc03889a08fdb065c45b47a188f61d9618386588d830ae414b46bf82ea0a422a4c2b9052914f624e865e828309340a044d9832232fa1d2c18f14290b7604d8b4c859b0c5c1a6427b82f2073a133c573032e2fca06cc0d9001600ba11dc4750cb9018632480cf016a333c4438cb319b607fc13385f904760624114823104f60f5c03083a5024108ee2fc80cf047602d466781ff19b61d643ae876f06261364360823084cf033c11d80b5199e07fc66d8cb30d96062411885c90f021fc43d380d786260a92067c64d03fe336c6718cb305ba192447b82670d7e14f43b2824b019e0624118859503a21cf439b885d0e71033e13c81ff05ba192466d8cb311ee1afc1dc85f101ae1d942a4830d05c2193467182670212208c3f687a108d60f5c1e883cb046205ac15582b319de15ec16680ab01a60e041d48ca1019d1fb60ff864d19b6338c13c82dd0c9223dc1338cb30d7e14f43b2882304961fb408948238e6a2b3c39247ed82e608c42ca8cd91606195c30182f90bbe1dba3d0c65119da1b7c1258cef0f420be418687ed1046300409047a18f421d9a411cc31046e2b723f6c003000a02843f6813902411fb667788c90ece1dac3d0cc510ed11bee3e080770df51d960ff8cdb19660b7447b86bf0a92) (ReplayFast.packedGroup 6 0x13761f189af13120f14317863d0f0625bc55543e3931228d41f184dd022606dc30f8535110a14cc2f38cfd0d26187c37d8a110f891bee08985690c3e1bec2ae82890cae05cc2ca89d50a411bee30f8a110f5914ce089861f10be14cc68786938d26187c145894f00ee1f12299c56d0a651a4e05d86fb051514d63168a7c89bb0f8c51a8989022606dc1e284dd087634041e2861f051610ec038807310d61c7a26ec62d0fa624143e684dd06fa253c3e8856d0bce14d226ec62d120a1f3426e85e7129e1f4226ec56f0a650f8e51a89890c52187c3f989cf0c5218b43ea8113036e0f1421d88850f761a4c2b484dd0a66164421a84bf07c51a4e30f87e70aae0a243498656946b18f451a4a7d8c3e28443de4a358c52262430f89cf10cf18a431687d5078a219c0388a34939f28443e447db85061f6c5de82f90f0d1f6e3ed87a88c37186c217c2f705c61c321e2c1131a2210bc315862f139e29f43e1877f00ee28d431e87eb078a0bbc62b879294fb18bc0898d11139e1e3c3664a618fa60bbc3c649dd8f8e0bbc3c549cf9312187c508842f0da92626688862912f70a0c31e86491a3e1ea45de87868fb70b8c3cb47d98f3a0be43e3461b8f0e0bb4387442f9a22044c21787db0c5618bc3bf83230576186c3f0863d0fd60f1462b879305de253c3f482730695186e3ed862b022610bc317877f05761f3c68880bb0c7a1fac1e28c570f260bbc68e861b0fd209cc5798573191e2a8230dc7db0c563444217862f0efe1f6431e87eb0f9e044c1e28c570f260bbc68e87b50c3e29f41f0828b00e2186c32c47cf8c5618b43e747db8c5e10bc68887db0d9924ee5508120907b187c1448cfb0cad1f6e3c781128faf2aac3c7c1b706460aec155442f8da218ac36e862f0d9a344421785e7022615b441e46938a160e1a337c30d067d10be31786cd022634443c781b70d260be45a787db129e1f5c2b48c950a6619bc680842f05651e3e34982f90c5a34440898aab036e24143e6894f0f1e1f421c7c41d071e1082482cd1b06fa3252349c6930da120f60db85328f1f15b42f385328d2734445a786928e9b0f0c1c247339a260ea234ac6ab0d2a095234fc9430a391376314862d0faa26444d78113036e15a44a089cd0fe614cc2c880af19e6001c44781710a3a09044a1864d0415044e314861f0e9a044c39e862b0c5a18bc39b87310e4e0c8c26e84c50c8e191433a83bd0c7a19242f7873b0e52209c17786b7051601dc39744dd8c52044c39e874d0c5e1c9c191862d0e6218ac39b84dd0d3e1cbc3c787350e661ce42f386450cea192432384cb0e520ef449286af07a60f2430a47338e7a253c17786490e511a7e08987330d3e13723c7c1130e9a18a439e862b0e6e18b4398862f0e4e20f439c873309ba305438280bb195219243c78728907b0c8c2f385650c8a19d432384cb077a2494664478f89ba0bbc089872d0e66187c1f0855d051601c4501861b88d62c7421044dd82262fa21f6ca950e79044e3a68337022613741f68d110c3618bc086878f06461ddc24388198c8a20623c7c337021a18ac3238785098a19d4324864510321f043e1878b0bce0bbc4a787c48c371d340898d1107da186c19183250c5e2aac262882709ea10ec675461b8e9a044c68883ed09ba02ec315861b107a131433a86490f1e24ec03b87c30f1632fc482493b81761d3408983ed1a2218ac30d883d098a19d43248b5f0f1d2416089874d1a220fb430d883d098a19d42f785e7189e209c5b9478f8f1e1f8241ec62d0f9a32843de461b8c8e1e1426286750c8a186c1de47858c5a1b5a30dc4c508761adc3c285ef104d0fb626e81130e9a0cdc688862f0c8a191c30d867106460c9c1928aab077a014c41386b707da1ddc08684f68c37344432386450c921374089874d066e186c08688190f160ef424d88530e25186e3a681131a22186c26286750c8e1914324862f0c56137405d883d120a01dc49d878f8bde1e3a49dc9ef0f25241641e84c50cea1f0c3bb83bd0bde14b449d483d88761f7e4a1841a8c37344432386450c5a1374089874d066e0ef430d810d0fbd186e26e862d1a2219243c682ef0c8e19143a681130176187c41e87bd00ee186c38a815d028920f64a1881f93ba10823efc4930f791e3e41381448f0b10c427883e706fd1c5e01e81208c37187c3c244dd82261d3426e861b0c5618b4317863d0f061fac3e98323098a191c33a86450bde0ef441386b7107a298235bc43b139d186e3a6811309ba18a430f87f30fce18b40bc87d50c3631e43e4461b892a10ec66744dd8c3e18ac316862f09ba186c03b863d0c92191432387830fd61f4c3cb83bd0646131433a85ef104e14b45c0849b05160bb438f452d87da0f341e480530a2e02c429682b28c3718b431e86450c8e1f1c3e983e3877a250c21d84930835044e30e861f022601dc1f1861b0d6e1c5c3c2c30505151ade03b89f68d2718f43ee461b89ba0f8c08980770c3e18f432487850e3d0f8e08983e30c3601dc30f86490d3e1a4c3c7469f80ee18744fb461b80ee18a430e89f70fbd0f8e089807709ba0f8c31e8b5f0fc90f8e26e8113080a18bc316862b0e9a02ec31e86490c8a191c3ee87830fd61f4c1de83e30f7218ac3f5898912da15943f744dd8c521fcc0d4c6291399044e3a680bb1a2218f432486450c8e)))) (q (q (q (ReplayFast.packedGroup 6 0x23860db899911c12a560db82bf05560c3447086d694fb0afc0db802d0ade07bc12589990679292e5ff80e0946b0afc0db896880131b4436c800908961b544e7c445104f28f436b40098012209c4e789f98eda1c244e8c47b05fe19624e7c6c512df3054370492b981a1f2c38f48278012190c413876f0eb600dc3844827803e1b8c36a843f0e7b0dbc345c13f17be1b3a1b7c71516461c3201bc31116ad007e60686c48013007c004803700aa0dbc4b7876e86df1b8c36a843f03f307e432c86cf06222f7c26b866883f31f4c5918796806f1b2c004801f0a4600dc39e872f0e76275421f89cf0cb2279439881090dfa11bc23c84b70e46160c2d3897a806f0b3c07e80bb104e1b5404789cf02121b24126817506860a4409c8121006e07e4345867d00f90426047892b0212192c3268421000e0dbc1de49cf894232ca413c0fd0fb20b7c17c808f125609e40038041139e289c09080d1104d273e3258c3692df1d6c3b0843f126f2c8c3b140098c86007c36a808f094624dc32088bd001225d408d493781ba128c04781210c7e19044e789d112860f541bb48c385c61b3a1edc4d10871007e202844f0156007c06d807f0116010e6238006803f007c06e80df07b624dc202844f0156010c0308b9d061a0b7c3e5833d16fa1cea16fc8c30eda0bf439f4043907a24ac4ea864b0c9a25bc3af80070eda0ef42b182fd00861cfc090811707a20b7c00e8ce502e62d124b7c9d51256338c17c87b9000e32cc2b1896f008204841e88b490039275639282f90e750f6e00f80dd080a113c055864307b62e74002863f0c8232ec46643db803e0374202844f0156275431f806f01ea0ef4252812107b6197a469c8d30eb60b9439f49d5803e037400389cf8c8218fc1de84a5008604824d7c3590cf6267249bc83d00ab24bc3ed876c803f101422780ab001322f415782ad01c206fc0de801f066601340968008803f0cac029801f00aa24dc0034991809a049c070800d801a00ca4c4c1b70ada14da4bdc5e10cc925be03089fd0496094c4b787ee917b034445e496f80c224ac0038041022e03dc16f8cc6926f03cc08b492b814a23ea484c175123924160df832905652336248811a917b054c44b486b85ee0a42413c0dd112d2066057806f122e321a3c2c297032a31d235bc0af19ce01ba338c2b7036e061465b461f801a006c1d64111822218ac36e41a990f6039c04981199146001a088c119022206dc3c2886b01560afc157400f815610fc007411182221b1a089c1731239044630f81a90ce2344408883370c5e044c55586ed0f06110c0b189f9021a1ddc48488188c3f19c46888323022618b408881a90c8e187c15e81630699187e3228323066e072437b8701077a131433a86490bde209c35b86f5021a0512088c111023318bc3664111822219c46888323023202ac5d641199a2219c41918111057a06a419b862d0fa619243228647175a167415583bd014a25d40af81bd000e04643de836f11790466316861f021a292c08c8714917b18b468886490d5e1e3244ac3490df3092c0e841118352072468881130c3e1c0444a86f902220a2237cc1130df222f40898d110c921bbc323864512861aba45ec7cb0de9225617786490ddd21d600c851c8ce3044c338878510ea110c36148758db219c44c481a910d61e1421f883d0da919c6317886b0ce21b346888785098a02ac21a46718ce234440d48cf90c921f6a338c67113121b640d4883d8f961b823f9c05f0c251efe045801f02a6038a338c86b1a2218a444a86710f7e25ec31e87c70c5e1ddc65a87ad12da20f42b287c48ce321ac688862912f618bc6888671035234043c146718ffa02ac21a86450ce21fcc5ce8874912b18b43de86290c5a34444bd81a91a021f4a442c5bb0a3d21ae08986c290cf0af441881bf1129200e15f81b705511ff61b9892a8fe7107c20e846112851fa613b86188fc30dcc3ebc19f0a3d1f561ef838a8f9b02ac46647998ada2f923c7c3630a3901960328610895712ac0a1477f837a14da37dca5b15111a4e0d788bc8a6b066401c801c82d3013c0b445338052014a26ec2bf18d10f8e0108c4301ce226400b81e6878b160c2f0411382260f141f1862b0c5e1a4c26e87cf0efe0aec29a44dd87c60f14349862f0226187c3c786fb0a6618bc08983e30d260f143eb878f0df6187c26e8a130e151bee3c7863d0f060bbc18183050ee21d04385831d04ca200a349c62d07c60f140898629017626bc4c887d5036e0aec64b8c990f321a4c3f386fb0f9a1f2421d87e10fe6253c3f8856d17e2323c41387e9126e12fc1de47e9992e15b46478827057606dc21a80b111221ff4637803100be13e23f0c6290f9a1f2408983e3135e0aec4c881b719321e6437d88668f9b18a408983e3135e0aec4c881b719321e6457686fb85da2ae43904693857606dc4d98c97129914d66388ac1104e09c457944dd8876057424b89f887c7187c4c483e30c5614d41f1862b0c5e1dfc1e289910f9e1314089843b086210d41bf80b109ba15dc1f8827509e2121c54144dd87c62644315863d0fd613743f08989129e1fa226ec3e30c5618bc3bf83c513221f3c2628989022602ec141861f09ba14d650887c289bb10ec218843506fe02bc1b38cf10aea107c4a0809e87c7262430f83e309ba18bc299ca110eed) (ReplayFast.packedGroup 6 0x1b2a1cec3930146101400e85230012244c14a839c87df09343a1439d8e7a24da1c9c01d00122fa405582ad086a0cac32684d0819f0d9c2b883a88147028c5b6801d019e2a1c606433396461d6a067c009015610dc067808101220fbc156800703720e7419940cf8a460dfc055801f011601fc00385cd055a0abc3ad8725048605ac59a854d066614a40a384fd01d221cc3b383930a39028e00e8b6d01461cbc06787611192331c65d8be4819f1cbc2a6852316be033c3894b1f8e2a3284003813f1172276c3a540a38012148c00e8827015610dc58f82af055a0dfc0028003037205ac19580530a660a4c0514c0d8f7a2c8c3c54b6d803a1b5400489cf150f2a1c36b4b5f981a1b524e7c0ab0fb7039c072805b112d007600e86d0819315c4480401d803a0ae406487db0b9a1d843ad808f06222df438447db8192007415c852300121f6c3b0875b16461d8c489c0ab12251f6e064801d139e1f6c00486d503f202ac2918912939f032400e8009139e02ac39ec6d511d21cf24e7c0c9003a148c00486d511d21cf4489c43706fe10d420e841f08be0e4c268812901c5032615c80c90d951d3e17d89da8193032436346138a9a0e5e5ee828a819f023c4fe80cf1a161d22064c0c90c8633643628109942e1b82064c01d0c86032432586d50c260e5c53f8108872f03f41cb87c68c2703f417c87d9072f30dc08440c9847e1b2200ec6d1003a032415c8009072e17343ad8311164619a40d287628b9b01c42bdca070d9d0e5e15c83970e4a328c321873a872f0e5c15c86ca8a6b1db416f87ca872f0ae460683970c8633ca1cbc2b919460074291864300e227f4067823d8eaa0b7c35f401d8da22a8c36b82b90d960ae400e8ca3181a08f41c8c6430e3d08f6202801e803b007411e83910a46002429a89a9072614743f886da847f09340ba81ca847b0e4400485230a6a1adc05582b901c6051c0a98053047a001c0dc8c2d056508f6029813919462f7c11f82b3046e08f41cb87290f2e153468a857b0a521d0c27e80410b9a08ca1cbc1390c260e5c3a787350fe314fc58b474f8a9a345458b874e8c270dac29083b3079a32ca11fc139061a226411f8329067e234c1cbc04104510e4600485230a6a1adc05581730722008c1cb800702d60acc1cec13508690e5e01180ab001210dc2998397000e06e4159830d0472091c1948ca3123a1ca43cb854d163a15ec3a187950b8e184a1c8c5230a6a1adc05580e30272051c0a9805317be0e4400381b905660ca4367439180360ecc1ef84e1034b12cc21a401d8012148c29a801d073a26a200ec0090a4614d435b80ab0572038c09c814702a6014c00e800703720acc18683290a760cfc171857b0f2a15c458b8790803b014c09c853b162e10dc1c881a5003a01043f887351a2a1d3a3f8c53b0ae2244c2bdc5df0a55069629180130fe206942bd8ca3041e2b342fc87e516da2f7c11781fd0f211fc60b9853b0ae2067c3f889138e7234543a947f18bbe1494311828911a6190c16f453586fe26a2004c0090dc505a63f88c7b0ead049e09381690665096617382e30e110866010811904b206440d981e68013002436c402586d614d4012827518c1002610c8008889f33c43f5421996be0afc2a4888d15c9002600486d0823300840458cfb12260382004cc4f139e002422586d48013046425b84b300120dfc21c86d68233273c5af81190432113a40ccb9716f9113e21686d6843310fc3b08713027e0bdc19f830d131d0466004837f16be0afc40c844f011e33ec10c8937023201bc0778ce719d524de49b875a82330afc0478cfb0232038409c814717be33ac649878c82330afc0108118843308646674cfb804e054c0704819857e228c4fe881899f31d8c65187d299e71c24651871e99e30bfc23b865899cf0c3433449cf939e339a676cc61000d33ae46582a899cf10140048b5f057e113c05582ad061a0dfc6714ce58c861c32671cad90871334e3b48c0d0e35292e03f88bd8116046240cc0ab057e0abc45e8819035e292a667c8e300a52d7e37186d915462d7a654c8c90e252d7e36b8b5f001232a226bc66909ae0cfa5f2c0810122025400388b917c9331e4648cb70e252f965f2874899770a540408091012a001c38988b905f61d2265bc0950a9132a615c80ab07de0ab412181c302d60a4a650c715000e0bec45c874a992b170c637cacd04652c7e1578b1f055905be11e816e96bf1b445af86d898d31c4c60a87c696bf1b2c3718be9087e1b545af8ca30dc12d7e5af86d098af051c08b4b5f8db21b8c5af8c4f81562fa25afc6d916be1b8a5ffc73116461ca25afcb5f17d32a8c36b4be5849a27125c0c8270da92d7e5af82af00120ab4121844506fe190c199813508712d7e21f8b5f01ba036c004844506fe2e025cbc3110d9d2e0631f8439122e23325afc643003f2d7c5be83110eb6007c3c54b7d827e2d5c19f8b738c361d6a5afc709003e1c4a5a2c2f70e0d2c7617a824d06792bb60db83ef014a0ae4065c801052d002600480cb15d907de58e81f705fe1c4c168871483ef2c7432c87cb03ed2c763e98a870f8d2bb657680088197032c2a44aed8572311c5764af385fe211a576c54915cb02045cb4aaf96e21e2a551c4b708592a5617487ca946b23843cf40098db200243718a351529266636b8b230d9d)) (q (ReplayFast.packedGroup 6 0x1416630831115ea1414021875b11d61d0a539ca3d0ec5141663086cb15ea2bcc18981c90d92063c2828a728c1731845af8af30d862bd430588cd179f2f3c33348cd866e0ba402a86890e1a0b14466460b8e062bcc57a860b0e122f9439f460b8cce2f3c0e482c50c152f3e5e7865696bf3184186831316be31a6361898f104d2d565aa829296bf1bb43ac82c516bd299638f80610c9626bc5324c618dbe315e69786c6979301845e44a658c9a29945d1433985720a4c0b98338989f11f42d586548e9729cc3a5429f853e1432616c27d1421307624e885c981b2ffc3a34c0995fe2ffe46d84990ba2197a590c5c716412fae0cd829897d3335c6424be785fe24bc3848be580c2055c4fe884f174526be38f8085135d2f3e2fe833c9227244c14c4bb1854a1b325d1c06119612e1e079884f02352e060558b7d947a1f4a5b9c40b05212db605680ef00dd00ae2bb82750056014a43bc44d005a21dc07380ab07012d7e57a8af30e8223343854b559102289a59cc38110ed2c8e01380ea908703a40d98842963f15cc2df8516955f0a4c4408858950f110c05589cf11462b9243bc57710ed23360c788cc907b05cc41e4663802e001a295c42d0a96198c29547ff8ffe1c1251ac981000d289e4008a2f0e4527e60c685188e071c0c36c49af96a61c7a474c783056e1cea2d9c01506e9141614c8913056e1d0438580610a0a16ca381c661066e23a2305c2fd05fe0a5438182931226005c539888d0c1526660cf8c9492b7170c30c4937815e10d2495c56303a509064ab83d91592090440d491780ea02f2489c7050e4601845aa48fb856e0a52475c2b714e523a65a780090d85238617c86e0896b12d433443c387860f1c289433986720732466c08d0535231e326864b1a4122f604881a10535002600486e2915f060c0d881ea911f020414b4785812a0a5c0cb878490f71e046448778907b01c414d401f82a6007a40cc557135d200e162888d110232b400347f5858a2e1a3dfc2c517d51e4e09f82fb067d1cf6012829a8e3712dc60e46b78036001a344c75505d21d0a309c36b0a4114d60488b3889af16d4490444f85ca1d021f1c189118d0ebe485875a873b023401b815380fe054a1c9c24d05f60cf2004c6d101ae0022199c09104f322e4003400980121b3211ec95b03f300541bb4153814e23ea093c24d1745042629b853102d61a2203dc6a50cfa01ea05ac3130d99010e18983110ee100de42c8298804b31d400d841e80130024371401d857e007401b8042803b00b40108095052e065c63a4009803a002401282bf1102008415f8c5a8087025414b8cad0fe90026004801d057e009401b8cad18b500de04080a501cd009636c86d1003a00240848025006e010c55187d30e2a30543b14043804a00dc00e82bf0012010c05a80a902a6009c0934153816a02a404782bf01d6054c093c053191a266205ac08f057e039467d889680872a8c67c87bc806f007415f80090156273c4d4803711460dfc016812713f233644958c68804b007415f8009004a02d40218a34816b007405a8aa30f3d049e43d8c08816b00244d48037016a0dfa012c1270049051e2b4888f115d049e004801d0213010c36b801d057e2382021c1b7057e02ac4d9880311460f8c0034037857e273c03f8042804b009401b86dd0a7e051c36b4037803a0afc0fc80ab006e00b401288a3024e1fc408441f9803a00dc01682bf0012028c02188eb0dae12dc5918643155d07de63d8748828f12dc5f34025803a00240128037016a0e0436d802d057e15d434983b1075e0dac00380a501d2018c44b40b5801202d2093c0ab10f6003a05ac2bf005a02ac074898f0c86049a01bc00906fe26a45f44025803a002401b80250db5010e15f80ab117a273a012c2bf005a028c2ba8693000e010c045838118060092051c0a500fe039a021c9fd139d00de004837f1352190c4cc401f80c2001a00ec6d90da21b1c051801d003e0ae4040808d0122025401b80b5008607da05ac71b089e1f0a01bc643057200dc0218b1f096e2c8c48a878a808702ac02140378e3600dc3c9401f8146007400f814700aa02d441e86c5011e1b520a3c0b5028e023c04980830e3e1b74384800705f21964674830d09ad051e05a814719e61c4a0a3c08b00fe051c3b0800700c214d20a3c6d500e2328c4fe82790479007e321801f014601c42bd89368213334c3e1401f8146007400f808f0126020c003864302122df43624109861a0c446748792803f02ac051801d0012190c00f808b00fe001c36e8b9d061a051a051c6c70a92028c08480fd1031042605186c5021224dc199805503f10cce084800911d22e02084c0a30012042402a883d0daa2f3c32c86e0821300244758108828f069433441098146007c00480ab0c7e190421a891709a2051c46640a38a92028c32180b5816a27443b640b585ee0422051caa30d8a1b2c00e86430dae002405586b70dba2414199823f0146328c32c846b083a02d21b7cbfb0a2102d63a480b5144e001c0298041028e0482051c90501461d52199c90505be028e05a800700821efc02980f118ad007636c86d10726028c00e8009073a01c404a808f0e7a0dbc439891317fe184c19949138f1a281c3b1487385ce2dca39ec0ab17620ab21cec393014600742918009073a244c14a805503f2) (ReplayFast.packedGroup 6 0x10263ff829286671da41bd8762807300e419982a486730bdc3b6403980721b32143c55915f906ae2388bae80731b6c36180390666182c3ec84d70d060ce414381ab05ea1f0c1f888d70e0a22d438341ab816a10240d587c2881305ec14880710d8e1b4c15f8a7d10ed0a1e2ab83590ea21fac2ca865f08d6104c206828708111fae1ac8557150e0a1c31047518ea2333c362475197f205ec3644339816a01e417b866b067205ec0d586d28d070cdc0bc8b1d0cd61a0c3a887c311ae190c30d47c38e22333c3a34751963a156405a81ab0f851a0e0bc855906b22a1c4d085950812303c206466b80f221aa26bc4d70cd61b2c31488c90e0a2644413466b89ae1b2c341833d067e092c09c866b0da623541f88489150615dc363468385f62f3a335c6831975135e2ac866b09ae1c2424e88d7162a1d7c39f835902ee144c2ca853c89af02d446484d70e221fac32187508fd70cf412681aa8cd719ac365468386b2267c0818a928cd70e4c05a866b0356190c658466b8726303426bc2b90526208c2a441ab87e2113419e833f049604e446a84f9091212cc33585db09ae185201cc6db0ff20ccc30584d50072243c0d586830dc106ae69389150f2d00e63fc86c30c520ccc30584d5121e0a0c4fd86830e3e1cec0ab82bf00720b7c03089fd170e001c0108b8101c100e639d833d049600e429f85570fd629f43dc40398e760afc0ab82830c5214145aa83290656014c1fb802714a200ec01c8755035615dc5e44b558e76263c66387d28d0702d417c88ab04ab0cf419f82550d06050a4fdcb1d122a1c7c5f28754922b156417c8b730cb1243e5c586ca86670c44367864306651f6605a86de8f6b0c443da47c382f22fec1b7850f06b2165429e87108f6b190c36747378966245219cc359121d0cce3058337066611ac39b87c706721d843ec865886730c4c39b87770f8e1f04361860b066611ac18682b90f86316432c833916a91cde305833306261cdc3c1804306262bcc427870a8e6f1b0c305833317161b84235865905be0be45f3460b8c521c0a199c6db066e1b0c199860b00aa2ff43da82de8c170ccc30586c30daa0c4c31485050e6e010c3c188ab0e822bcc385815700c2192c4fd47378c52141463e86e106221b3c186866116722e8c5798b7b0a7e156439b87230e0a192c0ab864d0d7a0ef40228cb5023a03c42694b7b95e60c3459c86590d92192c5b9870502ae01844fdc64d077a01145bd812106ca27ea5b9c17916e60dba5d1caf3174531f645586e08f8714fc66e8b270f8522ce01688b28c171b6c19b83330c16015416f8c7d17fa1ed63da8cd897fb0b7c10780550eda0bfc5d1460b86261b3436a860b0d852d0e3588b4312f50dbe0bc836e97471cfc38487b582ae01844fe8ba28c171b8431480b509aa309432c8c4f08e21ac435a87b50c1625ea3dac629061a1ed458b4bc998b21ee43b6835902f62fe23dac53f0ab2155c3da8bfd0e590cce189833319f20bf417f8ca90dda010c5e48740995333e417f8b8b19521bd267cc3130f8e2e2c3c14333862633e419986ed0eee010c3c1874115e62f263858157011a28b45e4433399f22e2c37a83330e91328e2128ca299f30c4c67c8b8b11561e0a67cc8ab0f8d33ce2c185b099e3063c1654cef850227a21e2c6570cb20f1c22c83c499d7195c32c8be3078e120a674c5af0b3e1aaa673c5c10a2d149632689428a03160c2808524884f109c20e4ce3945e1d525b2cc3d18a5109e61e8b6488071164201842696f70fac2e48b7a916b15dc45a4ce18aea2292603c14f180d335e0498d2299a715944dc85170efe1ada59cc44d057e00b44c789c7167124fe2b8802306d624fa667c5c70a79331e0888a3c8fbf192c32687de99771b1c4c886d697172e2c3614ca38c52209a5c5c7f9166b232436247f995e61b8205ac0b516761fe43654aed82760e345c583428ff31fe45768c57166a31a618880430e1a0adc46f4b35966a01c414a82b717612cd605f80b4964f0adc4e347f98c861fe2576c0b515c704ec06048c3831e0a62169c80505a521d614c887510891fe62fc86718c52141205ac629016915ee30d8708816b02d415286cd0ff219c446185f9016a1c0c2bd87f90ce20cfc09c85050d8a1274367827f15c6281a338c7f90d8619c43a886ca8ce31fe462b86c3016a19c419e47f98bf231a23a8c8c906662bfa2bdc6c3164e17e46348cb1016a0cf433880790af519c6128867111d61b2a338c661066e1d0c39f8b350ea2328c33887f915d92c9e2fc86c318d232c405a8b27067932c607e8aff066621ca593c5f904a609443948bcf164e3382543c5570d45233618188aa8c730bf446645438c72150a253c56f094d21ce19b88728c3b187467148cd85fe23324c8c2b9150d1e161628784826304c44c845478c6e151a0a2c1c90289150e2a18824894f11142534cad857222025bfc44b16fd320e31b8c8290e703f44394ca3858a32b248fc43d123d1f3615e87cc994315a46864c958aca33ba02ac33700a931262818c4883f30f540fc433385721524440833298d3190c2824bcf85722d52450c8a1000d02d605a830d18d2315a48bc13b122d141637086df0a0a0be45e7850516760c4c63086cd061a31a263dc6b50c1728f425d45058d9631842828af50c1602fc0388bb1056e0a6c5afc18f0d91))) (q (q (ReplayFast.packedGroup 6 0x191c1de85050fdd0b4e169815313990fbe200840e86771c7c24d87dc85a71b8459d86cb0d120fbc32382d3061a102419d8c5705d22c9c15b8981055a25d457986590cae11ac2d3860b0e961f3c51e460b815e001c3628a310d910fbe1f7860b06750fbe1f786df061a191432382d3077a18ec3b48587076a1b122c3c3eb0c760ba42c384050176126c38184b30cda2dc439881450272195c2ca861504960d0a2c3c6450c8e101419b80bb056e31c432c865708d616543e1858707d60ef22c3c6750d7a13dc2788bc102ce1a8422885770b0d1f0e264866d04ea29523b4c6450c8e0ef457987410d8918ee403863b0f1a2bcc38685058a0a1c0a31dc8070e822bcc38643ef85a60fbc3ca830f0f010fbe169830d07de18ea3a8cacd0c2918ee3b8880715e61c343a0878d0c7612cc3814741898a1c0e1f5849b0d7b19d427b85eb10091a4e402849b10291a260a986e28c170ba45e886588b670514394450589662dc2204c33b07df0c3c366433b8d9e0b4e0a982218c921b8a0e5c47d159d054e30584090c52088419f8139067a072c1f78505016a101405d86590cae199c235847108fa16542ed8583028a1a5462c86db0d8e092c0a94221972e072e59e83ef0dc2102431481cb067e04ec09c833d04961c0c32c865708d6165405f86c500e2048408d80f101e6088416986c9049a1b1a169c3e316f108861108c5911ea1b6a110c1c904961b2451382d30455072e59e8313061a0fbc0e58ae3039208843c188e911f626044d742218442072c62c80bf0db601c447a422195c618a41f781cb06260c3428284090e06030409c85b30cae16543648bb7031e09a4110829b10660adc3854221831e0a6c119822b056e08840fe88ef0e15072e060833b017e01c414c817303961b1a305c3ef0dc116ce532875487df10243148703016a0fbc32185b315c6182c59f86ca8c171e54386875b199e06b43a1817302f622dc3c845b38c860fbc5718c69054a02fc366807111f50fbe20486290e0602d420286430b66194405d83ef0c161c14394849d062224cc5c6460b8ca2182c188897d067e3074383460b8ca21c343a1849d10ba276a1f7c13b13620d0c1f787288b67194405d85b306220cfc09c880d1719102648b84088b672c843ca44098c521c0c20485b30e1a0ba4604871e8b6718a438180b50b661b7c24e89188b671b84204857b85d21b3a204c6430dc2102417e86c888131024362422184420b82204c6290a0a1024381857b0b6e17242d98061135e0ef424580f70c1516ce47385950caa11ac03085b3081115ee3148703109e01843148505081215ec03085b39462001c04285b28c17336c08f422184420a622bdc0f101e615ec00342d383fa0b4c47e457b8082066c6374409881221cc3218338881318a438180b5066e182c02a857b11a61274107840905c62c543ca440988121daa305c6430c151a0e259897a8c1716fc370433985fe0ce22dfc2f90d9516ce66d8c848a7b12c4659452b8d120e7617e88f285bf1efc39d870505fa02344dd8722834b275416f85730b86064c1348233156e028e1ea85b2803f182c00f8bff073a069405183930d910e765cb8643003d09565b38518834b02d436f801f00721b1c4af8b1e814702d436f801f0c16028c362849d02872c5436440a38146007c0a1897d19c9050e00f860b007216fc29e40a3803e1b0c05a80390c16028c0a186df067a092c01c86290b7e199c2ed86c702a715cc30841438cc20c3418881430c86010a0a1c1a50b7e190c3948b1f0ae60afc51983750c7e0fac4e38b768147007c36180b50072182c2268255067a0a94125815302861c7439c8575005a0afc34980a319d90956188831302a6050c0d2c6430f29054e3c088d70e15050e46b86830e09007e3708af3003e050c35e865882870c4c00f86c30072182c32c846b08e211f432b8ca30286010c3a0870b02a61de20a1c629016a1b5c05584430a06050a0a9c06102ae054c450401f95e6182c26a87510c161b0c12a801f0d8e093401c84d5062614ac0d28ca30ed21f0c385839d0eb11f0e5c5875f0ac60742295cca302ea093431480b50cb211c423e8be303a615345a1401f8c521414361860b003e14aa3b4c77917161d8a39bc0610e811af623e84710c5202d401c85030cce33cc32b452b8c5219642358669067e12cc09c86bc803f2bcc00f41a58622010c5c5875a824f2adc364401f8622049c361860b007218a4282893f089a02d4281865908e211f432b8ca3003e010c0d2878c803f0c4c22680b50dae14ac3a0801f0e1514ae3148503034b02ac0a1c5b10b060694332412784aa050c09386c682870c4436783130d86182c01c86290a0a24fc2b8825515e6196423586570b2a050c295870b0eb228b44fc80068a5718a45f1865908fa11c42358af30a0a02d426a8b8b0e4a14ac1268b430d0b15340e8452b8c521c240ab87370d79050e32b865908e22bcc12a860b09aa33a436386850286345212ac6e10ed214ac0e4860b09aa02d457982548ed31b84295860b09aa1d46579865908e211f419f8be309551a0e15f8573089a24fc0168c070d2609d400381ef014a210a295c6290a0a182c3618313061a18a436682bf131e2ce44e386d70da614ac36e44d7858a15dc459403980721b52204c709199e1cfa065c2c511022234204808d0195) (ReplayFast.packedGroup 6 0x2e261738c30917b0ae445e4b87887e273a456c43d11592e062b682730b6a178c3084a8994da2a225bdc83101d106a60d4837f182d2de613f82ed05112dde60789ec9667085c609834a92ab0c8c4aa4217857a2cca108c2170422180a5b9c5df02222eea5b3c2bf138d189e15f81b70c4d0a3e176828e96ab0f7c4af4a7b94f60aaa5a9c095133d252e1a68237024a252a5a2ca1f11aa05344f14b439852001a59fc27114a12cf60e7821103a1175610785d4967311ec32e473782ee2a1a35fc3010d7d1c2e3b887370e1526a621e843087b726a4055844307b5262e2ef8546921f0c1440846dd921e1b723eec98b0db9189e31386dc8a471f7436e43998a460e62596cc050db924e649c86dc964f334c36e49c7938e1b72590cc9f0db922be45786dc9313262436e4147828e1b72084c1090db9247e48f86dc920b241436e4b1f988e1b7242fc85f0db91e663cc86dc90cf219c36e4b1d99421b723bfc77f0db9129e25386dc89bb137436e41c58a4607120b7c52302dd2c2664a86dc929b253436e4b07992e1b72580c52319a9221e44386dc9043208436e49f593ea1b7257ecb9d0db926ae4d586dc95af2fd436e4acf97e21b724dcc9b90db916762ce86dc957f2cb436e4ab7971e1b7208ac1150db92a665e386dc9083148c420451b8a361b724a2c9450db9259e4b386dc915b22b436e41bb83761b720dfc1bf0db906d60da86dc8a5f14bc36e41b183621b720dec1bd0db90dee1bd86dc8bd317a436e45ef8bde1b722f6c5ed0db9178e2f186dc836f06dc36e456d8ada1b722b4c5690db915be2b786dc8afb148c2be45678ace1b722b5c56b0db920a629188288387148c0e145f38a4617ca0e3c523038d14e629c86dc8a6f14dc36e45318a621b722f8c5230be1179e2f386dc8703148c1c045f78a4617da2bcc5230af10dfe291837e8acb159436e457f8a4615fa53ec2730ae61862532cabf069d0fbe23883ee8207040c0604a63879e0fea52dc699061122160ce888494b301ac4744a55858e23541a689c384e22272166c2bd059910a64e18428949f00b40558a2d113620c244ac2bd112920ae415817b0b462b4a526c17b15ad292e41880d1113528ce01682c703e128c60558a4a945b111452c4a1f86a60d34135889c93f709fc50f49db869a0d4c13b889c93970b1c46a49c18aae2f324aac9550df526be0108c5e8e6b06bc39a49a19542208c0fe810b045d267e21f841c89c309b4270499181220a624bac46f0ca9257e2d38b0092b70bc416b44e1869e2a842f586110c2a19d425984e08c1b0bc44b244e187be183454e84e0927f093c0e6492185e6196248ccc2b10ca216410e485590ca28bc45c821d90aa0a6a104c21d046a082248bc35318ca0d3248ac89b10620382488c2bf014a33ec37d403d9046047200fc03d003d154e04682c3052914362d085530a19243e2b585e30c2123f62898be10ca923ce35d851e91df0c0c4b24627805a15bc0f6445b8cae0f1c241850708b6189a0d4c02d087e0afc05581a88c2715d430948e988ce272a46fc0a7086d235e23d886a91ab0d4c1a5815f113922de6218c44916b057c1a948b3818a01a452648a1865a0a2243bc1110c5a1d8a439c835084121b62a781d08a4b192c292486b8b4e2176183865c909f0c4417483c48bfb018437443c58c5219a4333833d0cae17f41e245018cae19641e385010b61210e13f817b10670bac1444823954207f466548178aa2334240ac5a1183d20360448298900b15cc4ad47ff8ed22d6a3fcc7a30e8a05dc39547eb99f6014a295c52b0f521d1417887868fbb21644a247d9832e15cc0f8400982c220c400447cf856a0aaa3e1c5c10c311da64328a268eab16ec28c474b8aee064c1b38ab68e7f250c6734735830e07a22c3c17b14d1054e0a985870dc51c7e3a188eb0e511af667787628d5b0b8c3ca46a18f2a0b943a946938e0a23ac38346898d122d1439f468985f60bd4384458782a6273437086490b0d19de17f86c48b0f15ec01e41d38ab2074a296cb0f124216d43a944f786b2244201ec153007a1b8a204c62d104d0f9631587f0870b19dc35683e507090b4e03a89c0807b00f409d82d2873310e41cc837e865b09f413f877085a70b4c19f403d82a6273401e8b3c854317042b8860e807b0b4c15084f70e3e1a2414e852d0b0e1f4c16980bb053a14b42028c350fde0cfc19e8139049609343aa840906620cb452d803d028a0fdc2458a990779161e169840501761a242628c350fde1a84197832d14b620140a286930e9514b647488df0e7513de1508b890a5a13dc36c452d85a6205a27bc6c505a602ec2c386bd09ee0cb4197833114b62014403803d876e00f227bc2d3080a02ec32484f70a5a24cc0a2452d8936201a27bc645098a19d432387690be6201459383bd14c61ce427b894f0a5a1cd23b4c24505561d0615b86c68d7b1af43e88c350e61161e20280bb0b0e0cbc3a08a5b100a1a4c40a874b891634123a0c32d065e131440286bd0e621c0e53f81448d7b0adc47d886d16122d4a2c3c6470b0e19d43818a4e8b0f191c26286490c8a161c1de403d893600f458346a18c8e1d0468242a18d421b3414082d30c5e0a82350c6490d9d1a2640b87dc8cdb094436f463b8a8a149a305c29919e20a522c9c9df05310c3e18787828a0b164c1de44098c8a)) (q (ReplayFast.packedGroup 6 0x25445d439989260aae24383bc846f169c32a403f8b9614544e68643007e0aac11b818d030e062c1cc87870e8a1d744b8872a8733234c00f87610f161cbc48487488557273401f85cb02e61454321819f03420aac469801f0ec224743c542ab8f0e1d141cc875c846f00fc36889cd007e172c28a8643046e0aac1ed819d0e0e007c0a98aff0d86232402182a5089e1dc21edc63f0c82273401f83bd000e08dc32185150b960aac35081c90c5218f43ad87610d5a068c188801f02a612c412c86c306fe129402289fd023e0484485866901de055c3ac84b707b50aae374876105561c92374c197033a1ca4397872305ca007a350c63f0c820ef435086e88e2b007c36a46a18b9606745888abf02e614544e6864315f61a843d68ad50f891a8605a86a1003d1c1e3c5897d0e911ba64e681c90a2a190c57d86ac846f2734141863f0c820ef42e581730a2a190c11b891d0f161ca4155c01f0326234a11bc2830392068c36a801f0c361294582403f8c8218fc1de85151622172c0b9864317d61ba401f8c8b046e30ec37280770e2508de146827f0f161c34053c47713d900fe37489cd007e18c432180a7065a2e42053c03f014e07242e582bd0e0e02ac3748b1117d6273401f80a70392172c0b98643055612dc11b42ab8f1a2de46458714846f273431885cb0cd20c3415581c3046e0d2a383c2bd055e2eb418f81c28dd32c04365403f96021b2c58888db10be029c28a85cb02e618fc321803f0f1609fc14482ed19161c4a01fc6cf04fe2de44b8828d00e201dc01f87070dd212942ce81550e2d00fe64586e50b3a013c01f826b1035217e58086cb0c860cb40888b90838705ac0e143db87b61d8a428c3eb09f5029e05388da9067242c3934743800200140d145b9964206dc4d9837c882306dc42f40a79602304c2e5819302e6145432180a70ec21e2c3a4839984fe20ca053c9cd0b96066432180a70eb60e642b485750ae626021cccb110b72145a053cb1117d627342e58199030e001c0c981730a2a190c208807100ee01e4053851707aa0f441b183c9073209fc485874311e20a223a1cb75191e24ec372439980e221444c986ee814f064c0b9853b0ad215d42b981e5183a1d0c05387530f020bac53440a7965e2dcc259887b0dda029c1cc47438e861dc43c48795042a29a2208cb110b962734321898d0c4a09fc196841105760d5428b85690ae6075c3ca8b33055526364c685ca983b15a40eb82af055602941868ae70dfd304e58885151602172c0b986430e4a1ca4397827f19161c1403c828e8abb15743964b019602172c604c1970d8d2c066048b00981b05945364c098a761ae42e54b019622190431f85170b720ef24c0c75f0ed62c042bf830d062a1d6415d8981055a262c00380af0ec508561f085df176a08543024b75958a2a22428c78b00f21c32356c6ad0ec21e2c3978b750f891ab600f80b50d5a1daa2e5c8db0b96147c2dcc3d10cbd1456320863f128616e442885151115214631f86411286214204fc0fd013d2cce1868ae690a3214428b42179666085a603c4c309e503ee23480fa980b054c3614bff86f611041d44bfd832e223a1f9c445098e014c29983f307611cce1f88447097e0dec56b873297f7058c0724bf587d6124c2784523888e148a480c56712012fc61bd89a880c713d403184f097d7126432f4be787e218625f2c053124a17a430b4be1889a058c27d4bd18c6210b25e5c33717952bde19b8af69717168c610473f876e1cfa4c1c2c713051c66225871896670af459946338c662a8a0a0c2fd0281032e0e480ca8fff0ad43ff4b23858e2c8a59fc44517152b160af8b3e949f0af452749178576245a150c3e9054118e63288638901f111c4074009809e002236cc573158913562258cd688ab135422a44ad89aa12b2254c4d50951114e26a845287f313541fc43fd89aa0ff2268c4d509a1133e26a84ce899b135426644f989f21b62279c4f30db113d627a86d889e313c436c44fb89f61b620b0c1610db105960b286d88297052c36c414f829e1b620a8c1510db112fe25f86d88917122c36c448989121b62243c4870db1058e0b186d889d313a436c443b88761b62221c4430db1110622086d8889b113436c44e789ce1b62276c4ed0db113be27786d887ef0fdc36c44eb89d61b621f9c3f30db10fc61f886d889cb139436c44c7898e1b62264c4c90db1130e26186d88983130436c44c5898a1b621f5c3eb0db1124e24986d88937126c36c449989321b621f3c3e70db1125e24b86d882af055c36c415b82b61b6224ec49d0db1112622486d8892b125436c415d82ba1b62223c4470db12f3e13989ca97930dec29b4bc783261f721c4c563071105fe0bf82888fcb1f943cb8d270e752f0613f8288977702745f545558b4215540bc8bcc975f0b0c29a4aa1896604da18cca1f02922a844f183190695260e41881b31306226a409c26510251ffe10787fe81670dec0594ba3857e2e76052821a972f15dc6264203840616ec1184b8f88fe196a5c6c185036215b45f94b2382be2c8a515c06d01c9288e0af859c915306dc15d8a2b14da271a38cc36719c2061c0cc88a88b0f0c0c2c3421f858e288a01ec71913c6087c078803c94d711fc53545238a4602246534b33966605360a6892495f7159457d4991833626425c5c37b11bd) (ReplayFast.packedGroup 6 0xafc4b481b316d905ae15f80270dc62e742e680a5057e0ab41868b9d12220384217893282d30c445ac4123804231b2089c011057e14ec2a2854b0a7e1edc3cd87b3019a05a446087470226001c0cc89af03da092c13a875f01520bd409180e102720d0a091c093003205ac2908a430f75044e2a585450f6e14fc3d982bf0a7605a4460874700221e6c26e80a50ebe0bd4091816b0f762e74458878904ea044c0f841238022152c3cd853f0f6613743af80a50a7615143db81690c560afc041806f01c2048c13a81f103de05cc0d9891d00a61e245d1800882d30334008879b057e0084013800709ba02943af86fb0f7605a40c981d50e8e0aa417a830d02d6020c03780ed025a014c194878904fe0b5a0b4c0270042033400386fb0f761374008879b039205a40b58c4b034905a6052808300de076c01382bf02d204b446581e882d7007c3d64169857e09d40ec8c80819b0afc0d7818702e21cd411a827504d202a4154832b148e082a008c2bf0022325c4c181df019a2a32008c983057e05ac00880ab1366245445186628023260c0c883a1014a0044331819116462a22008c1d7032231bc1c0816b057e012c44881ef002210144c1800302da061c0f0857702d224d4591831f18e209242f883b906f20ff41d5416982d60afc025889103de07842bb8983030a061c0c1801103ae06441d08c6f018a0d2418683230c7a05a457382d10fa107860b582bf009622440f78983030e328463741d782c6245a0c8ca4b122d05a60b4876e82d706cc4188916803b0c8c371401180221b540b588931062260c15f801d002e2454054889103de0a9c1a4416b93060afc0b58c1b119d012e19082b0803b2dec003401198de260c15f853b03c2004452785770aea0e040c881d70896306402583ab07be07dc1e580071646023c038801d130605cc637818309aa0c3418b85790c7a0a3c2d18ae70ead0a3e4c181730ed61e54147871c8c7b1f9c57387e28af3246c3f388ff0fc513560af8c68879729b451a43a1857e226a0fbc2bf064628d2025c2bf1832260c0f086b707420d840c1804b02be2a22025c2bf1826023c0258ac51515075e15f8c6f1306004452785770aea06440eb87bd0f8a1f040fb898302e631bc15f891b18a2168c3e387490306001c31e80a50f92324c15441f7857e31bc4c18011149e15dc2ba819102c632540528801000e060c0fb41918702065400d8017032207dc22584d519322c8c1d583cb07f907de3e287c103ee1d82008c98303ae078463782bf0022328c4e98199002e004c2bc891512aa02ac3e487bd15f6058c60380eb14da24ec52849d39306075c0f08c6f057e001c0c1818712d215e43de89550f922bec0b18c0714da2ae41fb89d31589328e63782bf014a26cc1548ba90f7a0c343e48afb17fe2b9c3e24011802225543714011994631bc1bf8c170dae2dec15f8ca908923264047800702c6260c0f08c6f057e060c0c38579180e29b41fb801109f532a657d8c6e994731bc4c181991943085c2bc4c9f95f61b5a64cc163089203aa5bdc0a50106245244dc89b16f5245615f8914851f09fc1474c9793060afc0ea802714da0aa24e9c04b07b2274a64ac02d089a03a24c1c9171842260a642c54b174b18ac5d2493590620afc591893501c931f62598c8698df16740af891698d30afc1a44c5d88463174026805f01d6038c425899f057a02e20a7c161029e014a632c153080a273401f803898bf06c45e44c4d888e311e1f884fa93a70edc1f589d31625311637582ef0e01310e224849510950c6e226831a986b125420e475386260f12372c71d0ea600f43ca45fd8dde1b942fe8bb2986304f406049d790ae0a6a382c70513ae1cba610c25f10611bc643886f105821b9a60fc4b7183b18bc21647398ad2159439c4c13805a112c075425783a22cf412b4c0782c60d4216fc7ed05bd287e15d8917143e0544448834a97ff0aec1398a1f06952ff6167814497d70aec0db8c9897cf20c40754be586061f2a440c8810a6a09e22c2c3f102ae113427d45838b0a160c2934005800200140448b650842111c1bb4ac194da2a14560421d90ca2234400821c876715dc1f883b2945b28b40558009112d23160da88c483db065c1628003004226bc45e81ed04c2071a5b6c0a500fe33ec5b6805289bb0b145fe414789ba02940a345278a96149a5e8c4b307be13c25bac15b00a52abe1618aae9623093c0e84b018a2e0f243074aff82a2131c27c4a838aee09cc5414861896621842624afb896e2f42534c4a902c50826160834b069a2244091864b05c20a4c4468208943f29b40b28916935b0bc432b493f82ee24fa4d4c37d0a61264e0ce8ab6831f063c15b81b70ada09a40f4498d846608ac02b88be93030dec53a40d581aa0d4a4bec2ff1359259e0a8816500a5256e1fb84f892770fdc2778a8a921315dc5f348c9943e0d2c0b2889c90f70f1c6794489891212641de41bb83760fce22680ab12ce0dec21981bf07e5217e04a82c301c91cf613e8179060a0a22399c09505861cf20ddc56b089a0fc456b837b17fe259c4d583b106c606ec1de853314ea053c603472388ce134238bc16502a22f9234fca470d3d1c1e24387f68dd30d9c65c892d07311ab61bd89a90ad61cca350c16504ee0d3a2e5c281062a256a227c90b0e510d7634e835c87b7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x220658786c88d771aec364420184021b2243fc97f0d9121be61386c890c328743644849978a1b2241dcb050d9120b64a986c8903b278c364481b92ae1b223fbca5d0d910b6e16d86c88feb2b3436447eb91da1b223f3c8bb0d911f8e46086c88fb7083c47847d7914e1b223e4c87f0d9100ee01d86c88447088c36441fb83f61b22112c2250d91097612e86c884b7096c36445d7841e175a113c2270d9116f62de86c88b7716ec364404180821b220ffc1ff0d91099613286c88347083c0d14049841e0122105c20f04151f0640d86c8846308c4364422d845a1b22117c22f0d91011602286c88b9f173c36445d18ba21b22115c22b0d9108ce11986c88b6f16dc36445c98b921b222e3c5c70d9106260c486c88337066c364419f833e1b22134c2690d9109ae13586c88cf719ec41e8cc28cf711d433d8cc28f7f075c0e88b3d0426195a3dec2c10529082616288d5138608221f1c3e30d911eee57b86c88f6710fc42441fd83fa1b22147c28f1395020604083a48cff19fc03e422984521b223d5c37b0ade061459f8929000d05b6004872f0e621cb4055891f175205b23d1c77300121caa3cec5df0e65032e04a88bb01960a623c8c281146d0f6e161853507b62d0a3c7c8810d911dbe47c86ca8ecf0b0c3abcaa90d911d261f885710c311d1e5cd889e8e8b23cc3644279858630a45d782788e67153441d426d8ba209b41208b148e4729b41a541198232271a390c63f09111c5e1f8856b0e2d1c760cb878e8e2715942e08b0084df09bc364470d8b2a169c28f819d833a1b22384c1a10ace25ca383c4470fed1bee45c86c88d3b221436445c38b861b22349c06b08411a2618388aa8b9b0fc42e641938aea064c519403d821a288401e859513420b6a337c4430e65198e24983bc8677122c19d463d87e22f8230ec7170c322c4c26189248c37264c364418b83161b22300c7ad08ea1ee22fdc1930d91071e46781c6893306fc029433b877a126419d45f18b4e180a208c411036e29ea0ecc13903b111b6226844708d917360a784f88b731d9c2ab875e8b5320d420e446f88de17ec4ba457988f22e7a1f7c3ef10de2d02296c7d70d91135659586c8897b16e40db894c88db1d84233c1530dd510be13686c8881b1954300866508d62f421fecbb30e110d7e34e835e879710ec21843ab8e621b9c60b872e87431bd421d86f68723002460b873086f311b4206432382962dd217bc14f09f5019603283f881cf039465580e685d71dd4008872c85af0b5c46d42e5830e338216bc6d505ae1b22152c30d05490b5e2518643154e197c2ca85c513ce01c404d86cb05521e4436f855114990b3e2d4860085631ef460f8776855720b436342a985d62072153cc910cbd0a3e6108a54843f06d410f4259889a058c0754249827a26d2014c2c3012a00a45f3424386d2027420f42398bf221f42bb8610846b2fd415584f0843710ec20e4219888e1c1a0fbc095084507c604a82c5182504b6162802d025900e60a98038817b041c08280bc83cf10844f38b030531069642681a483c314b432f41df8ac60e1a0edc17303ad076625984f283af158c0e74151869a05441a541d592960d2a0a8c151124906be09c89fe823306dc2b781188353111c21d8581135106964fd81730a3d064621d841a830b15bc62f418386220cfa0b6c0ab087e305c1bf8435133625a45168243026a14ca0b5c44917f504b62ba81f082330aec1908a6d112228a207cc269172d03a61be85388197112462184950d6e108a048c2b90fb5008635884bc80130afc36b80e9088a00241bf81b712d1002636b80e9087e008409682bf136606cc065808100e202ac21c84b3061a03e40048091023205ac486828a82331d8400f876e8123008436b812d057e26cc0d980cb010205b4074843f01f219840b586d503221c22010c6d701560afc45180070dae02ac074843f030603e400482bf0042069408c8185027204fc070871300e2024400f87090e42086c145827f0e19069636b802101d210fc09680f9057e02ec0d9832f0472079c0cc80390dc5061607c86d7030a04b20c8c18308ee03e436b800901d210fc00f80ab0872218437140e9825a03a436b813901f20616004866e81d304b436b80ab057e03a4016802712d206cc0db818500a5060e09686d701560afc2218969036606dc0c1889700a632540c2c13506fe2aea0c1c02702c203a2096c98f0dad03e600886d081970afc4e7844301562db40378c87025a119c391821b01f1002640180cb0156004415f875d0222060c3c3898f04363234157832b061a1eac0db80530352009c004879d145a0384074837f0f3601c4221861d193627dc3d1803f0f51060e06582bf0156228c00882cf05d6186c0c2874481970afc05588a301960b3c17382e5030609640c288d2830707243fa8692819702ac15f80bb0392032c0c187bf13b200e4371821b0e3d060e15f80ab1146060c3ad88d3085e06160b68219000d060e15f80ab114602ec4c7821b191a0abc1958053036e009c0d4819103060be40c2419181fa0bdc344876f0ec200e405a88c10ed5061615f80ab131e0cac6468053004e086c4518183022200240708391057e28c20c1c70913fa33ea065c2bf0156228c10782fb0196234c3448c8d11c627f43f540ff97be05a407f8a0682d705ac37d86e282db) (ReplayFast.packedGroup 6 0xab239fc3b90e7d281e2b28ace93870f4c2eb423f847e1b1a2dfc5bf0dc124c62df8930931f2bac36549318daa319437048ff947a0022415c629166d16fe2df87cb0da908b6414822c8b2730543b044d98b8226e217ac55105ea20aa22dc2690ada048a215c5d119150be60b98592850b1b7c17c80cf13860a1408886d70da610ac6428625126212aa142c07305f2054c675865908b2281a030cb4f00c234a422d898e80c30be4612815304fe196432b846b0b560a1414880730906115c17c8657129e32f417c829100e61b1403885950dbe233436386cf04d2018447f84d8850b0a1405f445b85f2044407e815308b60a2250ec42b0dad116e612845b0cb128560a982f917b2196422c80bf140f044436a842d13861b5a262c4c50dc516161398584807b0cdc60a803c832b065450a403d807a1b124c0c26504510196032860e92ab11243f4c4870839048609086c4868b0c3444e834512aa199a248c2b5170a30340a843f587ea1fa21e7c0bb079e124249bc18d11491b2616186fa8c3b0b0c36442dd85ba1b1220bc0af08d211940378417126d02b628b85190bd2178c4b38943090e18741fb8053098613d421d841706fa042459380ad08d201ba3d2c4ab13721c5e181884c87630c0c32b41bb87e21c5c1bd844103760ec427d802f13021e924ffc929083d0cee19d86c48cef04943dc449788d6125c33b8658891f123c36249778c961cfc56847c98f9209944bb822893fb0aec56049478926251a4fbc3e7077914b61b5852c938701c40398999043507be0f787a892471ddc3bc82d30dd922ce2f486108fcb186430a857d0bd119ae03a80730ec119265698c7889132f043674315862a33ba092c641091100e601c86d4816f0494459821b016d18164e186d4891318fc244458582c6294a244c9230912197a00fc405003e1b8c33586c50b0a19243f243e18c0a17c41f0433b81fa0cea1f0c3e10f7118d608886350eb1278e0888b60816b1dcc3bb80b50f01276e210829906aa05cc40b409b81361b12073c0a501cd274e21e8ca6939f0d9c10c87449397249460349a380e202344d186c4938f10144e1c0390da1161624e85849377233437047218e422da20abc1570d8926be53b80e4935309941a949a788d611ec211808f811e1b12213c4270d89268612281ea841f0c0410786c49333125c362498f80e61b120dcc1b903f605c22b0c24f0b4e15824bfc60b0596263a0aec15d0d8909b6321826c91cf29fc20e45618ac228ea468c6cf02f22de2465c337058e21c4392488f85e6195a42ac967122120f64bf8150905f0b0442a48238a4a147a2b1c5630f7d201e1b3844b012a107a014c04f00511d362ca822a8783100c24183c10e9912ae2e189b88687230c4438856832709940c941cb8b4e0bf4128868103962ee41a1823b09551ec6038840b053605cc66847578aa2269c41e8cc4830b061459f80068e23030409c82da8e1f058c3fb455396be0b14447853518b513861868bab06910a361468bf71a061952049c0930ffa2dfc20f802503f208ca248c3050d890f3e181842f05de23040aa83cf0dde16dc2e488e710450f3e0aa88cb0ddd0e2651187f684db236436a8c650da20e2446c863f0c82050c13686c30586154c53487568713236436a8c650c7e19040a18389091212444db870e871309b41de4115822a1b8c1c48711079e138446847118bce13844688675096620bc36244e18bce09bc40343cf8c8a1384323895687132c6436d43198a9a073a08ac29d03921b8c05d85c3079e0b243d8842f022a1ccc3c885db0c2a18441ef857118e60e243c483190e2104562b28114879f0a740e480bb1042067439985db079e0b2c14943cf833a170c21786150c2208cc1e780590ae20fe242ec5ad10b91d160c58744932710ec0c884fb0fab0d543ea49918112224a4c7c09d01121bec003498d969a2d6c04e80890312001a3e1c3eb0f851ba60fe822a819f111c1f8857106ce033c10c86e9125a0ef41c085c1157d136626c8006930709f4366497f913a05944ed497382ea0c045ea49698b86145a4abc5c9077907be38081530f8d071e0e381ee92ab0fd4547495382de070c116494d8d86252e36686d11277004436349358fce23b400349338ee61ddc0a986ec9253062435b491587a60f5c20d46c9834e223a13cc2790d91020604086c88197032c36443db87b61b22136c26d0d91064e0c986c8807b00f4364491195621b22091c1230d910b5e51786c8841f083c16b40f981f21b22120c2410d91230e46186c8921b083c63347518ea21b22464c8c90d91215642a86c88fc31f8436448ff97d21b220c7c18f0d9123ce4c686c88407080c364431986321b22478cb450d9123b64c886c88a6b14d436448eb975e1b22471cbbb0d911ffe3ff86c89027204c3644743841e1d0a46acbc70d91234e58e86c88a37146c36448af915e1b22443c8870d91232e4d086c891832f2c364482190421b2245dcb090d911e663cc86c89173299436444e189c21b220d3c20f034d208e41186c8916329043644805900a1b22295c20f0a551fe610787f88c17182c36447558eaa1b2236cc6d90d911d2e3a586c889b3136436444d789ae1b22453c20f15d9228e4cc86c8913723ac3644897999a1b22030c0610d910e961d286c8912726ec364488599be1b222ecc5d90d91)) (q (ReplayFast.packedGroup 6 0x1e5412585c70cda1b0c2a48771183e1e3421f809318e919b609f80c085f7049424a841d08921b0c09d89b1168e1e52065c2fb0072032c09f886905ce0cfa065c039066e032c361813b13621c7c4ef860a867b190c37042fb85f61e4c19e81250cd91ed63da86e0887b025450d86c2843b0adc10e40b3887a1eac059449f858a0872246c6e1091a127a529c5510dbd18b631686de891b1b842468b4f0d85127e4078038891b00e42258095091a107424f863f077928d604d8a52924f111c6598493124d286e038809b0276030a4f5c1f90241261631a87ee918b03cc08d4419883231fa0f8c66b09f2185422f84d30ce5053e01682c503e223140a7495d85fe1c521ebc3d70381236626283ca915b18ac4f589228efb1e5c48587828cd7165423586550c6b049437045c5860e195a27bc6f10e661bb2265c075017d0fa617f865c848f301412343ad9556209a123c6550f51009e12385f7038e009c1b243a982ba0d4a012c095004a2e9a1b2c327064a014a070c0eb01c2110c05c426382c605441a98263124a04d4200808d02620a6a19ac04f009a0cd435041cd8bce07341b28ac903810d962f38925064e19d429886470c8a132c1de837d07d20f5c30741cd8bce14ec2b281c1159210bc12586c7039a05dc36d41c18c8e03f632283bc81bf008c4e640d98eea1d643bb877d09ee1bb2011c641004500be468875a804703f42b580d90046000406f863f077a0fa42e28d1707ea197c4c285e907a20eb40178217038214da06fc0fd0ad618fc1de83e90b8a12941fa860f0c860d9206cc00301fa15ac321863f077a0fa42e284a507ea25744c286190c1e098c2ed83650efe0ea41d68109005e036441880df05320d34186861f8c6a199a1b2c5db01fa04941bd8364804703f42b58125000e008c31f83bd07d2171425283f50c1e176c32183658c3e29b40ea83648c3f1bf43bc890b0f190d9646c8125042e19aa011c0fd11b215ac0928ad706f60ef41f485c5094a0d9430783ad0c3e26142f48023179207045ad866b8d8619ac4cb4819915a28d45f840fd91b2190407e45b584da1b2a1ecc2c702aa0d4a07ec6d30daa00fc36d812507b216d41dc85e3181e2e0440c81730d8e05dc0a1842f046603f430a803b07f10f661ec83bd007e286c53b49858ada261250dc6d5024a17142528a1b024a0b0c14a89a30db529de2e28643094a049436a87891436085c4858774943726dc36143d98d9629dc1de87ad0b8a303c25283d90602286a1ecc5c5094a01e40a1842f07b208cc0b98b7694ef1b2c36a803f0db60ef409285c5134a1296252865e94d701843654a698876131421a4a6580760472531c03b0241297659d86d494ab11240478a5393321072528c56501920192527c08f133d29362ca85a70bf61462525c0870132001a521c48f083929060478999084528ee2c7823290bb11ac42e8998816722b45f880b3026612342684a37886e28d609984d0946303cc0034a2f8bb619d2516c03b00cd28a60228232942b025c042800686570cac0788136941f13d4031814b00a5260624d83bc8dc7056c2458b1289cf16dc3a844a9888e139c30a84a90c311b162ed85e709fa149a330c3f1189a15dc2788129098209d45078d12895315f42f340fd81fa12a2256c0fd0959059e07e8166808f03f40234117822e1b1208ec11d0d89047e08f86c48237046c362414b82961b120adc15b0d89127624e86c48937126c362448b89161b120a4c1490d8900ee01d86c480830104362408b81161b1204cc0990d89025e04b86c482b30564362415582aa1b12251c4a30d8901fe03f86c4810f021c3624085810a1b12046c08d0d89011602286c48943128436244a5894a1b1207bc0f70d89043e08786c481e303c436240ef81de1b12085c10b0d8903d607a86c481e703cc36243358cc20cd2327c6610c9d134633084d0899b198426645f78cc217da2fac6610be9134e33084d28ceb19d437144c989921b8a2f6c5ed0dc50c9e19386e2864b0c94371432f865e1b8a198c3310dc5132e26586e28bdf17bc371431d863a1b8a2f5c5eb0dc517962f286e28bcf179c37146738ce61b8a322c6450dc525764ae865e851b05e4146417f84fa05fa0b6c2bd02d9229e314866484830ee412042df83920b7a31bc30714d518b617d88a681cf000407344bd864612f22c1c62d0b05149e31b852686df15641b7463b8c5618ea411c18b104517362ac86c6880311342e6437988020de20f6c57303d90fce2b383f28dcb10bc372490996be26020dcc18b0371046615d81188227044c42040cd8ae60332096c197025923ce13989088aab0b8c2aa48c58ada231244cc89911e5201613488048c270044647404b857a012a0ccc1990c25016602c8a628e3b15d438e49e790ae279a074c52301d123863ac82f50ee507de22481f68a2b049436f432380122c84212837c81cf020c073428586461b12030c061050a1b840a985150da90a165a781530daa018414282e302a6288c50a88e0850b0a1405f4a2380e602fa470cbb90cae169424186588c8f191c37144c794061e22260c4c10dc5018603086db05ea1b7c5a78a22885702c4263843480c3238436286db00c218fc320842b0779288e092806091c304ec67f406180c21b823e7cc050da90b8e17186cf0c862382156cad50f71075615a87cf03aa) (ReplayFast.packedGroup 6 0xb1444042358b42074e23f865482cf179c3cc4091811a21c414d40338392055c04688710635007e36386d103a61b6c01980910d861b44278801f139a0ab43f783ed0fa6059c2f286c5046a14420b3c091003e1b4401989cd0d860a1c15681670fdd0ab64e6822102761e5c1738cf6850f1b4401984f1068225fc0e9c2870db506ae0bb81d28123007c368803301221d3c09d86c281231b6c00f86d109e200cc16b832f0dbe024431585e702cf06ac0b340918da200cc36d801f05fe156416b86c302761b7c19f830d0122059e01984f1003e19d40e084c9055a124c428826f02cd0cbe17f8341115625fa16bc6c305fe0e3211ac44707e20b5c11a41ab865e0cc402983f7061e13040d542d78982198c2544253888e1fa41de8d130926108a048c5db104a179a019c6db003e1b4427886070ca600cc28a801f0da213c430386530db62614019c5f904a6273404a84490f06024436080a500660b5a129c253012a11245c4841d092a0e6432587968ca71b6c3688607003e315c36f81250eda0ce40bc82210911181e27886d1003e181c22482ff012a239a303c01f0db6088446886ca89e313c42a445558c6a1b7a2a4c9cd0dc114464e687b889e31b543688af3003d13be2d0865c895331341f8812902ce130402b830f0bca0ef468985c907b90fb6262843b17ea07021cac64707790c3e2738394835719d43238645066206aa156c4c909821fd42ec84a882b70bcc3c3414b80a22b22036c44d188d007e36386db003e05dc2ac8d090da100ce5a587ee803f007c3688c050daa01b41a08999006501b636d801f0da230144e6806d02961b544cc87ef0eda026c20e8299088e05cc156414b8ab205e465786de80db1b6c00f86d1180a1b544cc830f013610744bf89eb08420a64223814b02b60d540fc81731252014c08f889f00da0cbc0df82b2861f0c3c365433b8136276a187c5550dbd00ce04d841d061e27ac277814b02b600ca187c999189a0fc4223814b02b613c402984c10bd6139c0d5c9570ea1034e03b81ad18f22b4c32989ec8067079c3f2401f83560fb40d58635139a007c0d587a90fde1b6c0bb8a0a803f06ac1f681ab02ae152400f8a550daa181c092876d006611341f884fb09f20cec26480d28067023409286db006605cc14d82b90f0618bc1108797061e202a019c1250f720d64046855902ae2024090811b00760104019887708861f4c5498a87078e144427f86b308b22dc243bc0eb0572038a404c64506751c86224841c8c0f1b6c0d585490ab2055c36f82530dc2127432f85950b7a17441de84c116260f7c303401f8db606ac2a4855905c605e465786df024a20243e38721003e1ee2390c1790ab20d645fc45498e421ea20d5c6db0da2316436886510db606ac36a8449146a202436f894f0a922752404c99902ae313417a454983561b542248533946a2b521c2c877158a278a1b7c835024106ae36386d102ae2b5c0d5844d07e213ec27c866b09921fd43a885eb0a6628b402941ab86de02345cd836f011a17e436d880915ee06ac2a48774835716ac2cd855906b206ac1c24af78db61b4c2ac862f053a0d64576c5110c462e42404c221101228043c4439584de0ef21b7c6db15da1b2c1718291072a0dba576c1790d952b5e63086d095ab1b4436d85550d95038e27a80e3098a2be2567c2bb062e2ac46468966950b007415d8a8512cd2b3615e8c0684bb09743fa8ac989921002562c0ab14d12aee2628aba94af09cc2b68a5695830d4c55fc34d15730c9c40e4ab184ca0aec1a440ff823603fc09042f59332112404782f49033190440c458b8b1627d2514c5d11451088e07b8a65023a227411182e081a3034443349af893a197a4cfc99f024122d626a8c0d13d1017649288b4801b0174006425982c611344d7825883e307c427d4029889600a2555c2c302aa0d341a983271249272e33a84c913952aa6589866b0c292a9e1a784eb0c292a3e2ed87330bcd2a36078815d14bd27ae04d8a351332108422389ea951712840228120951315142ef85f094f7026c14a4a7786ca0d2252bc5e7147733240e0442d861a10b45c184b3145d28c600e81d48e4713540a48159103a1c8a50dc15900a527a61a5834d04b6259a4d8c16514ad267e0ae8085162623a408e40d38bca139a000c00101e601bc32580d31486107c6898c748fcb014c3fa87e493131b44049864b109e1b3a009c22f0456004c02348a1861a0d9418e801d07ee1d6c3ac8b13050213144f48762865702a4195488b82c613e2440c08d0535175633585d490d328ec114430f861e1e5a3dac0f707791e4e1aa81de8e3f19142eb468b84ee0d42336cce3053518ce00e8350811701040458120891b00441c9cb6f0e01087e10f883081ff010451840cb8f2e2fac3c140938dc2024c06580ff0d950bd64f58a4081ff1b6c32183930d1600e407f86df05ea05ec03086c30946023c4cf837d05c600e421083551142227c4c4891d06de1ca217ac5c7111503fe17a864301fe128c41d443d8c8222021c9c0610d8600e452a864301fd032e01c80cb101d03fe07f86ce8197024c065834194d61b0a065c64301950bee31986d6819700e4367831108962d5c251808f0839024e370848d012600e404d84a303ce128c32f40938f6a12343708039067a032c1c9843d05f604fc5ab8b470682))) (q (q (ReplayFast.packedGroup 6 0x77436f83f715522c4c37185e51301077644883a90297154416080fb98461b2a035c06d000a0d940b2800d064e2244192831d007601ac1fb8645162619ac3e0406b800a003418e832706ca0c9403689b10076059444886db0dbe16840a581dd09da2994090806b01f5077601d8b1300ce126c0f182330452163c2e9414b906a283a036c00506ca00344d88005003a19cc1b28165001a0c9c448831d0db60b040a5806d0d9e0bcc4a786df07ee18541eb88a1065a284a036c6db000a0034160801d0ce613041b28165064e224418e806d03ba1b7c36683f70c2a161c2ea88a083bb16b42a889ad18461d6a036c03b02c2139424d806703c601b20b0c03b14ca2964090414b858e0b0400e867306ca059418e86ed0dde1bac622894f0dbe161c137400d8dc20034071c6db0b5a26b4014c2210d9d0036363800d000a00a410e800501c6007451886db03561b2c1108179060a1222071c00501c6052c33a816112ce09620b0c5db0bd617bc39987808297132440e834f02720302071c0bb000a0c3418e832706ca20740b280e302960a943c083f703ba2aa427c8b130bce11ac33581610c321b542be8075088222b20eec3f7098219cc187414b800a059440e803b0d9a0ab436f8a8f07ee1d441eb899e81c70d940b28327103a02ec070c283155900a636d80050052007451886cb01b606ac1258a0c80531b6c2d080050052038c070822101721dc2070c5a10ab2223c0a586750bb6180c2a1824b0bde03820a5c2210966131460e878c81c71b6c2ac800503ee06aa014c029001902e6179894e80531b6c05d8029017e040c060810109dd01b643483bc80531b6c2d0800506ca059418e80e303b9003637080b90052001436d800d0dda01b40a586e680db28c4375400d8d8e02e436d868900da02e4002816300520e8c00682bd06990e8e0a586da801b00343ac406d805201b4002439981522eb205cc02901721b0a0d5c15d069d05863c085e50731036e0bc8305102902e6002806d13d20af4366406d803a1b32014c6e10d8e1b6c06d8005035600a403686370dea2d2c37f8a8f0cea13242608925017213a427586150c8a24541de40b9800a19d42648a5e80db1b6c002806d1696052c05c8a8f13960b0c36540b9889200140b1829d0ed60e8c30e885f0992131405c414b8ab2308a036c00502c61b6c2d6806d0daa0b0c23f873706a22a0436986df02962492014c1ab01b61b0c36d800506ca108c14e84a908922d2c0b0876b0c3a00a20b0c327124a0582254c6370da906ae36d80db000a12a40ae834f049606aa036c6db0b5a001421186d50e6e1d7c278876b151e052c1f8892500da175430a44f18ab22a042358b5517c112a636186db000a0c7421185ad053a00344d6875a884705dc4f940db8dc2001436d80db0846088425486ef05e61b9c4a786ff151e10bc1378967064a139e33a8aa709821762137c42f069e0c9c13783648953058c1618ac08847108c363416182c60c9c0b0836488471b6c06d84098e7a1b2a1d1c67509ea176c24984870e6617b41de416187ee058426281f0855b0e8c3b540db853a001419b86db02ba038c06d82ad0de22afc1d442ad8442057420489e9069e0b0c21782ad0dbd1026110815d064e0d9440e83a905860ab436f83a3951e09be1fb826f09ce2aa426083bc855b16840eec8350289036e002829d01c61b6c363815d03ba036c12cc34f043b10bc36f40db82ba0a7418e832706ca0c9440e83530592036c245849b0dbe2a3c1fb84e70779036e01d812114ca01fc06d88e9141d07762ac815d0b4207741a781f78496207430184c9145d07762d0829d02ba0cdc186831d064e0c9440e8353059207dc32a81dd08d613142218a0e83ef1d844ee8a9683bb0b6c35e875a834f058c15e801d069900a60b1844910be0134014866f017104c62d6817710ba144c1aa81f6816f10ec05b4103820602fa05bc4c514d202dc27a40e192ce0d3a006c15d011a0b0c14d83a904b20d340d38131001a0382071c00502ba27ac07182c911722ae41a940e3933200140ae8449011e0bd452084fb02360e8c07141678c8a17ca00fc2bd0e4500164e682ad0da2007c0b38061000a07743b6821d0f0507760ee8167079b2b8c36841dd8da21b6c62c81dc870b111c51a432f84421e22129cc590db50776368816700c202ec156801f0d9604ee44d838c800b1b440b38ae302760ab4368816700c20cbc3b6801f0db6266404d83850dbe00143dc844704a615dc1f884230bca19843074005803e1b6c36882ad02ce0cbc030876d0276266404d821b070a1b7c3e986c514f60a6440081dd03ca332400243858136168c2a8829902e62efc289413b8da2059c19782ad003e02ec14e80610eda0e3409d80610eda277c461432f82ce0ab436886db18b22b8c14e806101760e3436541678d861b6c20486cb02ce088442186ce82cf102436582ad070a1b8436882e3003e1b6c4a786df04d21fc40b3832f079a0702204c2ad0892025420e864507310e3604d860a855b27341c682ac87db055c046831a871b1b8419fc6db06633164368432f8bce15b430b42ad855a1f3c36842ad803e1b4437082ad0daa088431c8847098a110c110863902ae29fc27a416182c2256a156c6d502a61b0c36a82ad08120022156c2ad0dc10b5e17f84ee855b2bcc4c7828796be) (ReplayFast.packedGroup 6 0x1e8411a44e79366001a26fc0050c860e1e48587868503001431486db04e208d426f84e709d613a41c38b4d050213b62528704850316b42ac828089d313a413844eb84e2139c3de827109be13a604d86d489cf0cfc11a44df846a1b6c2d68a20896b1b9c23ccb8d000d0f664e38004846b001406f832704690e1e0b98177094a0a6a1aec4b50bc1006e36d853f0b7206141ec801b094d09c63658271119a1b6a138c3270dbe001406f823580461b82112c0050c521fc206fc00500f7024c368405b810e001a002c225000a08d436d854900f6016c06f85a1144209c45db86cd0ab216844ba82b50caa0a6c23c8173102e165c1ae4271976e0e1c13844a98c5e20dc3674387950211ac4ed42718b4228843c884a881bf01ec02d8271044a001411a854900f6037c08a86de869712841de423580f6037c02d8549000a1b6c2528387046a219437d8a2713ad08d61a586df046a1b521a5c4a5085e015c1a5831d17de1ca21c3c07b070e016a252c2c10d8d089603d805b0db6152400282250d8611ec161805d0dbe168451084a511ee12a6110878a894b0bcc27742258a92037c02d807b0db612942d086c305860234440815506de00ec1128a76894b016c03d86df15561b0a198c3370de20cc437386f507af026c1d24331850e05343b4872e80b71b2c02d8549182a001202dc6db0a92037c03d805b064a1b7c11080d3997e1b3a02dc0050a92016c36d80df00f6034c2a885a115ba25d4198817917ee2a042cb847906bb075c1ae4331861e01ea085c10b05c1034e05d830f039205e42ac82c913f6034c1eb8139029205640298331003a08842f5878b0cea12cc323864509be075c26783bd08d625e43c443d787ae00741a743d7885e0cc61108794861f1b1c15d8aea80b7152406f807b000a1b6c252830f0d9630540bc89fb00b60542192c42f06610c3e36186cb00f60af45754051861e0c9402883d70ce9129625284a90d861524002807b01be23c45f786ce894b037c03d84a5095312a436144e380e227bc2fe44a980f60b1c36344a580b60cc413286e680b70cc40aa8abe80af2d7c13282c110260d4c18e83651132015c02d89090b1e1f22211c8eb16850f765698b930a1d0f662b78a32874701141ee40a782f2029a12fc26507b1038e1de85d10949037e06f86db1696097a06fc0e301bd09c651886cc81bf1b7c193807b01be1b8212fc6c7139a0e8c36f827104be00121d1c07b064e295a12fc8d70dc103ae016856f074603aa10fc56f182620c412f821e84e301ec1388422891329ec36a44418292286a211c6cb139a26ec36d43e98bce05244928a3a87cb31e436143d78c8e266c26743a39806224410f43878d8e09c6160833104e222441b2814906990cc61a5835302b20d92196ca1505290c9e1f286da829b0cdc048405d80ba0d2c0a6834c80bb0c9c02e8364864b17ac187c2bd003a20c4345839900a50b5e0478c1284770c0c11d42d58db618ac27e85510a51071e48181c685032b4c5c8407b939a01ea137c08f0896290c689425981e6200210ec6ed00c21d6203dc6e10db60cc403d41f381b21b2a03dc9cd0da200145a7807b0dc103665af877a80f71b4406c80050db6096403d821d0d86274436f82870d96155c13482e313ca1424137891d0cb20a0415f81f30da50a06110877084df09f41718288843b01ec361826f043a16ac2cd81c905ae087420282870d960b8c03ec11117ae19f403e81730a0e2bac36985290c4d01f603e8290843b1b0c4f28281043909be36181c904de166c2d582d7050e0b5216bc2ff138a2f6434a42d584de101436582e3055b2f5c33e838700fa142c148426f8d860a04143826e850311ec1f4426f9402279409fc2210eb501ee36a85bf04de166c2d58283152a01ec09f828702a30884377413f88ea04fc17f815109c501ee23a83590f9626741bc82ff00f509be36a85bf0d860a1c17f823a84b31b4400280d90db61b0c2ad821d08f60b5a10ec2870d9507de119822b007601044148ada83e7112c0168577172e30644d381e5919e1ada06cc9cd01b1078e15c878e814f01e405340d981b21b445a7800481b31b1c37086c303c61b4406c80050442274436d8c590af629fc06ec095083a112c21089d911da0374545837683c71b4406c80050db6101436581dd8ab20b8c0bc8bcd0b3616ac1488bd90cb21aac23d867e81b3001436886e10daa088406c415197b22c9206cca950d9d02e662b86d080db16fc3684005939a0012035ca530db5001600286e0801b09940d54005801a001403582bb150a18cc132827301b21b7a035c06b000a01b436f80b902a1052e48a893c81731b6c002800d00da1b7c035814b0b5a0b0405c8a5682970014139814b12ce17ac273414b800a0b0416388b88173246c0bd86ca80db01ac00680050db601b411080b881b31b6c2a8806b001a00141a8824b1122132433a85db0be101b60ae81ab04ca052c1a6406b8db600141b2816500da01ac06c85ad060e077436f83f7162611ac32d41dd81b200141b2800d0db6052c4d840d980d601b4002836502ca00341938891003a0c740ee83f715522c4c2f2866b0c3226c433588f3061a0b0416386cf03ca0904179822b03e60ef416a8487050203620eec06b000a0c7436d86df017302e4367406b80da00141b28165001a0c9c44886db00d6)) (q (ReplayFast.packedGroup 6 0x20436841838eb6060c0ec882a831f001404086c30aaa00640c78327032a0d0c021813a832b00140ca80d7043906563ae88f90ee5010e0ca804312f906561c38772831f1b7c040818f0d860184368418f864e00640c781858d8629ac3ae41838eba1d6c02a8182810302040a6c019105e1b2a040c0810dbd04d6531889c810302045ff86cc810300143148a048037006c363402b9596321c1868ad8803700640bd80b308ea001436d803900360204015899d00e20e94365402b800a00e4059817b00361b7c01586d3064e22a4366402b81021b7c00c842f08ea0a74015875f0de60e945af82c10caa26dc2ca81f7012e021423c402b81021b7c00c802b0d962edc1d2402b8aee001460f829d003210bc37586f7074a2d7c16087d700162fcc09a84b5036a01a40154135803220a43a68a2081031b7c00c842f0e221b0a00dc17b01661b7c36d82c7026a006c040855706b219ec3654081826a006421784750ebe2d7c4758081029a001c51086590b2a0bcc1f18788803700441638019085e001431486db09ae15dc01687590246233c60f80070ec62cfc00d8b16826b0f3c3e540b381661b52094ca75146e10c2059c6df000a00e400c812901661cec136872481671b7c00c887d030a02cc0ca86e1000a18a436d855700472c5c01140b380321b6c43c813501661db44d183a4830b006443e86df030a06540d8876d16be26f20d8c0190b69065600c887d0f521d743618b5f136e28a446d418590f204d405987b909ae1db2059c5c7016504d62a9875c82531b1c36f80050db600e400c88f9025226944a581350d9a05de15d872282bf12cc453413580321b6c3d486c30b8e01dc153412991f20064002803910fa1b7c094813196761b0a094c019000a04a416380110f061dd40118861005a15dc0e34129800a00643d4879b0f46171c25b82390bb6229a015c02b073604a409a834881c718fc32080e281f7014c0fe82e0819706c43f540b382862f3c120825f10c226a40af88bf0025006609885f90db601ac49f86c701f606141608019016604c436d85a3129e0c1c3ab848880331b1c07d8019030a02cc09886db0582253c1838865111a026c065401981f600640c286c702621b6c2d180b318c60b040bb86f50cae0c1c178865502ba1e2c23580bf00e2046c12c829a82ef0b0405981310bf201ac36d85a30caa054e3d88033817e1b0a00cc185003200cc36386db0262168c2fc806b01660b0c04a8153041218343c441538896087c27e8c7680671b1c0c281310db6168c059801918c60cdc36980b300660c1c36d80b3129e04c200cc185016604c42fc806b0db605dc00c81530329006636d81310bf201ac0598019032b308c392417798461d7a0a9c0b302621b6c0a98307129d054e1638152803302cc09885f900d61b6c0ca81850db604c4002862901660cdc4a783030ebe05dc00c8a72832b308c3b04185867e02ca07dc0b3026217e403580fb0db505ee302800482ef1b6c0028af1026102ce059813101d7093c55240b381661b1a065c195000d02ce05980df0582032c36180bf00e20a52065c6c7100602ce05986cb02621b6c5a586db026200140bd8b0d0126168c48d80eb1382210c10787a901961cea075c1310bf201ac36d817b0b46001431488390a1d02ce36581310db62d2c47c80b30db605ec09885a301d6037c48d8b8b1086083c39d8beb0f2d03ae0c28782816702cc47c86db02f6001404981310bf201ac2d186490d8603ac175879a81d71b6c09885a3000a17e4035817b0c921b0c04980eb12761b6c0bd81310bf201ac2d18177000a18a451e87a281d71b6c0bd81310bf201ac2d188e10e4e03ac0bbc6490d8503ae0bd8163058e0a3c18d87db00e23102059c0b30d961b6c098824f141902ce06f81310db61dbc059875f0f721cb43ba817b0c8600440c287890de609fc63c40b38ede1b2c09880050db6168c0bd891b01d605dc05981850e762c1c3e94185841e2e2a059c7270f061ddc059877882ef1b6c09885a3000a05ec2fc806b0c5212dc21440eb8db604c42d1800502f6024c2fc806b0a1e188c4a583e4803321e42538445030a0064075415382aa0b5a098c6df0db60a042d685c5050208d4138813102661b6c2d684910d8e05dc2ac83dc829f05744cc8c4c82670b0413983a882631b6c14081330262094c3cd86890db60a042d6855704e21b5404d829902e623f2099c2810db61a2411a81310daa111c51a8270826304c40a986d082631b0c36d8281046a09c4099813105861a2413141338db60a04098823504e20b041398689075104c636d82810b5a08d413886c3029e173412987f90e5604cc3cd86a302621b52099c00505021b6c11a84e904e20fb436a8689012a2554356856b07e211340ab8999148213cc13784d3127204cc5cc43ed846a0fc4226814f09d2001420280390e561b6c2ac8281000a18a42d682350caa11ac23f847108fa055c203868309e5053e13881c9029e0fb424f86d487db0a0400286db0b5a09c420280390f36155c31b83590a2605cc048414f84e20b1427482810db616b411a83ed029e0c1c5c786d489d30a0436d85ad09d2094c3fc891a89d31b6c14085ad046a09c416284e909d61b54224802489d71b6c0028405007215043cd44e984e20b1436d8281046a1a241f642818dbe18d411ac6df0502) (ReplayFast.packedGroup 6 0x6406c85510b421954238847d02760c2408382c1106504ee36d80190d2e1a64343867902fa165a083c6c30db615443d880be820b006406c86e1093a20ea06cc0250daa036426586c281b300d400c827901b103fe32f8353044e0a4a07cc5db0ea1037e28a876c81b3036436586db006a058c00c807911a227c43fb86cc81b70ed436740d9806a001401280390032027400c803515d6058c15e84d4813b058c3928879135102260b18727058e26a201ac005005f1814012c089005e00640128999013a037436f808f02ae112401a800501b6194407c811b0d360fc407686cf02d2060a04ec09d01b2111c21d8005005e00d436d80251332194400c809b071a0a6421089eb02e6066c1aa8285113e0ddc0c783b70772193a06cc025146a02761a080da804b00bc0128449079a1b0a012c035004a00bc06c809d0db6156406f80e184f61b2a06fc0950839036601a802f01b211ac2438493092e248455e83bc81b700bc36840d98d862edc20e409d892e1b42044c035004a1b6c01781c9003217e40448999013a10ec2248447129e16041be816505aa03643bf833b13322ef41fe875b01fe063c14240d9859629ec0c2409d811200bc01a85330049022601a86db0b4200bc32b82ff0da100d606f802f806a00bc4cc80f90c7a1b7c00c802f0892027404481650d9502760178449006a023c61a86e0810322744884035803200bc2248089004a1b6c01a808108121b32040c081003200bc224808902c6009436d87f711a2085c3b540358102006431a803481030064017844901121b6c012808101b61b2a044c095058630a44ff829a810304ec36d802f0032020404485a1106a0272063c0951699027604e86db003200bc04080890b42112406388eb0d92314a063c88f0eb5027636d8019005e020404485a1106a00bc0408449013a1b2a044c3db0329020601286db01b60cf446840678e16001a01ac0e10fdd00be36d80d9018e0414083802f088e00d4033841d0fd216a420f846b0926344c2ca835512421d1c00c8a910f2a10bc36e4067800a00644c68067011210bc04083f1066a121c249866b0c2a14140094089800a1e04485879480cf022422382430dbe10bc040866b07c6001a01ac0d90d9500be06c8019005e2634365402f818e00bc01a846b090e124c49083bd0c961bba01ac02f01b21bac00281050dfe1bb40a58857006a242c3774035803210840fc842f004a072447181e7006a0ddc11783c903fa259c42a80671139052e00c842f031221bc002890b0dde0f8c2e48ad0805f031c017846b0203196405f8101018100be0178025017e01c4210835500e21b6c2ac80050c520a640b98aec813b006420e809d18a606240ff814a805f009436d8005020a03640e480190ed60b243ac842f1192242c017414f856603bc24c410581b20414083c15b0d95041606386db0b42195c32a8105020e030c361414b8032106c0a581f90461038624a864103c1031e00c80d9032a03840a780c682b705744f5414f800a0064070880f0f06242c493879681c30ad445a40c78d86001400c80d9032a0384063877c81c3009432187b9017e01c40ed829881b3009436d80d902ca05ac070814f0dbd038636d802501b205ac0bc89fb02ca03844cc80190dca00940d4815b0f1106a618b81aa81c31b6c01280d9039205ac4cc817913f600640b286e502ba03820b5c179060a0a4403986c282cb009436d8559000a05e431481c9080a17e454085a101b62a7c2cb83c318aa120c3118459051a19942ed81a882b71b6c0bc81d6829b19dc3db40d982761b6c01281790d86288c0ae80bf00e206dc069c1d70f71032e04180a502d5009601286c6818f125441d4025804a036406380cb003207ca065c0cb0db6071c00280cb0126203c3d440cb82c60b1c18d802d0032001436d8b0b15e2032a063c0c701b2111c01286db01a616840a681650cae056c51a8bbd0eb5056e17f815a82cb001436d85a10aa218a422380190caa11ac20685df110e06141218c52829b009436d80d30b42031c0d840d381be031e00c81b501a605343ff80c70d950536575814c81a7053400c80d28277203c37040d9804a006409d816501b21b2c36d80df038f16840d8c9e50da10596012813b0db603e4224878502ca16840b180190cae0c14179882d05aa1d6c44e888716162c8a0b2c0190362065209dc025080a006400286db02ca0cdc04986c30b42018432b865505fe0ba4235813b0eb60b543af88871496071c3ac80ff050a086c0c741c78db6001404985a10c52195c17f8655062630cc353845909060d5c3fd850c82cb05940da86d0836f006431f849502422a2c11e41b5803206c441781948363287c57541958eda12543208b630cbd05960b28019105e1b420b2c6cb02ca1b420c7c1fd120a0ca409582e082cb006406380d3959e2baa063c02501a61b6a012c0250d8d02062238243029e10bc6268c5312ce05940c481fb045208ac2e48046804b1b7c00c80050db609a40408629031e11240128577005a0ecc1b083690fe222bc003808313121fa41de4025818e063c224819503620b1401241b1800a1b2c5ed86cc81f3055c17a40c7831e112400c86df04d20afc0638577005a03e460c81e50765031e0c782bf0032112436f826903622cb40db845b055e031c63a41b180121b6c64186d2832b)))) (q (q (q (ReplayFast.packedGroup 6 0x1f7a033c707000100d600082190d762402012c4050036008c3654019804a000436f8019060e195c2ca89b918121b2a012c0010dbe1ce439f86cd0382000436f87390e7e1014485801b004632cc3ad40238002026c563401b89da1c9200cc0010b8623544108724800b140c000c019004a001400089d10125006600d86d50da200d4011801900ce01ec0128c9f000901ee00286290002006c36d8425182e1f341bf88d1070605b200cc023006a019c14e80bb0db6000400c838911a22532033c0c70d95003e00882bd087e247c05580e7163e003a01acaeb0046009400280350eba1dcc60f879f09be2d4c04a843f083e0f440008025003212b423189c9126900d6011801907b61b2a011c6c3000230c4012400180460014000865100f500060118089000200d44f280a68003008c04480010db600d405380610d8601f429f806680fb1b6c012801b00c2077436182e3055a01f436340678db6009400d806103ba0b8c00283c5061a2d9c3634035814e000400d86d5006a1b0c65b86ca8003006c01186d50032001400086510946024c5b440018db60894011808900361b5400c86d1000219544f2846b006a1b0c06e86ca806b2d3c0124001804a008c01a86d1000a022436d884f00361b5400c80e10d86077404780d70eb21dc453d88e30002019a06bc0d70009038601180890db616ac2cd85a1000a18a401286d100361b5400c80bb00c20e343ac831306ba187a01ac0350046038436180f103620222078c0050046022401286db00361b5400c86c7050e1d743ac8313183e1d8c21f87ab0b7219544d38355053d03860128b4f014f008c36840358046022436d85a1006a1b7a044c00501261ea201ac59515d600d436386db0aae0064134856d1a56186201ac595006a1b1a035c97f0e4900d6002862900361b5401280190f32176c37e86650966022404d88c28047006c36a86db014e008c00c84a305ba050c03580e1000a1b6c011803515e2001431480251546008c00c8005004a128c0a1806b006a1b5c40c80e392d61b4a06cc96d0f1102ce04d83fc814f008c32186cf16a2001201ac651004a006405986df0946050a011c01b0daa1b6c01180350ab209ec16e86ca81131d8c5f8875e806b008c363801902ed008e05386e10032008c57586c707ae1b2a011c6cd006a03645db86cf066e00d405d8aeb0112072400c80230942123c54840238dca008c0a4815901c6014c44e86df0b9216dc0fe87b505c1008e090811b0046010407982c90fce001a044c0050c521b6c01285a1129e11bc2bc890b0111038e0a48159103a227402981fd021608ba01ac0350d86006400f40a780361b5201ac01b003200d4198898e8073123c210403580361b6c2ac86d50d8609ec47b86ca804704d41a4401b880a05ec00286290db60094202801b006a02cc2ac86e100461b7a01ac0350036006437080bf00ea038a01ac3d90d8600d400c82790d9500d60028035080a00e40538aeb053a2532053c6db014e009201ac005080a00e436880f1006a006407f86eb16b62d3415a86fb03362c6a07fc0f1006a1b2c0468b4c81e300d414e8005080a00e44a686db0aa209ea01ac6cd006a03664858004806b00d4002840500720364321878681b32bac36186cb0586023414a40358dc2006e01284750db6001400d85590caa16ac2cd865915ba101401c81cf04ae142c34883790d61006e20280250db62b7400d402f8546103a012c0250daa001401280390da200bc07886df000a03640ae8629003210bc1a78081061a0fdc33386690bb612cc554402f81e21b6c017803501b2057400c80ff02f223044fd879481ff006406c815d01e203fc0028107003e2d42083c75b0ece1e5207fc0f1000a00bc06c815d003218a401281450dbe19ac21781ab061a199c2ed861507ee29b45d840f1806a001436d802f189e03640ae8025007216844a7865508d611c4078808917fa1b6c01780350b421954078846b05aa03640ae801901fe1b2c04681210076167207fc005004a00e406c802f0db600d462785a1129e195423880f116a2022600c808914b503c62ac8bf708162d72044c019000a1b6c346867909fe17740fa8588806b036401a8b3b0d86006400f8aea806b03640ae802f003200d407886430eda0224161808d022e03cc33640f1800a03640ae801901e2127400f80ff020b0ebc3ac40ff858603fa078c6db0ab21db416186b911010246044881d01e2047201ac0d902ba0cf401a4089808a32ca01ac02f01b200940838986805f00d401780d902ba022404886c6813b01141de409180321eec36540898aaa036400c808901c61cea044ca1f000a03640ae8019005e18a4012803901220274416808904fa2892048c02f0d86024400c80d90dc212745758104820f1274370410582ba1db432f822316c50246002802f0122242c59d875881231b6c2a8800501b218a4012803900321e5c3ad8771135e01dc616800d0b2a17442de830b061a18841de86990d4e0d6c22b8678805f001401780d90032001431486db02ba024436f842f02660d3c18686670cd2176c2598aa907be0fc4396855715c1024608286db0b42006406c815d000a009401c865508d6041c4388287011a02443ab872d0236289c2268a2a820f041436d85510b42195408382b502a5041e002802500720a0c08286db129e) (ReplayFast.packedGroup 6 0xade04d89990471031e063884f15ea1e52143c8e310c6022206bc0d7014b0a9c133826f068606744f3858d0bad00de124835b006e0a1c04a80dd05722e1c052837d12720ef201bc2710492056c0de8a9902e200dc14f85e90c9a082a143c271050e0b5c1248629051a0adc18386590cae11ac2ca8b65048204d421d8173046a0df429885db03ae199c3cd83110f110ade124835b04e2101404d8999043608e41be852b127233ac22b83bc851b0a3415b872b109e215c394849704710b5e36180c181821d04146c2d70d8d0a1e124828706b603fc1a1828d077a11a4003846118d6220a076c0ed0dc10a1e09d816502d503b600c80ed0d9502961428469000e029444140ed81da0a1a16ec5370a6206fc2c885f4850f0ad416f82dd0f420a1c0bd86c71a320ad416f82dd060e195c2d387bf0f6d0006528800086bb1e94000435b8e7e00021acc9470001033e0678000815b02b400041bb837600021abc52d00010d4e50380008697136400040e981d20002191c32300010d0e49b8000867f208c000433d94fa000219dca4900010cc6255800086533304000432792d2000218dc7c300010c564e980008627273c00041b9837200020cfc19f00010c2e2fd80008327064c000419d833a0002184c51b00010bfe3a4800085eb1f8400042f18e260002175c71d0001062e0c5800085d31a7400042e58e1a000216fc84900010b5e25e800085ab1c2400042af88220002066c0cd00010ab61728000825b04b400042a792020002002c00506bd06960d28000854b0b7c000403f807e00020f6c1ed0001086610c800085470fcc00042a1800a21ea14fc69f00010a7626e80008537186c0004147828e0002101c20300010a5e38c8000851b24b4000417f800a05fa143c52300010a1645e8000850315a4000427b8fba000213ccab7000109c6410800084df159c0004267928a000212cc9ab0001095e61f800084ab22ec00042538e6a0002124c5650001090e3a28000848326e4000423d964e000211cc8c7000106660cc8000846b149400042298d760002112c0050a01087e3ec8000843b2014000420f85420002104c7550001080636c800083f71d2c00041f984aa00020fbc53d000107d643a800083e71f7c00041e7914600020f2c9f900010786653800083bb216400040c9819200020edc845000107663fe8000838f250c00041b7997200020dacc49000106c644280008353099c0004181830200020d0c2010001066e43f8000832f22940004195985e00020c7cc2b000106363f6800083132fb40004187929200020c2c9950001060e258800082fb00142d84127824e00020bdc9bf000105e64a0800082ef1f8c000416d8b7600020b5c51d000105a60c3800082cb0684000415b831a00020a9c5710001053e1b5800082971704000414386e200020a0c5cf000104f61b6800082770dcc00041358a2e0002099c519000104be28f800082571484000410b8b860002083c5730001040e0cb800082030d8c00040ff86ce0002078c575000103b600082b510920b743d0849081d704bc26840e7916217d429c40838002159439f88bb0b860df459389390106029403784690779038625081c0816f086c0ae811b024204ac020803b14da2bf40a7800680fb000408c82bb0979006637080190d9602dc361807d0042127c56b40dd900e000203ec0b701ba1b3403e86d081bb000436580190d86025444940b78d9600643618093955e0002021c1630892023c4cc811b10961a6c4748c5d09e5006600c86e0806f00042b28a46804b25b43dc4019803202ec3658025006e010c183809303920b2c05b824d10b502de00087a10a461e6c0ed8bb7052d024e18380dd0d8e000429180bb0ad2065c049851d06fa0db40358419016d03760008b4f08f61cac0cb8a090fb9010e00080bb01ba010a06bcb4f01ae1e9a06ec001033a15a444b87550729035e5a7813d08f626d43cd40378176026c01b81c905960a52063c7870c1a1e9a049c0010ad2065c3ee851d0a620db42f385ed0bad00de363809b00d5009600c86cb017600dc04981c90596009453d40c182821b42049c001012603040cb87dd013616542e240c180d6024e395872700fb0bf43a9406b91ea000201bc001017600dc0e480438596212201bc001033a02ec05e804311c620340358887000d006600c86cb004a01f401b80eb017900de00089990136057408d81210a461b3401b80210442016458984c111d21a4c3228942806f266404d815d023603b404485cb0002266404d815d0236024c01b87948127000404d8523011226640ae811b0ac61e241528a8c80fb026c049807c817b000404d88928127157c044895f046e136c060407d8d9a01f401086de80fb000404d807d0112242c04987950c9619341a588c68127158c000856512ee1e22044c893000101f6000836712021654439402582060402010c0010aca1cfc0e040198032009403e80890d96029c05d805704421c9c39482f30cb2195c235848108e6166405b8021183a1cc2044c089000211ec39282490ebe0d9c46b88d280fb01f43658093014f169c2e24093905e1c9c000899101261cc418a872911c6001c41185950caa02f432b4093800210ec485894719661ca203ec47b00fa02262528919000101f600087250ad2293432a403781e600da03dc0010876)) (q (ReplayFast.packedGroup 6 0x96400181ba830f043404882da809b01341de414387e210bc0858618808702040218910824f119c3ae405580aa1c5208fca110d85044636880f785c61c52073c229009b122c026401984de09644fa801902b617b44e1816a8147062c0ed4025807e000401286d50da2039c051878305fa1f2a051c0250da2028c317883f0051039e07380250da2263c1388c6081cf263c01282810206200c00086d501f607ba012c03f131e009403d81110dc211dc3b2402581ee263c05186cd01ce01ec08f81270212009439d412780021b7c1248aab07d208840e681450d8d047e03d8111810e1b8201bc19d0b2a0b9401b8007028603f207dc1330b2a2882073c62f01ce1b7c03d80fb021204440ad825916f90446137813302d60a641aa83d300e2175c444858b0fa5042623a823681f70a6c2ca8a210dc103de0bd898e81cf179c10781c081b3169c11d40a3807e028a068c9310da1032e0c78006818b0bf436840b980021b5413886710da101b6000806c815b0c1c0c78422814718a400080a3104e0ac2051c6e1014616540008c628147028c37040a5820609ea051c98f000201ec51080870f42169c36f82490482079409a810302ca1adc12c80a306ea02141db83b907a2047c079864e810f06740ca808380e2022203dc0010da90196000830b04ca0084184406388d60434501878a809b03dc11181590292227407d4037800204bc1dd83b701460dd411982310006096c1064035824e00860518232803309bc1bd810904f1000601f8000801f1cec4b887968003000400780a500421b7c01a80b8800302940078037034e1b8400780010032008407440018dc202940078019003a01340008037071200d403d806305de0c1439481551129018e01b838900c61b3c13f8bd280c700740268001006a01ec01b80d1112a02b2026c037057a112c1538267044e0d240f080c510cd003e052800f0dc20064141804d01d200dc22480350492033c043837d0a6e14c403181bf0c1219ac17b404d803203a401a8283009a020c032808784920d6c01a8037015610d40ec8465053e0ef40d181bd06a5020e01a8283006e10fc032c3b106fa1654031404d806e03fc22582a7134e2aca01ac037052e0c8a007c037014a003c02680650dbe00d40434065806e1124124808302160cc4055842b031610d43fa87b309ca1862026c00f006e029402686df00ca021e19180b880cb006401b844b04ce1b440b982e318020782026c0370106042c12a8064808701341fb827703e1003e37080a50032010c181800f109a021a007c71706060a0c3148037001e0044153837d11de018c3e88657096e167c2d78bd912f5018e12087430479010e0658595014a00dc007808300320364031804281b3007c1828b388197029401b800f01060a9c1be82f50712006415e80610196061c0734061982a007a01bc03f006d00062f3810b05e2000201bc6c300320184368820b00fa00dc00c86e101a704443638175147225640eb846b0c4a1b4c0db8a1c806f006403086d1006e082c03e86470c8a08a40e38019054e04bc0b980d901a61cea06cc1c7025e05cc4fd8028816f0bbc0d240ad8e7619143238221038e1abc394403982ea073a01bc03f0d8600e400c820b006e1b8403086d10e2e021e47786df054e01f41418249015a0d7409a8a990e861ada01bc6e10032018401c820b0da200dc2ca86550cae11ac1828bb7016d00de511803705ea01f44cc80b700e2021c4f78007067e062c3c487290f2604ba01bc2a704ce0c4c0a0816d006d00e6361801900c21b4400c80390416101403e80d9000a1cec3dc80c712e21fbc3cb824906b632ca002c3b106061b1c369859f0b5e2f6400281de81b3036437040eb851a02bc64380eb00dd0366105807d003200e40c8810b0dbe036400c40998276026421040d98b2a2b7c114864d01b1064600c8c150072082c17a828708a60df415b8191010e107c20e823508d619645018a610f2a1c6c3c441918322039e00381b9037a039a15bc24906b624e411e83bd010e290a143c20b00320bd460a807d00720194143817313f6064404380af00de03cc3c4879512da1ca2146c007091e021c20b8420850f01f403d812f06aa1b7c65286d280cb09241ad833100ca04d40c585e30d6e105c0e34187830e05cc4fd40398d8600e4153859507621b8201cc26704de0a9c1058255028205b40c58039077a19343cb885305ba1184525838e841700fc05242078bce0bc40e04205820e1b7a0c8c18b000d036606c872881db293c36b40438892023c4cc8257008503a618180d7947e195a03dc07b0dbd031e0ba8b30814b2bac00c407b9a321572031c3050cad00e61538267028205b40c58037833e03fc1de80070432305404380388033006436580ed0dc232dc01b807b0d86191c0ad81bd00c600840528645037a056c0b88647077a071c249819101d217bc110820a80c722c4031407b806e1b0c42b802100f6029432380c70c8a198a063c421018319140e340a5814a030203dc19d0c8e1914031c1c7077a05040974037996e00dc052828702b606f40b8806305ae035c1838659018e11ac103820500f617d407440d7856e031a031c1bd02b61b0c05e819b037222c406b85f5077a03a42438465087610ac0318052850f1b0c01b80a5050e0b5c14681c9018e0adc31680a70f4d) (ReplayFast.packedGroup 6 0x8c141801b053205cc18c8000804b0094370806d0d96034c07f82430c9a02dc367406d80da034c365406d80da01e403880bf09c501e607f8315084211ac250848f01fa000407f80b70caa1654548878d096e0324597879480db000407f80b3062a10843b1848f045203243b58c8901c101263ac87910eb5009637080250d960c0c15680ff076219642ca846b0332016c210402581e20c2c0cb4003810a0a52000c03f000600940008285057232b4065400180060094036800100921b540f786c308fe01d41238659060e06740c240498dc20ad416f830700020122036c003004a2cd4012800300021f3c368802d856a025a012c06d0006009403c82070dbe1b440168c5680db01e4000806d022201ee3b6895d0eb901b6001802500f20004088806c805b0c8c016814680db000436a876d0eba01b43388055018a055c124864b0346022c03d80a3000e01fc462407b88da0a8c1f8876309e60ffc259868e80f3028401280030022000403d80a50f8e1cec03c86bf071223743cb40a5837e01ee00087610eda11fc3b280010ec20e2403d40a1804a000c36586e101420c0c10b80d68143000436a8155066e0b6c135859c804b009400086d5024e1b0c0008a5c812306c41de40258dc20244012407d860a302c052407b876a1d6a012c003004a0004050807d0d9601ec10386450346045c08081ba822f000c00e80010356088412d826b036e0584228867517860acc2978438816b2f9436a407b8d9601ec032c47500c902860018025066e046403d80a10c8e1914365810d016a04061818337021a0574000811f04fe08842d940b582ba08840b089f71625028623a86cb00cb280c014406380ca018c0a24025804a1b84048c1bf0d95009600087cf0da20094000800302ba02d404886cb0142039e09887c681430004050814102021eea050c6290002277432c846b028a045c397409180022fac00b81310d95005e18b815d0ec21eb4397801702ea2dac49540178c9a0574073864b077a068c022809102420474119801701e6028205ac02502ba00040018119016a04ac36586e102831f3c08681450dce04d65778728825700043e3876113ba1c0c39740b5816a1b840ae80010f9e1b2c0c3810191de0c0c31483b10cb20f1c2cf84710d6231ec4bd40b580021f1c3b0806503ee06ea032c64d01ce192c1de81a302020f9c1d1402580da02d40328024822f0aec157406580da01ec032876d01732cec38040658f9602e4365402580f61b8423a80010f9e00943e580650d96043417787290dde06bc0a240b58c520004001826f016a1b54370847514420094168859501b62ad41378763066627d43bf85db000e31f433240db829e067c09540b580da09bc03d80b505a21f4c1bd81f705b902d631487cb14420b442ca80b501730c0c01e40b584de1d8c19989f50efe176c33284b3190e001c0a78134814b164c3e3402588ea1f2c22e83030eb50066260848b09e9000e01f86e10006006400086d50442036a00cc003044200044c78003040e1b7c00c8093004a169c36a80bb135a072c3c34025811a022200cc0a50002263c0128003040e1b7c00c86d5059602d423f886b05bd02d6012898f0006029400c82cb012f063c19640198002081c36f86d5003211fc43580010daa11fc01bc19d04420ed437780750caa061432c4019840e1b7c00c803700b318340144037840e088432280370fce0164245849b0832090a02cc15d02c22c4c02c811d08d22ca41214037806608840ae82070dbe00dc0198007012e01041b74033810a022200cc0010daa081c0198019075900ce14d814104de067401940a5931e000c0528281020605ac1e982070e3e0294140810302d60f4c019c2090729000e3708001131e000c019804d860e012642386d4806701ec23f819d0caa1964041818480071b3405a898f004a0004001804d0066056c0b280b902ae031448580490f0d03be11b86de8093001c024864d09362a42062c2fd0e2902e6165832c806700944c780b5000600cc0468298809b263c05a8025000602e2019c2cb0532063c50a4003800614ec12486df0d8e01341278b4912a200ca026c1c7033a00ce14c80710065012604288c48007013400186df0b4e01242af824f0caa11ac5a4815d000204cc0b583d30bae192c06281448093013436f85a702ba01240ee808512161954394846b11890126026813302d60f4c2eb890b0c961ca2001c04d02ba000436381cf0006056c0b28007010a012407980ef028a0cd449280530cd622ca024c15d0002046c08b849b0cd601241fa81f8800701ec0e68002839f0b0c131400382d60d54000895103ea0a64001807111121bda0e6c1330cd60d2c0ae8629000202ec0a2883d03ea0b541a28a8d0d42012408e404d82ba00040ce8209026605ac2ca83d3038e073432a846b009a05120e6c19d1226113a0e3c19d018b0b0c44040b58dc2263c05a8001014a16540e986d4816b263c000817b018a1dcc49980b5054a1c52062c0010daa0294081828102d60f4c0628271041219c41de890b0c9a1e1a062c0a50b2a031432b41bf920e01ea01ac10b0069000e1378002837b30ec48740658caa165403241bb91de1f120dbc15d09ea05860ae84c902c220741b281aa834b1b34181827d0555028e00080a28347122c4c0419186061ddc533872e8007))) (q (q (ReplayFast.packedGroup 6 0xf7c5ca4025800a00d40128b6f0e022fbc0a8403d982a1cea012c76d0ed61bac3ac8c73022a042c0124035800a2bac01a403b864a0b24102801f80ce007a01ac6cd0eda1d843b586eb022a1c941028066804b0f7c19e8724800b00fc0028035004a042437040258dc2000400280350d96009419b847500c23054501815504be061c043879d0ee100d600280a50002001401286cb131e01843f781b515f61f4c3e68797006a0bb4605403580021f3421782bd002205541a48a6d063e0c8401d87c112a6079c0d084e6804b00040028003006a177c2a286cb004a1b4c10a80d907c22ed43808213035900960008005006a1514365896b004900d600286cb006a2f9437040358d960014202801f0172101423a803d140605040d786ee804b101400187b90c0200f4263401f80061b7c1398034800b00fc36a801f0d96263c00286e10002177c37e86d7000218c42ef86650966000c60a8ae7061a0dfc21c80b1103a0d3c09c844103721b4c4da846b00f1007e4c78025003e0004001837f182e014c57d805d182a1f4a02ec00100060dfc60b8afb07221f444b8805d0f1901be00186d2803f0004001837f182e014c00f8c1515f61f4a029c00115f61d8a012c6cb00a6001600080250006210400280390e75014e36f86cb00a630541c94053931e1b2c029806f091e128423586e114062a44367406f8006114c2178427033606841de8a4300e202fc271870080a70004001810b06fe014c03c8129082a0bd40374053821610bc19f805280f3000c04c805b00f1014e0c581a1037208cc3278441007611a42328a6d00a62f0c09b407980020dfc04c806f81d6001a012c02b004a1b52015c001000615140714025931e00ac4b78001131e000c008802b05761b7c10282730c2601e457d8253004a1b5c367890d04fe0aa4144807102e60cec037846b140630da037c099103e04f400380af077a03d4037407980020c2c100817702160cec09d80310bee1fca015c001040a0aec36f827304a618c4001837f15f61d8c0158179000d00d618586df040a00d2033c00104e6000c0858201061608cc09d822b007620a401881ea80b30efc1674003807e000a026c00100ee15142578211143100de026800080671bdc429878c80071b8401b80590586000c01980a70f1d00ce00080dd00650136392879d0eb100ce02683810dbe00cc22680030c7a0fc40a98a711116117c54d404d8066113436f863d07e201e201bc06700b2013436a80a9000611fc4358036809b0164033804c80eb259c1a386e8809b00cc001804d0dbe00042ef8337165e029c0ce8b5b014211fc5d086550b3201d427b82de80eb01d416983ee814300042ef87770e6605ec397404d8066000c02680a080f32bfc3358078816f09142fb40ad88fe241c490813e8153191c32283bd03061b7a02cc0a900b2000a054c067000611fc36a407d959e1e2a03cc92505fd019e0198079043203fc001806708d6124c1de876505d1019e019806680f300cc001806708d6016656186ca809703fc025403380661b82025c153064d00ce019800308f6012c32c82c30159012e01180028093088402440338d8630c40014023982a1b2a00cc07d0d95000e01180930dc2000c011844d02ba0cdc025805900660064365810d17c20f9c07e4033806601e407480010ed602161278a8880f3113431e83f102a6222c3358a6e80b3021402c8078810b1134047899904ad016601981c902ba033c0428761059a0642025c0010006008c019854d02ba0cdc00d86d50d961be416d4033809600cc36f8059009600cc0ae80010dbe177c2d3854501d22b9c46584e08097000401986df089a057419b819300361c9439782db030e043412d826b103a1ca40db82ef16e6195c3938595057a29b402580a902de070c0728231165e043c5504033866e033c31e83f109162a0c67a40238006008c370802d000203242a68033016e1b7c2d3824f0c1a180c2ef8028816f00040ae83f102a61b3439985db0c1e185c33589251626130c0c0403381920e1405086df006606740ae80d704421b5405b846b0936122c1de87030caa05b406240d78002032e3ce86cc819305ec36340c5830a0d5c0038071065102de0ae8161036e2c4c1d3839f02d5008e01186e080db00740d5825b103a13240b386748047000c03680230d9623bc1818175016e1bfc0d681bb088e26646008256816f05d418180b7035a1b0a05bc0cf03ee0212011c0230d95018e19b810d030e0512011c02302ba0cdc031406d80061b2c575806d06061b1c5ff80d680db2bac0ae833700da008c059c6e70e5e061c09a40a182a6050a011c0ff088e266420d40038006024c001802301420296370847514721b2a050c003014a028437040a5803e000a051c34907322072050c0a115d60122050c00102aa008c0c984750142021c19b81870d9a1dac3ce8220814323043654087866e1c940c38a44810b1d844b8878a80bb0af402e81550f9a0c5c32684cd06920cac492407983761d82011c6d50037112c04781e08007006c01186e108ea021c077800102a603ec0b981dd00060c6425240238046006c3708475156a1b2a036c0f104ca0c2c15d81e9193a06cc53684411561008e011801b0dc2193408486df0c96060c1de40258576323422089168047006c370803d0d95006e36a80250136) (ReplayFast.packedGroup 6 0x245a015c03f0ed9007e000800f0a8a000c002800d003e0dfc05686d511b200a600986d6803f1b2c4c7800f0bf2003400288ef002301b4000400f8d96003c51186c2801f1b2c006800f000a00f436f801d002225c40144011885e06aa007c003000a003401e8aeb00021d7c3b58759151e21b412581c107d6052c30a400d802e0004008800d000a007c0428001003e003c573830d0002058c2a6889515d5003e00f81c900061d7c01b870f0eb6003c179800113160112007c001039200dc573830d001d007e000854d003e00e4365401f8d961b7c000862b085e2bac00f8acc804f0004217862b1222020418683f713c2199a008c011002d00963b680c70f71005e01f86e080230004006854d0022004e5d2800080230004001800d0392001400885f9165e15fc3658aeb009223bc25985f90ca205740098025002e1e345308a0315be2ee422c85a515d1005e326864b077a02440cd805b1515004e0ae86510392000c031801713ba1c0a008c001001a15343658039131e1b2c006800500de1b7c00080030c560dfc2178013003e06ac1828907182200cc32b80110cb20a841d08665096610c2008c30500e62b0c061846b0272004200fc10b061a0c84536866707ee03e2009c42f02160c5c464891110aa06e40d586a100ea07f41828173033e004c11782e10522001c40d83d50d2630ea008c0010a9a264c381400d80020014001801f005600342ef8027001a1b2c00080110bbe000c147854700021dd45b98788801b000431586df024a1b2c006873b04e600441638c070f06260c512400d8dbe1b2c00686c7040a09cc1638c07061a000431583b10b2a29e4308400d82c6003400085df000600d4013c5470e59003601f86df004e003439d800100061b7c006884102c6109431588c10e5e1124021872905de280c2018224801b0004217810b040a08740068011058e0c2c091831b07ee07a4023822c8057007c01e802b007e0004001898b0f7100ae01e802b003e23bc01d403d8dbe1b1c0028bff131d00ae36380010006007c015803f0bbe00f42a387b8807b000400f802b0006001401d85df165e12e401e83051772258c352868702fe01340008003159e262c37988530f11013600086ed0eea01cc2938623051500f600085df0c56199c186826502ba0c3c1a4403b8002177c00185470ebd00ae00080050006007c21286df004e00ac01e830500761cb432c86570b0611cc240817c807710bc085800500060814100821d06162ffc30883f7007606f4491403b800204ec19d8031134217da013c0010dbe000c3af803b0e49007e002801f004e1b1c163816300022b9c186834c80930c14022c001165e30445dc896315d100d60008b331059009e36b8001003e177c3658005004e00d418086c300e60a2c311863a806b00fc01a80010a8a177c47787010f8e01dc02c804d114e116425d84850d521ad201ac03f0876266420e807111de0aa40f98796804f000400f86cb000a000c1bf803f004e011439d8305120e00d436a4045804e001401f86cb008a1b8461d83051022196423f86f50eee214c03e4045804e00fc00f86cb0dc20004002800306fe0c1401ac0010876177c4538659096611ac219821b187a01a404f40278002001401f801f0bbe17e4365833702ba009c39d88a7096602cc012c15d000610ec4cc802506b213cc13583fa804f00040ae8ae7061a2ac4575402580020dfc21d899906b2109c0d083bd097e0f2a00fc6cb000a1b7c0928027003e012400086df024a000c1bf8443004a0c042c2873b006a211c3974035982e011439340258886058c36f812500060cdc01a873b004a1cbc08681a509f60af405583f7116d00d61028273006a18d200fc027000a1b7c09286cb003e01263e98731040a09cc01a401f804e1b7c365801f0d8e0014102827317fe0c04002812500921c043c18073102101260028034808b09f45e9401f804e001436f86cb0d8e0574102801f04e6081409280e7006b0c0c32c865717c60f1c2ca86110bb6229c22c8ae8804f001436580350002058c05d86df085e0494001837f066e009c39d82db07562baa013c001085e042c1028011058e18441a88591004d00d600086cb0dbe000c01a87af00761cc201ec0010dbe049400187b90e7600ee2a5803a806b000401580050dbe0494001837f006a152c01d873b060a241c32c865718221cbc150843b02be10c201dc2010faa087201ac12500061ee4379872d00e6087448783f713fa1dd2015c6df000a003436340259332293a00fc43b133213d421384bf003305a414f400d843a0fdc102825f001a29b400f400580560012007c155057a028a002c03f000a003c00c86df003a0af40284019800a2bac024400f800a00644c7800f006a00943808973091a00f2012c301142d003e002898f003a0064365803b0fde0884012800e80771b7c002801d004a034c05a402580060aec102827306a2184c220401980060014012840508aa006401d8035120e0e4a01dc01d00a600ec03287ee8077000400e800306fe042c217834f02b2052422085eb0c2a19d432383f9099e06e421b8045015e079c0034019804a101401d8019136e1c0201dc00500761b7a012c025000a00d45b786c2806b1db45f7813e804b001401286df003a00d2029c76b006b042c217834f027211042f586150cea)) (q (ReplayFast.packedGroup 6 0x7c011800b0299009636f810b002600240ce8029053201c40128355025d003e013800f0025009e36f8009004e09b400a40278012001c36f810b0032000c009801b803a248200cc19d01120a4c01a801907c607fc0168170800f002401980270df600ec0034013801200f404440118f22006a004c0050026002462b400b8022002a01fc1e3001500f6046800a807714d400540398802002a01bc12d001500d6572800a8003002c0f6800080670a74005400d801a1c52018c8030015003e579800e805f00340ed402d838a0002015c195001d00a623b800e804f0b1400540258826003a011c37f000100862a28000803b11fc007400380061e1a00dc0030ee5006615c800a802f1534000401580061ea2004c00f000218ac51e800b0d9600245754013807e00144c78023001a263c002893100261b7c00a801f00410056001800d001603dc02a807b01e6192c0ab807f0346046a009c03f000a263c011800d131e001449886df002603dc00e4013801a1b7c4c78019000a24c40098007002e005400d4023804608fc36540238002003c005862b11fd007600e801f8016042c12e82fe8027000400986df0216008c06f87250a9a088400f4023800600340c580f700aa01ec0ff864d0c960274118402180360076370800b001e000417181130c56007200dc00f00020dfc00d862b14e5007e00780010c5624bc00ec6810449006e005844315750056001800d0016067c07b805500f6005200cc00b040a09a415f80cd0246001a00bc10b02a6036a00ac1570082022c10181a28027000c00680d0801f1b54006c005001a0004007824d0d09003600580130019003e005800f001b00043158005002a01c4006854d0d960b8c1cb400d8002001436582e3002a01c40068017024a006436f4017801600040028017002a023c19c86cb00e200662a2828b0c562f7200bc6cb0d8e1b840058205002a023c002833900e2195c148859502e604ca00ac03f001a001400a8999067229fc370401580161c84006c03f001a1b82009c095011100360068013000a2744000854d05b202f2009c00b001a003e04a806b0d8d0036005800d0046023a006c00d001e072462b8004801f003436580010a8a004c000800b001e0dfc1c88aea801f002c18a82970e6100360058003001a023c23d865113a21d7461c8658801b00340078003000215343688d0b0d95003e00289d1000200342a680130dbe0014007800b05c6196423580ec801f0004005804b06fe1d8c60b843f001e1a6c082400d800a003400a82fd142d0056363800b00021b7c00d8205002a1b4c2a58028802b0004005801b06fe10fc0ec88df14860064003400d800a27440068001001e1b5c64286df00961b4a007c00b087e290c060841e801b002c36f800f001a0bf43d0865908d6293c17d400d8dbe0034363400f80060004005875d0e5600341818659142e11ac5278afb0f3d002e00287cf0d860014571803f0dc20004002800b007e005c00e8999001e0e741c2809b043610145f1801f002a093443686d2802b0004420862b002a196200fc005001600fc00b801d1332003c1ce838517c6026c10d840511f61b4c25480010a9618ac3bc83c10cb100763618b4f0009005e05e800a802b1cb41e08730801f026c11c400d800217e4102810b043a0804185826903f604f419d861107f2013c2fb400b868200163688003801e002c36f803f0006005c39d4003802a000c006801d03aa0012007c00f000a12440064003803e1b7c000800500de152c00682b505be000c3df86c6803f001400682b505be029c016401780021514002800d056a2c4416f400f802a005c007400b82f60012001c005001a0ad40018103067606a41398107043e23ec015800b0c2e017c0184017800a00345a68071132e1b0a007c005005a003600a80170d9a00040068003004217e42a2800f03921ccc3c8857f004e00044b0886d02e617fc1c5835502d5003e00085f9000a000c1bf800f003e00bc306819d00ae15fc012873111b207d2017c00504421ca402b818912c9003e00284a5001e235c16f4021800218ac0068021005e20dc00681510002258443686cf0496001418e8a9d05f100be00182210f221e22013c003065d008636f80210d8d0096000854b0c5610b4677402184e60014160821f000a0b0400180d50f79007e002800302f61cb2006c0170002009c065800c802b024c002400d8d9a00040068027000615340178001004e1ccc2ed8791003e00140ce80210f2a0cd4085842f0c2a08cc1f58047002a04ba010c00505be009436f400d804e00340108000805f1efc369402b816e0002013c0c9000900960858005033a01d4013401f800a024c0158025003e00043ce8c310dd900ae01287a1000a009401586ed0106265a015c0010c6211ec00286550b2a2fbc61886ff0dde10bc04483e300e2215c01786f4804b01bc00f81c9004a158400085f9000a000c0ce857f0266165451080bd0da90096000801f001a0086037854f0f7d0036002819d000602f436f810b085e003200fc005094a003c23d876505be0012007c09700090036010812e800b0014006800f034e263a008c011003e13142218430803f1f4c09287d080233214000400f801a0014001801f0d86263c015800f0bf200cc008803f004a1cea008c03f0022214c4724033950a) (q (ReplayFast.packedGroup 2 0x1b1c36f80090206081419d800100d601c40c6802f0dc200dc175802b04c209d41de84c30071000e003800b18ae0034004803f0022000a006c009001a10f40038018801b002c0038c57000e004c0048015003a006c0018ab30031002e00486df04da009c36f810b000e004c004800f004a00643cb82e7001a) (ReplayFast.packedGroup 0 0xc000800504a200840e8800900621b1a000c0050006000400b82d88003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482595 : (runProg 6 (evenMask 217) (s2482595,get4 s2482595 0) p2482595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  intro h3 h28 h44 h58 h64 h94 h122 h124 h125 h128 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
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
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482595 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1056,(R u57 Z2070 57),(R (R Z2880 u64 64) u184 184)⟩,⟨Z469,(R u57 Z1248 57),Z2349,Z3470⟩,⟨Z664,Z1517,(R u57 Z2499 57),Z3958⟩,⟨(R (R Z889 u2 2) u17 17),(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2699 u124 124),Z4046⟩⟩,⟨⟨Z181,Z1108,(R (R Z2168 u105 105) u122 122),(R u57 Z2926 57)⟩,⟨Z490,(R (R (R Z1364 u11 11) u28 28) u155 155),Z2373,Z3661⟩,⟨(R Z704 u94 94),Z1585,(R Z2593 u122 122),Z3979⟩,⟨Z910,Z1856,Z2764,Z4072⟩⟩,⟨⟨Z290,(R u71 Z1171 71),Z2254,(R u125 (R u121 Z3137 121) 125)⟩,⟨(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),Z1431,Z2411,Z3868⟩,⟨Z777,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2650,Z4000⟩,⟨(R Z964 u67 67),(R u37 Z1907 37),Z2791,Z4134⟩⟩,⟨⟨(R u71 Z368 71),Z1215,(R u125 (R u101 Z2310 101) 125),Z3211⟩,⟨Z593,(R (R Z1494 u89 89) u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u3 Z3935 3)⟩,⟨Z802,Z1749,Z2666,Z4025⟩,⟨Z1009,Z2028,(R (R Z2829 u23 23) u39 39),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1072 u69 69),Z2126,Z2888⟩,⟨Z476,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2358,Z3495⟩,⟨Z679,Z1521,Z2554,Z3962⟩,⟨Z895,(R (R (R (R Z1843 u4 4) u35 35) u44 44) u164 164),(R (R Z2722 u61 61) u181 181),Z4053⟩⟩,⟨⟨Z185,(R Z1123 u94 94),(R (R (R Z2193 u11 11) u44 44) u171 171),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z525,(R Z1388 u89 89),Z2377,Z3668⟩,⟨(R u71 Z740 71),Z1590,(R (R (R Z2618 u19 19) u35 35) u179 179),Z3983⟩,⟨Z914,Z1865,Z2769,Z4077⟩⟩,⟨⟨(R Z296 u69 69),Z1177,Z2262,(R u125 (R u121 Z3144 121) 125)⟩,⟨Z575,(R Z1444 u124 124),Z2418,(R u3 Z3901 3)⟩,⟨Z787,(R Z1653 u94 94),Z2654,Z4008⟩,⟨Z970,(R u101 Z1932 101),Z2795,Z4139⟩⟩,⟨⟨(R u65 Z415 65),Z1221,(R u125 (R u101 Z2322 101) 125),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨Z597,Z1504,Z2468,Z3941⟩,⟨Z808,Z1753,Z2677,Z4029⟩,⟨Z1018,Z2049,Z2839,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1087,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z2907 u128 128)⟩,⟨Z480,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2365,Z3546⟩,⟨Z685,Z1557,(R (R Z2565 u58 58) u178 178),Z3968⟩,⟨Z902,Z1847,(R u125 (R u101 Z2740 101) 125),Z4059⟩⟩,⟨⟨(R Z189 u67 67),(R Z1127 u94 94),(R (R Z2217 u105 105) u123 123),(R u57 Z3010 57)⟩,⟨Z538,(R Z1392 u123 123),Z2381,Z3743⟩,⟨(R u71 Z748 71),Z1598,(R (R Z2641 u113 113) u123 123),Z3991⟩,⟨Z947,Z1869,Z2776,Z4107⟩⟩,⟨⟨(R u71 Z330 71),Z1197,(R Z2273 u124 124),Z3158⟩,⟨Z579,Z1448,(R Z2432 u103 103),(R u3 Z3909 3)⟩,⟨Z794,(R Z1657 u128 128),(R u60 Z2658 60),Z4012⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),(R u101 Z1936 101),Z2799,Z4143⟩⟩,⟨⟨Z440,Z1225,Z2335,(R u125 Z3253 125)⟩,⟨Z628,Z1509,(R Z2482 u128 128),Z3945⟩,⟨(R (R Z859 u89 89) u113 113),Z1757,Z2685,Z4034⟩,⟨Z1022,Z2054,(R Z2853 u103 103),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1097 u150 150),Z2161,(R Z2911 u128 128)⟩,⟨Z484,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2369,Z3602⟩,⟨Z700,Z1581,(R (R Z2589 u113 113) u122 122),Z3974⟩,⟨Z906,Z1852,Z2755,Z4064⟩⟩,⟨⟨Z284,(R u71 Z1163 71),(R (R Z2222 u105 105) u123 123),(R u57 Z3014 57)⟩,⟨(R Z545 u67 67),Z1423,Z2394,Z3816⟩,⟨Z758,Z1608,(R (R Z2646 u113 113) u123 123),Z3995⟩,⟨Z954,(R u101 Z1892 101),Z2784,Z4112⟩⟩,⟨⟨(R u71 Z364 71),Z1209,(R u37 Z2278 37),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z587,(R (R Z1471 u61 61) u157 157),Z2444,(R u3 Z3925 3)⟩,⟨Z798,Z1726,(R u60 Z2662 60),Z4017⟩,⟨Z1002,(R u101 Z1940 101),Z2805,Z4148⟩⟩,⟨⟨Z459,Z1229,Z2343,Z3324⟩,⟨(R Z649 u69 69),Z1513,(R Z2486 u128 128),Z3953⟩,⟨Z879,(R Z1763 u97 97),(R Z2694 u124 124),Z4042⟩,⟨(R (R (R Z1049 u5 5) u17 17) u23 23),(R Z2059 u103 103),Z2859,(R (R (R Z1049 u5 5) u17 17) u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1058,(R u57 Z2076 57),(R (R Z2881 u64 64) u184 184)⟩,⟨Z470,Z1288,Z2351,Z3472⟩,⟨Z665,Z1518,Z2541,Z3959⟩,⟨Z891,Z1818,(R u37 Z2703 37),Z4048⟩⟩,⟨⟨Z182,Z1112,(R Z2169 u122 122),(R u57 Z2927 57)⟩,⟨Z491,(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),Z2374,Z3663⟩,⟨(R u71 Z733 71),Z1586,Z2594,Z3980⟩,⟨Z911,Z1857,Z2766,Z4073⟩⟩,⟨⟨Z291,(R u71 Z1172 71),Z2256,(R u125 (R u121 Z3138 121) 125)⟩,⟨(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140),Z1432,Z2412,(R u3 Z3895 3)⟩,⟨(R (R Z780 u8 8) u15 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2651,Z4001⟩,⟨(R Z966 u67 67),(R u37 Z1910 37),Z2792,Z4135⟩⟩,⟨⟨(R u71 Z369 71),Z1217,(R u101 Z2311 101),Z3231⟩,⟨Z594,Z1501,(R (R (R Z2461 u44 44) u64 64) u176 176),(R u3 Z3937 3)⟩,⟨Z803,Z1750,(R u60 Z2667 60),Z4026⟩,⟨Z1010,(R (R Z2034 u8 8) u39 39),Z2833,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1073 u69 69),Z2135,Z2895⟩,⟨Z477,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2359,Z3521⟩,⟨Z680,Z1524,Z2560,Z3963⟩,⟨Z897,(R (R (R Z1844 u4 4) u44 44) u164 164),(R u101 Z2729 101),Z4056⟩⟩,⟨⟨Z186,(R Z1124 u94 94),(R (R (R (R Z2194 u11 11) u35 35) u44 44) u171 171),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z529,(R (R Z1389 u89 89) u123 123),Z2378,Z3670⟩,⟨(R u71 Z742 71),Z1591,(R (R (R Z2619 u19 19) u35 35) u179 179),Z3984⟩,⟨Z915,Z1866,Z2770,Z4078⟩⟩,⟨⟨(R Z298 u69 69),Z1182,Z2264,(R u125 (R u121 Z3149 121) 125)⟩,⟨Z576,(R Z1445 u124 124),Z2427,(R u3 Z3903 3)⟩,⟨Z788,(R (R Z1654 u94 94) u128 128),(R u60 Z2655 60),Z4009⟩,⟨(R (R (R (R Z991 u4 4) u19 19) u28 28) u148 148),(R u101 Z1933 101),Z2796,Z4140⟩⟩,⟨⟨(R u65 Z418 65),Z1222,Z2329,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨Z598,Z1505,Z2470,Z3942⟩,⟨(R u65 Z840 65),Z1754,Z2679,Z4030⟩,⟨Z1019,Z2051,Z2841,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1089,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2908⟩,⟨Z481,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2366,Z3548⟩,⟨Z691,Z1560,(R (R Z2567 u58 58) u178 178),Z3971⟩,⟨Z903,Z1848,(R u101 Z2742 101),Z4060⟩⟩,⟨⟨(R Z190 u67 67),(R Z1128 u94 94),(R Z2218 u105 105),(R u57 Z3011 57)⟩,⟨(R Z540 u67 67),(R (R Z1393 u89 89) u123 123),Z2382,Z3746⟩,⟨(R u71 Z749 71),Z1603,(R (R Z2642 u113 113) u123 123),Z3992⟩,⟨Z948,Z1870,Z2780,Z4108⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1200,(R Z2274 u124 124),Z3178⟩,⟨Z582,Z1450,(R Z2434 u103 103),(R u3 Z3915 3)⟩,⟨Z795,(R (R Z1658 u94 94) u128 128),Z2659,Z4013⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),(R u101 Z1937 101),Z2800,Z4145⟩⟩,⟨⟨Z452,Z1226,Z2339,Z3257⟩,⟨Z631,Z1510,Z2483,Z3948⟩,⟨Z864,Z1758,Z2686,Z4035⟩,⟨Z1023,Z2055,(R Z2855 u103 103),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1102 u150 150),(R (R Z2164 u105 105) u122 122),(R u57 Z2920 57)⟩,⟨Z485,(R (R Z1340 u94 94) u122 122),Z2370,Z3613⟩,⟨(R Z701 u94 94),Z1582,(R Z2590 u113 113),Z3975⟩,⟨Z907,Z1853,Z2758,Z4067⟩⟩,⟨⟨Z287,(R u71 Z1165 71),Z2250,(R u57 Z3015 57)⟩,⟨Z546,Z1425,(R (R Z2404 u15 15) u39 39),Z3820⟩,⟨Z770,Z1614,Z2647,Z3997⟩,⟨Z956,(R u101 Z1901 101),Z2786,Z4113⟩⟩,⟨⟨(R u71 Z365 71),Z1210,(R u37 Z2281 37),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z588,Z1487,Z2450,(R u3 Z3927 3)⟩,⟨Z799,Z1729,Z2663,Z4018⟩,⟨Z1004,(R u101 Z1941 101),Z2806,Z4149⟩⟩,⟨⟨(R (R Z461 u2 2) u9 9),Z1233,Z2345,Z3328⟩,⟨(R Z651 u69 69),Z1514,(R Z2487 u128 128),Z3954⟩,⟨Z882,Z1799,(R Z2695 u124 124),Z4043⟩,⟨Z1050,(R Z2060 u103 103),Z2862,Z1050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1060,Z2117,(R (R Z2884 u64 64) u184 184)⟩,⟨Z472,Z1296,Z2353,Z3475⟩,⟨Z668,Z1519,Z2547,Z3960⟩,⟨Z892,(R (R (R Z1839 u35 35) u44 44) u164 164),(R u37 Z2706 37),Z4049⟩⟩,⟨⟨Z183,Z1114,Z2170,(R u57 Z2928 57)⟩,⟨Z522,(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),Z2375,Z3665⟩,⟨(R u71 Z736 71),Z1588,(R (R Z2615 u35 35) u179 179),Z3981⟩,⟨Z912,Z1858,Z2767,Z4074⟩⟩,⟨⟨Z293,(R u71 Z1174 71),Z2258,(R u125 (R u121 Z3142 121) 125)⟩,⟨Z573,Z1434,Z2414,(R u3 Z3897 3)⟩,⟨(R (R Z782 u8 8) u15 15),Z1637,(R u60 Z2652 60),Z4002⟩,⟨(R Z968 u67 67),(R u37 Z1911 37),Z2793,Z4136⟩⟩,⟨⟨(R u71 Z370 71),Z1219,(R u125 (R u101 Z2316 101) 125),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨Z595,Z1502,Z2463,Z3939⟩,⟨Z804,Z1751,Z2674,Z4027⟩,⟨Z1011,(R (R Z2035 u8 8) u39 39),Z2834,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1075 u69 69),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2904⟩,⟨Z478,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2361,Z3522⟩,⟨Z682,Z1553,(R (R Z2562 u58 58) u178 178),Z3964⟩,⟨Z899,Z1845,(R u125 (R u101 Z2734 101) 125),Z4057⟩⟩,⟨⟨Z187,Z1125,(R (R (R (R Z2195 u11 11) u35 35) u44 44) u171 171),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z531,(R (R Z1390 u89 89) u123 123),Z2379,Z3689⟩,⟨(R u71 Z745 71),Z1592,Z2627,Z3987⟩,⟨Z916,Z1867,Z2771,Z4105⟩⟩,⟨⟨(R u71 Z320 71),Z1193,Z2267,(R u125 (R u121 Z3150 121) 125)⟩,⟨Z577,(R Z1446 u124 124),(R Z2429 u103 103),(R u3 Z3905 3)⟩,⟨Z790,(R (R Z1655 u94 94) u128 128),(R u60 Z2656 60),Z4010⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),(R u101 Z1934 101),Z2797,Z4141⟩⟩,⟨⟨(R u65 Z424 65),Z1223,Z2330,(R u125 Z3251 125)⟩,⟨Z599,Z1506,Z2472,Z3943⟩,⟨(R u65 Z843 65),Z1755,Z2680,Z4032⟩,⟨Z1020,Z2052,Z2843,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1091,Z2156,(R Z2909 u128 128)⟩,⟨Z482,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2367,Z3551⟩,⟨Z696,Z1566,Z2580,Z3972⟩,⟨Z904,Z1850,Z2753,Z4061⟩⟩,⟨⟨(R Z191 u67 67),(R u71 Z1158 71),(R (R Z2219 u105 105) u123 123),(R u57 Z3012 57)⟩,⟨(R Z541 u67 67),Z1421,Z2385,Z3752⟩,⟨(R u71 Z751 71),Z1605,(R Z2643 u113 113),Z3993⟩,⟨Z950,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2781,Z4109⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z1205 u8 8) u23 23),(R Z2275 u124 124),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z583,(R (R Z1469 u61 61) u157 157),Z2435,(R u3 Z3921 3)⟩,⟨Z796,Z1712,Z2660,Z4015⟩,⟨Z999,(R u101 Z1938 101),Z2801,Z4146⟩⟩,⟨⟨Z453,Z1227,Z2341,(R (R Z3262 u123 123) u128 128)⟩,⟨Z632,Z1511,(R Z2484 u128 128),Z3951⟩,⟨Z875,(R Z1760 u97 97),Z2689,Z4038⟩,⟨(R (R (R Z1044 u5 5) u17 17) u23 23),Z2056,(R Z2856 u103 103),(R (R (R Z1044 u5 5) u17 17) u23 23)⟩⟩⟩,⟨⟨⟨Z87,Z1103,(R (R Z2166 u105 105) u122 122),(R u57 Z2921 57)⟩,⟨Z486,Z1341,Z2371,Z3632⟩,⟨(R Z702 u94 94),Z1583,(R (R Z2591 u113 113) u122 122),Z3976⟩,⟨Z908,Z1854,Z2760,Z4070⟩⟩,⟨⟨Z288,(R u71 Z1167 71),Z2251,(R u125 (R u121 Z3132 121) 125)⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),Z1426,(R (R Z2406 u15 15) u39 39),Z3823⟩,⟨Z771,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2648,Z3998⟩,⟨Z958,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2788,Z4132⟩⟩,⟨⟨(R u71 Z366 71),Z1212,(R (R Z2299 u61 61) u173 173),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z591,(R u125 Z1489 125),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u3 Z3929 3)⟩,⟨Z800,(R (R Z1734 u2 2) u33 33),(R u60 Z2664 60),Z4019⟩,⟨Z1007,Z1957,Z2808,Z4151⟩⟩,⟨⟨(R (R Z462 u2 2) u9 9),(R u57 Z1239 57),Z2346,Z3415⟩,⟨Z652,Z1515,(R u57 Z2490 57),Z3955⟩,⟨(R (R Z885 u2 2) u17 17),(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2697 u124 124),Z4044⟩,⟨Z1051,(R Z2061 u103 103),Z2863,Z1051⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1067,Z2124,(R (R Z2885 u64 64) u184 184)⟩,⟨Z473,Z1305,Z2356,Z3491⟩,⟨Z671,Z1520,Z2548,Z3961⟩,⟨Z894,(R (R (R (R Z1842 u4 4) u35 35) u44 44) u164 164),(R u37 Z2710 37),Z4050⟩⟩,⟨⟨Z184,Z1115,(R (R (R Z2191 u35 35) u44 44) u171 171),(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185)⟩,⟨Z523,Z1384,Z2376,Z3666⟩,⟨(R u71 Z739 71),Z1589,(R (R Z2616 u19 19) u179 179),Z3982⟩,⟨Z913,Z1861,Z2768,Z4075⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z1175 71),Z2260,(R u125 (R u121 Z3143 121) 125)⟩,⟨Z574,Z1437,Z2415,(R u3 Z3899 3)⟩,⟨Z785,Z1649,Z2653,Z4005⟩,⟨(R Z969 u67 67),(R u37 Z1913 37),Z2794,Z4138⟩⟩,⟨⟨Z386,Z1220,(R u101 Z2317 101),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨Z596,Z1503,Z2466,Z3940⟩,⟨Z805,Z1752,Z2676,Z4028⟩,⟨Z1017,Z2048,Z2837,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1076,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z2906 u128 128)⟩,⟨Z479,(R (R Z1313 u58 58) u154 154),Z2362,Z3525⟩,⟨Z683,Z1554,(R (R Z2563 u58 58) u178 178),Z3965⟩,⟨Z901,Z1846,(R u101 Z2736 101),Z4058⟩⟩,⟨⟨(R Z188 u67 67),(R Z1126 u94 94),Z2205,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z535,(R (R Z1391 u89 89) u123 123),Z2380,Z3690⟩,⟨(R u71 Z746 71),Z1597,Z2639,Z3990⟩,⟨Z945,Z1868,Z2773,Z4106⟩⟩,⟨⟨(R u71 Z321 71),Z1195,(R Z2270 u124 124),(R u125 Z3155 125)⟩,⟨Z578,Z1447,(R Z2430 u103 103),(R u3 Z3907 3)⟩,⟨Z791,(R (R Z1656 u94 94) u128 128),Z2657,Z4011⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),(R u101 Z1935 101),Z2798,Z4142⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1224,Z2332,(R u125 Z3252 125)⟩,⟨Z626,Z1507,Z2479,Z3944⟩,⟨(R u65 Z849 65),Z1756,Z2683,Z4033⟩,⟨Z1021,Z2053,Z2850,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1094,Z2158,(R Z2910 u128 128)⟩,⟨Z483,(R (R Z1338 u89 89) u122 122),Z2368,Z3601⟩,⟨(R Z699 u94 94),Z1580,(R (R Z2588 u113 113) u122 122),Z3973⟩,⟨Z905,Z1851,Z2754,Z4063⟩⟩,⟨⟨Z247,(R u71 Z1161 71),(R (R Z2220 u105 105) u123 123),(R u57 Z3013 57)⟩,⟨(R Z544 u67 67),Z1422,Z2388,Z3756⟩,⟨Z754,Z1606,(R (R Z2644 u113 113) u123 123),Z3994⟩,⟨Z952,(R u101 Z1891 101),Z2783,Z4110⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1206 u8 8) u23 23),Z2276,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z586,(R (R Z1470 u61 61) u157 157),Z2439,(R u3 Z3923 3)⟩,⟨Z797,Z1724,(R u60 Z2661 60),Z4016⟩,⟨Z1000,(R u101 Z1939 101),Z2803,Z4147⟩⟩,⟨⟨Z456,Z1228,Z2342,Z3318⟩,⟨Z635,Z1512,(R Z2485 u128 128),Z3952⟩,⟨Z877,(R Z1761 u97 97),Z2692,Z4041⟩,⟨(R (R (R Z1046 u5 5) u17 17) u23 23),Z2057,(R Z2858 u103 103),(R (R (R Z1046 u5 5) u17 17) u23 23)⟩⟩⟩,⟨⟨⟨Z178,Z1105,(R (R Z2167 u105 105) u122 122),(R u57 Z2922 57)⟩,⟨Z487,(R (R (R Z1363 u19 19) u28 28) u155 155),Z2372,Z3633⟩,⟨(R Z703 u94 94),Z1584,(R (R Z2592 u113 113) u122 122),Z3978⟩,⟨Z909,Z1855,Z2762,Z4071⟩⟩,⟨⟨Z289,(R u71 Z1169 71),Z2253,(R u125 (R u121 Z3136 121) 125)⟩,⟨(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),Z1428,Z2409,Z3854⟩,⟨Z774,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u60 Z2649 60),Z3999⟩,⟨Z961,(R u37 Z1906 37),Z2790,Z4133⟩⟩,⟨⟨(R u71 Z367 71),Z1213,(R u101 Z2304 101),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z592,(R u125 Z1493 125),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u3 Z3931 3)⟩,⟨Z801,(R (R Z1737 u2 2) u33 33),(R u60 Z2665 60),Z4022⟩,⟨Z1008,Z2011,Z2811,Z4152⟩⟩,⟨⟨Z467,(R u57 Z1242 57),Z2348,Z3420⟩,⟨Z653,Z1516,(R u57 Z2493 57),Z3956⟩,⟨(R (R Z887 u2 2) u17 17),(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2698 u124 124),Z4045⟩,⟨Z1054,(R u57 Z2067 57),Z2869,Z1054⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482595 ok2482595)
