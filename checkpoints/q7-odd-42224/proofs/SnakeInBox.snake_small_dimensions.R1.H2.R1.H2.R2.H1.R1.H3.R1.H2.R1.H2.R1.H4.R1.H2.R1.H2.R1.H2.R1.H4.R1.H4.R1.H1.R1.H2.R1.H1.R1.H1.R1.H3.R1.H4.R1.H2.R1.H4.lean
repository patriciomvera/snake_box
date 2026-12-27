import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2444876 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3391869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10805829789) (lf 12819292319) (lf 9076870068535266164902)) (node (node (lf 647215) (lf 92369446043676) (lf 647215) (lf 647215)) (lf 127005875314855) (lf 13758931085) (lf 17114800375)) (node (node (lf 99516071190661) (lf 126456051843126) (lf 99516071190661) (lf 99516071190661)) (lf 11879702695) (lf 9076770979996205891734) (lf 3490065)) (node (node (lf 10404368998033204142098) (lf 17047683198) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 100617327796375) (lf 53332690034775) (lf 3375433))) (node (node (node (lf 4630683653) (lf 10470088732) (lf 4630683653) (lf 4630683653)) (lf 2885984291) (lf 104466222547104) (lf 16040943787)) (node (node (lf 5435957257) (lf 98967321215016) (lf 5435957257) (lf 5435957257)) (lf 89462576903014139050622984) (lf 6510223377) (lf 1040507)) (node (node (lf 30238650343447) (lf 14227767363) (lf 30238650343447) (lf 30238650343447)) (lf 11879702697) (lf 119311441764505) (lf 3522847)) (node (lf 51129505521685) (lf 94905178124558541550665770) (lf 8265145767599913156766) (lf 3473749))) (node (node (node (lf 319495) (lf 1695879) (lf 319495) (lf 319495)) (lf 95119098552483) (lf 125908377182341) (lf 663601)) (node (node (lf 5570224147) (lf 12483657786) (lf 5570224147) (lf 5570224147)) (lf 1400875) (lf 1744981) (lf 14093884496544365527102)) (node (node (lf 7895918115861830975622) (lf 14362001487) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12148170899) (lf 6376087579) (lf 3375413)) (node (lf 1302559) (lf 9224227823600260169882) (lf 6913024035) (lf 3440993))) (node (node (node (lf 92919001391241) (lf 92369177608216) (lf 92919001391241) (lf 92919001391241)) (lf 6641602578041397330052) (lf 12101532535098593280008) (lf 2023603)) (node (node (lf 46731190542357) (lf 13893009460) (lf 46731190542357) (lf 46731190542357)) (lf 97318390243469) (lf 972894631594852500) (lf 3260675)) (node (node (lf 88520954929289) (lf 16644735060) (lf 88520954929289) (lf 88520954929289)) (lf 103915996881045) (lf 53332555767837) (lf 3473723)) (node (lf 14966579355) (lf 1564735) (lf 61029808365639) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (lf 88521223381137) (lf 105015911309487) (lf 7047274537)) (node (node (lf 1433745) (lf 102265050841116) (lf 1433745) (lf 1433745)) (lf 6715398561535624495238) (lf 663631) (lf 17114783975)) (node (node (lf 117108525670533) (lf 13087752250) (lf 117108525670533) (lf 117108525670533)) (lf 12819226795) (lf 53332287348821) (lf 3408153)) (node (lf 120407194837147) (lf 855784546461073558) (lf 69825498701855) (lf 3490121))) (node (node (node (lf 10000343173) (lf 1409159) (lf 10000343173) (lf 10000343173)) (lf 12013838499) (lf 680003) (lf 8523735143)) (node (node (lf 9731940489) (lf 13087604776) (lf 9731940489) (lf 9731940489)) (lf 89464347826477860678565896) (lf 5839167571) (lf 8523833403)) (node (node (lf 47832447049751) (lf 15033172035) (lf 47832447049751) (lf 47832447049751)) (lf 11879653521) (lf 136904298930389) (lf 3178789)) (node (lf 85837127663781805736230924) (lf 105015911276715) (lf 53332690051105) (lf 3408215))) (node (node (node (lf 1368199) (lf 14362402902) (lf 1368199) (lf 1368199)) (lf 125905692565667) (lf 6912925767) (lf 974931)) (node (node (lf 14161191059) (lf 14228488276) (lf 14161191059) (lf 14161191059)) (lf 102816082665643) (lf 12544182333624451366932) (lf 17114816735)) (node (node (lf 31337759301653) (lf 1867855) (lf 31337759301653) (lf 31337759301653)) (lf 12550824099) (lf 16846135515) (lf 3506485)) (node (lf 2080595991) (lf 4094124061) (lf 15369789603) (lf 3539297))) (node (node (node (lf 756688309946753158) (lf 102264782405656) (lf 756688309946753158) (lf 756688309946753158)) (lf 56627600613411) (lf 1679555) (lf 1859795)) (node (node (lf 29139004465157) (lf 15302295604) (lf 29139004465157) (lf 29139004465157)) (lf 846773498580123788) (lf 65427317907527) (lf 3350935)) (node (node (lf 119307817394313) (lf 126458199326806) (lf 119307817394313) (lf 119307817394313)) (lf 846776247694688404) (lf 123709890978005) (lf 3326269)) (node (lf 8191210140627843104918) (lf 69823216705583) (lf 108203214782563847118798886) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (lf 15100813469) (lf 140200551833775) (lf 128108608659625)) (node (node (lf 1433759) (lf 116558702215196) (lf 1433759) (lf 1433759)) (lf 1384489) (lf 1712335) (lf 16577781943)) (node (node (lf 7822122132367603810436) (lf 117660227125306) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040583343) (lf 53332287348761) (lf 3522841)) (node (lf 102815008776339) (lf 1107989974220062870) (lf 105785658223678075989245982) (lf 3260747))) (node (node (node (lf 13221601413) (lf 12214919222) (lf 13221601413) (lf 13221601413)) (lf 15235080355) (lf 1728707) (lf 13503584176538181550126)) (node (node (lf 14026940553) (lf 117659019165736) (lf 14026940553) (lf 14026940553)) (lf 128104447402121) (lf 5839151123) (lf 16846250171)) (node (node (lf 118207768879251) (lf 15435874371) (lf 118207768879251) (lf 118207768879251)) (lf 3557187619) (lf 1117015867454570708) (lf 3375401)) (node (lf 88521223348365) (lf 138001528610971) (lf 12986944728738332016672) (lf 3539287))) (node (node (node (lf 2751537157) (lf 1867911) (lf 2751537157) (lf 2751537157)) (lf 125905692598437) (lf 5436399685) (lf 1007667)) (node (node (lf 12013756563) (lf 15436447846) (lf 12013756563) (lf 12013756563)) (lf 129205167038635) (lf 121510330785989) (lf 2089209)) (node (node (lf 31338296188937) (lf 2031695) (lf 31338296188937) (lf 31338296188937)) (lf 33538930286613) (lf 14967070875) (lf 3424567)) (node (lf 6375858207) (lf 12685107373) (lf 128108474425541) (lf 3359079))) (node (node (node (lf 95118293082253) (lf 13892780056) (lf 95118293082253) (lf 95118293082253)) (lf 56628540137507) (lf 1925327) (lf 2023543)) (node (node (lf 99516071190675) (lf 102266795671606) (lf 99516071190675) (lf 99516071190675)) (lf 3288719399) (lf 103367511405016791359471638) (lf 3514795)) (node (node (lf 972861642219094152) (lf 126458870415456) (lf 972861642219094152) (lf 972861642219094152)) (lf 34638307581975) (lf 123709890928797) (lf 3350935)) (node (lf 53328528793625) (lf 11732412989545260630046) (lf 131407277777095) (lf 3391859)))) (node (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (lf 15100813457) (lf 1564849) (lf 128108541542568)) (node (node (lf 1140957193) (lf 126454307012636) (lf 1140957193) (lf 1140957193)) (lf 31339370061861) (lf 1712209) (lf 136905775456473)) (node (node (lf 7822230220957885309060) (lf 16644522042) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3288670225) (lf 5973385241) (lf 3293467)) (node (lf 1286173) (lf 31339772715033) (lf 140202699612375) (lf 3227987))) (node (node (node (lf 7231862348606289805445) (lf 1105987) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1351717) (lf 1459212463387459588) (lf 1144045712696787118)) (node (node (lf 1543675923) (lf 16644374568) (lf 1543675923) (lf 1543675923)) (lf 8560081976655523119240) (lf 14295916691) (lf 2089087)) (node (node (lf 100615985488019) (lf 17046683715) (lf 100615985488019) (lf 100615985488019)) (lf 3691405331) (lf 1794139) (lf 3506473)) (node (lf 8117414157133615939732) (lf 9224227824150620029098) (lf 15101304993) (lf 3277151))) (node (node (node (lf 2751668233) (lf 2031751) (lf 2751668233) (lf 2751668233)) (lf 99517413499013) (lf 12101460473105837752328) (lf 13651140118577370775602)) (node (node (lf 46730922074131) (lf 102266661453876) (lf 46730922074131) (lf 46730922074131)) (lf 97318390292645) (lf 119311307415701) (lf 3162371)) (node (node (lf 84628054252200188107210760) (lf 117661971955796) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11363446580124630417428) (lf 6510321755) (lf 3211577)) (node (lf 12819112095) (lf 12685058221) (lf 1044961022799544484) (lf 3506535))) (node (node (node (lf 918820095555379332) (lf 15302066200) (lf 918820095555379332) (lf 918820095555379332)) (lf 100616656707747) (lf 1053962173398220994) (lf 7986798679)) (node (node (lf 117110136283283) (lf 116560447045686) (lf 117110136283283) (lf 117110136283283)) (lf 7449468971) (lf 119311441649815) (lf 3244303)) (node (node (lf 32437673631771) (lf 2031844) (lf 32437673631771) (lf 32437673631771)) (lf 93696104730989123407855638) (lf 1008927827197329564) (lf 3211591)) (node (lf 53328528744465) (lf 12819325103) (lf 9076870068535266394310) (lf 3449251))))) (node (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (lf 10805829785) (lf 17114325175) (lf 9076870067985174806694)) (node (node (lf 9961593105864873607174) (lf 11544002588) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 100617059360931) (lf 14832738445) (lf 16712130791)) (node (node (lf 117108257235077) (lf 16644489270) (lf 117108257235077) (lf 117108257235077)) (lf 12819243183) (lf 9076798002144061472918) (lf 3211543)) (node (lf 10404369013426501148690) (lf 105015642742935) (lf 69825498701915) (lf 3408201))) (node (node (node (lf 4630814725) (lf 11274616839) (lf 4630814725) (lf 4630814725)) (lf 6644097059) (lf 1597507) (lf 16846250155)) (node (node (lf 3288604689) (lf 100066832859176) (lf 3288604689) (lf 3288604689)) (lf 89464347826477860678582308) (lf 123159329751244) (lf 1007707)) (node (node (lf 47830836387863) (lf 14228676692) (lf 47830836387863) (lf 47830836387863)) (lf 11879686313) (lf 136904298930391) (lf 3178785)) (node (lf 51131384569877) (lf 94905178124558541550665754) (lf 9371954918371161129118) (lf 3490133))) (node (node (node (lf 581639) (lf 14227767303) (lf 581639) (lf 581639)) (lf 99517145063587) (lf 954875284410613892) (lf 1657385142991847472)) (node (node (lf 10134659219) (lf 1409091) (lf 10134659219) (lf 10134659219)) (lf 32438747488291) (lf 51132995510293) (lf 14093884494345342271550)) (node (node (lf 7896026205551422750854) (lf 14362992726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550856883) (lf 104576584825608357357961242) (lf 3391797)) (node (lf 2214846487) (lf 1548349) (lf 1594330349826490402) (lf 3473761))) (node (node (node (lf 684626317392527492) (lf 11543969816) (lf 684626317392527492) (lf 684626317392527492)) (lf 8412526037914533249156) (lf 745551) (lf 2056419)) (node (node (lf 29138736029701) (lf 116560312827956) (lf 29138736029701) (lf 29138736029701)) (lf 6936768500368374268044) (lf 990909030104334484) (lf 3285391)) (node (node (lf 119307817394327) (lf 139652204838996) (lf 119307817394327) (lf 119307817394327)) (lf 103366241173668) (lf 6510321693) (lf 3506491)) (node (lf 12819095703) (lf 34638576148527) (lf 61029808136231) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (lf 10805813401) (lf 140200551866551) (lf 7047274537)) (node (node (lf 1695889) (lf 10469531676) (lf 1695889) (lf 1695889)) (lf 8486285992611741450374) (lf 647239) (lf 17114783959)) (node (node (lf 117110136348821) (lf 12482895930) (lf 117110136348821) (lf 117110136348821)) (lf 16040452267) (lf 5973401685) (lf 3424537)) (node (lf 102814874558611) (lf 1107989974220161190) (lf 69825364451415) (lf 3539273))) (node (node (node (lf 11074084997) (lf 12080021511) (lf 11074084997) (lf 11074084997)) (lf 15235063971) (lf 811075) (lf 7449927727)) (node (node (lf 10805715085) (lf 11274936360) (lf 10805715085) (lf 10805715085)) (lf 92919941079177) (lf 6107603027) (lf 17114816747)) (node (node (lf 84023517438318590189256710) (lf 15033983072) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1466419) (lf 123709622493337) (lf 3211559)) (node (lf 88521223397525) (lf 105015911276699) (lf 12986944728738600517712) (lf 3424599))) (node (node (node (lf 1630343) (lf 15033171975) (lf 1630343) (lf 1630343)) (lf 125906229436579) (lf 98531217821735768159698950) (lf 974899)) (node (node (lf 10403111059) (lf 14362706006) (lf 10403111059) (lf 10403111059)) (lf 129204361732267) (lf 12544200348022960848916) (lf 17114718399)) (node (node (lf 31338296188951) (lf 1867983) (lf 31338296188951) (lf 31338296188951)) (lf 12550824083) (lf 14832853147) (lf 3522869)) (node (lf 6375596059) (lf 4094074909) (lf 15772475619) (lf 3228003))) (node (node (node (lf 1155085) (lf 10201096216) (lf 1155085) (lf 1155085)) (lf 30239724216359) (lf 1794253) (lf 1859763)) (node (node (lf 46732801187861) (lf 126455917625396) (lf 46732801187861) (lf 46732801187861)) (lf 846771849111306380) (lf 65426780905495) (lf 3449251)) (node (node (lf 720660063086346376) (lf 16644751446) (lf 720660063086346376) (lf 720660063086346376)) (lf 103366241058964) (lf 123709890977949) (lf 3211583)) (node (lf 1318945) (lf 69823216705567) (lf 108203214755541699262988326) (lf 3506545)))) (node (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (lf 10805780625) (lf 140200551833759) (lf 136904835915945)) (node (node (lf 1695919) (lf 117658213859356) (lf 1695919) (lf 1695919)) (lf 26940786663461) (lf 1695943) (lf 16577650871)) (node (node (lf 7822230220957885309074) (lf 123157785346106) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 8781505959783715651750) (lf 5973401625) (lf 3162395)) (node (lf 120409073868947) (lf 9076653868811560468630) (lf 123710025195735) (lf 3293515))) (node (node (node (lf 11074183301) (lf 12482723847) (lf 11074183301) (lf 11074183301)) (lf 12013887651) (lf 1859779) (lf 140203773485287)) (node (node (lf 11879587985) (lf 123156577386536) (lf 11879587985) (lf 11879587985)) (lf 128104447385737) (lf 102157552558725185994768402) (lf 16846119099)) (node (node (lf 100615985504407) (lf 15436636262) (lf 100615985504407) (lf 100615985504407)) (lf 3557187603) (lf 1008925627905638552) (lf 3408169)) (node (lf 121506840682637) (lf 102816351084699) (lf 12986944727638820388896) (lf 3359067))) (node (node (node (lf 22541666230281) (lf 15435874311) (lf 22541666230281) (lf 22541666230281)) (lf 99517145063557) (lf 5973270597) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 2031788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 129205167022243) (lf 117112149942421) (lf 2089185)) (node (node (lf 84626873552489231146975240) (lf 2031823) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 33538661720085) (lf 9224371956933029675162) (lf 3473719)) (node (lf 86441664369572614550798358) (lf 12685107357) (lf 128108474179749) (lf 3408231))) (node (node (node (lf 112711552868493) (lf 116558433779736) (lf 112711552868493) (lf 112711552868493)) (lf 56628540203047) (lf 1794243) (lf 8523800679)) (node (node (lf 117108257235091) (lf 13087719478) (lf 117108257235091) (lf 117108257235091)) (lf 4228259887) (lf 103367511432038939215052822) (lf 3547567)) (node (node (lf 972865490711134344) (lf 16644833376) (lf 972865490711134344) (lf 972865490711134344)) (lf 65425170161703) (lf 123709890863261) (lf 3547567)) (node (lf 18143888220177) (lf 11732696719070832476190) (lf 131407277777063) (lf 3539315)))) (node (node (node (node (lf 4630585349) (lf 10200743943) (lf 4630585349) (lf 4630585349)) (lf 8264866511433774596240) (lf 1564833) (lf 136355080093864)) (node (node (lf 2214731789) (lf 16644276252) (lf 2214731789) (lf 2214731789)) (lf 26940786647049) (lf 794705) (lf 16712016089)) (node (node (lf 1237015) (lf 139650460008506) (lf 1237015) (lf 1237015)) (lf 1369121227842846736) (lf 6510288921) (lf 3326235)) (node (lf 18143888236565) (lf 31339638497305) (lf 140202699612319) (lf 3375445))) (node (node (node (lf 1105927) (lf 1597575) (lf 1105927) (lf 1105927)) (lf 29139809902627) (lf 125908377247941) (lf 909417)) (node (node (lf 1812111379) (lf 139649252048936) (lf 1812111379) (lf 1812111379)) (lf 1044928033423917192) (lf 14698602707) (lf 14093884496544902529118)) (node (node (lf 118209782145171) (lf 17047249022) (lf 118209782145171) (lf 118209782145171)) (lf 12282405043) (lf 6376104027) (lf 3522857)) (node (lf 8117414157133615939724) (lf 9224227824150620029082) (lf 15101272225) (lf 3318163))) (node (node (node (lf 84122371432581) (lf 17046683655) (lf 84122371432581) (lf 84122371432581)) (lf 125906229502117) (lf 12101532530699875680264) (lf 2056439)) (node (node (lf 29139004465171) (lf 12080144436) (lf 29139004465171) (lf 29139004465171)) (lf 97318390292621) (lf 121510330671253) (lf 3195139)) (node (node (lf 84628054252200188107194376) (lf 123159530176596) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11363464594523139899412) (lf 6241869909) (lf 3359035)) (node (lf 14966595743) (lf 12685058205) (lf 125909249589412) (lf 3539303))) (node (node (node (lf 918828892453707908) (lf 126454038577176) (lf 918828892453707908) (lf 918828892453707908)) (lf 127004935774371) (lf 14027432133) (lf 7986798647)) (node (node (lf 86321931657349) (lf 117659958689846) (lf 86321931657349) (lf 86321931657349)) (lf 4228243495) (lf 9076798002144061571270) (lf 3260687)) (node (node (lf 32437539397651) (lf 17047519358) (lf 32437539397651) (lf 32437539397651)) (lf 93696104703966975552176150) (lf 1008927827197264028) (lf 3227975)) (node (lf 10625473221738958618640) (lf 12819325087) (lf 9076870068535266394278) (lf 3187075))))) (node (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (lf 123705863954585) (lf 17114325167) (lf 1908841)) (node (node (lf 1187975) (lf 98966515908636) (lf 1187975) (lf 1187975)) (lf 127005875298467) (lf 990906280989720716) (lf 16712130775)) (node (node (lf 117110136316053) (lf 139650191573046) (lf 117110136316053) (lf 117110136316053)) (lf 16040468655) (lf 9076798001593970114710) (lf 3277079)) (node (lf 87421711769747) (lf 135802505322663) (lf 69825498701911) (lf 3424585))) (node (node (node (lf 78582687194285503361908741) (lf 11275395112) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11208532131) (lf 565315) (lf 1126030764498763946)) (node (node (lf 5436088337) (lf 102265856147496) (lf 5436088337) (lf 5436088337)) (lf 89464347826474012186542088) (lf 114912791199888) (lf 1007675)) (node (node (lf 47832447000599) (lf 14362001475) (lf 47832447000599) (lf 47832447000599)) (lf 97318390276241) (lf 123709622509721) (lf 3211553)) (node (lf 85837127663781805736280084) (lf 94905178115550791936065562) (lf 9371954918370892693662) (lf 3539285))) (node (node (node (lf 1122439) (lf 14228185172) (lf 1122439) (lf 1122439)) (lf 125905424130211) (lf 1026932878448541828) (lf 1007735)) (node (node (lf 10403094675) (lf 1597612) (lf 10403094675) (lf 10403094675)) (lf 163830319898658) (lf 12544200349672429731908) (lf 115457101795695841518534718)) (node (node (lf 1253401) (lf 15033172047) (lf 1253401) (lf 1253401)) (lf 12282388643) (lf 14967087323) (lf 3424565)) (node (lf 4228128799) (lf 33539064504349) (lf 15504023779) (lf 3490145))) (node (node (node (lf 756683911430455428) (lf 98966247473176) (lf 756683911430455428) (lf 756683911430455428)) (lf 1368103) (lf 181425459019842) (lf 2056403)) (node (node (lf 46730922074117) (lf 117659824472116) (lf 46730922074117) (lf 46730922074117)) (lf 846773498580123812) (lf 990910679573102740) (lf 3293443)) (node (node (lf 119307280507017) (lf 123159664394326) (lf 119307280507017) (lf 119307280507017)) (lf 103366241173652) (lf 6241820701) (lf 3522875)) (node (lf 14966579351) (lf 34638576148511) (lf 65427854647335) (lf 3441009)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (lf 123705863938201) (lf 140200551866543) (lf 860201)) (node (node (lf 1302663) (lf 13087506460) (lf 1302663) (lf 1302663)) (lf 8486322021408760414342) (lf 778319) (lf 17114783927)) (node (node (lf 117110136283269) (lf 13893058618) (lf 117110136283269) (lf 117110136283269)) (lf 12819226791) (lf 48934106603545) (lf 3473689)) (node (lf 120407060603027) (lf 1107989974220161174) (lf 69825364418591) (lf 3195211))) (node (node (node (lf 13221568645) (lf 12080701492) (lf 13221568645) (lf 13221568645)) (lf 11476983971) (lf 1614019) (lf 8523735087)) (node (node (lf 10805715081) (lf 13892911144) (lf 10805715081) (lf 10805715081)) (lf 97318121824393) (lf 5704933395) (lf 17114816731)) (node (node (lf 84023517546408279781031942) (lf 1867843) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691421747) (lf 136903762026649) (lf 3227943)) (node (lf 88521223397517) (lf 105015911211163) (lf 12986944728738600517664) (lf 3473751))) (node (node (node (lf 1122313) (lf 15033491552) (lf 1122313) (lf 1122313)) (lf 99517413531813) (lf 963883583311200390) (lf 1007715)) (node (node (lf 12013723795) (lf 15033794656) (lf 12013723795) (lf 12013723795)) (lf 102815948431523) (lf 12544200349672429617172) (lf 17114587327)) (node (node (lf 18143619751945) (lf 15435874383) (lf 18143619751945) (lf 18143619751945)) (lf 6863008549520194945170) (lf 14967070931) (lf 3359031)) (node (lf 4228112407) (lf 1423171021246464028) (lf 15504007331) (lf 3309923))) (node (node (node (lf 86321394720901) (lf 13087473688) (lf 86321394720901) (lf 86321394720901)) (lf 56628003282983) (lf 1925325) (lf 1728691)) (node (node (lf 46732801122309) (lf 16644472884) (lf 46732801122309) (lf 46732801122309)) (lf 846773498580074636) (lf 103367511432038939215151174) (lf 3482023)) (node (node (lf 7969714099905612644488) (lf 139652339056726) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1499191) (lf 121510733455517) (lf 3277119)) (node (lf 18144022470681) (lf 69823216672815) (lf 108203214782563847118569510) (lf 3539313)))) (node (node (node (node (lf 873787397950718084) (lf 3473791) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863905425) (lf 9371806279240076607646) (lf 136904835899561)) (node (node (lf 927837191354318982) (lf 123155772080156) (lf 927837191354318982) (lf 927837191354318982)) (lf 22542605918217) (lf 1827023) (lf 16712130793)) (node (node (lf 7822230218758660702340) (lf 15302344762) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1450033) (lf 6510288981) (lf 3244315)) (node (lf 981871590655615122) (lf 31339772813353) (lf 123710025162911) (lf 3342667))) (node (node (node (lf 13221666949) (lf 12483354682) (lf 13221666949) (lf 13221666949)) (lf 15235113123) (lf 1613893) (lf 140203773452463)) (node (node (lf 7674638256168252833928) (lf 15302197288) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 792726454291169416) (lf 14430150867) (lf 761917)) (node (node (lf 118208171548823) (lf 2031683) (lf 118208171548823) (lf 118208171548823)) (lf 3959873587) (lf 1117015867454570648) (lf 3424553)) (node (lf 6936696433977169445004) (lf 138001260044443) (lf 15101321437) (lf 3277149))) (node (node (node (lf 1677860873) (lf 15436144742) (lf 1677860873) (lf 1677860873)) (lf 125906229469349) (lf 4765294601) (lf 811059)) (node (node (lf 1220629) (lf 17047060606) (lf 1220629) (lf 1220629)) (lf 1053937981860438178) (lf 121510599237829) (lf 2040033)) (node (node (lf 84628054252200188107210772) (lf 17046683727) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11363464596172608782372) (lf 1810525) (lf 3506487)) (node (lf 10805829787) (lf 103916399665325) (lf 127558718603460) (lf 3424615))) (node (node (node (lf 95118293049477) (lf 117657945423896) (lf 95118293049477) (lf 95118293049477)) (lf 88859811084653856798556166) (lf 1925315) (lf 8523800663)) (node (node (lf 99516339626131) (lf 12214460470) (lf 99516339626131) (lf 99516339626131)) (lf 7449485359) (lf 122610110881991) (lf 3162383)) (node (node (lf 972865490711117960) (lf 139653010145376) (lf 972865490711117960) (lf 972865490711117960)) (lf 93694038668630720082395158) (lf 121510330736797) (lf 3227973)) (node (lf 53328528777241) (lf 11732696719070564040734) (lf 128108608413863) (lf 3252619)))) (node (node (node (node (lf 2483134469) (lf 10201653272) (lf 2483134469) (lf 2483134469)) (lf 1335331) (lf 1548449) (lf 16040943843)) (node (node (lf 3288473613) (lf 139648446742556) (lf 3288473613) (lf 3288473613)) (lf 31338833158153) (lf 6510223377) (lf 136905708339416)) (node (node (lf 30238247673875) (lf 1695811) (lf 30238247673875) (lf 30238247673875)) (lf 97318524526761) (lf 123709622509781) (lf 3490077)) (node (lf 51129237069845) (lf 1405154423445291048) (lf 140202699579551) (lf 3391829))) (node (node (node (lf 73735) (lf 1695751) (lf 73735) (lf 73735)) (lf 29139809902597) (lf 117111747289221) (lf 909393)) (node (node (lf 5570207763) (lf 12081004596) (lf 5570207763) (lf 5570207763)) (lf 1044931881915957384) (lf 14430134419) (lf 14093884496544902529086)) (node (node (lf 118209782210711) (lf 14227767375) (lf 118209782210711) (lf 118209782210711)) (lf 12550840499) (lf 6241869907) (lf 3309867)) (node (lf 8117414155484147122316) (lf 9224227824150619963546) (lf 8302034753247350751392) (lf 3375457))) (node (node (node (lf 92918464454789) (lf 17046757502) (lf 92918464454789) (lf 92918464454789)) (lf 125905692565637) (lf 12101532535097922191368) (lf 2023651)) (node (node (lf 46732801122323) (lf 13087703092) (lf 46732801122323) (lf 46732801122323)) (lf 103915460059301) (lf 990910679573217476) (lf 3227907)) (node (node (lf 88520954929301) (lf 15302557780) (lf 88520954929301) (lf 88520954929301)) (lf 11363464596172608667668) (lf 6241869853) (lf 3391803)) (node (lf 10671579287) (lf 12684992669) (lf 127558718357668) (lf 3244399))) (node (node (node (lf 647185) (lf 16644243480) (lf 647185) (lf 647185)) (lf 100617059377319) (lf 14832771277) (lf 7986667575)) (node (node (lf 99516339658901) (lf 123157516910646) (lf 99516339658901) (lf 99516339658901)) (lf 7449468967) (lf 8191327264458147414166) (lf 3293455)) (node (node (lf 50031738724379) (lf 16644882534) (lf 50031738724379) (lf 50031738724379)) (lf 93696104730989123407757334) (lf 1008927826794610844) (lf 3260743)) (node (lf 10625756950164884652048) (lf 17114325179) (lf 8781695141208057757862) (lf 3219847))))) (node (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (lf 15100813471) (lf 17114325151) (lf 860263)) (node (node (lf 1302673) (lf 100066027552796) (lf 1302673) (lf 1302673)) (lf 127005875364007) (lf 1695823) (lf 16712130743)) (node (node (lf 99516339626117) (lf 12482797626) (lf 99516339626117) (lf 99516339626117)) (lf 11745452199) (lf 1777753) (lf 3375385)) (node (lf 102815008792731) (lf 135801968320663) (lf 53332690001951) (lf 3457353))) (node (node (node (lf 9463472261) (lf 1409031) (lf 9463472261) (lf 9463472261)) (lf 11476967587) (lf 581699) (lf 1957999)) (node (node (lf 82209907429036952849055752) (lf 11274838056) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 89464347826477860678582280) (lf 1728595) (lf 8523833435)) (node (node (lf 47832446984211) (lf 14362894422) (lf 47832446984211) (lf 47832446984211)) (lf 11879686289) (lf 136903762043033) (lf 3326241)) (node (lf 85837127663780156267462668) (lf 94905178124557991190806554) (lf 1843297) (lf 3359063))) (node (node (node (lf 1237127) (lf 14362001415) (lf 1237127) (lf 1237127)) (lf 99517413499043) (lf 1630279) (lf 974947)) (node (node (lf 12013707411) (lf 1695916) (lf 12013707411) (lf 12013707411)) (lf 96218878664867) (lf 12544200349672429731860) (lf 17114816751)) (node (node (lf 18143619768341) (lf 15034081376) (lf 18143619768341) (lf 18143619768341)) (lf 12282388627) (lf 14832853203) (lf 3473717)) (node (lf 6375612447) (lf 4094124085) (lf 15772459235) (lf 3514795))) (node (node (node (lf 756688309476966532) (lf 100065759117336) (lf 756688309476966532) (lf 756688309476966532)) (lf 30239321546787) (lf 1695949) (lf 2056371)) (node (node (lf 46732801155093) (lf 123157382692916) (lf 46732801155093) (lf 46732801155093)) (lf 792728653582860428) (lf 1761367) (lf 3326211)) (node (node (lf 119307280490633) (lf 15302574166) (lf 119307280490633) (lf 119307280490633)) (lf 99517749035156) (lf 12839366271999406669852) (lf 3277117)) (node (lf 14966841503) (lf 69823216705591) (lf 108203214782563847118798918) (lf 3457393)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (lf 10805813393) (lf 140200551866527) (lf 136904835916005)) (node (node (lf 1433735) (lf 13892812828) (lf 1433735) (lf 1433735)) (lf 8486322024707295297670) (lf 909391) (lf 16577781975)) (node (node (lf 6641530511650192507012) (lf 116560715481146) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452263) (lf 6510288983) (lf 3490073)) (node (lf 120409073885339) (lf 1107986125593821334) (lf 105784551419033653416149022) (lf 3244363))) (node (node (node (lf 10000375941) (lf 12214255623) (lf 10000375941) (lf 10000375941)) (lf 12013854883) (lf 1630403) (lf 69826438291503)) (node (node (lf 11879456905) (lf 116559507521576) (lf 11879456905) (lf 11879456905)) (lf 128104984289447) (lf 6107619411) (lf 17114816699)) (node (node (lf 100615582834835) (lf 1867971) (lf 100615582834835) (lf 100615582834835)) (lf 3959857203) (lf 136904298930329) (lf 3309863)) (node (lf 121506840682651) (lf 138001528610987) (lf 12986944728738600452128) (lf 3490135))) (node (node (node (lf 1677795333) (lf 1867783) (lf 1677795333) (lf 1677795333)) (lf 95119098552453) (lf 1035941177349128326) (lf 1007699)) (node (node (lf 14161207443) (lf 1867948) (lf 14161207443) (lf 14161207443)) (lf 129204227498147) (lf 119311307530437) (lf 9408965512754617893054)) (node (node (lf 31338296188949) (lf 15436734566) (lf 31338296188949) (lf 31338296188949)) (lf 1482805) (lf 16846151899) (lf 3408183)) (node (lf 6375596055) (lf 12685107381) (lf 15772442787) (lf 3342691))) (node (node (node (lf 95117487743109) (lf 10201194520) (lf 95117487743109) (lf 95117487743109)) (lf 56628540153895) (lf 1794255) (lf 1126035161941164210)) (node (node (lf 86321931657363) (lf 139650057355316) (lf 86321931657363) (lf 86321931657363)) (lf 1433647) (lf 103367511432038939215151126) (lf 3490053)) (node (node (lf 972865490711134356) (lf 15302656096) (lf 972865490711134356) (lf 972865490711134356)) (lf 34638441930775) (lf 123709890928845) (lf 3309887)) (node (lf 53328528793629) (lf 69823216672799) (lf 135805726957799) (lf 3359091)))) (node (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (lf 15100813465) (lf 1564861) (lf 136355080093924)) (node (node (lf 1187857) (lf 15302098972) (lf 1187857) (lf 1187857)) (lf 31339370061863) (lf 1958095) (lf 16712130777)) (node (node (lf 7822230220957683957892) (lf 126456320278586) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3288719401) (lf 53332287332377) (lf 3277083)) (node (lf 981886983952621714) (lf 31339772813337) (lf 140202833862815) (lf 3195219))) (node (node (node (lf 13221798021) (lf 1597447) (lf 13221798021) (lf 13221798021)) (lf 8338730055520019054755) (lf 5704818693) (lf 1076488969238724782)) (node (node (lf 1204243) (lf 126455112319016) (lf 1204243) (lf 1204243)) (lf 1044931881915957412) (lf 14698586323) (lf 208915397312572)) (node (node (lf 118209782161559) (lf 2031811) (lf 118209782161559) (lf 118209782161559)) (lf 3691405347) (lf 1117015867454554264) (lf 3457321)) (node (lf 8117288054694580748428) (lf 7010609527555859234970) (lf 15101305049) (lf 3211615))) (node (node (node (lf 2751602697) (lf 2031623) (lf 2751602697) (lf 2751602697)) (lf 125905424130181) (lf 12101532535098593296452) (lf 679987)) (node (node (lf 29138736029715) (lf 100067638165556) (lf 29138736029715) (lf 29138736029715)) (lf 1053944579064422562) (lf 121510599237781) (lf 17047683296)) (node (node (lf 84628054252196339615170568) (lf 17047347326) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11363464596172608782356) (lf 53332555817045) (lf 3522871)) (node (lf 10805829783) (lf 103916399599773) (lf 127558718603428) (lf 3457383))) (node (node (node (lf 112711552966797) (lf 123155503644696) (lf 112711552966797) (lf 112711552966797)) (lf 88859811120685952352403462) (lf 1925339) (lf 8523800631)) (node (node (lf 117108525670547) (lf 13893025846) (lf 117108525670547) (lf 117108525670547)) (lf 4228243499) (lf 122610110881943) (lf 3211535)) (node (node (lf 1269787) (lf 15436906598) (lf 1269787) (lf 1269787)) (lf 93696104730989123407855654) (lf 1008927827197329612) (lf 3342661)) (node (lf 53328528777233) (lf 12819325111) (lf 131407143297191) (lf 3277175)))) (node (node (node (node (lf 2483200005) (lf 10469212167) (lf 2483200005) (lf 2483200005)) (lf 2617548835) (lf 1450145) (lf 16846282987)) (node (node (lf 2214731785) (lf 11544100904) (lf 2214731785) (lf 2214731785)) (lf 31339370061833) (lf 663569) (lf 2056315)) (node (node (lf 47830433718291) (lf 1695939) (lf 47830433718291) (lf 47830433718291)) (lf 11879702701) (lf 136903762043093) (lf 3522845)) (node (lf 33537319477269) (lf 1531963) (lf 9371954918371161194702) (lf 3424597))) (node (node (node (lf 188423) (lf 1105999) (lf 188423) (lf 188423)) (lf 1315073083908046852) (lf 125907840311429) (lf 909361)) (node (node (lf 1812127763) (lf 12215222326) (lf 1812127763) (lf 1812127763)) (lf 1044931881915941000) (lf 14698569875) (lf 14093884496544902398014)) (node (node (lf 6715326495144419672198) (lf 14228774996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12148170915) (lf 6241869851) (lf 3178801)) (node (lf 8117414157133615890572) (lf 9224218816401005428890) (lf 1859683) (lf 3408225))) (node (node (node (lf 92919001325701) (lf 85772107743256) (lf 92919001325701) (lf 92919001325701)) (lf 125906229436549) (lf 12101532535098593296392) (lf 2023635)) (node (node (lf 29139004497941) (lf 12080242740) (lf 29139004497941) (lf 29139004497941)) (lf 95119232770189) (lf 990910679573217428) (lf 3252619)) (node (node (lf 119307280507029) (lf 126458065109076) (lf 119307280507029) (lf 119307280507029)) (lf 99517816152213) (lf 6510321749) (lf 3440955)) (node (lf 12819095707) (lf 103915996946589) (lf 1892455) (lf 3285391))) (node (node (node (lf 647199) (lf 139648178307096) (lf 647199) (lf 647199)) (lf 127005338443943) (lf 14832738501) (lf 13798732086115580952630)) (node (node (lf 117108525703317) (lf 15302311990) (lf 117108525703317) (lf 117108525703317)) (lf 7449600047) (lf 9076798002144061571222) (lf 3326223)) (node (node (lf 10404224882845128286226) (lf 139653412798566) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 93696104730988573316399126) (lf 1826911) (lf 3342663)) (node (lf 88521357631641) (lf 12819292335) (lf 9076843046387410583718) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p2444876 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d25a1c34307a60eea5a0c6b70c9e131259fc4a909e12cf6015816a967709fc31a85fa8afb17142fc45798afa11ac2bc4b398c96192458b4a6f8e8a0d5a4c2c83501292426357890913091d163a28a6f0d6d2cde08d857f09fd2cd612082cd05c52cce166823696630cbc1e3835a965f12bc2c084ec965b1a8435f4b2b80e208240df47758fea1dd2594c0e701d607ea593c2810bf61b2c1c54b25824a055a591c11d02ad2c8634485cd0cdd2c7e22b84ed0f4e1e02501c5ad0f57280c3d54b1d8a02140c25d85a2963725fc33d8904963325b433e8904962f0d5c4d7c9af098d2c56513869c9627138c27284b50a692c463528b0f8ac61ada586c0df16151e563ca846482a70d5c4d9815293630cf41ea83688e87145c073855f02b626c43a1474d901e1d341bd4b0b82b62c264d98356960f0cb41bd449d893a117a50ac38f071a0c3450a4b0587120aac1b3479f95e61e7c35b4b038d622a2a580c3c714552bfe1b38afd8cda138257dc7c10b652be6016806295ef181c21b8af50bd609c44c64af58b822632579c55f098d2bc60268ae095df193c2634aed824204744c94aeb865a0d624ccc3c713311e763ce845d10061e0a3a1c7430f3a2ba61ac8ae78cae131a572c11b141f15fc2824737941e1cda571c79f098d2b8613282a695bf18544bd4add84f2277a56dc1250cfa0de256cc6150bb11cfe193831f01290c6e18d873f01052b5e0fa85b28e171c2c3fc87c1157f146c55f4ad587b20d8a554c51b15511c463fc870a8de71bcc38846f78dee020a569c9890f052b464d9815a959f042c1b24acd83c2065a376c6ed0e6d2b2e06183648e6b1fe439a4ac984aa0d8a563c25b06d12b1624085da958703845544ac182360f841c64abf893616ca55ec4470bfd2aee09d838e8f1f1e3c2324ab98e6e1fa43864ab793621e7255ac1370a0116a62d481549533032c54c4ab38a4e1a72558c13707192abe1f0838a955307d45544aad886a1332555c519155301640ad4aa78c22175a552c0e709912a8e18a842082c3058415a4aa184f20e2a3dac43b0bb51e463da86e388ca1b8c3c84a9f80ee0bb254ec26b07c60dda54dc307045a0b5a54cc1dd032d1c3e3e3870e952f095c2eb4a958c1a126c22f4a93826e0e3a548c67b04de0dda547c3b9076e1acc0ee8194951b09bc30582a48f4f203c3d34a8b86860fdc1dd4a89879e27da3b6c6fb0fbe1db2543c61504ae0aea542c43b09b92a0e12b84410bb12a062c984bb09f529fe099809494fb08e41aa480d901a203c3a04a7b932a1ffa53cc61f0cdd29de14085fe94eb040c2704a738c5216143604a718ffa1b6a537c7f9100929b60f085510b4529ae25484ee94d3117405084568d87039c28c83570cae1322360c6c30c8a1b02533c6a9074128a632586510d7d1e8e187830505791e7e40286f18ff21e7a375c7450e921bac37888050f4628a252ac32314a9299633b83e706f1298e32886b694bb0b2452e4a618642108418682bc94bf17242eb478d8f1a119252ec40907711c76378871c94b71a341c64a59830e07a252bc40d081e025252ac2410569294e16683be94a318a43214a1d87f22872527c5850d7d28e61dd83bf03b228e2526c40b071915062a0853f0b5d292e2008420949310142038094948f0af411282be948b157c2d94a4387ee0e32520c27d012928fe29680ff02e128f6343869c9477094415f4a398612025251bc5c50ba928d6123836894671a34209838c94630a0415d477d8fbe1df2517c6af078128b635983c094571a9435b4a298996193c35b4a278cba175a512c38d1447196c1dd4a2184f20d141c74a1f842e14bc0b94a1d87f6025250dc27d1427284c1ff8a198cc20e4250bc279068a0e22181c303142b076404a4a1387fe0e22508c32104fa0af2507c6ed0e8d1c7e379871e941b0c8404a4a0b84860d8a504c3fd0775281e19f8362940b12dc26f4a038dd61f02500c3cb0ac606a24ffc68b09fd274e4e9879c93fb0d04078836493f7094445e49f9849a233a4fbc33d06c5248e491801493eb211449f809493e7242441a801493e309541b549ef8d7627b64e487bc93d70d041b249e98cd617624f3c1e1032927961f386be93c71d34407870693c3020c23286f70ffa1e324efc38b071e078c0a049dd8cd2133c2ec49db8a5215c426f47c58f8e1f124ecc69b0ba613824ebc52d0d3927562d688019002274e40187be93a312d428049cf93921f824e6c34101f20d923eac7f90fa91d5e3798756939718542eb49c9901e20324e3c7d50ff2204a4e2c33b0719270e0ee80cb027d27062bf86ba937f204c3a8c7f90ea126f640989bb8ff21eaa4dcc4b70cdd26de13785e88e971bcc3a549b5896a13ea4d9c7431363200c38447ef8cb21adc3f7880f0ffd26be4cd8748935b03cc25c84de9357159435b49a98fde19624d3c2390bad269633d85e90caa0dea37fc07105d91ba63bf80830dd21bfa4d1c5630b592686116828e933f081c10c8094933b262c402499b8de21e8a4ccc32f06ad265e4018800897f12fc33747d1901e1f424cac80f0e99264e00080830db61ff437b46df80021b7636f86dc93230cb41ab498f90061e724c6c00108ca1b743fa878e93171bac3a2498990061d0a39fc6f50ff61cfa4c3c3d7075a0ba24c2c6ab0d5a11e223ac4750029260e139862b0bd1) (q (ReplayFast.packedGroup 6 0x2f1e33986290d7916a609284a90a2e1d043a487a70e1e266c2d44bc58f0a1f925e1c0e707320d643a386ed00b22a34073839906b21d243a3870f0f121bb41cc8517177601643068aab054a2a540f8826b0dd116a63f985a9098d2f0654a8bbf8f0a204a5cec009173924ae4958358977b160c2c489e09777014c0fc815a9773016430682a8976f12b42634bb58e761e2a5d5cbab15292ece33b826b0c5a0ddc4df86bc9763041c07a87de975f039c1ab4bad867e091c1b14bab8e021c3257dc34101ea0d92000c0010e7a0b12261c7850f8a145c02c860d09362aac23084c30b652b0e0fa85610a2e2bec5614ba9888e2e9e02c8a94974b004c00887ba9747111c5d0c0590a362a525cdc26b17352e7e3dc858e973b004c00887de9737099c5764b99886e13325cbc7550f2613c257dc49b0e222bea5cac7350fc91ba624586e908952e4e341868512d12e0e30785c50bad2dbe33b837696870774065814295ef0f5c03882e294e3199426f4a2f925225144258992944718cc2e5862493430fdc1e88a0908420c7c39f813313412826191842093430d0c1c4838d0cb61a441dc82cd051524ee1668b83002524de1a58b6f002124ce25c84dc925f0cb44018357125726243a749278d66154a491c3d1075a1064174491f89fa13fc347844e91e7171c33748dd8686102c51748c586960d2423948a9831e1acc5a1488d86620ccc36f486d8d5e2822422c3d1063e0c9c41b483b8cc2288a41bca1d012a061c1db48218cca1382407c66d09c5200e19683788ffb0cb41bb45fd8bfa197430047fb8cda0d243fcc42d09c51fde01880788feb19ec57b47f38cfa29c200ac84d00291f9e40e87e68fbf21643ef47d790621f5a3e6c82d0f991fc642289228f9721243e547c790aa1f1a3ddc8210f751ece42887b28f5f21743d74799904a1e623cbc8290f2d11e642084788ee300ec3b8442f809610ba211c83908451fa602489a0889b124c226444f8926113a3c6c8410f19112e2458427089511e641d84788027004c23c4009801211e2008c01108f1005649580148fcf21b400a47df926e00523ebc8f300291f3646e80148f97249c00a47c7926600523ddc88d00291ece49780148f5f24ec00a4799915200523cbc8c500291e3648f80148ee320dc00a447388e60052217c42f0029108e2118014886310c400a446988d20052216c42d002910ce21980148dcf1dc437347698ee21da2393c7710e4d1c6e3b8871a88cb1eec23240838f76020a000c7bb00011c663dd87188dc31f7c37046f98fea1be2259c7f509651cb63fa872c8ef71fd43bd46ef8ffa1bba3b9c7fd0f191b6e3fe86da8e271fec38941d38ee6074a39dc7730e751e163fc87848dfb200c37e475d90061d72053c7c7014d00963e380248f271f1c3d747898f8e1e223c3c7e90fcd1c863f487d68e031fa43c34543901e150a33fc7f70cfd19663f986588dfb1fc432c45c38f9a170a37cc7cb0b85150e3d9854289671e6425946ef8f2e12ca232c79308c9074e39081d2814f1c0405340838dfa020a372c6f901050096377802480031b9400046e18dc20002373c6e700011146287845095db00fc5764af588562bd2561c515158529c62868a70944b0d0c51249838cf6260a5a1c3f716852cee3448b3a94bb0d0c52e4a65866a299213bc04104ed09d60208274896710a425945c38856170a318c48f0c61164624685908b1f12342c74439884a10e2225c043089504b601f812c825700fc0954af988162e4a4e2c04515f1129634389c4888710b42214065808a0192031c04500c501a602280688923124425244a38922128a0a0c0470281050e0238142827f011c09f49a1860e2682145c049051518de24b863685130124144428f80920a3a2d1c4950b45111621684448c73125c31c45a1892a16822d2c4950b49167e24a859e889b10bc226428d80920a32227c42f089d019e022806694db125453649c3808e270a577caef0d6d29c6254812509dd1bee37d80828e070004538870296c715945b14b938d1a1abc3674b9186660cc411e86de8db71b6c0004b8f8eba200c4084b8d85820b9252ac06114a92e2e13782a497130b3c1724b8790161d961d1875b8ee61d92181c80f0eb502ce05983028e53172411b46d982760e3211fc001047e1b643fd87289353203c4d447cf8002170c37387710f9d2e1616683b897071ac41dc4715859e08da36ec18100021b7438a4b81875a0b8a5bfc57f09f52df6349813d07192b9e573835696f7120c1744b7995c61ada5bbc13709f92616486898496eb2a640b74b7386860f5c5b74b7186862dbe35882d107712db6118822f0cdd2dae1e583c711112da62c6858b13c11bd637a808288a316ac22884ec96cf020c0fd86f58dea1fec3914b6584a2177220ac089010e10525b1c3cb01d629ba281c26f0c5217b227ec4fd0cbe140a5b0c6a10d6d1db618b831907e70fcc3b680828df71f7c37d4b5f89420c6432143bd84720bb21dbc3bd0cce0eda5aec3e712252d6e1968a9096b3244c48d858512212d5e03881b496ab0d6439b82a296a712a42634b51892e124c3004a41871a0e2c0998a40969f04dc0b74b4d84fa0e2a5a5c3ff07151d1635087449693082c10b85788a8f151c2a284fa968f10041ff8094941b0124025860088270ca450644118822104c04a4b4580c2) (ReplayFast.packedGroup 6 0x143c24d833b1426158c46c82650b662dac3de87bf0fa2265c2f5864d0d6d2efe2ef8d271222181434d844902e61b54368804d1226246c287849b0c521a8422f8bbf1939349e2938687121a20d436a86d1089e079a692c3450d220a141c94d23893616c2690c0fb0369347e28084fb03ca030c09f4d1d8eae1f2268dcbc70c9a179a67cc7550ea21e4c4098cf883cf13f42808b1d0cda079c5be4d19970633d667a85d49a2f00d423584449a2b10d42ea4d1389f217fa4e9c9d30989344625484ec9a1f09445c14d0d999e115a685c4b509b9342635389e094e7246c314891312222d645398449102e20543c9872109da341e32985e69a0b040c270802d02e1340e35386ba9a03141c28d851510d2243c09b8cab0bea0e4267fc4a113c133f60928cfb8a222b6c32b84ee9553037c5544cf989de193c5274cf7888e13ca67ac037088533ce24d860d0c8533c64c784c699df126c02c864317960a9c54a85e3122d33b631489ee8233179c3ec87d50f26204c276864f1939044e0898005023130761258c1c99d70cb44f182650bfe171448a49e386f6278c0ab4ce98952131c2768ce7931e1ea2672c32d04de0e545aa4ce381ce24ba670c6d11235337e304826f0c520dec65a85e899bb260c5764cdb867e2b7266cc2b7057602bc0314cd783ea055266ac6d51225334e3c987d899a326fc5e34ccf8e021f0a666c24904ba11d253dca7b06f5330e1b38aff06820cfc6614ccb8b8a17fa664c11b0afe247a663c66d09bd331602c84609987110421646e187820ee41e9819482570dec1bb86e1039a1c140954ae381c2159457189aa99831a1428f89b4997b0c1c65e4b8586922e1265fc34b03160eea645cadb19161fca65ec22d05a91b0e4c4898f0d8532ee19d838a97c30d0c52144a597c2129265cc57101fe137a65bc26f152217b465ac7210ea532ce26f8cb1806a1112410c82108fe29c2657c6510d7929fe5a3838b071a0a1c53f4cad895e12c44c64cab8d2604dc4e84123868a0d1c216411f8246047c4c94337866e0ce436d4ca98cd21382501c51714061fca653cc5504b60f641b5866b06820cfc2ed803513e532961ed8888994720d434a869b0da21b5448d89130d42145c2af8059093624543078917089e18a433989ef0afe2d6427e84fb023619b425388c118aa23641cd80e719222bca650c7110f81327e4f98c1d13d5327633a85850d75326e4ce835497d319d43d389c909da2fa435d4c998a2a2fc44f04c6b878e31ac64bc99d160132561ed836499271a0c2ff85f9061f0c3c1444c91956e055a647c3a3017e32361d181810e361e52645c7930ea927be4f785aa991323341ee889493d3096c4f48c54990f096c12f824b190132161b2836b06820cfc12d825f0f2d320e36a8970988331246204c8191062bec3cb4c639132041c63147d7910e041c3eb4c7f86760d9a3cec519084e10a421288db0f3a2a9263ec7010f4131ee4d5880118e531e61a0833f0fbd31de2868b5298eb145c25081f9148931ce28c849b18e307d45224c6f8abe12a433a858515e613bc0a385ac98db0f9c19a8bdb137e2b6a635c39b184531a628b8af298cf0cd41f38a91137e2f621f2c3e507c61b92632c8050de21312627c945189d318e44c80f50f8d1bfe19386fe98c315fc5964c5f8386073c2d64c5d820e03d43f849ab8d4a0f244d54c5b8386055a54ec3351539316619a81211855315e32985ea97fb1dcc6108bfd13c1306e1b1836b06820cfc60d4c5584b62b5261acc3508410e9e19a83a698a708ec36d4c5187ce1af21d3c3e7074d313e425892913c1313654f8442989707c409081588f2310845be873e8acf1e442b34a5b8806296a624c3db07b2220a623c371074531160e483a29887225407a81070029310619d8c1306c6097c12d824b0f2e03d44414c3f891212342d54c3d86821f5a61dc429084a131261cc6b5155a176a61bc949125a213c4f04c358dfe2d1a619c37717360de2618c5c90bb530be154821f054d30b613b82a698570f941bc4c298afe1afa0f9c05303e6056a613c2650bd1309608d838c98470cbc5d74c2187de0fb437b4c1f911a1e3a60ec0f51837041c4f94c1983ee16ca60bc0f5020e1f9a60ac8cd04b625ba2abc5570b59304e19d8364982312242478642981f10c4219866e981b10a421284c898171aa46038bef02a93026255853b098d029e0fc80a68a8712ac2ab85830a851c0e25484ad0e0604b25f7c6a9039e2fba603c1c5038e1afa37ac6f503f93016247848d0d75300e214842b1351029e02983190942029a600c6a90b122fba5ffc6a907d22ff631686bc97f7041c5fcc25906d52fde3148bd2979f07d42b0849b179d2b2e19d838b071e277c20b8aca97eb18a433986ba97e7031408a4bf18956155c2634bef87d61afa5f6c11b07252e960048ba497d71a043438904807b00fc01e815697832f0435d4bdf97be14025f4c4470c4e17e25f3c0d50236055a5f2c0c302812f8e27787a70e0d2f861c7830d044a0a2a261c49b0c861fb43f287eb0de6130a5efc13d0b4613ea5e7cbcf0c852f7628b80e10ac2131a5edc6a9149d2f663548bc697af0cec1b14bd58bf217fc187863897a71aec4de84ec97a3155c3ca4bcf8fd61f142d94bcd80ae2ef25e5c5c50e021e1c32186270baa17e45e4c435088e115a527c675149d))) (q (q (ReplayFast.packedGroup 6 0x11240a888f10cfa139c2d3855f09d92efe283852f122614b448784a902a223c433e84490abe139c276cbbf0f5a13b43688b58977f244c224860b02a223c4137867d1066241c48587010e422efc2f64be9932e1ea25dfc44909362a54315805714ee2b9e69785aa94ef161c2c089e094e703542aa84de935f1bdc37286db111a035c1ab49a381ce268c40588050e961bc457349a381ce298c35b8baf0c9e26ba0a8c15119a91ad62e28a768b1712bc2c586750c5211245e9415182a22efc43486b501aa268c48780e701c223644448a13867632524d1cbe90da2139c5df886914261a1c41a89a3114a113402c8a73122e245430785c517061a742fc8bd50baa00dc30f8ca3899e048c33746018c1218ac32141518ab22fa42c086a30c0209940a88bbf10d2284c24d85ab0f7a1f244e4873b122a33bc36889a31236229464e80590c7e0a9a35ac6b5114a268e5f486010502245c33c85a709ce2efc4348a130da2246c5ac86a10c521aec40b87c5134622244608915138b0f744e246b599c2169c5f484e7177e21a434386b5121e328c299869c8d6b242c4838d270d6a1e3c3ba860104ca05445df8869142620cc26080590936183469a870d0dda1c041528461004610e269acbbb02b607c469f46b597d2161433a86a114261aec40b87c509361ad42d54d2797d2161433a8151177e21a469381f903e234d269fc62d13c134d63508833120e242c653878f13c2236431686bb10321d2c5c84d2782a220cc483890b194e1e3c46c8d270e922e461ae8b9106ad349e5f48585142631be3e28d22978312a43cfc55f0f3d275625480e715e518764ea86b68c03180430e88a517d22efc4348a1300b234d4539c6d1123619d42738a728c0318744528be909ce2efc4348a130d0e20d422680590c0219ac2ff89170cf229ce22485a70da2246c5ac86a10c522f02300c61d114a169c5f484e714261a1c1c583e10da20ffc48d86750c1a29cc48b85ff0c02172c31c4b4b90021ada565c02900660aea4f9c02d006e0aea30ec6871a1e169c5f484e7177e21a450988350da2246c5ac8d3f1022205c4c787930f8a31bc4d1890f1112126c69185ab03d6155430e866b068e0d144f98a97122918764ef838b071e03dc20b80cb037105465f484e7177e21a434388351a4e2b2c46c839b114a343c50986d112361b544898bbf10d22fa42738b591a4e1a1c41a8acb11b20e6c4528d3f102e1f143c4844d0936348c0a88d3b122e33c42ff861d0cd62d2c31c4d3f8cea1a843438b2d193a0f8431386290716245c33586130bf534f630a8251056d349e368891b0d421b544898be9177e21a45098ca711b20e6c4528281122e18a464e88170f12230448a83230c2a094415f804d093634ea4d1c1f51345329e4608ca7122933c6309860097d32444678890f17d22efc43489151a4e22941cd88d9194e2302693ca13177e21a436a8913122a1a1c687869d1a7a181c48b85c505022a5c2ff84f91a4e0e3a69ec9150936157c4608ca70646094446c85dd057e039c21a804d099a31f663e846099e32444343851f0d3a33c4687c615122933c648886d512261b4448d86870a3e1a7424d8605096a1a845df8869142620d44528059122a183c48b844f0c5219cc4da8bdf0afe151435d84dd102e10d43c4846097d32fa41e186d51226157c368891b0d422efc4348a131066241c485849b1a1e245431f88c1194e23645b580e7138a229418c8317177a27bc2d5864919e21efa687c91512222fa436a891309360f0c368891b177e21a441989071216230465388d916d6039c67789c5114a328c02c8d0f04722ee43a187330e6a07e40f8898f0fca326431686429a1f243441a8b830bae1bfc48b866b168e18a43c881eb0985271630a832304a20afc37f89c50bb933be460860d0c0e2294687891697d31b54489855f0da2246c3508bbf10d2284c3438833120e242c35b880710121e1c3e28c7517d22294677849b0b6616ac0f88583122a2784460862d04a2190c5c18607122d33be48a868714262efc43486d51226157c368891b0d421adc5f488a510121f1463a87ff1392126c2d586a11066241c4858bbd11820bcc1288bc71706245a5f4c6d5122620243e28c75100a1e14405873b100e157c368891b1066241c4858ca3093616ac48a8be9062e2ef25f4c7870c1a33ba5dfc6d5177d2f1602b849f1a762f1432149c7978e271c2f64bbf94261a1c4898bbf0a4e1a6c2968911121e157c25486d112362d643508675093616ac4f787bd0c52245c48a85c517d134ee303844908bd34e648884a91226157c48d8b590d4219d435b87ff100a20243d386f11a6f1f1422884c48d9b04dc55a84fd0cda1b341c64bbf8d0e1a745df8d35922e34ce30789149a6320042d54bbf977e1a846704d2f8f5613b25dfc6870d3a2efc4894d2d8aaa158c26f80ff1111349e1a3834513e5284e36a89130da234b443485070d0e1454287890f122212d409b8a130d3a13fc6938d050802168c307846b0a8a111426e4d2d8daa146c4894d2b81aa137a680c5550d6d284e28389130d0e04dc34e8d011426245a694c6690cba2ad25dfc5a70da2284c48d86730c52046c09b891116b211242878c9d137a13ca50ac3d917ad284e2ef8d27122219e43438605121a20d42248bbf03d6080c10b82130416244c50a80951112) (ReplayFast.packedGroup 6 0x24425f1c55f0a2e268a56ac08900c5276e31f8c9c9327056435b81f90ab227822f0c6850a3e1a743688613089e34b20f6c4ed15aa054447881ed0cae19f4276812119aa07c42c38be302b107b60a888f10cfa13b409089930e0e178456d87550f26306c0ab815901aa07c40f681c71226222464584ef121e129c4ed4c1b89da2b562888cd48bc305442f088f09327054447884ed132a2b6c2f0c3ef19c10cae19589171a6617846a5490984d6099c4c945e1921213b436a89130a22054447881250cfa139c2f083991066241c48586d112362d6467d83ef15aa038c06b8c1b183a0dec13386db184212840fc85b1193f32840ac4c1d8d4214443aa87510e1e1e4c409815909de32740fc84af1a7d306e48484ed0a22054447881250cfa17841cc8833120e242c029814d18421b6c1338d231a3a0dea56ac4ed0daa242436884e716b2016448484ed0656245c34186d5122614440a888f1024a19f41cc8ceb02ae111c38387a709e529ce0f2813e93830d5c53986b6921324442f0832b122e13b40a888f110661b5448989090a3e243c48a8ca71706236411c8bc292130cac6a245e182a223c41968d4a899308e42ec432b82a223c4276839904de182c65a891100b219ec41989071216178426485070a3e148c487891309362b0c48a88890656242446c8bc301ce08ec11e89e3138231d466e8aed0fa20c5c3f0860093830e643de87c90fa21bcc5dd8cdc92130f6c60d824b04be327a195c15111e20cac19688d907b60d9460e83628993054447884ed073209bc3058cb5122201642ef8835089e2424398879b054e0a9418c83170472230426489c106560cb456a88d889931a1408d85010cda129c264823b122a315446c49c189da054447883990bc219ec66f8ce0921317840a888f104de182c33d87d11a9217a22f0cd4702a223c4276839904de182c65a891100b2177c41a844f0cf6195432685e11a9a24241538731132a27241bd811b09fa15fc3688d529213242c419815111e213b42ef8835089e0164305839904de32d448886550c9a351c2f08d4d1382263c48a85c10ca616fc342867b028a243418c831709920dec3a888131a9e354448784b5136a347c2bf81e509c204fc21d80cd0cde24246a9c6bb123535460a888f10caa09bc27683990cf60dec3a888130b82193402c8833120e242c28c86d113c6246c4348c21178d353e0a888f10caa09bc27683990cf6177c41a844f0c1632d448886530b823534485883300b219346a385e11382263c18c831709920dec3a888130d0a241c4e884fd121e15fc28c86d113c6246c4348c210d89132634284ed02a223c4483890b02362bb44e8890f0a32039421b84c8938309bc33d83990e9e1ccc408837b15220a9c08d81210eda270427e4d4d8b8219540a888f109da0e64137860b196a244402c867b120e242c283851f0a46243c489849b1a9a1d3c39987830f7e0dec54882a7054a118463a82f300462bb26a6c65309da263c63480e71a97329c46c4d4782a223c4137860b0cf6351c2f68d498c5233826a3c15111e213b41cc826f0c1601643ed873b054a08e46a3832b065a23641b183d91181351e30584ed02a223c41cc826f0fb61f643c48757196a244434285df106a113c33d837b0236351c283851913a2243a6a3c4ed00b2117c24d8cd4996b19ec092851308921eb427886570ca60dec65a85ea8f5b19ec3d887ad0eae1c841bd86550bd534e628b855f0b5926fe13789bf178d33ee35086b902a223c427681250cfa139c4898b59149e206440b87570f2633ea4f6c6bf13da16b2696c4b50a3e1a1466089d11a3e079426f8ced8a8a168a4dfc9bf06f92fde33d812508922cfa434c0d901ca1b6a276c86909da229466a8bf7122e24545df86d11a712fde48a86151a8e24540a888f10cf6169c488850f17ee243c2968d410cbe1a0424d8d2d12362d643508cec97ef2444224850f02a223c433d85a709521b44488891b16b21a845fb4d478d0a2aca5f4c6a3165e2fa435b4d45922e2efc48a4d418c2a1a7269cc1510a0e149c297852d1222244c487855f1a7212a41e18d41122a131430a84351a8e23645b588c104160c8c1288a091a7a176418685c50b920a3a6a0c52f123635140a888f10cee1a843cd86f113921f0435d863d1a81351e29389110a5a243c254852f1226157c2838915098e03544f84d458a4e14bc5ac4d43841603fc0b74d419226141c293852d16b2243c2af85aa9a6b1564697c6a30d6d349e35b85590f1d2f36149835489db21a427689148fdb0f840f5842089db13b448885270daa244c69386850d3a18140a888f11066241c485860f122e19ec13786d112361a843148d2f194e34d446c8cf3072a1f843f6899513921cec3fe86bb054e0fb45e64d35862e0c6418a83c30d4205444788833120e242c6538bbd11b21aec1ca8b6b1032082c3ab842107c21ff2697c6290d4219ec35b87ff100e27243c38bc70d7633cc1f683191779349e2af890f096a34b2276c4ed122e0544148883509ce113448a8cef8d06183c2e285ff192608942eb4bbf8d06183c34e49c78c52271a276c44902a223c433e84e7177e13b448786d51226143c368891b16b21a846778d2d094e2fda677c6d50da2244c287815111e219f4273891b16b21a8424d8cec89db13b466a4c95809a05d2276c50b0952)) (q (ReplayFast.packedGroup 6 0x176c124825d0f9931f663e84c49b571a8441685a70d7219bc27d8bdf068a15fc2a2847313de157c471844109b936a61cd882d04621a1c2d386b90cca1a6c6d488eb089e365c47284fb0a9e2f7a6d4c39b1b4f2efc4744da596060e326d0c66d09f50176194805d057d32c634384af096a147c30a8613089e33045ef846b0a8a105465884dc846308c46cec8ed072e240a118cd9b1b4208c447489fb93f62e0a118cda1028a36746cd88e9046222f26d0c1451b3a366c1cb8da111fe22fc118c32304a234f42eb85dd057e08c40168da380c602241474da19b360e5c6cfc8ff1706094445f4d4b8abe1a8424d851b0ce618a43038bc713de204440b8815131e265c3e287210f0e352c63a86430ca60bd45de4d9d9b3618546ce839711fd36766cd861511d1366e6cd88d7073222826cdc3970736228a6ccc8b511d20e5447f4d978c0e18a408c4d9586ce19ac54b4d93800e00a45658035057e176418085c5051d3646314857f13dd363e2e6827b0bf512be34284ae95bb003c56e4d8d886a17626c5c4bd0276141260dc68718361a726c4c3d7031606f23d5c7ab09e5361e01a84429b0b1a8435d4719912e041c38c4d83805a0ad26c0c89307ba232a5a0c98f132e2d026baca83088235d42e385750ada0022222c4e109be11fc2224d7f808e01241c7414f948a053c2664d7d960623726bdc6790c9a193c2f58cd309e135e615b802b057935de11c85dc95bb0d1456e4325864a017412782be95430d145504d75950604246b9c66909c535c625c80c309c535be62b84f09adb1b446a341498a2205226b1cd6316f135ae28b832f106d357e1e388bc9a5f0c8c1ee84209607032c697483781ce157c6af42d586860fdc1e9838d071609f413c8d6506460ca404a883703ba2c0c16a4d4b8d42157c6a54d6984ae0afa6b3c5090abe161435087c1102616ac31e8c9c829319d40a44ce78486094c3d74a0b867e282a0a5c107029505262c2814897b70f9c5ed4a6b81c215945bc47198f6603d444b414b84a60daa0a4c4a90292053c0a58ce715e50526288855f0b5a1ef43df87a7131e29ac0a48c76830718a433986a103ea158c1e586b70ffe202c4e4874b0e3e2f1c35d835b034a0bcc0e885830666060c1f887190edd35961e9832b0841358e32b8d5e9ac32cc41e38ce09abf33841ad4d5d8a2e16144ea8ce799ce29aa6adc8ef072e24126accbeb072e23ba6abc3e717b1355626f84dd01f210b26a9c8e7072e23f26a8c04500920af26a7c629193935362c486be86df19d42c287a7139229ac1b78a4e9a972bcc1a886b693b71a842c289db102e1f1432085aa9a730d1c5a38d389a930f7c1b54d399a7202526a3c6d512e9351619a83e706fd34e609c838c9a6710a421284ca9a5f07740a04d1d868a0a141c74d0f80ca05ca67dc16f005205ca675c5f5089d33863a4898b133620145774cdf8aca31da66ec345085d335615b80af0575283614086130f4628341c583890cd6011c22685fe961f03ac06f8872941b184c506828106222c3c653c5ff16a3012c2264b0f85023072506c2810c2633c4506844c94f3158c30e46cb8d422c3a067c34707160c44365838f019e307453c86388f470a043d18abb868e2aea3d1c6130d3a306c1408b51057a1e8c1408c1d0bfe13e4645c4190711307633585cb07161b2c31c4c1b8502184c67885fb09f219ac1c74ba58b8a095c122842f0bfd2d46309869d05022d440228ba509f20e3c1c48345085e01745a34ba5808a0a043098b5119e217fc331866b0b9a0e3c1c58c0f03c60c4402e8094911f223c5d249d393a616aa50cc6830c261a721c4ca1907112dae32786ba8233112433a850f0b0a0464326865317a52d6602c851b02b529fe1258a06869b004c008800908f20d346074a6184ca0ad251dc49b0b55264e31485e8920f0ca41908b47012a04cc1c848f1826e1a4c41ac52113a1068e2ae8d2e833f067c0d185b290671a4453f472d82ea075c0b845e38e5a1b9217ac2f505e217a2276c0db06ad0cae1078201012907b648c815182a223c427681ed072e352a0f6c32b114a343c0f6804d065622944608915064628ea257c51f0d39105625a851f09bd07b667081ed07860cac45284ed028a054441a86d51226306c20a85e1121e157c65389a311b1105619588a51a1e1b544898c1b0d421ae40f683c309da05444788833120e242c4888b59024a33ec1f783ed082a1c1c3ff8992882b19dc4ca87a7139213bc2798c9d0cae111c313837b04ca178c2fe891683db0cac45281ed064623020f6cce1106a054427681450656229436a8415121e178448881ed11e2049433e8913183a20cc483890b0b0a33ec1f083ed084207ac0ac87070e221e9c3e084ef0b6212bc67f44158daa244c60e84ed121a20d441989071216157c368891b082a10840f58ca711b2039c4d1815b16d61c44100820f0f82025469c8c7505de2ef220ac15111e21b4448d86771226157c60e832b114a13b40a2890d106a0f8420d8c8b082a298404a81df19aa099466e82bf0472352c19680e712561ff266ec32b114a13b40a282ab00c600a4013836b036a23645b589a299ab335415e4a6182a21b4420a8c8b08360cac45284ed028a0c345308cd5856e00ac0314c8b8656343c4524c1d99aa306e19588a509da05140a888350b4e145c288890f0bc2) (ReplayFast.packedGroup 6 0x8c63498b0284571844665414f873623b202ec2310b4e1ae40a286870a36053c115805d104a22d431d82f1116e183c5568bbe85e322d441286870b4e1ae42ef8d97089e22c417888af0a3e12d41c8ccc1072215145ef42f181ce0bc21c8c687095e147c25a8cc117be13742a785d108820bd609189b885e3365c45886290ce61a8445688a710462094455849b0a360db42af8d4b13de160c2c4889f0ee61dac17a85b318e60bc41ee888085eb1ef43df87c30fa2263c4cb8787098e2c04321865305ea0fc2178c3e103d607e43c88bbd06860fa40a840918a3e12d40488bc909b90246343851f096a10545ef8d1709b9017635a822b029e08c434385a70d720e4402e839f0122147c65880471082012c0468b1c8123257404880e706da2524634864f095a146c0738c0d17e2010431486730936157c6a584cd13de0bec3b98795086e16243b586e707e2087c6b040918082181c314849b0a361e8437887870f82190c1788949148a07c40fc831a80bb0174118868701210e4602e822b04621a1c1c88837012318540488abb073a1e8e0238c8b1aa10e7630a86870f460e7433584330716269e20c8d78906f365c3438851106e259c496884f129212bc55d895d1a960f8455088cf0f660c8c6bc48379b2e181c2ef844f0b4e1ae44b38cb10c5219cc343895d01ce31a4253864f0ca617a43ea88130d7615fc34d84fa8723181c314867300ba126c11886870f361e843e889c90f0e17b42f48643088e16fc32683150d761af42bf83e115420e2c1c8866d068e011c04884fb073a1ecc34d8d78873b185454b842d0ba9017602e822b0d4208c41408049089e09e413e849b0a361a1c2d386b901221ad465886730c5225744a5892d109e25242af8d4b13de15fc4678d8b06461ecc12781830eb2025c0378bbd05da0fa41e88150830719b41c0850480bb08ac11882810092113c13c86870c2a18ec04886b500ba12546c5878d04ae231c2ee83230739017635c85a70c2a12bc1408049089e09e413e851b0d0e051402e8183065e0f1c41b87f1119234e412889fb0bad20de30a85a7028a039c2af88371b22269a0c1c6870c52012430a827d00ba12bc13c851b06da054416a8be102761eec3f8842d0866037c5e785d90472060a02ec25700ba1d64651c66b0bad1e8e550824508320ada190ca1104fa0c846d3802b056d1ad63d180910456146c11889770c2a1ad23d1c09104621a1c3d14091846205140488b51194502461158231012218541cf89769b5307c4691439f9b2e259a048c6870b4e051434e853301220e7c6cb884915ba1f2c4b38257088217721cfc091028a169c343869d0a66146c42a8969129e2b742c286a10f8e329c44c8d7512ed02460a280910d0e146c00580b7073e24c44a68969129e19d42c28d390d420ca4653889906560b540a8832f1a320f1c21083e1165a206440888170eb6265c3e283a31602348c29f81f1191934661ee88d0994f07d42b183cb0c390e7e007800b028a0244343849b0a36365c4a18d390d420ca41cf815105aa224c0fa856307962d2e5a585b2873f0e7c4b388cb04a20afc2eb80a90b8e0b5c17340918122286c6d380050281328e34389df8c260a04067c5ff0bfa19ac0678d7f13bd18ee0a782310c0e18ec45a8977141b1a1c506463b84621a1c302869d0c0e08ac0a7851b0b4e1ae40a2863b104a22dc556c5c5089a12bc45780e70abe290c27c8be102a235845808239100a17643788aac948717145ea846d1a3111362e28533089a17e45ea861f0baa1104651463b8c0e1814115851b04621a1c35a863b05021714653463b828a08c434386050d3a169c28d822b0c0e1ad4299849b10aa25a44a78add0cea161431d85550ac622646ba87c701ee369c521825111a1369e04480631421290e1a3832b1a720ca415f80a9036e06fc5818417071918ee350863b13dd1ad62d386b9028a12bc35a8049050209f413c844f129e257c073855f1b22175c343823904ae35843e38151068e290a6c8c4af0d0e19ac3ac89fb0472095c6b0843302a2290e09d8a4293f70ca4043866b0cd2017415f8433015a02a409d8d8b071a29b42d1841701a615140dd81128eb32d1c5be80948d6b12bc34381450d6a257c073855f0eb2095c54b82b70cd610641c5475999b21a1c11c82451ac21f1c0a8834707ee0e2a35ac6871836033c5d28b82845708ac4744409868609f4204838a8457053c450882d04621a1c30a822b11ca11346cb86b511d508ae350822a873b00b415f422b829e228430a84af11c608c40a788a111b6237c24d851b06da157c4fd839d11d61d6433986290ee6160c4f7414f8a3608c43438059073618346d386a11b5208ac0a788e4845720b424d84e71b2e11344758dab0b8a205c3c48d1508c1053e1cd82310d0e369c45e8da90d4220b430680590936146c25788e30abe053c21a85d504561714227414f8abe126c28d84610f061e144c787c1029d08ae41685dd0baa08ac12e85c5086623ac6c586731b2136ae6cb8c9d11d6189c2be4da9873623a26d3cda90736016428d82310d0e1a6c6d38daa9b5b137426f8035018610ca6d5c6a111c220b4148849b0b4e1ae430c88eb089e19cc3148d9711ca079c09d8dab0cd2174427d8bdf0afe15144f784dd0abe238a6d5c60d093636ac25384b511c6157c45e8c7d086a)))) (q (q (q (ReplayFast.packedGroup 6 0x130e30684c298af123c4c64c33873230ca5e1c32d178506a633e81a8978b18345e2436f8a120dba60bc48f1a7d2fde2448cfe94ef123453b4909808224225f5c67d19f92c9e3468b26823f00fc08f4bdf8cf632da5b4c48d16d12f4e33a8bd2977b12345de4b4b8cf22d2a5eec6691b592f460058d38978314245e0458b8d4e162a5d2c00f19b52e762148cac8e0700fc3814b898d262f7a49dc34912752c463088ba495bb003456e4abb87922c42300c3170c01275628b89d48ff70d2c3fd41838cc2060a55bc6771a892ad63498ab495231a0c67845438d4e150a37fc3dd0dfd1ba602186e8951b1a4c55d4a238d26362a0a7c14f117124ae0858c5c8fef03f460b47f58d56288a3b6c95317391c760248cea8d3312043fb444f8096113a340c24917110c4632d865d06120c4431245a987ae06fc0dc807503161eba151c957001232aa106c22d05150266340809912c6083415180e7125623ba151c681054622ec10686610b5235646d38ac912f516a634082a311761a6404c89630d0a25b41068beb0b521c7447745a9865a0d642d48d468e3b12a4248889d0daa25d438e8ab717b912461ed849085471a0434c809912c61a144b6820d17d60494341897f0ce2198413783990fea23bc6d3836306ca00cc151889d15f635443d742a38ce22fac340885b12aa1a144b6809912c6083434c868312fe09bc30482a309522f746a342a3873204943cd87a5132a1e9c39d837b06fa1fcc151833503a21db2495c681041a02644b1866101aa03841b283db11391fd619680e712560dea32ccadb0eae196234cc6810d3223bc11c86611b4e0d8a34cc20d0d021a144b6868312fe2fac1cb869919721d3656f88ba8d330834340809912c62fac11c868512da1a0c4bf865d0d3210d42ec897a8d3314342548aa50f361e9c5fb420d8d021a0c4bf874d117618245f5826f0132258c34c88ef065a315c43f868512da255442d89390ce20834283852f12ea112424d81a9023604a409387f515222a341ac804d01aa03ac66b816a8feb2fac340868512da19c4341897f0a0e1d3445d860918ae09bc34c88ef065a21fc22481a9024e14bc4ba809912c6255442d8939047608f44bd86e70fe90836340897b0d021d3445d869911de19c45f5868312fe1a144b6809912c621fc62b820d0472322a3fac50b089212a43388d4b0f021e0c3d387d1131e2cbc3fa8bd10989352e11c865d013a10d42ed4c8b8d2a289a106c50b0c1209bc19684490352049c094811b12aa216c49c8c8b12ea2a4410683589523182413787410e8e26543e886ed152217ac15182a50eda170418c80510dbe0f9268bc73706a9322e285860904de0cb422481a9024e046c24d8a8d009a05c406a8c8b06b12a365468bb508bd335e105889c99171d043a487a70fa21e2459787f50139083606a80eb02de083444e4a8780be2a1c180c2bf06020a3a62bc68117d61d3445d839511de1a66340866112f6315446a40ad8e5a050a04cc68112f60264340868512da1a0c4bf8beb0cbe1104056825704be00cc45d88ef09c20e546d540ad81321104340868512da1a0c4bf8beb0cbe19742ec86150d3222ec270810d020623bc43f839519710266340868512da1a0c4bf8beb0ce202643a688bb04de3644477832d072a36ac2248cb90c1621fc07f8c8b12ea143c0d4811b147e02b40b74c3585a20efa3d6c39919711d36340874c81331a0404c874d986a25ea38ec1250a22335a0fbc4490a1e027624d860708ad02665f586811b2223bc45d83950d0625fc137867103ee1d044ca87fd07c20cb41bd8099113a1b544ba85630d0a25b46d588d50e3a027454e891a8e3b1a0432d866107a20ee41668d170f5d07de340889d0daa25d46a58d9111de22ec5f5868312fe1a144b683951b5609bc196867106ae035406f887f0892143c30581a90236341a0d4c37b0f5a1d4c278872118ad02761ca832d12aa216c3a0898b132a20143fe837b02522c041f940998d02227436a89751a96364447788bb0ac62fac341897f072a09bc0fb874d0e921d1c38e86ed1b6203540d4809d013218241534db18d02364447788bb17d61a144b683950ce20cb4341897f04de1d343a0899506f6049443f811b012e36ac03281708e9b025c340889d0daa25d46a58d9111de22ec5f5868312fe1a144b683951b5609bc19686710cbe0d5c06a80df09c221fc21a80650892143c305817114d2046c3a687809b5f0d5c1aa80e918a536ae2968cb910fd36463408d911b4f0f6446a4d918d02198446a89cd06c6091c3d74d4b8d020f0c1e588ef1a960f0c340866106c6354612388d4997309bc65c4d4b939a1eba68bc6810d0a25b45f5811b024a21fc0798d0782de05c4056c0ad00c932e63058cb49613144c58481549957255c00980110f5d322e32f8cb8986b1854340865d0bae094446a4c0d9b2e2392248cafb1416052c3d7447b88f61242242c961096a25aa16ec06f000a00dc01582dd05b20eec05a8485035e0652370c3c103ba1b825e7c5070a36143c28a887d12d632ac4b04bc98c0e11245a54aad87ba30d248cc3c7155a0fdc48c4b4b8f4e1f4468384f0955b0f0c21089fb8646234a420c563169520de07b889a8ed70d1c3ef46b585021a44115405d80ba0e7231dc6b90dad0fc608487de873f0fdc1a1838a873b1ae4178c5a70dad) (ReplayFast.packedGroup 6 0x11724a7c94f077a1b544b7494f8cee23fc4a3c059073619c42af8cf1128d252e11c8b8289931e2c3c1874b131e13224a3c8e103da046c5f049439a260e3a1dec3bd12c124fe0188ac508851c9e045893b12850ef633b890307361c9c1e183c7079607b444d88d307ee0d0c4548b730eda0ef418a894712e6016449f4947811601dc49d82110ae606fc0dd80c5030e250e3ef80030e7d24fe073839b0c9219c428b8c690f4a1bcc39d815702360e4c3068ae0877b19dc48183f716e622a43b6807701ce1924325893f12e631a43d2874b077a0d6249fc08b07ee2dcc454876d00ee24ec1088573037e06ec06287df123b00cc176472792f219cc4be85c50c960e6c5d7898b100a2d842ad864516c619240738749133631a43c4870f0cea016428c8aab02ae2a940e184350baa24d44a886050f2a1dcc393877903fa112c052845e91ef192c69583568553192c68b82a891c3192407385191922352a456c64b115a0d5a463c969082a257a456c0d51b7610544b344c9954a0d6421a84c8911f184c34189d690e3161467c483d8c0e1124289812516951e3621a877f889202722f1c4a1183115f6373877e892b082c504447181ae038c373408b92a6022c6e440938a4e1a146a0408b8126252c30a86d112ae022c46382510646177415f802d00c611c40498d971286149c3428d411295024e04988ac8927018c15a44878a4e13f2049c09312a511be1f78bfc86fb18fc15440a780d6029a118c38b04620e22144c20b084103a6074835c84ef178c13b40939b92024c47b828911c21b444ab86a106fa119e6688b5a86fb0df43f084670512238404988f7072a1b444ab8c6703da0f4c31486a104de19ec30486d5128e0cb448e883d07da0fbc237837b0ea2204c5fa858317ee34fc321446f87c21b444ab86d5128e0a24470809311ee0e542498495023611bc4388487024a370a237c6d5128e119c1058421062a33ca1bec6d112ae18a4350809311ee09bc33d86d5128e0a24470832d072a124c24a899513920df41bd8c9d0236250c27e8527090e21c2049c4710512238423789d910e2124c24a8cc1127e0e6c4638cf103da36c4132868717c2046c23383d301ce288c1488093129615f46e8894f041a18241728315157111be237894288e31b544a3446f88de1b444ab446f8daa251c4a5857d1b2e253a233c28911c211bc2388467111e0f2c36a86d1128e255c2b186a116c21ffc4e4878d07360e5443888f713b2250c64e86291b9127662498495121b149c5bb478d85122384368895708ce11bc238888f07961b544a3856316c2202c3a587ff13921f443508493092a252c2be894f0c1218a43398c9d1286330449f80eb16c626444cc865511ee07b42f482651b61130e65b878e892f041429689d719862764125825f097210c2144c8c7051223dc19d8dd885130db4368895709860a442498093092e376c335833d067e0d0448682890f1a180c4a78c67118e0e641ec8dcb10e23776080836a9bb7231c6eccc551295130e34180990d0a253c4a186d51b2e251a243c8f707da016447b8677090e130c6e4c94f0afa252a261c125065a141c6e4826f127e039c4f144878cee0cb4283891d107a124c24384951286330449f80e7178608f411d894b0afa253c314826f13c62bb418c81f90985375e11682889bab34fc6794dd38d421f843f189c9132e1aec29d86b68afb183c2be4b0d83ea2c32558c6931561374612e82490f1926c612d89b09b9f093c61e4b6f866a2dba6e6c5211369284e0858a129b97091c12c878c8fdb161452787ed0b59372629687ad10e12d6e1ca8b5a9b8f1a4c4da4dc581720dea2bec493092e1a0c2be4dc389fa250a4e5c5c9048a272a6e0c4af16a136fe2918b509b7b07340aa4dbb92ba039c43c437d939226545ad89050d422f1a1bac37d0c960dd255cc0590a320a9c55c81569b730a141c54db7872a240a6dac4a3016926ce4d981549b6719d44724db18d0e0e7a59bcb370d7d36463438a9294a7039c43e493b859a24ec1eb8db105d124ee006800714a60f5c03b8d9112752cce13d8b329b63003416688448f6b09243da4dad8d42293a6d5c60d1169369e1968ada9b2300340388a1c9b172f1c4754d598a4e2d426a8c05709392dbe1f38b6e94c726244cb8a6306ad03a6074888c94a70f5c0c786b3118a294a6a5c0e7098d351606c8bb69a7f0c6418b8bbc9a7318f431685b30b5607e45de4cfd8d4e160c35d863d0b551f5e0cc8afb19fa0d943eb8a7f11fd34ce1fc83b699ff23f436a890299fb066457d8cfd17ba097c47f4cfd86d60d8c19f87d699e3157c6354ceb8882203a671c55f0999336e1258368987b01d41764bdd867e30f217fc6bf05fe1aea536c1f900a605624dcc98f15d11c1616482e287831acc0c783ba825b1bec382812c846b0d0c34984b513a233045c4804714da1acc4dc8545078208d45ee4cd780e20ba265cc5650952142c5bc4cb7847a08ec36f4b33869217341208b32827f12d44da8d1f03ca1114002813e995b0f5c1dd4cab8ac203ac2548509162d249e0c78926993319a42ea4c8b80c205aa5fec67717f9290e3418a42978b0c645e24ba5872e338a381c00d174910a621487029837184c60d44518abe1a8435b87ff0a121e9c25486750b0a201437884c510121f142284bfd980a2ff262ecd331931)) (q (ReplayFast.packedGroup 6 0x2ea62ba876c963b2c4c26f843b16392dce02c85110c960d5c3a4870f0f12055c2758ba68f470f0c1e583c7113607b4469893b11522dcc65f876d0fbe15d43d14a4d868629325a3c0c3021d2c86374845c955b138c220843b0ed623cc6bf866f0eda1724219859915591dae1a2876a963b12dc3b64b0d819e02444c04ae1808e012c28042f5808e0bd2226c64b16190bd60248388819f033c368809112f5033e048844d019e0bd43688091028a0d3c322864b1ab6258c5b1889d138a235217ac6d105e92b160e68158819f1b440674aa5886a2a92067c44d0122051432486450ce2217436a8d6d019e258c07385170abe2de41e381ed07960b5444e40cf90ba19c40678cb115732ae44bf42f5920a19ec33e897f05ea25b2067ca190c260a04067444d812211346b649478da225d2226c6d1089a024432488bb120a19ec4bf851b128e258c0738af312f61e843078a430e022ea24a3c091120a19f44b6867b12fe147c5df897a889b1b4422680911a8d1136368844c9267046c13283e10711113604888bb089a251c4b1444d8122146c02c839b0b4e0514338844d0c0a1a6c499849b12f6252c227897f0cf225b425a8cc117122a042a287831a162af621a8460957319e44b64933878e0f2c46a81ed113a24ec1fb88a912f62dcc151857508761e8c49987ae889b169c257809112da19e44bf86710d3a21740a2844d12f52ab60c685528bcb182c32583550e921d1c3c486ed08be17941524aa58aaa1392540c6450c9626244cb89c089a3046c4e8413f896a04fc28044598cd213442ed414d829a1162539c34b0029295e5c182511199292653984fa882716cc29d85908117022c2094a4181162ab249dc08b127528e60458d64920f022c483434d81160d3216ac08b05a928760458bd08eb3022c3ac49df811635d20f3c08b03cd0cae045832a9067022c419479181161e42004c08b001100460458010926f022c49b473f81161cfa422c08b1089004e04580129343022c4d049d981162d1a059c08b016510460458410934f022c52b499f811629224a7c08b1481250e0458b1c91ef022c51c48ad8116287204ac08b012915f62be844a914b1abc1a48b20832f06d40df854b032d20de03b82e316f600cc0df47a3821210f427243bd84ba10fc2ee40918cee0ef4481867312fa024445c82810cea25ac0a28671151a12644bc463d878e0e7c0f644998c22126231dc4dd006a137a1dec677077a024445186731b3e24021dec3bd0a0e024433a86730c7622dc4b4851f0a46257c4b880e7011619cc32486450ce2157c5bc83cb078e22640f683431afe0b5231dc3bd012219d40a286710c76148c6df89df116118ee31e863b0502184c1de86b9028a19c441b8c1b0f460a045468321183a18e42ff894309f20d141c489a708e920de07383bd0a0e19d4324864512ca157c5bc83c70e8b36c40f6463d8c760ef40a282810c2619d433880cf12b22a3424c895c8c77022c1de8507012219d432486450ce222c4459851f115e039c2af8b7907860f2c1e38881114a227c1a18db107ee35fc143832b0f2112662e28b11152e3362067c51f1b82033a1dec673077a02443388152877b024415486710d390bd630984ae8553184c30788b482a722dc6a089768123054c048897884ef192c11ac74506a902460a9867312ee054c33b88ff052205141cd83bd02a609dc6d586b90daa12bc427892d12de08d428d849b03da0f1c04885551602201c40487870f8a16ac69c8dd4812319d435c809115a622b213bc67502a6259a11ac51f1b620fdc2fa823482a7054c2aa894f03da0f1c33982f510ae24d41de839b0cea192c580880b100a1d2c3c2899906aa038c06f80d70476226c36d85710ef225cc28d844b174d054e045839b05ea0ef433a84c1090a253c0f683c712d618ec4b9851d11ee1d1c37687490f121d044e484df01aa342c21d8441086a0164339897d0b8a19dc481885712a2192c338860d11a60aa42e98499088e012c2fa845b024609dc0f5899f02a60ffc5f644998a3a2744540804702761db409187df050a1c5213bc60d0932127c31e86410b7a30bc153857f0d820fac1f48276855318342e286710bae08e415482a50c82099455e845a8993138c2ed80d50492097426488370fbd255e20d838c8c77169c17a863a92a7192c2ea85d7086a08e42308ad306a9253e33982f512fa171433a83bd0982121433b890312d60e6c322864b0ce20d0c33786b10d661db44a785550aea226c1e580df14dd253e21d85c50736137427185070a3a03544b980590992226c08480f70fbe1ed446944c98c960f2c0fa8b0a85eb0ef426086750ce61ae40a286450ce2132436a894b12d225c425a851f095e113c28d89d119822e24023857f0a9e151465388c709ba226408485d105e9252e2e2860f177e12bc6e0844d009217fa264c6730cee19d41de890111f6183c25743bd8cee19cc1de84c91202257c4a38c8289930ef4264894b0daa256a4a5c4c912ba132435c83bd0cea256433b88f90a360e6c32586710c1e2efc52184f9088e2f845d381ed0f160f1c3a5894b06a913261cd894f077a171430789530a2e132435c8ba91485132607386490c9613224a9c3bd0daa19c433b83bd129e1ae43078a4316a2111c2e280e7073623f402c85190c1a2efc27c8be103da26643a487891a2a) (ReplayFast.packedGroup 6 0x24d44a8864b0ce2260433b8675120625ac09b829b03da1b5c292821704ee05bc0b98cfb07c2276406a876b078e01841c788b9050a1f7c07980ef12c2226c4d587ff10160c0c3a58a671662088411e8c1a8daf033c36b4821809a1e8e06a816a8d93192426284c7086a035459e85d884ef21641c683890ed60a1c67d81db8426080c04a40cf812219c436a86d1019e1b243cf88411635033e04886d1019e09dc0ed852710f109de13b80cf0da219c434e88210f461b4436a813703ce1c746c8838911c2106c67d4821812221e23d1c8ff0cee25ea14fc02d08890a6e09b8be084ef1b4406781db92ce19d44bd40cf81221b4436a86710c1e2efc28380cf0a4e12bc43f8b0d148621cc22384f90f462f844308151078e21dc30686710abe208424d8701152a2f2c14f829b04ed033e5df860f0ce22c644a980cf03b5115e3c18456994f095c12287de992305bc0ba813500c20252410c6490f422082641c0090022004c3d94c658ada1162629c60f199530f6104816b183b03ec07787de9837191432583a302f605f44c64a97826e19c4140838f0cd61dac54b8978924f139c4b08485124e148433784e102061daa53ec4e70abe2584242852114f9249e4b084850882249a487c90f0d561ab422c490f8b8a2164220843b0ed619bc25b84b90eda303c142890e98330a142ff44119afe10444a7406d84ae01b401c46cd8a4e1b325f3c8f308b12f46325835706aa007c06e8c529753145428789589673016c0ba4b339afe10441c5838d050e04cc04a48219042131258dcb1b0ce619dc4804b19963219dc33a88fa961b21fc33b886695cb017c1408389071e2fb456580b302d52a5e3088a969573184c2274a7d8aaa158c26f80ff1135246609b8919095d254e43f867510e9252e6328b60923312d44788d050bea23846c848418a4e04dc22781e68f3f2ae4339867512d11b2643f867310f5076e6ac8a42819f2efc296894a8123024406789810da6033c4bc8671019e0d3c0ed814f1b3a02444c0863d12e6254c32486450a361b244b080e70f3d1b264b9840317ee146c24d88411136113c0a28a7d0d922462556c76b0db21f7a53ecbf7096a25cc338840315420514227851b0936288c3ef84411082226c48c81090d561ab45d484e2908319140fa884092a7076c0678671028a0d3c6ce814f012226042018be712230a041c5834709311e8e1408a8d0931076e3d181da87e303dc1f8490f8c66172c30145e5878e2442182c3c7121d076e4a981db019e19c44b9896101ce145c182897d0cf6240c31e85e4860b033c4a9896101ce25cc28b83050bcb157c59c4305819e2c344a9896101ce25cc28b830503b6192432583c30bca31a41e3889b0f4a07b4469874b07fa2ccc65f832306b21f7c11c8c3c85ab0b54024839e92a7033c4bc8671019e076c5e8897d0cf6240c586840315422fdc4a986630cce1aac356838d08b204ec3ef82570bb5254e0678973161a2f445fb867103b625f433d89030c7a113c20181451232226c06f81f512a5246633884b514fa2a8448c825702122ab42b685750eda171c2ed49198fbe03dc572463d90b20f2c48c863d113609f41954bf792d619e44be4bed8cd60a042ff8d7911c12f465e88be7819e25e25e8c5c503b618440678ba78bae2dce12888d2963b347c2704b1384fa0252572c76b096a19bc53e88f30b922c4c3ef85750ada00424a9c4b5089e254a53ec859088210ec091866f11e617243b6842d0b32288a4a9c51b0c9619c41ab87490e1e1f140aa8ae51a45249e3b5866e91c30d1c66e41db819e076c45c45e58c92192c2f24821886a28da0edc1db0f471b4c58645e58aca0f2c58b44eb802200240098014899308e41524459888210ec23c8011002610b2226c011002600243e341db819e0514324897303b6130407385170a6e01642af8c6911c21e84378811b0e021f0424d8ba70b56111c275857f09fa25aa182c6490c961abc0f6855f078e2c5a16fc5c90cdd076e067897312c2076c02c851b096a02444c0897905be198c35786ab0d5a07b43b683c7089a226c469857509910b7e067897312c2076c02c851b0c1a126c0488981028a19c416f844d1136234c1ee845912fa186c33d85e5120608e420187a30fea1db42cc86cf0c6e0c1418582e48feb10ec2ee47a38b8e254a22cc4590c8a192c2e287a30aaa135435b880b0e9629f42ed47a38ce212d42e2866f0bbe033c02c851b08b2126c322860d11a6113444d84e710ae24d44a8809113021e8c264876d0b32154c4938177031a07b43fa80d501c6035c4078435088211843ef8783043a265c36f8d268feb146c02c86450c960d5c58587410e9207e40f883030f120e941d18ba705ee1ba2264c0cf087613223d1c5c507ba033c04889810fea132416582cf088213643ef800b01a20cac0dc44598c1a126c28d8059096a19c454087090f062e9c2308447086a27445f384e085bf0f0c1e583c7113607b446983fd127632fc3ef84410212097403a80390dfe01a20edc145019e14d44b5897305be076c4bc42df8122033c4c086af0d561ab40f6876d078e208406a8b7283b7033c4b98059028a14d4048898112d619f448184030cf225f428886710f46113444d88d307ba2dcc06a8b1d08ee18cc3fa86cf0b42076c0f081b5037201d416f876b08b223ca58ecb1d0ada))) (q (q (ReplayFast.packedGroup 6 0x2a1e30a8a8696772cec4494d1d9b2e23ea659ccb31a15345e08d8ab684eb087c13a4cab81ba32aa68ac48f091a1b02689c27b0bfd0c7618e87049a2326744c84d058d0a10542278cc10a0207946764cf9869619ba66ec5850a1e28ea59bc99513922cdc4014cc999921afa668c7ff0d6d06561dc8195077d332e39085ec962318a45884cc3982e342435e4bb781ba2eda0cac1df03292fe60808bf8897f0d2c25f4cb196a233ba657c34b031630d40084cab895a2c5a64dccaf06ed323e125825f0f8d028605085b2985319846d04c1b81d6264260cc45909c52c362ff85f9044a0c3a01cc075037e06d401c854b16192fde222803709c12f466a88a76841b0b241064ba78a122582588c7d1139217a43268bf494630a043488611162228c25abc1030fbd2cee6cb889883cf04dc0f34a439b2e232a276c187148503a6074833309d92cce2b18a6293ff0d0c4ff45578b06155a470c66d11c22ad2594c21f0bd52c6e5b48bf4963303ec07780148ff310c43fc420980c208240b54b1385ea2c4c1c44ae5894e193c61485048cff159433f4a9781d632ac3288bc0950325ac296895894f30d0c1dc838b14eb0c1c1064a4383fe06d24ffca4313fd29be005818b16ae0252521c393045a0ee2519c19703be06d24ffc39307720c1c14549278ac203ac5a940e9996e03a2487c5851a21010e01f8043167e211a074c0e906a922962d185048f471a4468e477d81e204043ef47278952204440b898f0f2634da36dc60f14851b5e07780fb0f951b263508a788cff03ac3508b630cae2de2338c24304a61f7a325cc45191d16be2e68c1889d301ac6d988ee853b113c4784277826e14844788d05085d08ae35586ad0025033e1408ae5045623841c74091888229d2036c281120d01ae0678979019e01b44be8673130219c4048887d0cf6240c5fb829b03da0f1c2018137071a1dac333866b07121b4c4b988590c9629f44938b01101620143a5871f0de209dc0f582130416080c20e841f012a226c18380eb06b6280411c806b05c6234a13bc64919f6141c57986c901aa186c158816a80db033c0368978838f0a0448382bc80db033c36b86d312e60a742af809110fa1924322806d0416226c07583cb0a2a2de2036c5c5019e1b5c3698973053a157c2ef809110fa216432486450ce209dc27386db0a0e126c33f84e909f2057c0b281350262229435b8b791016201440480eb0e961e1437887c51136131452285ab086a071c2d788b90c222cec115809504f601b43ef45af819e215c49a8db70b5e2f4402b8725165113a633f849b09ce157c04880cf10fa192432284e90d6e2de44058805101203ac3a587850de21f1444d84c50b5610d42bf87a3019e17142ef809110fa216402685af1172184402f8b3b00c2267c04a81e9030a1f7c12285dc89d30f0c1e383cb03da226c1fe8b1b09d2167452c467f89ce157c35c85df0122033c43e86490c8a19c41b68a97026e0a6c33f88b903da1df41e38b0108962de440280d50f0a05ac0268a948db71b5c36980cf053a09dc4b9855f012221f432486450db603543938135026214545bc88a5878e13a41fe81ec8e4f1b5c06786d312e60a7413b86db01aa157c048887d0c92191467d851516f20f0c1e383cb03da234c44d83fd12762c6c3ef46db8ce2033c048887d0db62164322864b02ea05bc09a81310e4e22e46db8b631136234c39f83dd08420ff44cf80a9032d1c9e2e28611167632422d7c515019e215c49a8db7152a2f443bc844a84ef171426080cf12e614c413b44e987860f1c1e5842103da234c393889a84ef033c4b5867d1206100c048887d10b219143388277025e2c9c274817501aa03ec5e083cb113513a6099805b16a22ccc04a83810c6a180a14ec0cf12f2033c4b086d70da625cc048887d10b21914338829d0a4212d453e84e903d6084c10582030836226c04a83cb0c6a1adc40487c5114a126c2d7857f13fe1b3c0ae86ab08b21382452c6ad0b321b3a274c0cf0dae1b4c4b985c509d222e43088ba689d319c4067809110fa148436d8a7d0c8a192c2748db701aa03fc44d83cb14dd1b6e201813704ed13a614880cf012221f453e84b50a42139c2ef885910ae24d44a886450c9605d40b784e1009a04dc0988435088210b44818db700ca0874452849b0c1a025c0f683c716022c6454087ff101608f43c183030e96116c1ab844b0ef21dec36d83e501760e8a14ec0cf12c21b5c3698973012221f442c867112d619f44818403053a141c5a8890f14662cf427488b9050208aa59ec2130406058c04a8287071113a606788d3012213a443e4a3382be040c3b5838c89d319f44818859134207b424d84030b8a19c4519842107ba226c2b18abb100a20243c287c50b5613a454a804d02d604bc4208b278ed636e43ef4a3390b21cfc0998a3302d61dac01585da853b1b5c067867d1206100c2e286d312e6024443e88590ce209dc0998b3d053a22e43088b2701162fb259ec40304ee084c0ae8b330cda1dac22084e0853b0244067887d0cfa240c338840304ee04cc42c864b0936143c46989a10e7e07b421083c707ba226c2b18abb10162014404874b0f0a1f142d584e9152a01340ba80d506ae0a745984b1b8d5e32fa58cc64b078e326c5804b0d88fe15da4a9c441108309742ed46d78122033c43e885910ae) (ReplayFast.packedGroup 6 0xaee11c804d05750cce06b8332954f17145534acd8aa22b32397c12501ce0cb4035879b0f4a26543d3874b0de6369c1bd8b3f06b2055c0aa886905f6027c04184490e5e09d2719c31706321bea687c4bd026214025a0ccfb1a1d11e622284e1000a2d0210fcdad079620444cb86ca81770be400f8a670746088405d800081730be400f83e714ca2dbc53380b9043e000214ac47900260024008842d0862137213ac29504e938c600f8353135d36462938d910cda2ad2717c62b04da17b2716c0571a5b0c641534caf87ce3322628c6a918a106a622481a898d30e446964b99821211042724a358d4a26a2501c05503f20562252c33b09491fce0728b988f63182c65747a9867e28d2111c55f0cee1a842c284a910e2049450187f307de0fb40fc87b10f521bdc3ab898f18d2039411146c983ea1b226fbc6b11bed2d0601680ac88af2d0422b4e2b86320c5c4f04aef931e265c5774e298f5a2562713c6b10cdd38962c284f29c4724ec03b807100ea22b43fc87fb1c430f0449b41cb87d60e8c0e586be9c3f0b4442282e89a670f5c19582c91a6535ce6b985da96cb18545b242d385a60ee270ec6bd03a21aea17cc3e907420be435e4e1b8d0e275a70cc51f1a1534263e889950c52182413789a48d830cb45b143018d761b041798d0882e300b418040ad815a05c270bc25f049610c270ac1d70281384e0e78802958b071456240bd817a26a2708c4cf19312c260928b0898cb138463284de827f147c2578d41157204fa36cc3470db1283e5078d229c1f2c044ce89989c1b091415b4e0b92b6147c4b24427884e109404e893089d715d42b684ea9c131e3c3518d269c0f087c11f49b393662642702c10701ea1eba640c107190106f60de80ab037136f63c0845c823f30bc153826d023d337e0708cde8617188418586369b7312ac2634869838a36f2111c869066e088c37e46479282191a4d9c1251365279e2a889e68c8f249442389e08447191c111837a986b1a8c6dc4c058d423012240c6b1186900c6240803099eb33d42eb4e0392761f1a700c00b00061f9a608c75b074121c609285110b0a21c25f5c8d11276307c3e349bd8d96037c608487190e22b6c4de8bea9bff2efc2274ad181be2b441ae4dfd821a03e43ef4dfb8ab612ac5bc420d868608341c64b81970206d2570c615147a095463f84d9021a03e421985d887231a1c25a8ae1072137e6359866e9bef1acc22c46ef8b1e1bbc3db4df58c0e183445b4df38d0a27426f8c57f198137be65b80d717210836581820c9bd337a426f4ded821206fa6f5c0f702120052664c9c9132a1aa46648a649aab18ec6aa4de989ba18ec07b842c9bcf147c342813e9bcb146c28989649bc70dac1b1833f12552d5e0798b569bc320643ab87fc9bbf37744d687de9bbb110408184e49bb700dc21645d189ba17443374d9f8cca1ac4359845909b9365631486a10fa21f543f088130c862fd424f8b689673040c59c42618882098268ac5750ada307a64dc10d01f21f9a543c6871b2928a60c583ad022a00cc57b469183161f1a0e1c1c3180e19441bc426b93922654316826b193507264e4899503960724514837885bb11ac16e41c78d22071a493c257150d033e34880ce8a131424493490f8a12243a208c68d0821330e19e8d9e85371a4c14d4be99a2a330a59bc06b166d0b7604382dc8cb319f432c47278a1e1c9a4dfc673137d2b962ac8be8938f19cc4e349118c922b92364c3cb0d9118f6346863c8f231a4448842f585ea1e425d9c3ed1765334e33c8cd2962319cc5884d1b8ce6346a33fc3cb0cfd2a5e1e58a9694df0f5c5374b278d222c9a13bc4b504ed033e30880ce979319e45e445a9927616a26c9c2571b25357633a8d5c9ad70f1c6b5492f80d624ba487c675121d01b6348806c97db19845f649198a4e24620a9c68702a52e960358ba482730d1c09c4c1f87ae307a3ebc3db0fad322e1098c8a8f6b17243da480380d6200a3fec06b0ff935d63498d749a271a0c6894a4d8d1a29322d7c6910b5d375e1838dd697bb0cec5ee4dd980c20ad26cac69112f9336606e833386660d5a549c69315252b2e30a825519b22b2c6ca472384aa2f5a389c1810e261c8a6e8c78908b932f639982a4841b0d0c1c58a79076e1ac41068cbc985b30bc6164dcb8d6632fa657c059054d30464ce835c939f30144e78c10983f32bc35880108d87039c3618437183d372601482b4827304e40c280d2955b1a4c5508aac95972b2c66c49f3956e2362180c30113e536ce30a8db29b8701840ba4dbf8a5e2efa07ec24d01f936e62ad86b69b67289c6a04cd38a16112459f8cd30bd919c633888b884a736cc126824304a61e5a6d9c89f04b2091c3cc4a5f8496297a018c031088536865d8889a9acb234c6b2889a9b3f0f5412d8362825b00fc0964d77941632024dec9bd145135d625e813b09fd359649d8bb09a9719ac1b247438d66063c46283ba8987145c0738bf11a8a130a050c0e70a2e157c4dc87bf03f202843a14c1f9312298c1ab855b183d35263098281056d351e2e385d6937326244dc4cab866632aa446c88d06a903f607e8d489a6f10d46bb4c198cca1acc3588c1899cf282c4fe8ce71bba1eba695c0f102021eba689c6130b9a344a543c007150d2e3e5c78a669a3718a43e889c91a350ae6120827b0571)) (q (ReplayFast.packedGroup 6 0x1614364889912ee27144684691815a21ec14688eb01ae038c062897d13662f8c368897f118e1614701894d1262214c14881dd1bea245c24d80590d221be42ac8d3116c11be63c7898d196e30bc39b8e348d23161435083170632276c31f8559193a278440b81f118dd0776056887b1c060a34475897d0da225fc06289b317c6231c2c286c911320f4c4af885511a21a4420f8bea815b25f40ee895f018a14b426f865f094e19b427288c71c060a34475806b0da2275c4bf8c1b015a1be43ff86cb113225dc10588d10c2a2e642e981750dfe019237cc5850f4e27242778ac11b5902b6062897d051a23ac03581dd12be14b426f865f18361b444bf86a113ae181425384e5086a26b420a8e03129a24c448080ad065a013401687c70936087423087810f0626a44cb86f91a4d07763a181dd12022a1c062897d1836157c7018855089e126c46887ed122e38ec40487c50b561b442bf897f08a224344b447ed9b622f841fb834313420f4453a812f04162a3a3a1c1dd120203144be8c1b15d239120eec0c512fa306c14688eb03ba2264075886c83bb3464105828d11d603144be8c1b0e860e5445b832d0abe380c42a81b902ee07741f081df1ca6022c35b87ff101620243ad86d113921f141d1897f0fda245c4b483f90a4e32420eec20b018a25f460d885503ba1b440b7897f0a4e392260dc28d11d621541e183cb078e226448b88d104162cac0dc88ad030e1cfc2104743851a23ac2af8e0312fa031460d889904161d0c721845112d21d3c105852702de046c0ba828d11d621545328803122e0f841e98421037e0774057802700c91d0e2af80c5132e34645b08e3b037e25fc3a189169c7b33844c84c1b81d6338460d4e3b8abe28aa701c97d018a145428788c69bf7093c18e4da388720084011835a8d230f5c348416383b6058c50d41dd837210840ee808a95d3215434981371916288450d81db143a05ac02f87c6818b03144be429d835634ca089c28d11d6257c14e8e42818b03144af811315d21a8e14688eb078e0f2c48b86a311a12ba606a886d90da1a84721486d8abe145424d8aef0f7e16ac2bf844f17822de44b48b93094e149c27d46a39132178607780fb1c0515f63518dfa82270a34062895f01aa23ac498885310f6044c4d985170da225fc2af8e0f122e234414e857d0f821f944bb8c75147634e44e28bbd116e0c5c679457d972624ec43d85171366035414688eb1262214c4c587850de213345748bb7004608e44bb857d116e0b5430a8323057e364c6d182b68afb08ec2be8ba0853b359c37889d4818b031414e851b10f50a76062850f0539031606289170bc20a341e388ea8bc325f4436828d11d6031448b832f01aa0a744d983570e821d2418189c90e1e1e2436889b310f625a428f828d11d60cbc2d3806b10aa25fc35482f9180238ec45b81530bc138ee5dd86e917410a76062891712d225f45c980d5051a23ac07f86d11132275c4bf85631576383c3ff89c91c7622dc1ca829d120138ee4b4851f17260a34475806b053a2ae448089b50afe25c2436c86d12ed2af666e8e4290db126c4be80c5122e0354436887b1c76226408480f70f8e26cc14688eb065e0d5c3a4878911a2272c12488b71bea30c402c8abc936721ec14689b29c7721ec6f6c1f5184b158c55d880190022afa436c97d018a245c07f88990da225fc2c285631576200451d40c591a20a344758ded10da03143e382cd184a38ec4808395116e0f44191824105c938ee4be82cd06921a1c1e88be107ee2a3a612c97d1bda226414688eb10da03140878563079614b43e3834901aa298c3df89770492134c2e48d9f0cde2e4c66e809890db37b444c80d5020600d443d81f5051a23ac1e5856312fa38644b4851110da26ce02e8e4290db0a344758a6313661c24480815507ee0d0c3438c24818b37b444c80f310f6030c062834b01aa0f44436897f051a017447583cb0d96202c3a5899112020fdc5124ded821203dc701444d92760f7442a8d150aea15b43e3844d00ea387a348c93b037237b43484e35865e0f1c1aa49bd879626f2706cd15037136361e983f7051135a602f8d68991f09e47064c6380e201d403b88ad0f8e38dc65f4beb865634cc16481ad05d12b4625a852109bd2b2e19783a4934f146c02c8ad08e8723441eb885500ea01c403b8beb134e1d0a135c3ed04d5279601580b492e31aa44f244c5898a16fc6c6428d9c8225dc146825b11a10a364bb8a7f06d60d8c33583410f8e00d42ec8e4712ee29fc6478e3b12e2257c71e8e3f18c60a34565897c991f29fc4e68c8f1c69328e65183629c6b38d41b54e538d4a1a8448b83fd12fd38fe43d897713fa38fa728c33d15912b2e0a28c6312022b2c45b8e4f87322b0a726ce3b12e1392e086836a9c8f18544be4e3d92ee226471e8afb191d38fe6478a7f1c7d38ee36a897c98c7318c4be4e35821a1f1a269c4d31c69318e36a8971067639041b28e3b18c629fc4bb4e3b867639041b18e4713fa38ea724c45112d1391e0cc8e4712be0cec720836306ca00cc343887b0222030c5f08c7b122d391e19d8e4106c6273471dce3b11a139164b484511c871b444bf4e4187b2234271fc36b02021f1a71ec36b06c60cfc6314e3b84b2091c3e34ded80ea37b271cc3d71a6606ea71bc6b30d62113271ac6690bb5) (ReplayFast.packedGroup 6 0x17f62fe80388bf717ec01c45ff8bfe00e22fcc5f9007117be2f780388b97172c01c45c58b8a00e230bc5df0c2d113e2ef844e8c37177c30d46918da21eba243c859009601243418c5286a30dbc243884906a2209442c800d0006002c00a846d0da22164047804b0092217431c8d9715222152243c8590da221643428351104a0dbc046804b0092011402389430d360af4191882886df1b5442c435190b21b44236846b10b2023c31c8351090e0dbc42a860f10a10dbe348836f10391a4642e88590176023c0468085009600ec0068003008e002c1cc88510f5a016442486850d22141c28f85230fe200542d1849b0a0a319c5618669094e26143dd83d30abe31f421a85db04722f0c643882c8d23216405d87ad10921a14046804b008e1a42243c08f08da18e41a8846b10b202ec046804b0092003402385fd00720dbc70087ad1092214434284870d231b544a1448790b202ec3d688490d0a01641cc808d0096003400180470016141c29180150b46126c28286691932175c21a823908c22ed4089436f90ba2164046804b008a003400180470016287c00a85a31b2e121c42443518096012430286090bfa2152146c55b1b71087e24f864282a706840ac411380b22e2a05dc8310176044c0a9882d078e0a34424883100920034001804700160e24201885d10b2087c3f884510daa213210fc831008e01241c4840310ba0f8408983c7065e01ac3528045107220fc006800300161b5400a821f149e16143dd88191022205c51f875b132e1e4c3e28e0107461adc288853f0c9613bc2588da919190a36418804b00920a3440e8d9110b10a360a9883100920034001804700160a341c4885908061b5442e805d00290a36006800b00060a343f8811302a620b41e3806b1062012c024804718461d044e4838f071219b41f084030a0a318442e428d8096011c4e8851f10b1054e418800317ba35fa089c831011e02340428049008e26141a1811307ee0e4a089c83101771a1c42c40ad860627243a5899901760d52034c1a3131203a43c740399c9a00e403489b312f901a614688eb007201a44808395116e25f405685550226257c4bb809312d21b444bf8cdd0d420dbc3de4113889e044c4be86d10a5a02b42d38969172633044e8813519d9044e01c828d11d601a4480897d0da225fc1ca88b7015a1554035858519ba1ef44e4897711a225c41288113122d01a64be80ad00d2149c4b4855502a61efc55e4153815a01a429685a70af2257c293896909520a34283868700721554475898f132e131c5808351122e1adc1a18db117c20fdc45482d50d3e29d409786e080d301a40a9444d8c0a1a72034c44f051a23ac1488687015a15542d3885511a21fb448b83c7160220243e2806912be1b444bf81e71c9101a622780ad0aaa1be201cc855007221ec226897d0d4601a44808a870fda2342034c28d11d60cb44be8069015a1554348898b100a2d84721469180d20a34475897d007221ec05685550b4e0d541ab88d104720354348852d0da225fc5b088090f8a33744b484b51a091a4635183d1007221ec05685a710aa15e434884ed0e7e0bb2351c97d00d202b42aa828d11d601ac4988853122e0cbc58086a51c1e1ffc4058995060627243a583550d4602e472146a3851a23ac48b80ad0aaa2c0440487c512fa00e443d89010d46113c37cc8f1157a25a2351c03910f625f4034828d11d6245c05685551c1e03544af8b490da225fc22889690a4e2d3a2f0c421062a1cfc099816b15e20e222cfc6a90175131626a84db02e9113622684c512bd11364bb828d11d6113448b80ad0aaa2c0440487c5007221ec2d3897d01261b442f085450b3d13164bb828d11d6113448b80ad0aaa2c04405874b1c6a08e440286f10d4a0cbc034803910f601ac28a897d012618544b484a9098a1fba226c44d11a1178605685550da225fc2278cc119ba25a2226c03910f6044c128897682270c8c1e880ad0b4e2154176811305ca120c2bd82c91c6e152c0ed8a8b14121fa46ec88ac82270c8c1e8820b092a17843488b8080d300e443d828d11d61a8c05683cb11320f0c10583c7122e234434881b50a9613b449d818b0f8e215439f8691015a169c22682e905da15dc164802b08fa02d404a40398a3601a44af8039015a15544be86d112fe2d8440487c5015a15542278a3b19ba15fc660896880d300e41468be311d500e605683c3051a23ac1e3891711a20f2c44c8691028a169c42a844d12fa044c4bb80391c6e15dc2a588a91a6606d40ee83bb077e10643f48d3d094601a20eec66b118a00d44204039815a0a3447588d1079622641e38917089a257c4be8b9312d21b441e18691028a169c42a885308d611fc23e8b65116e113c03480390cc619942ed85d504721a6c5e18b89120101a620d8419115a0bb405a825d00cd00e62278b65127629e465f87c704ba0ef454f86ff0bb61a6c20f80690cd2347c01c40c587ee0d0c1dc40ad818a0a3447580ad07860f2c1e38899122e234434881dd12ed1a4649d885518c5077649d88551b1206fc3e3841f0656097438240ad92fa1b444bf86a1051a23ac05689b310f6380c062893110a62f8c46386f9116e1a440ee891700b20cbc7078999161615643a081f903e2272460b8c9c8df302b443d8e03051a23ac4be86d112fe03144d98be3118e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c140b546cd8d0e149c6ff86cc9453181c2248d7a93bb03ac2b28b168dd7172421944d3909212963e38d590db5114e6b6897286f3225415e820f07f60fe41e9893b00e2114c1bc81b514de0eb400a8af716f600ac6da4379912a24ec1fe8975057a025c1fb88fd07c2310c58c8deb11ce21dc4ad89730dfe0e5c19680d50d4219dc494884b047200cc1ac80150e821d2406180c9132a27244cd837915b62f1c59686bd039e25945c9857f182e13fc2838c0888a7225415e80711276083c1e981bf12be310c58c8deb145108ae348873f05b6061c4af415d8f8e277445984a501aa097c473806b109624a4304845312b603fc08180f3112a00541e585c90dd623f434388cd0f6a134c227866f156a1a7c115896512ea177c0a8832f02ba0994394838b05820f845c78bc682bb18a422489c70bda0f841f4838d1b2a057455146eb8f8e097c4738a41011e07b43a0898b132a20145ad83e1119a2e1434f8d011b3d114e4ee88b30f8e182406a825f11ce01ac58a8695089e295c44a83cb0aca29e447e832d072a09bc0478b631c7a298c375864d08a61f4c2f54a7984be239c1e58d6d0da21a840f38a759972259252bc8b31632295c47e88cd0416214437f873f14e704cc5a04a57948207b449d88cc93bb36cc4b744a5894a27fc0a880c7002a0d1447e866113ba29044598d4112dd290612f88e7072a25bc3e38c671ad92776335896f0d36175a252c66b006a176c4b7425f894a21dc4ee825f06c60dac0808a4084bf129443b89dd13fa097c00a8a7f12dd097e12f896e949327f4082852d06ca0dac336833f11ee13824f8c5070a4e2d4c4b247238f8e356443d44a593ba25bc252860f182a328a252c9dd0e4635b425288fd0732319c0f68c1513ed12964b78a7f0e460a443438c1317ae129401980c300291c8e459896f0e4627761ec88cc8e47185456489f10e46364c52047038d0e1c0a4a6c4b9129a2772520c33f0682005251fc66d068a0d1c0488014947323dc6c14a3780c205ca518c44f11e1287e15e83ba943310640458a0d82660e224ffc34914e527d6099809493b30f141ad49b38daa239a4d0c033021d267e55f8ccf1741127602a849c930f0f2c36549858d0e0b524bfc7a70fa235ba0cac00f059a24ec0ca497d8796037c68886ca8d9316143644977950e0e4a2f0c4b50d1e19ba001c0030bc1077600181dc8bbf000c2ef41638006058a14ec003053925a60018bea892f000c24b495f800638e24a7c0031c3d25360018e169287000c699491f8006388a483c003195d23de0018dda91c3000c57048c5800637a2456c003199122960018d548ff3000c3fc406d800601b20edc00303b521660018c9090a7000c42941c78006071a067c003019d022e001808a90a3000c5204845800628e241fc003120d1d6600187588657000c19541238006048a41cc00319991cde0018736906f000c60747fb8006231239fc0030e7d1fb600187fa885b000c2164433800610ca239c00308e511d600184748863000c218469180062112234c00308d1121e001891e876b000c4d043b380062762059c00301650dbe001899e86a3000c4a742dd800623da15ec0031159025600180948177238409b8cfa811f0e544c8408d8b8a183c2ec408584f617f2025c1330a5a05ba024c00307ae11f403a8187035e1cfc41b82ed130e0b241da83b305ba0252023c589180e16b2022c69b105100ee3498ab5026e1494452403981be00361e589908017292428040038016000c0068859007600e4348403b90b21a6c01d4039801a000c005885900720dbc00a808d0096011c35c8d970fda1f2a01dc00d0016000c01d8049008a0af41918796807700ec001800d001602143e5885906de005436880bb0f5d021642c804b008e147c6f9403b80060034005879906a2023c046808513ea110c1b78859011a012c0068003008e002c36887af00761f9c24387cb0a4e1fb63428942890f0034001800b06de005405dcd97007100ee00680030016216436887af0d420dbc00a855f017619dc24d8515011a012c41c883f0076011c1cc82230f6600e43e586290d0a27bc4a1857f0d363264282403990a2121c01c45df8bbe1fb2185c5df061512962ef84a492632a9c01c41718bbe05c2213c5df084d08362ef820c924f363c01c46b58d6a00e248ccdbf0071245e6a4803885730ae401c49019a2600e2475c5df167523462ef8926918f177c53c48b7946200e2454c5df13fd22665868038911f32c401c46db8db600e243dccef00711e8e3d1803880db01b401c47918f2200e2436ca57007121765f680388f3f177c3cf4855964e00e2429cb3d007116be2d78038838f071c01c40cf819e00e2426c91900712126447803885530aa401c48418bbe29d2419ca190071126624c80389063177c6c5482d941a00e2414cbd50071209651b8038903b349401c47e9952200e23e3cbbf00711d0e64980388e6f20cc01c46f9970600e2370cbcb00710a1e143803884ff09fc01c45f78bee00e22fac5f5007109ee13d8038850b0a1401c45f38be600e231ac635007118ce31980388b9b173401c4281850200e230cc5df0c3117c62f880388c1f183c01c46898d1200e2347c68f00711a0e34180388c23184401c46138c2600e2351c5df0fd10a2e2ef828a8c6f177c31b428f8bbe0a3a301c6030071) (ReplayFast.packedGroup 6 0x2ffc62787470f0e25bc1168877094a183424f8a50845b256c0ce89750d4a075407e88b3128a24a4425851900b218344b9825f11ce01ac19783c716c631ac07386c31616308c2ad87090e662044603874102ae2ffc181811b0dea0c64716864b045a09941f0838911f908b63068c230e8226540358c590e8e1bb43a4870f0606039c1978bb9047a016428c8157185e0a9c08e86dd188d086e1e38e3519b232da0f3c8cd127601d40388015057a38820eac97301fa22cc12f88e7072a23f4343839b10ee23340ea821303b60ecc0f3895b1ada08b44898db10bbe0a1a0f3c96f01fa22cc4b9825f11ce0e5447e839b10ee075410983b303ce214c3e341e792e603f4459825f11ce0e5447e8687073621dc0ea820b112a03ac1e588cd0bbe113c48986a514ea1a1c366852703cd07560ea897301fa22cc12f88e7072a23f4343839b10ee23341da89130da225d410d8421191208b44ad89ab0aca03ac40286f113e225bc3e3844f14f108b64b9825f11ce1a9407e88b3072a23f4343839b10ee01ac494884b13ae18144b7860f089e18a44788965089208b41c58265138e17b41f487d51b2a204c18c8b1a845b03f4459897304be239c1cd88770a5a0e5451f88fc843725cc07e88b304be239c1ca88fd0da225d41cd8877119a0ed4489821b12de03f4459897304be239c1cd8877072a23f434389d70c0a13041d9809707c20f1c19786a500d62514494860f089e2f1c4788819102220544b2875b132e1c8422483a316c238bc29f8c4f02f2159a10dc0fd116625cc12f88e7072a23f40ea86d1082e0ecc1f08975073621dc46683b512260f1c19786a512b625bc2528bc7103220443ad8997074226ac1608cd7112907564b980fd1166097c473839511fa1a1c1cd8877119a1cfc193831f040604cc2008a1d07120e341178015051633ec2968d590da21b6c4b741cf888e374207ec97301fa233419182dc81fb23344b9832303aa21dc0e7889501fa233412f8d5304fa32241958421076601c423741d5839e22540ea821b12e6082c6448421045a0dbc186828f10d90dbe46681d505ba25ca116c8cd03aa25cc11682dd9a7a25ba116c8cd0482073c0ea8c89045a0b9210dc1cf112a233410d836f03aa32241058d8d08420b741d9801504f229521b7c12f01de082404a83ff1625086e0ea81cf112a07fc6448a4a83ab0c8c46641cf86de073c466832303aa076c0b08a1b0482093c097801483ab0dbc0e788cd076a244c352896f12e6097c47383cb06de073c04981d512ca086c4ad416183b609f40b08a1a86df25cc0e7836f10db25bc34cc6d109a50dbe46688fd0646073c4b78251012635b469e89650d420994351860708920b944e383d116b9086e0758cb8839f03f443b81cf154e354a0e7c877039e23344b986d10d0e20b44ba83230c0e18a410d896f04be239c03588cd04a218546a08d3d057e382c132804d089217b43ec878908ba10d45b2421b8d4218a430388cd04be0c8c47380df079601ac0e7856514d62bbc4b786530fa6309c69e41cf92e6141c466896f04a236ca07ec0fd033b1ae422940fd92ea03f444a81cf12260f24352892910962a9c473832f16c6256c0ce880b015a1d2c1f3899911fa037c43b896f12e6075630a8e1a833b03f444a81cf12260f2446683231602068c4b78251126206741f583e9189e025c4b98b650c2a34f434c8d471581067619783c90d4a2f6440c874b0eb626640ce83a2815b0cbc03586a50ffe02b440541cf956a23341e880fd06de073c1fb834310da075410d809506a2196c52e41d583ae0754512486d815623341e8832308df2b8446641cf86de03f444a88fd12e624bc43b80df10da025c1e58991131620143a089c91252212c6b681a3039e1a84237486d919a0f4407e8323057a086c0ea83b712de34f4351886c925f23341e8832303b60b244b7875f84a20b921b7c973119a0f4407e8895064624a442584211ada0f841fb82bd0d4223f404b86c112b6073c06a80df10ee14b453741cf8d420f2c0358991125e1d044c589c9100a1afc35e81a3039e305a07ec8cd064606641ee80fd12260dbc1bc842086df233449d83dd0656250c0c581ad1bf60052183c18b1c1903f655a80fd10ee233419183c7065e0c1c3af898b175e266471a895b01aa08e45748a3312dd0c1e466832306de0c1c574c41b03bd28ce07e88cd07ba0c8c4b986150842277c15f820f00c50c1e46683dd0646108446683dd0646373c07e832b041e25bc12882e5060e124a1b7c0fd10ee23341ee832301aa383c1b78a3303622b86176825112dd28ce69788cc86df0cbc1e386a5119a0f740cc894512520f841d083a3058214fc17485670c9601c45d283b311f903f646683dd03320c8c10580fd092a239c1f0837912261a941e3832f03be035458c899904821d041818b8d0741077e19783c70d4a0f8446683dd1252212c519807106de0ecc4ba88fd017215540dc817703be0e8c04a875f0612262c17282391c6902e619783c70d4a01ac5808e0f046a1ffc4ca8303139202e2519c32f078e1a940df81b50aaa05dc5c38b0085bb001407d8075146506f646683d7127627fc00a818b1a2a06f416e81b895832a6c1734abd85a20baa55ac8e7154f097c4b94a91850a08da51ac335146929be1098dc294af084c39b4a418676286c64581db0766)) (q (ReplayFast.packedGroup 6 0x182471745b58c1a38b22d3c6751c49169628d8a028b4719dc62845a18cee25c22cbc3971b4d14c62d385308a6f169c29b457b8b4e15ea2bbc5a70aed14d62d385348a67169c29944a38b4e128a2cac5a70b45164e2d385a08af3169c2d245738b4e15e2001c5bd0005085610a8002843308640014205840a000a103c207000515c62c980028ad715ac001456f8b72000a2b4c5690005085e10b80028a3b1474001453f8b76000a292c525000514be2ca80028a57165c00145298b6a000a291c56f000513ae2b98002899715c4001446f8b6e000a229c52b00050fae297800287231b4c00143798a46000a10fc52900050846108800282bb0944498411f891a123c10f410f80d6043c437811f00060574455848d091e087c1b7c48b1741097e08f825f0005043e08789490d06183c177c6d113ae12920aec10f00d60574437811f00060bbc49e825f8a2e097a177c11f0c261a0c246848b1b8212bc4a08de5052e13cc08d812511ea0a041c782dd8cd617fa14bc9bb102630140ea425f823e000c2af81bd987e1b443de8955139230120aec10f0d061234245848900d6212449e89491a82024c48c85071282000c254855f15cd043e4a4810f12a20d3c0ae886f0da2255436a805d000505764a8810f091e122c035815d1156182436889550d4230144e78815052e332a0aec1bd12a1043e4a8815d021e22ac4a481bd8126250436a86d1037a000a087c95104be2554350860b091e122c0358c05103220543a587210bda099413788f51b62242c1e3810f139d0b6636a800284bf1b444a8415d823e000c4378951091a123c245848900d60574455851b0c16016422f821f8f0227246c281d58da225520aec9510006077c0ae81d51279077e30a894883ab12bc3688941037b365c4aa415d8006146c4a8848d091e1224035855f0da2255435089ee823f1b544a8410f891e122c035810f0bda19545e6410f8916123c2f340fd8c1e25ea034c18f1959012e4348d4c802b003c003810e80072ad400a83c712260f2c44a83c312de000c466811f09d6345416888390d220b9200ac96f002a075407e88b3128a24a4425804b112a01a4399878303be25ca025c003002a012c48988cd12e6183c08f84eb1a2a20e46a3411f8006233449d8deb07a2247c60c81bf037a0974056401592e635b400a88770096244c0ae80fd1166182403586b90d4218a44b7821f0bda1f6c3e987d90e76265c3c487930d6e155408f421f80061304223844912ca382c634401592de000c36889750c521a84025891302ba03f44598609119a0f4403580150aaa2d843ff87d113922fd42bf85ed088e3304224896482bb03f4459826504de36c447e4015800614b446689ad1b3e377400a89ff049206540ae8a04809701ac07e88b3128a24a442586a5065e25bc02587410e921d1c4c5830313921e243768787100a1adc4b9860d03be1b444ba862917fe2fd40e5853b1c56087c627411f83be113c07e88b30c1a01ac0ea89451252212c0a2805905b208f411d825f0a2611245ce822f09e2190424f811e84bf000c26089651c1612d4342841504be347a16cc0fd116601640ef860d000613040ea8113177223f4320822f12ca382c12fc6d1072108be2898d3a83bf03f4459860d000607542e286f90d06183c11c882513ae10d443b805917720a94320826508b6111c2ff404b92e6075471a8239000625bc02585c513320354341860f1a8e275c43b80df112a13ac20a8b510da220a2025c0fd1166075471a823b1332007c03589451252212c304804b00d2036c3f1881112e61b444ba862917fe2f641f58a2f0632087a025c973112a03f4459860903aa266406a832f00d6000c466804b05de0c5c136832b03be1cfc11787310f620a9c43b804d0a5a1cb2117c6a50606272417c8946809708bc0ea80fd1166012c47e8c67128d012e0ea899901aa000c07e88b31c6a225446689451252212c368897504be21dc105804b0e7e077a12fc6290c1208ec00f806b066638c418c849f0c86374c4c6422f83aa266406a80fd11661a941978e35112a08ec00f806b119a24a442581c10e7e077c105887706661b444ba862907d61af40008c111031077e644889503aa077c2104069932e01a210dcb91196e03b444640038006114a0f3c3d10d220b8a056c3d104020cac39f87048007000c48988cd07a2086c44a81e7015a08b60ce89690841067616c8690815b000c489821b112a25cc0ce80ad0df225ba056c21b112a233400189131276256c20f83d10d220b6c39f8187036a2c6443b80d503820c540f3897304be239c35081d501fa22cc4a28929109618244208db111fa0cb45d9826f16aa08f411d80ac843725cc12f88e700d6256c35080031226075407e88b30aca2d8c1e580eb0d82195432b8b6114c623f440588050fa636c43a586f104ca0d742658239086a25bc04686091325079e466841906f1067646683d105da2a7c03a89ff03cd02b60568053054e1cc46848b11023615fc0f440ad8dea2bb468487071555000e4b9822d10ee256c0ce89750d4a075407e88b3119a24a4425825f11ce0cbc1e38b6312de2254644820b094a086c3068c67101602b447e874b0e760f844cc80d50005086e494894512b6097c47383c7033a30d407e88b30d4a212c4ba806b065e07543c7821b0e820c0c4e481cb1c56) (ReplayFast.packedGroup 6 0x25e2058c4e508f602c40ba470584ae11046b94205842a081404a4703897210c2326ca6f057917f665b838e8b5b029436985ac875f0f3c65240a5814a16b21b8c26506e233dc2fe40a5814a16aa1bbcbad075d0bf61f082bd165a1af41bb809705fa2ef22d4c1550e06055a247c48f173d0ebe4e687bb04b2392a1d4c8d70fae221a151c3c70796235448d8049113908b611e80e315d508ae191861504a20b9415b86a30df106761a58a1f0322025205ac32700de0bb2056c4a3016901a60d78942809324ec024846d08ee307c3d7807507a2253a024c3d1009208ac034829d015a0a8c359818f12be01c403a87fb143d02b649d80770376062c48e87ae80d3012449d85a9128606b40c580ad0f5e09744bd40498092250c436896312760f440ce86ff057a21541db82db036a3814477885310fe08b415186b300d207744bd422d87a21bfc15e8855064622ec1cd84eb10d22f8a0cec049128624ec1e88239033a08b41f0864d057a0fdc4c08071120a0ba40da83a9075e0354702803311de1ebc07780c9018621fc6ad8aeb0e8226542cb896d0e0a0a8c23e80b500ce09444bd47058a8a1414227897b0b8a1c12024c18f00920a8a116c3d10459012649d818b00921eba434c93b07860c540ce8327064608ac348873f057a22ec16882db0402061c0da898101aa3814477897b0df218244208db1120a0cb41ca826f16aa21bc434885310fd21be35981dd00d121a643689630aaa0a8c43484ea90db15d42b682a290d30e6c148893910b608e437f897b057a130c37c87a50e76215418a8691108236c4482826f0f61215649d8a9f05da0b9403a82d10f5e372c151482180d62c1a3acc0531a59194633683410015193604c898089231a4c1d98b4d0eb10d7616c898085770d742af82ba841303c40978a40827304bc07782090272025215dc2bb11de339c2608093175225b424d84d3079e124420e879f1236227437d8aba857726042608093175225b430a806b09a6126c30384491042227428480eb07961e6c3d08ce117821f4438086510c9a17ac69d835b04ca0aea410c9810982215237dc4490ffe20143d387850de22cfc69d86fb0236208242ac61511aa09441ee832316ca35a4626435d81320fac6a04021804600841ae485381f603bc3d7484b8ab219123ecc6290fa22d2c68d89330bd9033e067812f116d1e5615e83b88f1f16fc301477582f605f436a43098792068a0ecc5c5127e176a055c2ed05ca02ac0ec830884330f645fc89fd0fe1081e103821901291dce237817486130c2404a47618796158c11a437986f22d4205ec4650daa170c05e4227844e23da397c08714e50a7e0828bf702ea0a7c57f472d8aa216521edc3db15f51c865dc8bb517411c1604c866e89e70c6436644f18eea1132258c44909361e243c98d3b09e213cc02784b10b0e1b7c1c74703813e195a37dc4a90a16131a37bc39918cd1bd6197806b078a03ac1ad87410e921f444e4899b098e194c31485e90b462f1c1328aaf1a3901f603e8e08829301f40a445e780fa179a372c07d1c651b8e03e8e2a860301f418046d580fa2632261c07d098504b603e812c8da701f45b3431b80fa0c6a366c07d12111b0e03e89ae8c9701f432543f380fa0fca33ac07d18b90f9603e83e48caf01f437a465580fa30ca327c07d1841191603e89e08acf01f42b3446580fa1192247c07d0dc5123603e8772891701f43ca448980fa1bea23cc07d0ded020e03e808288c701f45cd444d80fa1e3a1c7c07d0dc90dbe03e8af4852f01f4576425f94a625820efc38f071a0ffc112828a83ab1ad41408a8d16a106f61c6812f10a9047e3808760821f0664040cc41119d01fe12a89f880fb254408f893d00fa19542af8515037901f632a86490c8a075408788df023e24f4231808100fe01f42af8515187e1efc4c78997186e2bcc35b860f01aa0f0c33d8c1311e9075608788df023e24f4231808100fe01f424684890caa157c28a8c3f0f7e263c4cb81d50c8a192435b89d315e630dc1e1843501aa352c2ea41d5823e24f432a85150abe118c040807f00fa1234245848904be0754437864f0d422b9c04c8ab30c8d075608f893d091a123c24486550abe14544f781d4823f254432a811f01321a0c3428d971281047e4a886550cae077c226886f023e0a5c1b788aa852f2504437848d091619542878951052e13cc09288f5021e237c38188e11291113632a81df1282143c32b8951021e237c246848b091214b408289d7092e181422684a7163e2a94573444d820a14b423c8bf718fd077e4a8810f11be195425a851f03be146c4378a49020a125c2708445005a10740ba41df92a2147c25a810f11be1954245848903be04144eb8ad109c218142aa84351a1a30fa0efc9510a3e21bc22688ab03be28f409f444d92a2147c32b8059089a25442458489023e117a32bc951021e237c231808100fe01f461b86570b8a183c361894116a219f433a85f911ea255419d8a3d129a1b1c33746c3895e254232bc9510ce6075232ac2d912a1153610b816e89bb15142a684dc8c8312d465942238cee22b20a4c1490445179e1cb872e8bbf0e6c4d340458da2011217cc6a905f1072e35481ca838707140e145bd87962772089c60b022509ae33b826a8b7719f443841c98cee072224ec51b093916e61cd8aa88b6f))) (q (q (ReplayFast.packedGroup 6 0x9c28c80290d4218a4073806b08f629ac3e986530c0e17a2013c06308420fdc0f6832f004e234a031c3c3078e10841fb81ec809b09f41c88403009a0cac21083dd11a50136476863d10fa145c073855f15de1efc639889a805301344694015917209140bc821300c600544b088ed04be00a4120887d11da0fdc0f6840307660f841e3851913022f64469881112f211ec12886ff11350906476887d07120e2c08d86930d1a25ac4c0850d0952234c12681ed0d5235741e3824107ba2b8c44d424188420844535889a805322e41228029042501361ee889a80530d1c1a2876b147235e43358617194e176a00ac06311da22e4122821302f2234c00a83f703da0cbc1e380278806260435083f703da0f8420b824310321d6c1d082c10ebe25e200ac8d3071200541c586670cda1dac12782b5005200b4013824109c211bc29a84f7073a2604367830b05cd005647688d3049a07b41e386a5071201ac43e865f0d261a344b5898105560f7444d82af002a0ca423784e1057610d4026887d0a260c4a194c389002a23b44b5806b0566138c21a82bb009a141c189c60708921f646de42bb856a09444bc4015802a030c3ef824f1b910ace31d8b4709bd0abe28886c88557197c21081eb03ae2f9415585110b0a18742aa853509bd0aae32f853f0ade137a126c34307a20e7c118c2311075090e1f0840317b22602031c8b900c609544bc4063867622e41228179056a018c1b3824306762ec4014811101860e2420b836280c70cec1268363000e003c45c8063082e285a031c693048a22e415a81790282021c031424d9976105c503424593f622e2121cdfd18fd09063b5880f00663722109c8b902f2084c4bc42158b961892109c2810f2218440ea83b3194e3352104c5cb0c7105e601588b882d7018410a817282331abc205834307720eec4f3811786161a343678af90d562a6a067c1db08360c4a064c89308a2227203dc6a11ac501b62008a0c80bf085c229817480770cbc4ec402b80be08e4036844f005604dc349829b1436082451081ed03b605cc0b5852701aa00cc49a88570efa30743b587df155a23b444d8a5b0922032451183e1080201ac19783c51302025c01d857f06b61aa429c8741060627241d186c502f218bc322402b80560464097805f194e25e2015c119005604bc02f806d07d61b4403d8257048a033c3e5407b805601b4368821307d500ae036802b00f6085c08b86871a821b44109c96702bf365c4bd4117805601ec10983b3042e017c036896b022e0d443b5825712f1045e3468d97130100ae08c812f00be00ac1598a3d055501ee08c8133011604bc02f806d02ea00cc03d83b3012a10841578a1106c20aec34386d11542057c08b407b80be05d401981190266022c097806d00f61f7c15d8a4680f70ca402f817500da1a1c6a086d100f609040af407b823204cc045805f006604bc08b824d048611a403d41178d0e350402f8033023204bc08b838104830904467407b894601ec5a2438188ea11cc234857b05290ca6157811885771f7c1228616855f017c0ba8033025e0b64155c7df048a25e208cca1b03b608240b9811900be2dcc4bc41198a0e0824296811907d5082602f82ab00c20ecc1c441199436076c0b586d100da04644ac8d9712c504663438be103da288408c8163857625ea08cc06d02be04e42b0879f01aa1aa408c84490b0a33a20afc8531b2e1b5a09cc8eb113904662b0805f00661a1c11c806d0f9625b410480c70c0e1bd447240cf9b2e1eba02fc0cf00da046402f826504fa09e40ed813901aa057c0b182af0822296c20183910da20ca408d842116ae1f5c1e18ba714522f02157c119055e260434382b19a8225ea157c11900be09e413e8139019e076c0af816301aa0abc16c877d0fae3074476889b0d420f2c65c42af8232017c13e80cf03b6057c0b18d9700d9058e4b586871a82259a0afc137146e124209cc1db14de27d40b7405f94320ad403083b3071204cc04a80cf06a204bc343865d00be1f7c11b82c711a50466283806d089e04e408c83e10766100c1fb841900c207b415a82bf04f20e0c1c2869b187a322c4c0889b01aa1df45ab87d70d5215844768531078a11ec5bc88111221046609c8163019e01b4558838104fa09e4157812f026605940af838701160afc34d853101160afc34d811912f10abe0678ab1027201b41c68a5b0d0e26046cb896a8273058c28380cf00da0fac292839108a61e7c4b5898112c2112435086070c521f643cd82af0702099413e827919a6046c1c6865f05620354520816b11da017c07587df0272226a158c9610952131c4bc8565113630740b582b1144d0e0650c838902ca0ad2157c06d07c20ecc20c89c700c2298208cc453023213142ed81610cc6171c17886370d9d05862a2859282331c143fc40cf8cd6033c08c82b5057e05841c0817302d60ab42ed82ae8faf2d5c4b0447b8aca2bba157c69b0c2e01b2156c035024504660458203019e04cc0b58661107e0abc3358119006a176419188ce82330c8c1a283470f2d033e33080cf055a20fa067c161068e0d1402f80cf0f5e1b443b540cf868e0d1402f806d019e1f2c05d85270ed5033e314860702320b643b5406d850201b40678917056a017c03081c78ed61cda067c06d019e0184159885d0e6d033e0e38613019e) (ReplayFast.packedGroup 6 0xb7e1a782d59b3a21f2169c51b10f90abe27182af09c90aee00a8902855f12d429a42ab8d620d24169424b83e20fbc12542938ac62b5a13cc4b9096a050a130c7590c89095e25a851d09bd092e09081c90b12074a0f0c1e10e59090e2e483490cdd089e4e184868033006400f82a483af0ce46e241718d761af41f7858e829708e461c413f83ae025208bcdef1c69043e1a282de820b0f2c0d180e9089902962c186a70aae0bfc05280470da503062e58e268103137c53884e50972089c1dc404b91a61b44469804b010222fc0608105028a23540878399113e045c2b181f5157e1ef44e4814b1192095c341813f00fe232c5448bdb1181052e63d807f151207b208bc081117e04140878399113e012c4418c49029635da087c04b021e312446788830096321453f8c80821f043c08282430181043e0608563009623540828b6115760f0c0f6833d1512233c1b2824b00fe045c44f8ac31191012e04088bf0182041446988bd072e1b4402588d512fa220a050c6090a05012e45e810f113e020445f8105072e012c46488cf11a61b4446a8081117e0304082861513be370425788cb148616ec63686830b8a24042fc882907c207b43cb861f07a632fa025c0c1010222fc08283970a36039c46788d30c2a09844e489950da2235446188270abe02e40f68be307861a84196806b05fa272c0b88239014226e438487bf009633f45fe41719262175c2ee866302e232fc3cb42618e821e6c5758d3719c5043e46986d111aa22f414888cf021e1a1413c410f91a6020445f832d020a0e5c46a86a11766043c46482910182146c02c82790a3e12d413087c701aa113c63289d1198211dc0f2859484f3020406088d31486223a130c397065a01ac28f87c704de113c26889e2821f020445f8105072e030446988c3104e145c073824d1196233c342849b178608ec11e810f052e04665dd8ca118e9043e02c860d072e0cb4035815713c61c3413782930c1e1b82040c0c1020a234c46188270d0e020408c88c90a2e157c36888d50d42043c45e8d5f00ba01ac07383cb03da220c16a8db117c2227c132811b0c1a01640ab87070e121c3438889c9131e1bb43e0804717e21b8c153410f821e0cec4698105028a046404083c306c6304c0198687110604441e480c3044b2f840f6411981020f0c469811906760d8c6098acf022e220c11283c90e8904664678081117a0f2c08c8882810302044648279119e046650988d30da21a1c06082610232113c28f84b5095e2744660813d0b2a11dc2a784dd0a8e319415685d084c3183c6e086b50b5e1be4130882484f3234c04088c901820414441856303ea146c24d8abf119e1ef43e089c90f0a095c416860f104a227c21a860d1989095e46986d111aa1a840608119089e37c45fa408191a61b4446a86a10182157c35b88090f8a095c060810518e6020212bc0c1020a22f402e8be2849b145c2f389d4842709bc410419f8c1e209208bc9cd021a1e5a082c8d305b204144648863022e227c46986d1119e129436888d50d42157c46188270ce618a408c844f0a2a126c342852713de15fc2c18d3f09fa13ec5bb848b19e6046c25388bf0ed21f843f187eb1a1209bc4ca898f132e1f141ca8179956e2bcc35b819f0799058622485150abe115c21b8cd10cfa1e9c3e8897f165e17ac093836e820b218c4698179020a234c16c86b90426058416c852d0d2a113c08c89b513a22b440f285470b29084e296824c820b03fc4418105117a0f2c06a88d30a5a045c44f86d105b2235435086cb0ffe202c4e4874b011e22fc109824d8f8e233a109c8d50c5228c464e88ca82f31b4446a4161895e046208bc8cf022e234c04980c102331b4452188d4822f234c34c88ce81830b64469404d88a61532014c0c1024a12ca013c8b9139a282c3388dfd06d5005645c80150676009c1ec88d2804f2b244bc40159172005413e8245042605e443e802712c20134201811900520e440b0811704ae07b42018391049a10840f5832b184a226a12bcd7d149909361c881ed11a60f746f6889a82c3021c0b08593049a2f9429a8a04849b12dc52d876b0a6a18ea014c8b902f221f41098245002a009c4b0804d023225ac34688ed04f209f404a8a1d0fbe144c014857f03ca14ac52d8a4d0a6a126c33681ed0c7615546988b008053084c45c817910fa091400a802712c2013408c896b0892144c303827904fa1a3450e87df080623b40358265022e0e444bc8257088200a452d82078cd6176a014c96b0806046c5818e1512fe237421087ff03da2aec01441198d1a100c36c88ed04fa093421081eb0656081c44d81190ac607b44008b00849b234c1ee83d1113607b46f68390848707d42b18800809b22e40bc8213048a0054013827904fa099402642418cda197c25c84b51c2a0e32026c04d07ee09041e888d2848310841788206809b23b4035887d03da0cbc1e382411136090c3ff844f0099090e4c086cb0346234c49a848d0f6e26044bc86a10c52258442b8607089e01343c082430fb61f543ad881305f2072c5fa86450b1e127c02a822e8487113c2f485ed0b7e11244a9896b0fbe1a4c09d851d13a109064bc832b11a60944428404d8c0e260431489610fa22c442f6857f089225ac24282f10d26147427d402791da09f4132887d009a2604178820700c6)) (q (ReplayFast.packedGroup 6 0x12a03ac07500950b36166804a86470c8c02542eb85d6012a173c2e700950ba6174804a80ef01dc025407380e6012a172c2e500950bb6176804a87ab0f54025424f849e012a123c2470095096612c804a84bb09740254327864e012a1eec3dd00950f5e1eb804a87bf0f7c02540d981b22c8a231c5cf0e29117e1ee84948873157c707442583ea177a164c2c90095104e0e88e1285c70b8c025412b865a04ac11d835482e705cc061817482570cb41aa8991047a04aa1c4c065005a32a44a9432b882616c20ebc2c9071104164cb81048257075c095429d867e336a12dc5db03cf096c02541d38d260c4a0e4c65b0cc2197434185e112d501a649d8069041e0cac4a1829d0592062c0d681e711ee203c27186650f29070e4e489950b120fbc62f81c90386074a20bc1250a1a055a208c4a9024a2b6c2868b9688171d041818995065a1a841f383c70803192c53242498492012a1edc0130012004421743d9992e38d21c0c38100950f4e2e68432879b2e54679425184a2012a12ac3cd10ca21e412a861519460f461ec804a879b0f441e6885e87a321e42af86a107961adc40286f108a221d434284c1161e18546a0850700f634dc26643cd81ca21e21c4ca5901290e1655c84ae87070a1c04a438187b22eb416c8383139a0e0412c825b0f650e064e684c106d6378c1c0438387b22eb42b983db17f60dea1c0c10d09ae0e021bdc46908e615da153c587038a16c2134c09d11d9027e24d848d0c8a1de42258a6908be006c04f8a450651090e19a83e714cd05e62e082691325043e1f08a4e813b0b6436888ef013a21940878c0d0d0a149c4748d41013a219436888ef021e303429388e9089e1a1468786a1114205e44718cc1096a23c44e8857f0406024446b811b17ea16543e6826f1032153c3ab824313e505e604e88650da223bc0878c0d0a4e1a143148673089e1a8424d88db105614542af89ef0afe160c5bb84fd09f6235c08d84a704de34fc2458cf30ed21f843f187eb132a263c4cb87c502f1043e368809d10ca0dec29684a511d1027604e88a1021e22140a280e511d107560ea8281093103964e2804a813b1b4447780e50d520274471805d0a36126c46d882b00b218342af88e902aa111c36d86730c5227bc1538461086e0e0c3df87e318ea18045de43838abe126c28d86730c5227bc2c18589131e351437186d504d208aa153c7810f0a27243e08bff18ea2ef20aac55f0a362e844cf878503e21f043f28a3b1a72160c3718cf281cb07b404e88e30da223bc02e82a711ae0e24472868502aa2284306851b0936236c415855f11d20e0c115826f0c1e1b843a987c30f42039463a87f308c50e0e04e88e30abe07b436888ef00ba0a9c46b838902aa2284306810f0a36236c4158319062e0e0c07281210dca0e3c3b3877b079a2d843ff88050f0a1bc45d087f3089618a41c243838abe1d543e28bbd14750a9e0aa88a10da223bc087888507a60274471805d11b620ac34383f7073e09941158315084225a4025422b8abe183402c851b054e1ce439a87c50fca34e46794155821e22141e98985066e23a2087c09d11c61b44477805d0a36126c0fa856101c22b0c638815511421ef43e487bf11d2046c3d386f3131e056c2668455121e23943428c7b15de07b41e1804b17c208aa04ec09d0706235a04ec10f11ca1b44477805d024a31b404e81ec87071b44477810f181a2d441bd869b080223a40f0c4cf0d361a0c2e28441008a17e4091861f11e5043e28d81450da223bc24d86850a3e12d41c181e111b21aa447483d111ae1f1c22786730c5233044e8857f03ca27bc2ca85550a9e0acc08788c487a31b4447786a900ba29941f38751102620c43e343838a3e1a1408d89d1089e0dee3e388e883c3147c34286d111de017404e88e911ae0fdc5f0839f068612bc3e38d41027a1c744208cc103c228b42ca409d8da223bc46d882b013a1e043c5878504961bcc3e085a506f623942dd8cdd07da212a1bdc6d111de02743c086850a3e23a43e38d411a12228204ec6d111de1a8428d81450cee0db446d882b07a22e84450809d1066147c47285bb0b0a169c1f783830f4e26ec0fc87bd1026337464e8559182d027636888ef181a113c04e843506f50f460a2836d0da223bc22383d11142102c60686850a3e35046f3440b8d0620cc3098401099e136426a88e90b8a2a0c6fb87ed0cdd100641288e887a31b44477849b0a3605141b6829100b21834230843506f6303443d88e886f71a1428f84b5163903960f6836d0da223bc46d882b0a3226cc24d88e902aa22141e9837b11420394383870d1a121c045d1887a86f70db419b414d8a320534671437584a21be219bc22b009505560fa80e118e232840aa40e580b2146433b85a502ae312c07280d90d9a0dd419b837a87131b4447788db105605221c3c1f5193e0a4a1c2c26f0cf626543e889b7134a170414b43838f56348a1b3c4490f12127433c8cb5024a09c413984b086c30f44025435b840615e42ca846b0a8a1902101c087040607945a04337866e193a1a8c66d0cca12ec25e83b9170a20dc16883bd00110cf621a8e188673184c341882885fb12d417e4329884a13c421c41298dbe04a41c743138a3a26d217fc2ff0b650c2e2c18d0285ff14ec2d842fd8a3a241a178c3e50ff9053e1a7814f10f9) (ReplayFast.packedGroup 6 0x155417788ef160220143c281991c1e035406f887f0a5a28c4045896d086a07da14cc98105de23bc4b180eb0aca0f2c6b682991c1e2f8c54b815110fe0a6c4b6429985de23bc4b180eb0aca0f2c04c8199052224e442d839b10fe1294065851502a22bbc6b0857d0d4a1f8c14c823d04762de467984ad18ad0c0617788ef01320664148893910b635b42b1814901960544580880710121e1c3e2830106f30e6c43f8a3112da126c28785ab0c02178c53b43018ac60bbc4778b01100a1e1470780d501be105443f896d0a5a143c3c684e4820b2624082421184220322112c96d16a2089443d42ef80162602159c3c914550326064889a81970d0c1fb839f17c221041db80cb151d064e1b08c31059a0d246fb8795064e0b920c8c6a11a9d022e2708ca9096e12e42bd82470b5e11a2039c34b07720eec164819303220254267808b00e60bb210dccd9186a086c226421f842e0ed20f0c6e917421b4a0a6c2c105c905263e3860f1b82078443d41398da2087c1bc86da8193081c44b80c91102222c40f814d02721b4444e814911261a14293844f05b208ac08d8297026e221a14bc6290d4201ac1ca826f1a12084c4df87310fc21d441f785b519e6204c69f83008457140427e84bb040616520a4c14d0da2227427388eb05b104e636882d9113a1a840a6814911222274314885f00d60d3c22781390936146c342851f136a12d44e8857f056615544f74149829a227431486a10192220442f839b00d6222c40f851719e2157c5f188890786052414b888704de126c1158d3f13dd0a5e6d883f706862f84420820d02762a3a0a4c6870d0a0524443414d8df2183c34182ef10be171430787c7029a0a5c4488dc103c3078441242978da2227435082d9019222041cd85c50c1e1f1c0a682390a0e1a0c445881f01ce33c42af825d049226e444487bb0f7e20441fb8d390db23274449414d8d06032444c8d591b822244368814c82ab08ec14b414d90be227406488811116207c44b887b088e055416c40c9912e0b641ba861504a2053444880c9043222241d4809d06460afc03583c30abe1b4444e86a10c520ebc6a085070272126c4f783370afe15e44e5802d0f76113c51143af8da21a1409c414d8c2a1b4412884af02721be2064c6d1113a0944148881f0982157c0648b6101261ffc40288071012217c24d89c90f0a1bc43c387c5157e31d40f883af0db60234223843502990ebe24d86a10c52181c5e3864305e60c6a1d4c3af13ed056e28d870b02b50e064b3895d12f608642284363876a0d0c52b4247849230c2086c10d0b5e19ac29f40f9868203e429f4225920a1eb445d41499126207c445814884330f1c103c00b013905ce002806502e50446228897a82031c0c67c40f181be2cca061c5cf059e189201ac33518be30aa017cc030f3630ea007cc9d0b4623ea005c2470016003c47c833b09ae2572007c00f00160b641a7802f0752081c0f388fe805f0f442c7800f08be0b6419d84f709ae096434387b30e32030c63d8224801f003c0058867067600ba007c00b08be04045ee80f107a2135c2c787b28017002c00781ed07aa155c544858f04b221e44fe87b2801f003c005845f01aa091c16c83d10da2163c3fb8035043234ac4fe86a9085e10c43dd83c913562f043ff87cb13921a142938b7f0b4100d61e8858f0fce0d04017c4d710f1003e19a800b08be091c12c8107020200bc42f8873079226ac3ff830307a21b4443f83e714ce0b04175400b801e002c088803504b2001c22f82d90e32081e1e889f718f607b201ac25906c6117c01a8259040d044622f800f0016096401a814506da091c4ae84d7011a19ac3308ad90bb222bc34d844f0ca238a2007c45f01aa091c16c834101ea003c44881f506c601fc2b188af07320cfa007c2d908be0d04007836309ae0e047278718801705141b6845f048e0b6408883df0b1e24ac211842d0ee210bc21886d10f5e05243e5868500161a6c26c87b288bf0f442b7836b04b232141b283410f650e060f3807f11690dde407845f09c50cfe55f8ca116b1091e368833f03ce096412383d1139a1eca19fca8909820b640f6833f07a20e041b18de3139a29241b583770cda043464d81f5114a1ebc5ee85070a3e1aa42b1867707ce27b42c287ca867f0cfc1b1c3d106c5117e2b7836904b21c0a025c45f00950e261c4804a83af075c025406980d2012a1bac37500950d461a8804a80930124025437786ee012a2d7c9530095086610c804a816b02d402540ab8156012a2d3cabd0095164e5fc804a832b06540254307860e012a0aec15d0095163e5d6804a85730ae402541dd83ba012a2c3c94f009515e65b2804a8ae7247c0254495892a012a231c463009515be3d4804a863b0c7402544818902012a2abccc30095153649d804a8a8b26c4025453f958e012a1dec3bd009514ee340804a8a572e1402545038f6a012a27bca1500950c96192804a89e334f402544dd9072012a26cc9e90095135e62a804a85eb0bd402544d18dfe012a267c9370095131e504804a898b1cfc02544bd8d22012a258c9230095128e5bd804a876b0ed4025449d966a012a24ccb7100951246595804a88f72974025407180e2012a037c06f00950b2e165804a858f0b1c02542e185c2012a16dc2db00950c7e18f804a85a30b4402542cf859e)))) (q (q (q (ReplayFast.packedGroup 6 0xf0c2f281fb076a025c68e83371682018c08d829680d318a435087bd0f7e1f0c4e489970f0e2f1c35b864307c20f0c551406583d6082c52280c90f7e265c4c340639b2e22c2025c049009614b429383eb1502365c252895c80970b6410380490096018c0328d9712ba024c4ac40659066018e025895d0f8e012c45780491242210c2278d9712b21a14115811b026e0a5c47c404f898a018a025c04f095e12d4342804b010e01243508065109e24b41ad8619090e330442681350bea17c447f8069013a366405c84c503da0d84057842107c20af459b8b390ffe11144c380e8815f076c16480ce80d3292420e829e80cb1a1402580490d421f1c24b844f013a33042bf820317ea16544088547132e01944c380c8809f012c0248069009d019607f806509c9021e2aa811700ca158c064406581fe082c6a1817509be28140168065010e02bc0548279036e363454c406980960124350800b013a01a40b089870d6e03241e1814282c3012440487c519b9050e07f820b1a8605d40a185750ada058403a8009036a161c54c4161828615b40b0854d060e1c0c23a8c650f65058654c81b500e20192034c5550ac6032407f820b1a860f740a1404f8d4222c44b387c7009e2fd44088997001602744c380c91b0203fc1058d4302ea01a45b085551bba1244032404f8f8e211c492800b1a7e02740278987019203fc6a180691b02082c5b08555028706e40df8a050ae62a62034c0ff078617942a68069076a0c1c0a187cb01cb01d4276404f8c1218a440387870936190a025c0490d4200ac42486730c52012c005809d009e1ffc4e481910d7615fc04c800f12ce07b41b0833681330e14660404f8d421adc4c38b01078603240f6849501fe1932025c02b0aaa158c4d680c901fe350c20a814303c6012a024c2ef11de013c4c0809900920e541cb88bb10fe03944b18adf13ad045e2aa856309ca03a607f80c881cb0bbc477804f00920e5c43f83951176058c4c04049809203944bd40498c0e0122072c11712c603a44c080e509a621fa08bc0e905de23bc15180490c0a2604027832d1272216c303884910fe058411c835505b2146c257811712d90586024898112f6181c37c40fd81921c0c46240e98092183445d4049930205844b1835d0092141c296851f10fe25b45a880e9009e049417788ef1272216c1518117066603f208bc12509360cb43a087491316265438787c5100a208456d85a51a6a0bec153864481fb260417788ef054603f4027832d1272216c1aa8239022e20843a7899700fa32dc4bd88bb0b8a351c19c41179302026413285ff0b8a25ea074c04f02c2258c4c080490a5a21fc28f896d06ba141c17788ef00d624e442d844906ce32d43a4827105462b944c8833301c61b52024c9810132012415888ba80930d744c0816112c603a44bd829105de23bc151887f009e0cb41b682250936146c25a81a70192045c43d844717421e2c3c180490e96265c48d86a51381045e17788ef13020d74074849b10fe0a8c28d81a7022e0322074c16112c625ec4c080991a8222ec07480c905de23bc15180ff130202646a088bb009e0cb44eb820b1a8603f40ba811b04261d3c4c48355047213441c440e986ba05844b189810132013c17788ef1272216c15181050e9e1ccc3f1849b13ae03f41378b5b042618042da81cd07e60e3c55d880b0e9603a20b0c98102c235b20d2c3dd019105862af898109360bbc47780e510fe0a8c02785151c7a03ac06481a5117625ec1b6806b1272216c0248723123609bc3528e3b02c204ae3ff880b132a1d2c09541a5930225ec24d85150abe0bbc47782a30126134c4b6844908ae10d42bc40e593020bbc4778d6d05462f8a045c7dd071e18c45af404f809e0d740458905117600ac43f849b0a36260417788ef0546258c2af80e715de25ec3df829301ca0322027c9810132241404588bb0056013c1408613064237042ff82090fd1013e26081a506ba022c48288bb005621fc24d851b13020bbc47782a300d60714257896d08922b94117877f009e0ca20d2c35d0116241445d802b10fe126c28d87850f82069414980c8838b2604045874c834f0a4c07887be834b26040458905117600ac072897a832f132c064416f932e086a0a4c283058e1ca2045c08b1301032e17a8da48117022c48280cb1ada21fc04580c905220bbc47782a3073625ec5f189630292045e30482ef11de0e6c1518be312c624e442d804902a205bc2aa8559089a146c24d8059022e1d243c48d3b08c20cf44b641178736045a0b7c2ef11de0cbc1cd82a317c624e442d8b011c1e202c40280e301ae1d2c3c28e3504761b9c3bb851b093601646d1846081970bbc47780c9054601ac105804902a235b406589630abe38ec40487c512f61294227849b0a2a16ac37d857f121a25b2065c3dd041603fc296816f025e04cc2628197051201c41d9408b9302022c2b18d6c8117260417788ef120a022c1e1893910b60d840a8832f0d4a2c043ff880b01960c0c3a5871f007608f411d877515960e8c0d281a705ee071404d83f501061dba065c8050f0a2604482808b12f60bbc47780d501d6037c4b1887f0a5a1f1c518896d089235b420e850f192a2a52045c97b130202640cc829105de23bc49c885b05320c042aa8d6d0292032c0a88b01100e20243c387c506f2) (ReplayFast.packedGroup 6 0xe7e0b1818707750e4611582a1044e042c301406f80de11f44f282ec816b097405a438b80ea03ec08b427d85920ee2118c34304fa08c4204438580d60be40e586c28513136c6c3428385120a0c04a43818452089c3b6437980e206ea1b9c071022d0dc60dd82db076d0c0612885d683a31a843148bf5178e0744371830086cb03fc502435f82c60b34059818f077d0d762898b24810327243d3806b024a1614288808109de189c5b540818f4e265409285850b760204410435b83ea0cfa0f2c50103ca0ac219ec0e7131e130c4dc4339893614542af826f0c521a845d989ef177a34fc1e685b48297263c0a589b886431454224849b0c12157c03584a915ce01a40b787d10f0616dc5e8431b860e1c1c4e48e1c860f146402c8c5b15550c0630487b10c8609b424f864485fb062c24041b587de00f20ccc5c50c1e297c3a140bd980602f203cc19900f103260da80c8837706ec06441b983720322179c4eb01910bbe2b580c883ff07fc064420184020322038c071019106ce0d980c880eb01d406440fb81f60322084c1090191041e08380c8835706ac06441b183620322107c20f0191082e10580c881df03bc06440f781ee032207ac0f5019101de03b80c8858b15d4064418f831e03220d7c1af019106260c480c8830f061c0644185830a03220d6c1ad019106360c680c88317062c06442b18d721652153c6b90c710126367804885470e4402442a18c66012214fc59b00910a6e20680488533103c0244289880e0122141c40500910a062cc804884f3167402442638c6a0122123c3fd009108be2018048845b1b1c024422b8d120122114c6ad0091089e3558048844b1a2c02442238d1a012210dc6af009107860f0865682570e5409541c38cee070a01ec03d0b51085633b82fc82e319dc0b8408186e60dc2025ccc701010016002804a81e30f2c078421388561f3a104c67d0821075601581d483bf00ac0ef40458d2e0112103c50d0bcd00e61cb803881472a1c05141938492064a0bcc67302f1081612485d6840719ec4db40a18ce602820f1c39b0459044e1cc811283af1acc25f41618d6205820cac39504250526124814881670d240ca40ab816602aa0e2c5190fe506fe0058d64836f00ac19041a78b8e16ba0c8c3cf1ca105d634986d88223002c088404b81e6012a0b9c25115b104ae035812a82df26240b741698ace2c0209ec693027a14bc27f416783b614845ab885882cb19c41b540c7845213043eb80c682c70f5c064416185a20852007c15f0d72003c4bc415f80921b444bc414384d2240c6ce8990827f12dc229856909bd04d61e080c8822304443be83d10b2631e41b24117837e0322088c3d10b1d043e4ce8e34818f08a41f880c706be2682085cdd70c49040e1a18df881ff15b4064402d82062ce40ba8737005a2bf2072c571044e154a069c99901a61d0206ec5231509034e1f38222819f170459440af81aa037c0cb825680870e841d182c502fa010a051c38b071a0a1c09f4085924e02143478b50813f081429288588127042c06440878da20122032c00b1171012e0978d06808f1b44007404388ca1cf2007c00b001e012c04e80470a4e13a41f584c10092021c25280930086157c314850716c211444038809124a211c3c387c519e634fc51d404387d6149c2af86290a0e05140328817102a1e243c987c50f0e109c0218219079607b4064820b076a347423383ed07de37542d640938d420122032c3c30c52141c5fa8c9d178e15fc49288470bca0f8424d806507960ed421080c91a3a0c9c25e82970236075a043c04707d6012400782910096027429384e90a0e13040a2884f125a259c3068381093612a40af858502221a842af89db1ace01940f680870e4e2b9c4e987350de226ec31383b5149e1154579869b11fe36641b883530541003e025809d008e149c27483eb0a0e01240078967116a126c2c281110d42157c03283c30e4e043c263400f87d6012402585270982129403183eb0a4e00ac68e832d0d2e0fac293802b1a3a234430a86290646094427885d7057e198c334866b0b9205a40b38165106e0a3c069830d02ee10841e1836103da1aa400783e70eca2062034c7410ffe086a023c2d90096157c2608145009201a42528833109e24b46d588b509361454043862d001602740358065008e1a8435b8b01130e0f0c0f680c90a9a024c04484d100e20c9c422826309623482049c54d057a05cc21087b3098a03ec07240478d421ffc402880913921e143e28cdd008e33f404f40878a2a126c2af86a1001609a403589ef0b1216142c18d3f091a190c3bc87250fc61f943f5844b132e1e143e28d51130e07ec52240698096012422780870c521a1434e86051a1e19cc2af86a1028a145424d89ef001615fc2c48583013a13ec27e8c2916ee019433484a70cca04d403484c5148a024c427892d11fe1234196872501460f0c10c83cb084207b40fd80970579028e33986a112962de43f7843701ba0dba049c55f0146252c21a85db048e024a051c00b013a0f0c10c83cb084207b406482bd0a9a1344049c25d106d021e2608ba90ce6157c35086290936365c30389ef124a211c4b3800b0b12160c04e848d0e4a01940348a45010e1ffc40389c90f0e2f1c32182f31a7e028c18d4087801602746cb8847124a1a840a286b7130e)) (q (ReplayFast.packedGroup 6 0xc661a283bf05d303fc3b6411f888e0e9c08f845c8233069408c42dd834a0b7421040538e5611e4029831918590a6e2c78da0813f085c45c81a5098e0c8c00a82e907f20af4077809f00e20a6c6454357834a0dc42624345822e06e403b80750316063c3b680b30fbd0ce612c810706d108560f98c0b0c8907264ca821515b625aa0bec9c9132a0f14354806b09820f9c5b782150b46165c0be826516a2189c0e4878e81671ac4059412f92ee06141c14129824e04a2079c07107650136079812f00990c9653883cf06490cc6191836105d209f4192c11709ca06e403a818b0859009e005802682ff0ba413e81b9022e062c0bf427d81ee09f2174c3cf093a1acc35880770ed90ab666382ad1a1505f618189c91352072c1d186bf02f605f437742dd86e60af2163c54703cb079427d42b1812a0b241db41659172312450581648553042407b876b07a62a443ef41659b4227ac0b242318462081a14cc093058a10f41bb428b81fe15440dc427d82121f7a122c421010e09120cec1a5064e131418f8187033a05fc064401d834a091c2108247034a0804107801c84c7046c0a38a0e848308ac2e582a10bf5029e0538094840f08041d741ff87c619120b3c0f5020e11d2063c06101122584242896b044a059c2908b6d0b9e29bc15a80c70cdd06ce08d826506fd06c6112896a835f0d2c17e41ab83fe06240dc40ef81f603bc3ef417f80ea1f7a0afc2ed05ca01c403a86a30925054e150816082830de45f981168267215c4b582691206081c4b0402787a2009a06cc4b307c9032e099806d05160d141c640c5824a0d7428981528183002c088887c8097058c14c827d012900760bf8094801f086c1e7400187920f740af804b00020f2447483dd02be261c405871f0e96030414883cb125a213c0078879137a07d406f833314020d5c00e8331047d03064bc8001079223a41ee815f130e202c37988b50b720ea2053c2630091028e1e585650a32268a04cc16301920eec24180750ff615da040c163031e061c2bb80950592128a000c3dd0792057c000804b92f2011c02e88788003057c06c83dd00962454000820b041e080404a8081014625e420d8098814700041078201012a107c06c81a501ee04240d887b3058e0ba204cc879082a259c63688ff0d0e090426f869b1b82365c051828705b90206000820f0402025420f804b03662452000c979079223a40258915078e0cbc0af80d9034a0f74035892d109e011c43c800101aa03dc08489991c1e1ecc3a087490aaa156418189c90816072c5ff88ff0c8a1a1c1a280970766131c06588b5014e06ea000c0d9008e21e4025891502be06941ee8001022e06e420a807100ea259c5818c6d11fe1a1c1d9838d0246203a000c04710f20f24474804b122a0f1c197815f0d4206941ee806b125a213c2aa8b011c1e0f643ff880b1012035c071830313921d2c3e281cb0b3e2ffc1f084c7116a08ec1c28001094207e41d285410db9012e0af80d9034a0f741e488e9013207ac105841b083e083c1008879012a0b241db818b035e06b40d582e30096141c1ce84150d361a5c4b381410b0a2f846cb8d23010223fa04cc15f07ba0e7406c81a501820ee407f82c519061ac416880c511fe0f7c04c40c181b206941a4835f0d661ac46418077058a06ec1d880c0813303640d283bf01320ee41d881b90556063c6414099834a03641df80ff19060b4404c83b70183061c262842081330364023887902be0f741f083fb018216ec15888b50132259a0d9c0d9034a0f24474855501fe0b140d983d9190608e416582e2810302043de40c1834a03641df815f0d420f741e488e907c20ec415e84670b7603fc038868312ce320c06484b5075603020bfc21b0a560b2413e83b7069606bc0d681ab101e23dc17140d987ba057c4ae855f034a0f244748979001e21e46dd805d1c1e07b406c81198836107c1078201012a0b241db81ad05d10366007887912ba06941ee83c911d205fc06c868706862f8417a811b1aba259a06cc17f07ba25740078879079201744748dbb034a24b442788ff08420c8c26288b50382036428b811881b31a841968bb3049a145c035833900b203643748baa80df01c408b80c9031e062c2bb84a300de0dea0bfc3c911d2003c6dd887912ba06941ee892d109e0f8420c82bd07ee025c03888ff075a0f5c45a855f00ba383c28b86a100d605fc31686bd103220443ab898f13721ff46a281c51c0d05fe2af86a10a2e0fb404b83eb02fe0aa405b832502290fb60f8858913d905fe2af84890e2e05fc33a86450a861e6a1f5c49b0d42157c3148bc713de20442c4898f0ce90f5e42783c911d221e447f824d065a0174350892d07ae2ecc06cc51701b10eb608b80c90a960eb4251857686f70b341bd40d980b20c1c5e180d90bf90ee61dc83df81ee04243d943b1834a0af41ef83b106f10dc60c383708773058c0dc811703160ee21efc07106f2045c0c7818b021202cc3d943dd85b225e21ebc32d00d61c1c38489951312078c32a43d587c20ecc04b8be8879f0d241af420781ce081c63b43cd842e0ecc1fb80a90192045c177846f16e90f2600589788783191436a811d14d90efe1628077022d0ee603a87b2876b287c0c38094875f083c04a43a9808e21e214dcb4301910a6610d8299073d09f610d829b04f9) (ReplayFast.packedGroup 6 0xfb4184808503da0f1c19789991c1e1d043a3898b0aaa0c0c4e486ed100a29c45ff81cb00a6123429c81a3075a188c154402990fa000c1b682bb00b20fb4205876b01f202f4306839b10ae01ac54380290472092438187df020607b471a83d90e821d243a3898b0aaa272438786ed100a068413e812e820719bc1b682bb0c1a215c08183f706c20f24267852309c635c413e8393020a099465e402990fa000c1b682bb00b20fb4205876b01f202f4306839b10ae01ac04281ed0052037c08289990e121ccc408898b100a0682014c3ed061210d42058197025e035407b89990052073c3a440bd86da0aec306839b0d422a1c1f6840b0ed6146c02c849b015608e412487030cde26f4058c27d0162138c1e9843503da11845698e34816315542a482c507b21db435881ec8157126c1b682bb0c1a215c03583ed061210d423087810f161e0c3a58997010a07b41e3832f1c6a266469a823d047602f2042c3ed06120ddc192840b0ed62a1c08180b10ed900a654383ed061210b40a482850531000e49a800300020a8a001c90301f20cb416f8001000608e401480d506b21d24387887d04a2092445c85b904f900a611c887d04a222e401483cb084900a612e824904720b7c04280ab06e60abc2aa82c507b21db40a981ec800703e400082d310fa0b7c001802907960f1c13e800f03d900a606a849b10ae01ac26089910e821d244c589950e1e1f1440282931a6a09f4246846500fa087400785c303da28d462c80290b4a208440182fb08f1000e00183cb078e07b410d800f001b007420f819c800721f416f815d1172000c06f856306b5000e43e815d11720164306849b05a60cb416f83ed00060c240868435075a2d442308153096a1e2c3c181ed0e96265c352800d1381042e05482e2815709441f6835f075a089c150810b04810216381822901fe0d942398535031a0a042a9400386ca000c29a400d834a0fb429a8003001a1354184400d896a08ac1f684e306e20eb411382a107220e1406184f50ff2012406880ab0371000e25a81a507da08a407f82810bc2138c2a9841501a2062421684c504660b92000c08501f20fb4481839d000636dc45c83f90001000e07c8453065a000c1e5800d0472092411a8555077100361e5832d0d42066445c8bb3027e03545ab800d043a1d04181819303da0f9c021413f88a6215c1f6813f02fa102c18483ad0366155405c81ed06c202cc058834b0fbd06ce1f683b9198e29c416782370be6030a0ccc3ed07f20c8c0be82b7027e09ec5ab4185833a0b920bec37f077a0eb20b8c757036503160b1818f0375021607c82df0d42215c481887d065a021411c8251117205f41e58761020a08d43848733102215742468059018a2ee43db863f02e105f6124825d0e0609f40d287df04a20fb41ce81970422095c27181b9022e2d441b98184810b03e4481832d10fa0b7c1f68085079600e406f87410e92262c3878805130e2d840be855503da0574205819311721f7c02c834b06ba09dc4b54085920603e416f8199010a22e410e80f9065a21f442b86a10982064c0f6839d078e0f9c05c81c90e82078c4cc8333042602bc2b3896b0a7a19620e4c3e70391021600383f906460ef4042419984fa06941f6840b06121f7c1ce8198830b06340c2807105c222641d68095062210820ccc197042206e408b818d030a01c41d684c5012a0b2c172408587f2021415c8ad5054d03e61f680f9013a0f5c3418199147a0cec2018dc10cde17e4143822c83330f5c6e083df00fe0662143ca8707da17fc2fc82870c3e0a9a180c33b08090006180800088331bac00040b5816a00020a5c14b0001037606e800083330664000441599d600020b9c1730001064e0c98000827304e40004191832200020a4c14900010e261c4800084bb0974000425184a20002208c53f0001103e278800086eb0dd4000440d89ba00020f3c1e700010cde19b800082bb0574000440b8b5e0002204c7f50001101e2ab8000840b08140004249849200020cfc19f0001096e12d8000880b135c000435186a200020ecc1d90001100e4a6800087fb1c8c00043fb90f600021fcc61100010fc6498800087db171400043eb994600020eec1dd00010f96647800087bf1be400043dd911e00021ebc60f00010236046800087a7306400043c99bee00021e2cbe700010f067088000877b351c00043bb99ea00021dccddf00010ec66ee8000875f17440004091812200021d6c45900010eae2a2800087530ef400043a78a7600021c6c50300010e16479800087072a0c000437f8bb200021bdc43f00010dde21d800086e7174c0004371888200021afc5d500010c962eb80008613176c00042e98b92000214ec61500010a662318215854e180a0d0cbff05660c2410a848d0342014c5f78158825f095c0d282110372045c581807500e20ecc40e87f9068e04ba0eac5550566065a081c4b70205069e0008a8703a9043600085c50bb60e4422c40b1800217142d7819302c237dc38185ef0cdd000e10b845301d206940cb81b9135a0c9456680b1000503e613483d1000203e453f8dfc81f3000414e80f9021a1f7a049cc490002024c14e80f90a7e1f7c0d38ceb05320ba213bc0010b8a14746cf85e0800b00ac2908137000a1e8c13b42678c8a0f041338758846306941fb8231098d))) (q (q (ReplayFast.packedGroup 6 0x2c2c3a0874906061c3c4cd83a107460c1c0ab828d017e00f42b285bd19be071409682c3085100f638981fc8067000c00a887d0002258428c82690522053c33f800112c221f428c826900060054148814f04be005c035893510ae0db401881ed065e0f1c61187410e921d1c18189c90e1e266c3768307051a0be4306848d00a500c610881a5005a12643b682f300ee06ec1ab80310689005e01e800112c214542af82690006005449a8857150e0d8c0f686a5078e0e74117803300ae03ac00b8d610afa2de411d84ad0da900f600089610abe09a40018015052221f412f814f007a01640f680690436056c05181eb009101a61348003007a07b41fb836109320d0c00a887d00b20a440a7800104be258428a855f150e0fb45f1867f005a1db408c807702961c243998157023620741c9826500d20dec23f80a9085901a61af83090c0a1322024c36107ee0d0c23d8a8b073e0ed40c584c500de02d408a403d90fa000c00a800119e2258201ac181159500ce001822f041600ac5438001034a108419384c50e6e01b439786670a6209e402485f7030500261d4800880630bb4019818b022900b61a183f702c604d2001c02d054600f40888031117200f4000896112060fb443e81e700060c242b28435014d000e01e8c49005a084401888b900061834000896110fa146402c803503da1a8448183ed03ce076418482eb086a0b046eb808b05e60a243b68069019218843308177023e180a045cc4904220a6c0454003806a00f41e880028117104408b807518f1000e0f38002806b21f401888b9007a00044b0890307da00d42b2808b014f1834070851900b20e64266879b0f4a1e8413586f30e020c1c20b81f3164100d601a803c80d300041f683691b0e0c22018c031007b1a840008961120624d442b8269065a057445c8395007a07b41e383e700d22d8c05c89950606156c200403d816209a448188b9072a0cb4350800112c200b45b18361042200f405e82f30eda0b4435880b301de067405382e4817b0d841a2808101de0b3412482e4807b00b4134890311720e540008961065a1a845b1821101622ecc33b83ed10fa097c28c80bd0aaa0bcc2378529026638f43b681610c4e0c6c1dd814b0be21c2427e811b007902f61b0808108420af403884b106f102c6134890311720e5419686a10002258449a88570a7202c40f683c707ce01a45b1899506061002058c269120622e41ca832d0d4200044b0802d0d662d8c1b0821105de03140c781b900e2077450f40ab868203d420840a9831606ea053c1af081902661f6820481030c9c15e8356805b057401688b900022584481893510ae03041cc8ac3006a02040f6408b886a096a040c49b0c1a01641cc851703ce0f442af800107da096c0ec843505da118463e84c50f021e1432484ab038226543e0848d153a31d423c4035837e0eaa016c15d073a00b445c890304d20e5400089610abe029c1ca806b000225842af893510ae1454306800f03da0f1c1ec806902de32ac4ca87bf0fc632dc54e80350115003e10581a50436091c00780ef033a0d140408098805b09a400089610abe21f409989030002258442b887d049a145c12f822b11720e542af83ed17c633c41e183cb03da086c123800f0a6e0cfc30681eb03e2108419384c5009609e40a58c2900921e0c3f185f10059021634784e70936183428a83950d421b042af8b6100d205bc095880b0f061efc3f182650386021452240a781d60f2c28a8e3c811310bc44c408180de0202016c0850bee00b2042c3ed0bfe17ec22386271aa233cc18b81e0806301fc1f84007841e080415e82b0800700041f6830908ee11ac018844305da0bac003831f05ad00060018047000100162aa83d880030014000822f000608ac1f6840b00af1dac0de4037878e1a941978563157604141ec8e0f0ffe1efc00f823b01b60c0c2f185b30dbe066c0f783a507460bdc1c7400580020a8c07c8001010a07b4481893510ae0d3c115800309820fb400288b90c1a36dc01b80e90416069402b83bf07020d3420582a10722030c3818b51085e19bc290813101a205b406480a9071100de24d83c7065a158c55d810507b2383c405874f0f06007c11d80db0e9632dc6d786e70ef21cac3bb80371b46118422d850f0895015e0d28056810b0004115821b07da091c1b0852b081604043ef40578006082c074822b045203fc0d5828b022e01c414180a6806f01ac54e805704ea0bc2016c3ed0bfe0c3c2fc40058456000c1f683f907060944191817d057e0adc25b822900c209fc13d866f050602540ed847301a2033414f81e88003000c0008005150e0fb41ce8453009a085c016876b038e1f7c04482850492118c014cb510429000649a80008007000c1ef83d70d0600dc1f68028806f1a0c1eb83ed1b821a7404383df008a0a1c23b819f078200dc09183c4805305746e08898800703e401482a310fa000c014836d05760e6c3068a8707da102c3b580590a36126c042866f0d3e0e0410d80ab071a07b411c80b1078e1092042c4b70e060e34142824908c6004a014c93501f2000c43e80bd06da0aec306839b0d4201ac54384c107da102c3b580590052141c289896b090a02bc2f08085047209243ef81031aea07b42bf89990e821d1c4e486ed06fa1aea042c36d057618341cd885700d6) (ReplayFast.packedGroup 6 0x2584074850f000211241e3826f065a181c03581a915ca049c00187810f161f443a5873b0bd6264400c836e80070004137832d0c0e06a42248005093634ec0fb8d5100a210d40018128800b00041f1862b17bd000e10e823b000a000a010c001078e09bc0a2893510ae25ac0958a7d1601003e0d2820b001e091c05e80e9058a03fc18c84cf081a0ef200ec07b117100361968b08801309a41ce800d0002126c43e82d3002a0e6c01682910c36088c49a8857001207b419783c7003a20243a4833306aa32dc03e401d800221f467889610d4a0f1c197849b05a60e6c01682910c360164303893510ae113c38787890f8a118469d843512d6121400e87ff1016201c181874b0f0e01dc1aa89990042180411d826314da1b0a00ecb010aaa01bc13e82ae801b000413482d310fa126c1ce844f12060b5401680291172186c02c87ad04de25ac112801d001a07b200ec00110fa1eb44b5826f05a6181c035893510ae0f1c6788485003a1d54404873918b22a7469a8260803b000402c849b0c0e1c3c3c487c51896118401187ff101626543a5819504c62642006c001034a089419682d310fa01ac227824706a200344f1811b0a02141429b8279098a0072006c21b048e069429580d5001a097a011cbe31a6a0ca437180e3004601b2016c0f10f7e0a4a014c00105220b5448182d310fa181c49a8857073a113c1288323034a00a40f6803506ce06c401640358d4a09a41e38903065a0b5443e806b126a215c3aa876310121d2462c8d3500d20ccc1aa848b08e21c6c1108034805b00043528269078e240c19682d505a621f424d860700d624d442b87c506ce00b43a0898b132a0c0c4028c591a6a123417287b705820cac1d081f903fd00b600082d504d221f41e38be305a6240c42b89350c0e0d9c242896b0f8a1c3c352832d00d601a4199835501c6098c11f85a504e2170411088210e9e1d744cb86fd074234d406c4029873a091c10d80728023000410581a50051002600081a5044608bc10d8343005a22a423d84990a5600441cf804b001204ec10384c500e2019c23480ac80e70694295832304a20bb40398075083210b4184407b80020c8c128820b034a131c141806100e20ad435182e280ef07c45628c4502b101be1748204800f09441038007035a0c72036cce5000101a643e80150285015e000822f0446086c1b088c680a72aec19a8a7a8093101c0f64045800206943508211120636dc022846703da0f8405e82f305de1db426786b105560b4420680ef030901166338000807b355c000403187ee00c2019c26910fa240c151800104de0cb4304839b034a084435084670dee0f840f68421062a13140408b55030e0bcc1778239076e1db416d85a6805f20344cc402988420c7c06584c4802f02ac33582e9067210ca003c163000d0046000816315162c0c454400389c619a420587028003000c00580030d060f5c00083ed0d3a00f400183d70d06005c34e8507010e04e40d3809d00220004587802f0ac2000c4c38029100a08e4378808d086a338a017c003013a00440008b0f10e622bc2b1805d06b500a61e5807a802f00a4001801106ea0fec22382d9005e000c1eb837507ba0b64014809d002e0f2c019886710c221ac40d8084806702746cd8be2805f00440008873115e158c0fa899e80230044017800307ae28f41f68c4917ae304c2c780ab04b2059c019402f80061a0c1eb800107da1a74017803d9ab2011423683ba805f000c008809d0092000c1eb82d900021a0c34e8533034a014c0a8832f0a0e021c035855f0d4200f411c824904ba0f1c5808d6b005e1ffc404881b0fce0c0c4e487c517fe05d40e580a507a9014e00183d70d061a741f683f709322f8427c80448093000c0d2801107ae0b6400086830d3a14cc043809d10e6017401e8239049209743f88347027605d44ab8be1076605440388005028100f61ef800280230044001868307ae0fb4624858f07d602ac03f8259011100ce21780448023000c014801105b100a6001868307ae00041f6869d07fa356402283df08da067c12784428023000c0088086802f021c0014011800602741ba80170052219c435881b10c2157c1ca80b9002100a600183751b3602740738439002307b401481a500060f5c008809900ee11a40cf8119031611fc0dd40178002000c1ba83fb088e027447c8873115e0e5c5d087810f16092c3a581e3002e00a612e83de802f00040018ba10f161cec02c860d12420f5c1ef809904721fc41528721016e13ca008c00307ae0fb4008834b069210b421780288023000c34183ed002e0bf40eb8010802f000c1eb83ed002e1ac4359820507b610b4014c1730e85005e0018683079e20da001c0030602005c134806b0002000c00a8961126a215c019836303da0cbc35283c7005203ac2b2803d07c20ecc117809705661ffc405830313921d2c17c81cb07462cc41c7817b196d00f6001836303da1a9410b800112c22a1c02b803d197225aa01ec1370a4a33ea014c003150e0fb40d282a3007a0ecc1ff8071009203ec077876b050a09242318a930051012610b83cd0ee6045a01ec003034a085c00a8291150e015c210838b098a11bc3974033802e0a8c001801510fa016400089610a3209a4148814f04be005c1b686a100660f841fb83b303da025c19783c71846)) (q (ReplayFast.packedGroup 6 0x365c45888af01ce2f8c21c815102320d0c1fb8b7d009d00460d2829d04620c8c12881b707ca0ef410382d7098e03cc171400d8002017428d8003013a181c24d862900d61a840168011002a016400680130f3a157c4f7801b007e0104417832d13c5006e000851b0c5234fc19e87e319e5004e000800d0d42146c3038921108623e414b832d1766047400987070e621d045dd811303c60552006c0010d42146c303849b01ce248442188f9052e0cb45d981210019005600086a10a36126c314806b1146208c45388af01ce157c4f785890b06123400a8bbd17fa193c1398de0802b07e402a815a8023069419b400785ea0042002c001089e000c00280070d0e02746cb849b0c0e21d449288470a36017401681a5002a018c02c801102a2179400d87410ffe38d4007c23b001d006e000832f108e2494314806b0fa227240bc830b17fe3004323848b003307e42388b0a802300440004015834a000c343829d04620c8c1288add036e0ef416b82e480230fdc106400f8432266469a84710915001e3438cc1096a147c25781e5058e153c15683ae800b0004001844f000a02740038d97093621d428d805d0059001e0008003089e001404e8d1d065a06943508d970c0e21d449288470a36017400885e5001e001c031846717660a5c1f7811d00261c1c3988bbb0bfa044a009c00104de0cb40008b1100d6002469f823d16a9001e00081a5053a0c8c1288007081e108415f86a302160af2007c001000602746cb81a50022179442386070c52347403580d501c6035c1a9800f00c6044c39887d11392080c185836e801f00040d2829d06460944003800f05ba103c21083bd01fe0c34009828e8023000402e851b1b2e211c49286070936000c04e86a11a3a0cb419b806300b209bc2338bb3052e0fbc006808f16161d040fc8bbd1621003608e806b01c6051c00487070e621ef417f82668013000431487d1139205e418586d4800b1a1425a851f058e347c26f400380060a8c001800500120004015861b043e07b4006804d002201bc5ab401188a6017c1c4805b00de1f7a006c0010d4200ac30d8629002a182c49a885712c200344b584490952142c5e98bc50b16163432283e904da271a006c001042e113c2928693026e02ec69481df06490026001800504d20004314800d12060514035893510ae1a841e580111b6e09bc08284670fa620441f780a10d761124095800880230f2c350832d00d622e400c89610aca03ac65c8b6112d61ffc29289c9002200f40f64019800222e412883230d4218a449a8453002207b41f385a3103220443ab875b132e090c0ea82c107620ee4173821d071a010c03c82731a2e05aa008c00104a20c8c10b8361098e0f8415e8bc700c205ac40c81710569003600086a11206085c0d2804511720c8c12884c7013e0f840f68bc7078e20643ad814d04850016000826910fa003400a839b126a215c001800512c2097c0518519006207b41e3816f0afa1ccc3f1881103a1001600086290d4221f400a839b00d624d442b844f000a04143e988110d7615fc0e9896b0892144c00840058002084400a82910c3621f41cd81a5000a25ac289858b003203dc13e81090832081200cc00f032e130449a8117068a06e4038807503da1dac00c876d077a05a411c810e803306340c4847302920252002c1a50a3a12d4002813d0989003600082d5120621f413489350006003445c87ad12d6006c00c8032803721f4057825e803300043148039003620f43a0400d85aa240c43e8269126a000c00c81eb0422037c1e5800d0035006600080030c0e18a41348903065a0b5443e801912d6112465a81250a2609cc5e4858b0e0e1d043ff80390646069400e896104be06d4104401d926a13040cb817f02d207b200cc00100060b54481887d04d224d4273801b0032097c00e81ed02c60c8c128815e803b00bc01e4019926a139c00d80af0a3a12d400c80d303d9006e00086a100720f2c3a0898b132a27244028bf50826002200cc197066100465e285b716d1003e1d4838d077e03dc23440098346123a002c001089e147425a819701ba18ec07e83a7052a15c41898dc70cb60392001c00904d20e74000800f0ac60f2c001849b126a215c2278005052236dc1ca8bcf00ae07b41978abb0d4a1ffc405880710120c0c3a587870f8a18042d985e303de020c1c7876f07ea0e8c0bd819b196e00ea002c001001e113c45c800504a20c8c0f68abb0ffe201440487d10f0a1bc43e280110a0e14542878961090a25ac04882251a1e37343ef8281071a004c167838105ce031c03c401180020aec2b1849b0c0e16cc2d585e303de00442848d3b03ee160400d8328802300042bf83cb10ae25ac1128dcd12c203ac2be8af30b22194c3dc89830911003e001800f052236dc11782230021003e45c801500f5000e000849b126a215c2278003001e240c15d8bcf005600dc02b81ec801f00040018607001e000424d893510ae09bc082874f0e661f8c0ca8b5b0b6a18040e683f3006e143c010400f80020cb42b1806b126a215c227800503da2aec35283d91c1e1ffc5b1801f01b61f444b0823f04e2033c0298449023625ac1128834800b22e41918251048e0d8412281db05920b92001c003045e088c01580108007000400e82910c36240c49a8857001e07b41e380210642) (ReplayFast.packedGroup 4 0xc1808007001200040438902800300241518001000a0a44004808710fa186c1cc800b12c22b0c0018c4903ce005c192400b80020024043849b000a0a4430d82d310fa000c04980010f5a25ac25a8009044a01641cc8003089e0e1c08d85050502079c1de84090ed90016002800300ca06440f68009010e21f463d800c8013002467f80010016000c06086f70091002e0058009000601940c882d903da240c01e8811132e26ac006c02712c1002e004800305b20592004c00300160e72003c111000500160018c490156163c129836b020e059c1f5879908d211cc14e876c8007000c0438005008e000a002c00305b20004303849b0c520014001809d00d6001c435881b10e61a8428a855f04aa27bc43085890b0634fc246844d19e61c943f087e30fd6263c4cb87c5176e261c5228009196e07ec028843701da026c01240078002000c002800d0d0e017428d809d0c0e126c6cb802d034a00440098059001e039c2af8cf1067e05440f5834307ee001a007c0010006027402e802d0d4218a4035892112b2210c00a8151060a0cbc00787d1139205e418586bb17fe122c00c8bbc801f0cbc3a087ff001e0d5200ac1a506860fdc08c82f480270004001809d00ba126c28d802d001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444876 : (runProg 6 (evenMask 217) (s2444876,get4 s2444876 0) p2444876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h36 h54 h56 h58 h60 h62 h92 h96 h100 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u118 := (R u54 Z2753 54)
  have u53 := (R u62 (R u56 (R u54 Z2755 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2764 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2767 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2768 54) 56) 62)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2444876 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3874,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u96 Z787 96),(R u96 Z1585 96),Z2645⟩,⟨⟨(R u7 Z316 7),Z3960,(R u7 Z316 7),(R u7 Z316 7)⟩,Z952,(R u101 Z1938 101),(R u121 Z3026 121)⟩,⟨⟨Z480,Z4045,Z480,Z480⟩,(R u71 Z1161 71),Z2220,Z3397⟩,⟨⟨(R Z621 u5 5),(R Z4166 u60 60),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1381,Z2383,Z3652⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3898,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z817 1),(R u96 (R Z1653 u92 92) 96),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z341 7),Z3981,(R u7 Z341 7),(R u7 Z341 7)⟩,Z991,(R u56 Z2031 56),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z499,Z4085,Z499,Z499⟩,(R u96 Z1213 96),Z2253,Z3467⟩,⟨Z665,Z1469,Z2430,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3920,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z891,Z1758,(R u56 (R u54 Z2875 54) 56)⟩,⟨⟨(R u1 Z402 1),(R Z4001 u22 22),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1023,Z2117,(R Z3235 u64 64)⟩,⟨⟨Z541,Z4116,Z541,Z541⟩,(R u121 Z1271 121),(R u37 Z2291 37),Z3563⟩,⟨Z705,Z1499,(R u57 Z2503 57),Z3760⟩⟩,⟨⟨⟨Z184,Z3940,Z184,Z184⟩,Z911,(R u36 Z1844 36),(R u121 Z2938 121)⟩,⟨⟨Z453,Z4024,Z453,Z453⟩,Z1114,(R Z2167 u122 122),Z3323⟩,⟨⟨Z577,(R Z4137 u60 60),Z577,Z577⟩,Z1331,Z2342,Z3594⟩,⟨(R u71 Z746 71),Z1553,Z2606,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,Z795,Z1590,(R u56 Z2654 56)⟩,⟨⟨(R u71 Z321 71),Z3964,(R u71 Z321 71),(R u71 Z321 71)⟩,Z964,(R u37 (R u7 Z1962 7) 37),(R u121 Z3036 121)⟩,⟨⟨Z484,Z4052,Z484,Z484⟩,(R u71 Z1169 71),Z2224,Z3433⟩,⟨Z629,(R Z1388 u92 92),Z2392,Z3658⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3902 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z845 65),(R u37 (R u1 Z1677 1) 37),(R u56 Z2811 56)⟩,⟨⟨(R u71 Z361 71),Z3986,(R u71 Z361 71),(R u71 Z361 71)⟩,Z996,(R u57 Z2067 57),(R u57 Z3118 57)⟩,⟨⟨Z512,Z4089,Z512,Z512⟩,(R u96 Z1225 96),Z2261,Z3488⟩,⟨Z678,Z1484,Z2439,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3924,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z897,(R u36 Z1773 36),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z422 65),(R Z4008 u22 22),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1051,(R Z2141 u58 58),(R u128 Z3240 128)⟩,⟨⟨Z549,(R Z4120 u50 50),Z549,Z549⟩,(R u121 Z1279 121),(R u101 Z2310 101),Z3569⟩,⟨(R u7 Z716 7),(R u62 Z1510 62),(R u121 Z2523 121),Z3764⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3944,(R Z192 u100 100),(R Z192 u100 100)⟩,Z921,(R u101 Z1890 101),(R u121 Z2942 121)⟩,⟨⟨Z457,(R Z4028 u50 50),Z457,Z457⟩,(R Z1126 u118 118),Z2187,Z3328⟩,⟨⟨Z590,Z4142,Z590,Z590⟩,(R Z1339 u122 122),Z2356,Z3604⟩,⟨Z754,Z1568,Z2616,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z800 96),Z1597,Z2677⟩,⟨⟨(R u71 Z330 71),Z3971,(R u71 Z330 71),(R u71 Z330 71)⟩,Z970,(R u101 (R u71 Z1988 71) 101),(R u121 Z3040 121)⟩,⟨⟨Z488,Z4057,Z488,Z488⟩,(R u71 Z1175 71),Z2230,Z3439⟩,⟨Z637,(R Z1392 u92 92),Z2408,Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3906,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z853 65),(R u101 (R u65 Z1703 65) 101),(R Z2832 u53 53)⟩,⟨⟨(R u71 Z367 71),Z3991,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1006,(R u57 Z2080 57),(R u121 Z3149 121)⟩,⟨⟨Z523,Z4093,Z523,Z523⟩,(R u57 Z1244 57),(R Z2270 u100 100),Z3508⟩,⟨Z689,Z1489,(R Z2460 u64 64),Z3724⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z3928 u50 50),(R u36 Z157 36),(R u36 Z157 36)⟩,Z903,(R u36 Z1819 36),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z430 65),(R Z4012 u22 22),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1058,Z2148,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨Z563,(R Z4126 u60 60),Z563,Z563⟩,Z1300,(R u101 Z2317 101),Z3575⟩,⟨(R u7 Z725 7),(R u96 Z1528 96),Z2570,Z3784⟩⟩,⟨⟨⟨Z287,Z3950,Z287,Z287⟩,Z932,(R u101 Z1896 101),Z2999⟩,⟨⟨Z469,Z4034,Z469,Z469⟩,(R u7 Z1135 7),Z2194,Z3337⟩,⟨⟨(R Z596 u92 92),Z4148,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1358,Z2368,Z3613⟩,⟨Z765,(R Z1574 u32 32),Z2626,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u96 Z804 96),(R u128 (R u96 Z1641 96) 128),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨(R u7 Z335 7),Z3975,(R u7 Z335 7),(R u7 Z335 7)⟩,Z981,Z2011,Z3086⟩,⟨⟨Z492,(R Z4062 u60 60),Z492,Z492⟩,(R u56 Z1201 56),(R u36 Z2238 36),Z3447⟩,⟨Z652,Z1402,Z2420,Z3701⟩⟩,⟨⟨⟨Z87,Z3913,Z87,Z87⟩,Z864,(R (R Z1737 u38 38) u50 50),(R Z2856 u120 120)⟩,⟨⟨(R u1 Z389 1),(R Z3996 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1019,(R u121 Z2100 121),Z3211⟩,⟨⟨Z531,Z4101,Z531,Z531⟩,(R u57 Z1251 57),Z2276,Z3514⟩,⟨Z701,Z1495,(R u128 Z2477 128),Z3754⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z3934 u60 60),(R u36 Z161 36),(R u36 Z161 36)⟩,Z907,(R u36 Z1840 36),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z444,Z4018,Z444,Z444⟩,Z1103,Z2158,Z3317⟩,⟨⟨Z571,Z4132,Z571,Z571⟩,(R Z1312 u58 58),(R u62 Z2332 62),Z3582⟩,⟨(R u71 Z739 71),(R u96 Z1537 96),(R Z2591 u122 122),Z3791⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3954 u50 50),(R Z295 u69 69),(R Z295 u69 69)⟩,Z945,(R u101 (R Z1904 u69 69) 101),(R u57 Z3013 57)⟩,⟨⟨Z476,Z4041,Z476,Z476⟩,(R u7 Z1145 7),Z2205,Z3385⟩,⟨⟨Z602,(R (R Z4155 u50 50) u60 60),Z602,Z602⟩,Z1364,(R Z2378 u126 126),Z3644⟩,⟨Z776,(R u96 Z1581 96),Z2641,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u96 Z790 96),(R u96 Z1586 96),Z2646⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3961 u22 22),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z954,(R u101 Z1940 101),(R u121 Z3027 121)⟩,⟨⟨Z481,(R Z4047 u60 60),Z481,Z481⟩,(R u71 Z1163 71),Z2221,Z3424⟩,⟨(R Z625 u5 5),Z1384,Z2385,Z3653⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3899,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z827 1),Z1659,(R u101 Z2746 101)⟩,⟨⟨(R u7 Z342 7),Z3982,(R u7 Z342 7),(R u7 Z342 7)⟩,Z992,(R (R Z2058 u100 100) u120 120),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z500,Z4086,Z500,Z500⟩,(R u96 Z1219 96),Z2255,Z3469⟩,⟨Z671,Z1470,Z2432,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3921,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z892,(R Z1760 u100 100),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z4003 u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1034,Z2135,(R Z3236 u64 64)⟩,⟨⟨Z545,Z4117,Z545,Z545⟩,(R u121 Z1274 121),Z2299,Z3564⟩,⟨(R u7 Z710 7),Z1500,(R (R Z2511 u50 50) u53 53),Z3761⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3941 u22 22),(R Z189 u100 100),(R Z189 u100 100)⟩,Z914,(R u37 Z1879 37),(R u121 Z2939 121)⟩,⟨⟨Z454,Z4025,Z454,Z454⟩,Z1123,(R Z2168 u122 122),Z3324⟩,⟨⟨Z579,Z4139,Z579,Z579⟩,(R (R Z1336 u92 92) u122 122),(R u62 Z2345 62),Z3595⟩,⟨(R u71 Z748 71),Z1564,Z2613,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z796 96),Z1592,(R u36 Z2657 36)⟩,⟨⟨(R u71 Z322 71),Z3966,(R u71 Z322 71),(R u71 Z322 71)⟩,Z966,(R u37 (R u7 Z1971 7) 37),(R u121 Z3037 121)⟩,⟨⟨Z485,Z4054,Z485,Z485⟩,(R u71 Z1171 71),(R u36 Z2225 36),Z3434⟩,⟨Z631,(R Z1389 u92 92),Z2394,Z3660⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3903,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z847 65),(R u37 (R u1 Z1678 1) 37),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z362 71),Z3988,(R u71 Z362 71),(R u71 Z362 71)⟩,Z999,(R u57 Z2070 57),(R u121 Z3142 121)⟩,⟨⟨Z515,Z4090,Z515,Z515⟩,Z1235,Z2262,Z3500⟩,⟨Z679,Z1485,(R Z2456 u64 64),Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3925,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z899,Z1791,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z424 65),(R Z4009 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1053,(R Z2142 u58 58),(R u128 Z3246 128)⟩,⟨⟨Z552,(R Z4121 u50 50),Z552,Z552⟩,(R u121 Z1280 121),(R u101 Z2311 101),Z3570⟩,⟨(R u7 Z720 7),(R u62 Z1519 62),(R u121 Z2525 121),Z3769⟩⟩,⟨⟨⟨Z247,Z3946,Z247,Z247⟩,Z922,(R u101 Z1891 101),(R u121 Z2943 121)⟩,⟨⟨Z459,Z4029,Z459,Z459⟩,(R Z1127 u118 118),Z2190,Z3333⟩,⟨⟨(R Z593 u92 92),(R Z4144 u60 60),(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1340 u92 92) u122 122),Z2359,Z3608⟩,⟨Z758,Z1569,Z2618,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u96 Z801 96),Z1598,Z2682⟩,⟨⟨(R u71 Z332 71),Z3972,(R u71 Z332 71),(R u71 Z332 71)⟩,Z971,(R u101 (R u71 Z1997 71) 101),(R u121 Z3041 121)⟩,⟨⟨Z489,Z4058,Z489,Z489⟩,Z1177,(R u36 Z2232 36),Z3441⟩,⟨Z644,Z1393,Z2409,Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3907,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z854 65),(R u101 (R u65 Z1704 65) 101),Z2843⟩,⟨⟨(R u71 Z368 71),Z3992,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1012,Z2086,(R u121 Z3150 121)⟩,⟨⟨Z525,Z4094,Z525,Z525⟩,(R u57 Z1245 57),(R Z2271 u100 100),Z3509⟩,⟨Z693,Z1490,(R Z2461 u64 64),Z3733⟩⟩,⟨⟨⟨Z158,Z3929,Z158,Z158⟩,Z904,(R u36 Z1820 36),(R u57 Z2926 57)⟩,⟨⟨Z436,(R (R Z4014 u22 22) u60 60),Z436,Z436⟩,Z1067,Z2152,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨Z567,(R Z4127 u60 60),Z567,Z567⟩,Z1305,Z2325,Z3577⟩,⟨Z728,(R u96 Z1529 96),Z2583,Z3786⟩⟩,⟨⟨⟨Z289,Z3951,Z289,Z289⟩,Z935,(R u101 Z1898 101),(R u57 Z3010 57)⟩,⟨⟨Z470,Z4037,Z470,Z470⟩,(R u7 Z1137 7),Z2195,Z3339⟩,⟨⟨(R Z597 u92 92),(R Z4150 u60 60),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1359,Z2370,Z3620⟩,⟨Z769,(R Z1577 u32 32),Z2627,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3895,(R u1 Z39 1),(R u1 Z39 1)⟩,Z806,(R u128 (R u96 Z1642 96) 128),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨(R u7 Z336 7),(R Z3977 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,Z982,(R u56 (R u36 Z2028 36) 56),(R u128 Z3095 128)⟩,⟨⟨Z493,Z4064,Z493,Z493⟩,(R (R Z1203 u22 22) u32 32),(R u36 Z2241 36),Z3449⟩,⟨Z653,Z1408,Z2424,Z3707⟩⟩,⟨⟨⟨Z88,Z3914,Z88,Z88⟩,Z866,Z1755,(R u56 (R u54 Z2860 54) 56)⟩,⟨⟨(R u1 Z392 1),Z3998,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1020 u92 92),(R u121 Z2102 121),(R Z3232 u64 64)⟩,⟨⟨Z535,Z4102,Z535,Z535⟩,(R u121 Z1265 121),(R u37 Z2278 37),Z3515⟩,⟨Z702,Z1496,(R u128 Z2480 128),Z3756⟩⟩,⟨⟨⟨Z178,Z3937,Z178,Z178⟩,Z908,(R u36 Z1841 36),(R u121 Z2935 121)⟩,⟨⟨Z446,Z4020,Z446,Z446⟩,Z1105,Z2161,Z3319⟩,⟨⟨Z572,Z4133,Z572,Z572⟩,(R Z1313 u58 58),(R u62 Z2335 62),Z3589⟩,⟨(R u71 Z740 71),(R u96 Z1538 96),(R (R Z2592 u118 118) u122 122),Z3792⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3955,(R Z298 u69 69),(R Z298 u69 69)⟩,Z947,(R u101 Z1932 101),(R u57 Z3014 57)⟩,⟨⟨Z477,Z4042,Z477,Z477⟩,(R u7 Z1146 7),Z2217,Z3386⟩,⟨⟨Z605,(R Z4157 u50 50),Z605,Z605⟩,Z1365,(R Z2379 u126 126),Z3645⟩,⟨(R Z779 u32 32),(R u96 Z1582 96),Z2642,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,Z791,(R u96 Z1588 96),Z2647⟩,⟨⟨(R u71 Z319 71),Z3962,(R u71 Z319 71),(R u71 Z319 71)⟩,Z958,(R Z1957 u118 118),(R u121 Z3028 121)⟩,⟨⟨Z482,Z4049,Z482,Z482⟩,(R u71 Z1165 71),Z2222,Z3427⟩,⟨Z626,Z1385,Z2388,Z3654⟩⟩,⟨⟨⟨Z61,Z3900,Z61,Z61⟩,(R u65 Z840 65),(R u37 (R u1 Z1666 1) 37),(R Z2748 u118 118)⟩,⟨⟨(R u7 Z343 7),Z3983,(R u7 Z343 7),(R u7 Z343 7)⟩,Z994,(R (R Z2060 u100 100) u120 120),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z503,Z4087,Z503,Z503⟩,Z1220,Z2256,Z3470⟩,⟨Z675,Z1472,Z2433,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3922,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z894,(R Z1761 u100 100),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z418 65),(R Z4004 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1046 u5 5) u22 22) u53 53),(R Z2138 u58 58),Z3237⟩,⟨⟨Z546,Z4118,Z546,Z546⟩,(R u121 Z1276 121),(R u101 Z2304 101),Z3566⟩,⟨(R u7 Z713 7),Z1506,(R u121 Z2516 121),Z3762⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3942,(R Z190 u100 100),(R Z190 u100 100)⟩,Z917,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R u121 Z2940 121)⟩,⟨⟨Z455,Z4026,Z455,Z455⟩,(R Z1124 u118 118),(R Z2169 u122 122),Z3325⟩,⟨⟨Z581,Z4140,Z581,Z581⟩,(R (R Z1337 u92 92) u122 122),(R u62 Z2348 62),Z3596⟩,⟨(R u71 Z749 71),Z1565,Z2614,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,Z797,Z1594,(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨(R u71 Z327 71),Z3967,(R u71 Z327 71),(R u71 Z327 71)⟩,Z967,(R u37 (R u7 Z1973 7) 37),(R u121 Z3038 121)⟩,⟨⟨Z486,Z4055,Z486,Z486⟩,(R u71 Z1172 71),Z2227,Z3436⟩,⟨Z632,(R Z1390 u92 92),Z2401,Z3663⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3904,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z849 65),(R u101 (R u65 Z1692 65) 101),(R u56 Z2815 56)⟩,⟨⟨(R u71 Z365 71),Z3989,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1002,(R u57 Z2074 57),(R u121 Z3143 121)⟩,⟨⟨Z519,(R Z4091 u50 50),Z519,Z519⟩,(R u57 Z1239 57),Z2265,Z3501⟩,⟨Z680,Z1487,(R Z2458 u64 64),Z3721⟩⟩,⟨⟨⟨Z141,Z3926,Z141,Z141⟩,Z901,(R Z1813 u100 100),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z427 65),(R Z4010 u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1054,(R Z2143 u58 58),(R u128 Z3247 128)⟩,⟨⟨Z557,Z4122,Z557,Z557⟩,Z1282,(R u101 Z2313 101),Z3572⟩,⟨(R u7 Z722 7),(R (R Z1521 u22 22) u32 32),(R u121 Z2529 121),Z3773⟩⟩,⟨⟨⟨Z284,Z3947,Z284,Z284⟩,Z924,(R u101 Z1892 101),(R u121 Z2944 121)⟩,⟨⟨Z460,(R Z4031 u60 60),Z460,Z460⟩,(R Z1128 u118 118),Z2191,Z3335⟩,⟨⟨Z594,Z4146,Z594,Z594⟩,Z1341,Z2362,Z3610⟩,⟨Z759,Z1571,Z2619,Z3832⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3884,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z802,Z1605,Z2688⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3973,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z973,(R u101 (R u71 Z1999 71) 101),(R u128 Z3083 128)⟩,⟨⟨Z490,(R Z4059 u50 50),Z490,Z490⟩,Z1182,(R u36 Z2234 36),Z3445⟩,⟨(R Z647 u69 69),Z1396,Z2415,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3908,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z856 65),Z1712,Z2850⟩,⟨⟨Z386,(R Z3993 u50 50),Z386,Z386⟩,(R Z1017 u92 92),(R u121 Z2093 121),(R u62 (R u54 Z3178 54) 62)⟩,⟨⟨Z526,(R Z4097 u60 60),Z526,Z526⟩,(R u57 Z1248 57),(R Z2274 u100 100),Z3510⟩,⟨Z699,Z1493,(R u128 Z2464 128),Z3746⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3930,(R u36 Z159 36),(R u36 Z159 36)⟩,Z905,(R u36 Z1822 36),(R u57 Z2927 57)⟩,⟨⟨Z440,(R Z4016 u22 22),Z440,Z440⟩,(R Z1072 u69 69),Z2154,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨Z569,Z4130,Z569,Z569⟩,(R Z1310 u58 58),Z2329,Z3578⟩,⟨(R u71 Z733 71),Z1531,(R (R Z2588 u118 118) u122 122),Z3787⟩⟩,⟨⟨⟨Z290,Z3952,Z290,Z290⟩,Z940,(R u101 Z1899 101),(R u57 Z3011 57)⟩,⟨⟨Z472,Z4039,Z472,Z472⟩,(R u7 Z1139 7),Z2201,Z3382⟩,⟨⟨(R Z598 u92 92),Z4152,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1362,Z2373,Z3635⟩,⟨Z771,(R Z1578 u32 32),Z2630,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3896,(R u1 Z41 1),(R u1 Z41 1)⟩,Z811,(R u128 (R u96 Z1648 96) 128),(R u101 Z2738 101)⟩,⟨⟨(R u7 Z337 7),Z3979,(R u7 Z337 7),(R u7 Z337 7)⟩,Z984,(R u36 Z2029 36),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z496,Z4082,Z496,Z496⟩,Z1209,Z2250,Z3456⟩,⟨Z659,(R (R Z1416 u32 32) u60 60),Z2427,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3918,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z878,Z1756,(R u56 (R u54 Z2862 54) 56)⟩,⟨⟨(R u1 Z396 1),(R Z3999 u22 22),(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1021 u92 92),(R u121 Z2106 121),(R Z3233 u64 64)⟩,⟨⟨Z538,Z4114,Z538,Z538⟩,(R u121 Z1268 121),(R u37 Z2281 37),Z3524⟩,⟨Z703,Z1497,Z2483,Z3758⟩⟩,⟨⟨⟨Z179,Z3938,Z179,Z179⟩,Z909,(R u36 Z1842 36),(R u121 Z2936 121)⟩,⟨⟨Z450,Z4021,Z450,Z450⟩,Z1107,(R Z2164 u122 122),Z3321⟩,⟨⟨Z573,(R Z4134 u50 50),Z573,Z573⟩,(R Z1314 u58 58),(R u62 Z2339 62),Z3591⟩,⟨(R u71 Z742 71),(R u96 Z1540 96),(R (R Z2593 u118 118) u122 122),Z3821⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3957 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,Z948,(R u101 Z1933 101),(R u57 Z3015 57)⟩,⟨⟨Z478,Z4043,Z478,Z478⟩,(R u7 Z1148 7),Z2218,Z3388⟩,⟨⟨Z609,(R Z4159 u60 60),Z609,Z609⟩,Z1366,(R Z2381 u126 126),Z3647⟩,⟨(R Z782 u32 32),(R u96 Z1583 96),Z2643,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u96 Z794 96),(R u96 Z1589 96),(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨(R u71 Z320 71),Z3963,(R u71 Z320 71),(R u71 Z320 71)⟩,Z961,Z1958,(R u121 Z3029 121)⟩,⟨⟨Z483,Z4051,Z483,Z483⟩,(R u71 Z1167 71),Z2223,Z3432⟩,⟨Z628,Z1387,Z2389,Z3656⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3901 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u65 Z843 65),(R u37 (R u1 Z1672 1) 37),Z2806⟩,⟨⟨Z360,Z3985,Z360,Z360⟩,Z995,Z2064,(R u57 Z3117 57)⟩,⟨⟨Z509,Z4088,Z509,Z509⟩,(R u96 Z1222 96),Z2259,Z3475⟩,⟨Z677,Z1473,Z2435,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3923,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z895,Z1765,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z421 65),(R Z4007 u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1050,(R Z2140 u58 58),(R u128 Z3239 128)⟩,⟨⟨Z547,Z4119,Z547,Z547⟩,(R u121 Z1277 121),(R u101 Z2307 101),Z3568⟩,⟨(R u7 Z714 7),(R u62 Z1507 62),(R u121 Z2519 121),Z3763⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3943,(R Z191 u100 100),(R Z191 u100 100)⟩,Z919,(R u101 Z1889 101),(R u121 Z2941 121)⟩,⟨⟨Z456,Z4027,Z456,Z456⟩,(R Z1125 u118 118),Z2170,Z3327⟩,⟨⟨Z587,(R Z4141 u50 50),Z587,Z587⟩,(R (R Z1338 u92 92) u122 122),(R Z2351 u38 38),Z3602⟩,⟨(R u71 Z751 71),Z1566,Z2615,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z798 96),Z1595,Z2675⟩,⟨⟨(R u71 Z328 71),Z3970,(R u71 Z328 71),(R u71 Z328 71)⟩,Z969,(R u37 (R u7 Z1974 7) 37),(R u121 Z3039 121)⟩,⟨⟨Z487,Z4056,Z487,Z487⟩,(R u71 Z1174 71),(R u36 Z2228 36),Z3437⟩,⟨Z635,(R Z1391 u92 92),Z2404,Z3665⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3905,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z851 65),(R u101 (R u65 Z1698 65) 101),Z2824⟩,⟨⟨(R u71 Z366 71),Z3990,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1003,(R u57 Z2076 57),(R u121 Z3144 121)⟩,⟨⟨Z522,(R Z4092 u50 50),Z522,Z522⟩,(R u57 Z1242 57),Z2268,Z3505⟩,⟨Z682,Z1488,(R Z2459 u64 64),Z3722⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z3927 u50 50),(R u36 Z156 36),(R u36 Z156 36)⟩,Z902,(R Z1814 u100 100),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4011 u22 22) u50 50),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1056,Z2145,Z3263⟩,⟨⟨Z558,Z4123,Z558,Z558⟩,Z1288,(R u101 Z2316 101),Z3574⟩,⟨(R u7 Z723 7),(R u96 Z1527 96),(R u121 Z2532 121),Z3774⟩⟩,⟨⟨⟨Z285,Z3949,Z285,Z285⟩,Z926,(R u101 Z1895 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z467,Z4033,Z467,Z467⟩,Z1129,Z2193,Z3336⟩,⟨⟨(R Z595 u92 92),(R Z4147 u50 50),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1347,Z2366,Z3611⟩,⟨Z762,Z1572,Z2625,Z3833⟩⟩⟩,⟨⟨⟨⟨Z35,Z3885,Z35,Z35⟩,(R u96 Z803 96),(R u128 (R u96 Z1636 96) 128),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z334,(R Z3974 u50 50),Z334,Z334⟩,Z975,(R u101 (R u71 Z2000 71) 101),(R u128 Z3084 128)⟩,⟨⟨Z491,Z4060,Z491,Z491⟩,(R u56 Z1189 56),Z2236,Z3446⟩,⟨(R Z651 u69 69),Z1397,Z2418,Z3699⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3912,(R u65 Z71 65),(R u65 Z71 65)⟩,Z859,(R u36 Z1727 36),(R Z2855 u120 120)⟩,⟨⟨Z387,Z3994,Z387,Z387⟩,(R Z1018 u92 92),(R u121 Z2096 121),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨⟨Z529,(R Z4098 u60 60),Z529,Z529⟩,(R u57 Z1250 57),(R Z2275 u100 100),Z3512⟩,⟨Z700,Z1494,(R u128 Z2473 128),Z3752⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z3933 u60 60),(R u36 Z160 36),(R u36 Z160 36)⟩,Z906,(R u36 Z1839 36),(R u57 Z2928 57)⟩,⟨⟨Z443,Z4017,Z443,Z443⟩,(R Z1075 u69 69),Z2156,(R u128 (R (R Z3311 u120 120) u126 126) 128)⟩,⟨⟨Z570,Z4131,Z570,Z570⟩,(R Z1311 u58 58),Z2330,Z3579⟩,⟨(R u71 Z736 71),Z1534,(R (R Z2589 u118 118) u122 122),Z3789⟩⟩,⟨⟨⟨Z293,Z3953,Z293,Z293⟩,Z943,(R u101 Z1901 101),(R u57 Z3012 57)⟩,⟨⟨Z473,Z4040,Z473,Z473⟩,(R u7 Z1143 7),Z2203,Z3384⟩,⟨⟨Z599,(R Z4153 u50 50),Z599,Z599⟩,Z1363,(R Z2376 u126 126),Z3641⟩,⟨Z773,(R u96 Z1580 96),Z2639,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3897,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z814 1),(R u128 (R u96 Z1652 96) 128),(R u101 Z2740 101)⟩,⟨⟨(R u7 Z339 7),(R Z3980 u22 22),(R u7 Z339 7),(R u7 Z339 7)⟩,Z987,(R u56 (R u36 Z2030 36) 56),Z3105⟩,⟨⟨Z497,Z4084,Z497,Z497⟩,(R u96 Z1210 96),Z2252,Z3458⟩,⟨Z664,Z1447,Z2429,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3919,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z887 u22 22) u50 50),Z1757,(R u56 (R u54 Z2863 54) 56)⟩,⟨⟨(R u1 Z398 1),(R Z4000 u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1022 u92 92),(R u121 Z2109 121),(R Z3234 u64 64)⟩,⟨⟨Z540,Z4115,Z540,Z540⟩,(R u121 Z1270 121),(R u37 Z2285 37),Z3545⟩,⟨Z704,Z1498,Z2488,Z3759⟩⟩,⟨⟨⟨Z181,Z3939,Z181,Z181⟩,Z910,(R u36 Z1843 36),(R u121 Z2937 121)⟩,⟨⟨Z452,Z4023,Z452,Z452⟩,Z1108,(R Z2166 u122 122),Z3322⟩,⟨⟨Z576,Z4135,Z576,Z576⟩,Z1322,(R u62 Z2341 62),Z3593⟩,⟨(R u71 Z745 71),Z1543,Z2594,Z3823⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3959,(R u7 Z315 7),(R u7 Z315 7)⟩,Z950,(R u101 Z1936 101),(R Z3024 u60 60)⟩,⟨⟨Z479,(R Z4044 u50 50),Z479,Z479⟩,(R u7 Z1149 7),Z2219,Z3390⟩,⟨⟨(R Z620 u5 5),Z4161,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1367,Z2382,Z3651⟩,⟨Z785,(R u96 Z1584 96),Z2644,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444876 ok2444876)
