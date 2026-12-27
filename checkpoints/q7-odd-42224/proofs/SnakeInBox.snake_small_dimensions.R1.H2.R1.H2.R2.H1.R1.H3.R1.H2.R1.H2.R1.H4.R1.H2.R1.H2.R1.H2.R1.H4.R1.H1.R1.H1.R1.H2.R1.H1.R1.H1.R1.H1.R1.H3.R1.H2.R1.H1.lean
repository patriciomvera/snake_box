import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s830222 : Store4 := (node (node (node (node (node (lf 155653) (lf 103916265447589) (lf 128108608659625) (lf 3424627)) (node (lf 14027202705) (lf 8486466157489704943750) (lf 13577312605488242360368) (lf 12215189544)) (node (lf 155037179535378) (lf 12544200349672429731908) (lf 139104127525053) (lf 16107044931)) (node (lf 127005875314855) (lf 6510338139) (lf 3375413) (lf 127005875314855))) (node (node (lf 11074084997) (lf 101717107974313) (lf 16712016041) (lf 3473791)) (node (lf 5704458261) (lf 1925339) (lf 811059) (lf 12080144436)) (node (lf 53328528744465) (lf 12617996333166656897046) (lf 3162371) (lf 2031695)) (node (lf 101716705222821) (lf 141302345474257) (lf 3342663) (lf 101716705222821))) (node (node (lf 9739988966106397196292) (lf 1126002723126591642) (lf 7584194661) (lf 14227767303)) (node (lf 47830433718291) (lf 1695823) (lf 16577781943) (lf 1695926)) (node (lf 1351717) (lf 6241869851) (lf 3211535) (lf 125359358771296)) (node (lf 11745452199) (lf 15772475619) (lf 3227993) (lf 11745452199))) (node (node (lf 1433759) (lf 55531042021381) (lf 1135039063399366860) (lf 98966247473176)) (node (lf 48930482233365) (lf 15101206673) (lf 16980599003) (lf 15302344804)) (node (lf 125905424130211) (lf 8389402717) (lf 3391773) (lf 125905424130211)) (node (lf 1466419) (lf 1062977070777794724) (lf 3359079) (lf 1466419)))) (node (node (node (lf 1204357) (lf 846777897163571364) (lf 16712016103) (lf 3219847)) (node (lf 10134659219) (lf 114362498449544) (lf 141303419347121) (lf 11274936360)) (node (lf 1279072873453092876) (lf 12544200349672429617172) (lf 1139548160517701820) (lf 16912449603)) (node (lf 8486285992611741450374) (lf 123710025195679) (lf 3506485) (lf 8486285992611741450374))) (node (node (lf 13221798021) (lf 136901614297257) (lf 16040960235) (lf 10201653272)) (node (lf 3556941829) (lf 6241787981) (lf 2023651) (lf 116560312827956)) (node (lf 123705863905425) (lf 1108007568553951430) (lf 3252619) (lf 117661971955796)) (node (lf 8560118005452542083208) (lf 1013431976714698912) (lf 3260747) (lf 8560118005452542083208))) (node (node (lf 92919001325701) (lf 16912982196) (lf 68726792429645) (lf 15033491552)) (node (lf 1252047976952643590) (lf 909391) (lf 140754200477928) (lf 15302312036)) (node (lf 3557072931) (lf 16846151899) (lf 3522835) (lf 138553498501216)) (node (lf 401449) (lf 1876069) (lf 3375457) (lf 401449))) (node (node (lf 1187857) (lf 15369609413) (lf 7449960551) (lf 13087473688)) (node (lf 10330573011789929414664) (lf 5839167571) (lf 2072701) (lf 16912957564)) (node (lf 125905424130181) (lf 8389369933) (lf 3211559) (lf 125905424130181)) (node (lf 12550840499) (lf 13208337187768711561254) (lf 3539303) (lf 12550840499)))) (node (node (node (lf 1597603) (lf 846777897163456660) (lf 16175145189) (lf 3441021)) (node (lf 7748434236364146507923) (lf 127557309071496) (lf 8892402629997261095088) (lf 123156577386536)) (node (lf 10671579287) (lf 120960574963860) (lf 210014909087838) (lf 15033172047)) (node (lf 22542605918217) (lf 53332690018385) (lf 3408193) (lf 22542605918217))) (node (node (lf 581639) (lf 136901614280857) (lf 15772442795) (lf 12080701492)) (node (lf 117108257235091) (lf 5167947789) (lf 2056403) (lf 126455917625396)) (node (lf 2617548835) (lf 1108007568553853078) (lf 3449251) (lf 131955623329876)) (node (lf 163834346430498) (lf 6913040483) (lf 3391829) (lf 163834346430498))) (node (node (lf 11342585993) (lf 581699) (lf 139104127639781) (lf 15436144742)) (node (lf 118209782161559) (lf 1958095) (lf 140754200363192) (lf 16912924796)) (node (lf 6778331173) (lf 68725987057755) (lf 3375385) (lf 138553766936676)) (node (lf 925745) (lf 13134568224772871192612) (lf 3514795) (lf 925745))) (node (node (lf 5435957257) (lf 15369543813) (lf 1076488969238724782) (lf 117657945423896)) (node (lf 101715631349911) (lf 14430150867) (lf 1711436586065690716) (lf 14228676692)) (node (lf 1026919682161262724) (lf 123709890928845) (lf 3424553) (lf 1026919682161262724)) (node (lf 12282388643) (lf 9076843046387410583718) (lf 3375473) (lf 12282388643)))) (node (node (node (lf 2483101701) (lf 1107986675685277846) (lf 15638241449) (lf 3359103)) (node (lf 3556941843) (lf 1925325) (lf 1007715) (lf 16644374568)) (node (lf 270361) (lf 1761367) (lf 141303956250849) (lf 15435874383)) (node (lf 10920940892388331929636) (lf 12986944728738600452128) (lf 3522881) (lf 10920940892388331929636))) (node (node (lf 1630343) (lf 846779546229620890) (lf 68727060930667) (lf 1523847)) (node (lf 117110136316053) (lf 15906513101) (lf 16712130791) (lf 1523894)) (node (lf 11476967587) (lf 53332287332377) (lf 3178761) (lf 125358687682646)) (node (lf 1351139265060618276) (lf 106993846205060452603936802) (lf 3359063) (lf 1351139265060618276))) (node (node (lf 106501) (lf 1630403) (lf 139104127590605) (lf 2031751)) (node (lf 7895918115861830975622) (lf 62128917192721) (lf 8389615707) (lf 1695930)) (node (lf 3557072901) (lf 8389369947) (lf 3490073) (lf 16644964464)) (node (lf 132503030849705) (lf 1062977070778040516) (lf 3391845) (lf 132503030849705))) (node (node (lf 11879456905) (lf 1630279) (lf 62129722499121) (lf 131951596797976)) (node (lf 828746454143238280) (lf 14430134419) (lf 141304224768189) (lf 15301640259)) (node (lf 1324114368157466630) (lf 1135030266232520908) (lf 3244331) (lf 1324114368157466630)) (node (lf 169328347856932) (lf 62129454243881) (lf 3506545) (lf 169328347856932))))) (node (node (node (node (lf 286725) (lf 103916265447573) (lf 136905372803303) (lf 3252619)) (node (lf 3422724115) (lf 15637995717) (lf 13577312604388730732592) (lf 12483625000)) (node (lf 119857371898002) (lf 12544200349672429731860) (lf 1153060609606910172) (lf 16107724912)) (node (lf 127005875298467) (lf 6510338135) (lf 3391797) (lf 127005875298467))) (node (node (lf 13221568645) (lf 101717107974297) (lf 9150666052579048063144) (lf 3506559)) (node (lf 29138736029701) (lf 1053962173398220994) (lf 679987) (lf 13087703092)) (node (lf 6509830169) (lf 12617969311018801217558) (lf 3187075) (lf 2031823)) (node (lf 101716168319113) (lf 141302345474209) (lf 3162443) (lf 101716168319113))) (node (node (lf 9740061023700435124228) (lf 139100906021045) (lf 68727060930637) (lf 14228185172)) (node (lf 1252013892092182534) (lf 663631) (lf 16577650871) (lf 14228570196)) (node (lf 2751766563) (lf 14967087323) (lf 3244303) (lf 126458870415456)) (node (lf 16040452267) (lf 15504007331) (lf 3211615) (lf 16040452267))) (node (node (lf 1695903) (lf 11953868503918561476612) (lf 1957999) (lf 12215058456)) (node (lf 48930482233353) (lf 16174948497) (lf 16980598971) (lf 15436562534)) (node (lf 125906229436579) (lf 68725718556749) (lf 3440925) (lf 125906229436579)) (node (lf 3557187619) (lf 1892455) (lf 3424615) (lf 3557187619)))) (node (node (node (lf 1597573) (lf 846777897163571348) (lf 136904835915945) (lf 3375485)) (node (lf 10403094675) (lf 1044949476048404616) (lf 141303419117745) (lf 13892911144)) (node (lf 1279072873855746060) (lf 121510330785989) (lf 1153060608667254972) (lf 16913031292)) (node (lf 8486322024707295297670) (lf 123710025162911) (lf 3522869) (lf 8486322024707295297670))) (node (node (lf 73735) (lf 136901614297241) (lf 15906726059) (lf 11274616839)) (node (lf 5704687637) (lf 7315529805) (lf 2023635) (lf 117659824472116)) (node (lf 88521290481808) (lf 999917328870719638) (lf 3285391) (lf 123159530176596)) (node (lf 8560118009301034123400) (lf 1153045214564843680) (lf 3342667) (lf 8560118009301034123400))) (node (node (lf 10268778629) (lf 401441) (lf 8389501029) (lf 15301640199)) (node (lf 100615582834835) (lf 1712335) (lf 1153058410315186360) (lf 15436529766)) (node (lf 55528894275619) (lf 14967070875) (lf 3211543) (lf 126459138850916)) (node (lf 3288670225) (lf 59930162274341) (lf 3408225) (lf 3288670225))) (node (node (lf 3288473613) (lf 13758931077) (lf 132507192090855) (lf 10201194520)) (node (lf 10330573015638421454856) (lf 6107603027) (lf 1711436586065690716) (lf 1695811)) (node (lf 125906229436549) (lf 123709890978005) (lf 3227943) (lf 125906229436549)) (node (lf 12148170915) (lf 13208364209366475784230) (lf 3359083) (lf 12148170915)))) (node (node (node (lf 873787397950718084) (lf 101717107859607) (lf 132506789388457) (lf 3473789)) (node (lf 1220629) (lf 745549) (lf 9445818464107209818288) (lf 125355600674856)) (node (lf 14966579355) (lf 117112082825364) (lf 141304224751857) (lf 15034081376)) (node (lf 26940786663433) (lf 53332555800609) (lf 3440961) (lf 26940786663433))) (node (node (lf 1122439) (lf 136901614182553) (lf 9224444023324234498218) (lf 1490951)) (node (lf 117110136283283) (lf 7315628109) (lf 1859795) (lf 131953475846196)) (node (lf 2886000675) (lf 53332287348821) (lf 3482023) (lf 16644735060)) (node (lf 128654538793122) (lf 7181475939) (lf 3424597) (lf 128654538793122))) (node (node (lf 11342651529) (lf 680003) (lf 139104396091621) (lf 16107044871)) (node (lf 118209782145171) (lf 1712209) (lf 2056315) (lf 1523779)) (node (lf 29139809902597) (lf 6510321755) (lf 3408153) (lf 131956831289446)) (node (lf 3288670225) (lf 13134568226422339960868) (lf 3539297) (lf 3288670225))) (node (node (lf 5436088337) (lf 125908377247941) (lf 1974385) (lf 123155503644696)) (node (lf 101715631349897) (lf 14698586323) (lf 1711436586065690716) (lf 14362001475)) (node (lf 1368103) (lf 139103322218709) (lf 3457321) (lf 1368103)) (node (lf 12282388627) (lf 1908841) (lf 3408241) (lf 12282388627)))) (node (node (node (lf 4630585349) (lf 9076626847213796245654) (lf 16712081641) (lf 3383707)) (node (lf 46732801122323) (lf 1794255) (lf 1007699) (lf 138549740404776)) (node (lf 270353) (lf 48934106587207) (lf 141304157634800) (lf 15436734566)) (node (lf 10920940892388331929608) (lf 12986944728738332016672) (lf 3547567) (lf 10920940892388331929608))) (node (node (lf 1122313) (lf 1126003273486450858) (lf 68726792478821) (lf 1597575)) (node (lf 117110136283269) (lf 14832738501) (lf 16712130775) (lf 1491011)) (node (lf 15235063971) (lf 1549291054346977304) (lf 3227913) (lf 131955757547606)) (node (lf 1351139265060569100) (lf 15504023779) (lf 3424599) (lf 1351139265060569100))) (node (node (lf 148439304372230) (lf 1728707) (lf 1135039063399416036) (lf 16912449543)) (node (lf 7896026205551422750854) (lf 12396644407632502292496) (lf 1007723) (lf 14228602964)) (node (lf 6778429477) (lf 68725987057749) (lf 3522841) (lf 138554572243056)) (node (lf 132503030800529) (lf 1062977070778040484) (lf 3424613) (lf 132503030800529))) (node (node (lf 14026940553) (lf 12027664488512300269574) (lf 13577312605488510992464) (lf 16644243480)) (node (lf 828750302635278472) (lf 8043744303020015894674) (lf 141304224653533) (lf 15302418532)) (node (lf 100616656707747) (lf 1135028616763703500) (lf 3391789) (lf 100616656707747)) (node (lf 169328347856916) (lf 62129454227497) (lf 3539313) (lf 169328347856916))))) (node (node (node (node (lf 286739) (lf 101716973625493) (lf 16175145191) (lf 3449251)) (node (lf 1812127763) (lf 13356277897) (lf 141303419363565) (lf 11274838056)) (node (lf 1279039888104259596) (lf 12544182333624451366932) (lf 1153060609606910140) (lf 2031683)) (node (lf 127005875364007) (lf 12913153249393756520526) (lf 3424565) (lf 127005875364007))) (node (node (lf 11074183301) (lf 136901614297269) (lf 7315742763) (lf 3539327)) (node (lf 46730922074117) (lf 1679437) (lf 1666398938913718322) (lf 12080242740)) (node (lf 6509830161) (lf 12617996333166656798742) (lf 3195139) (lf 16912449615)) (node (lf 101716705222793) (lf 141302345375905) (lf 3195211) (lf 101716705222793))) (node (node (lf 84122371432581) (lf 12685099188) (lf 8389533805) (lf 14362001415)) (node (lf 10256777027746147745798) (lf 647239) (lf 141303956299961) (lf 14362787926)) (node (lf 29139809902627) (lf 16846135515) (lf 3260687) (lf 131956428636256)) (node (lf 16040452263) (lf 15772442787) (lf 3277151) (lf 16040452263))) (node (node (lf 1695919) (lf 11953940561512599404548) (lf 7584211051) (lf 12483493912)) (node (lf 10330320810210796666888) (lf 8855446076609906966672) (lf 16846250171) (lf 16107651184)) (node (lf 99517145063557) (lf 6241820749) (lf 3490077) (lf 99517145063557)) (node (lf 3557187603) (lf 13208364209916567371846) (lf 3457383) (lf 3557187603)))) (node (node (node (lf 1335443) (lf 828761849185206420) (lf 15638257833) (lf 3391869)) (node (lf 10403111059) (lf 127556637982856) (lf 9445818464107210014928) (lf 116559507521576)) (node (lf 10805829783) (lf 121510330785941) (lf 1007711) (lf 14227767375)) (node (lf 1384489) (lf 1008928926708908190) (lf 3350935) (lf 1384489))) (node (node (lf 188423) (lf 101716973658265) (lf 16040943843) (lf 11275395112)) (node (lf 46732801122309) (lf 6241755205) (lf 2023603) (lf 123157382692916)) (node (lf 123156108132496) (lf 1108007568553951382) (lf 3350935) (lf 125358553464916)) (node (lf 8560118009301034107016) (lf 1153045214430625952) (lf 3178833) (lf 8560118009301034107016))) (node (node (lf 11342520453) (lf 21475229728) (lf 132507057873125) (lf 15301927012)) (node (lf 118207768879251) (lf 1695943) (lf 140754200477880) (lf 16107618416)) (node (lf 3557105701) (lf 14698569883) (lf 3227927) (lf 131956697071716)) (node (lf 7583703081) (lf 13134568226422340206628) (lf 3440993) (lf 7583703081))) (node (node (lf 2214731785) (lf 15369674949) (lf 132507192058031) (lf 13892780056)) (node (lf 10330573015638421438472) (lf 5704933395) (lf 208915598884972) (lf 1695939)) (node (lf 810740302977712260) (lf 139103322218715) (lf 3375401) (lf 810740302977712260)) (node (lf 12148170899) (lf 9076870068535266394310) (lf 3539307) (lf 12148170899)))) (node (node (node (lf 1089541) (lf 828762948696850582) (lf 16712016101) (lf 3506557)) (node (lf 29138736029715) (lf 12175328519692063703106) (lf 9445818464106941382832) (lf 126455112319016)) (node (lf 14966579351) (lf 990909030104334484) (lf 141304224751841) (lf 15301640271)) (node (lf 26940786647049) (lf 12986944728738600517712) (lf 3473729) (lf 26940786647049))) (node (node (lf 1237127) (lf 833265998702641304) (lf 1941613) (lf 1491079)) (node (lf 99516071190661) (lf 14027432133) (lf 1728691) (lf 16644472884)) (node (lf 6644097059) (lf 48934106603545) (lf 3514795) (lf 138552693194836)) (node (lf 3288637453) (lf 6778806307) (lf 3490133) (lf 3288637453))) (node (node (lf 6198790635083801870468) (lf 811075) (lf 132507057823949) (lf 16107233392)) (node (lf 118209782210711) (lf 62128917192781) (lf 1024123) (lf 1597626)) (node (lf 55528894308389) (lf 68725718605909) (lf 3424537) (lf 16644882534)) (node (lf 7583703081) (lf 130307766132963) (lf 3228003) (lf 7583703081))) (node (node (lf 5436219409) (lf 125908377182341) (lf 62129856946281) (lf 125354526933016)) (node (lf 720660063086346376) (lf 14295916691) (lf 208915598770268) (lf 15033172035)) (node (lf 56627600613411) (lf 139103322218701) (lf 3522857) (lf 56627600613411)) (node (lf 12550824083) (lf 62129454243941) (lf 3457393) (lf 12550824083)))) (node (node (node (lf 4630814725) (lf 1107986675685179542) (lf 136905372803241) (lf 3408255)) (node (lf 1677893637) (lf 1925327) (lf 1007667) (lf 12215287860)) (node (lf 794657) (lf 52232775721031) (lf 141304157569248) (lf 16107044943)) (node (lf 10920940892388331913224) (lf 12986944727638820388896) (lf 3178821) (lf 10920940892388331913224))) (node (node (lf 22541666164741) (lf 1126003273486450842) (lf 68727060930661) (lf 1695751)) (node (lf 810731505810817156) (lf 15906480325) (lf 16712130743) (lf 1597622)) (node (lf 11476983971) (lf 6376104027) (lf 3326217) (lf 16644751446)) (node (lf 11879702695) (lf 15772459235) (lf 3490135) (lf 11879702695))) (node (node (lf 1433745) (lf 1859779) (lf 1080994218402152652) (lf 16912539772)) (node (lf 1253401) (lf 12396716465226540220432) (lf 1007707) (lf 14362820694)) (node (lf 55528894275589) (lf 6510321749) (lf 3195163) (lf 16913465468)) (node (lf 97318457376912) (lf 1044961022799544484) (lf 3457381) (lf 97318457376912))) (node (node (lf 11879587985) (lf 12027736546106338197510) (lf 13577312605488510992432) (lf 138548666662936)) (node (lf 828750302635262088) (lf 1744981) (lf 141304224653501) (lf 15435874371)) (node (lf 100617059377319) (lf 1826911) (lf 3457325) (lf 100617059377319)) (node (lf 1387137825643986964) (lf 136904835916005) (lf 3359091) (lf 1387137825643986964))))) (node (node (node (node (lf 9518817198302440767492) (lf 103915996881045) (lf 132506789404841) (lf 3187075)) (node (lf 82814444134824463330082835) (lf 127557309087940) (lf 141303419347153) (lf 13087604776)) (node (lf 1279072873855795220) (lf 12544200348022960848916) (lf 1153060609606779068) (lf 2031811)) (node (lf 6715398561535624495238) (lf 123710025195735) (lf 3473717) (lf 6715398561535624495238))) (node (node (lf 13221666949) (lf 101717107875993) (lf 109412288176133265261609002) (lf 10200743943)) (node (lf 46732801155093) (lf 5436448837) (lf 2056439) (lf 13893009460)) (node (lf 123705863954585) (lf 12617996332616565440534) (lf 3227907) (lf 16913129596)) (node (lf 8560118009301034123428) (lf 1153045214564942032) (lf 3244363) (lf 8560118009301034123428))) (node (node (lf 92918464454789) (lf 16912982202) (lf 7584194637) (lf 15033171975)) (node (lf 1252047977019793414) (lf 778319) (lf 141303956185273) (lf 15033876576)) (node (lf 55528088969251) (lf 14832853147) (lf 3326223) (lf 16644833376)) (node (lf 1450033) (lf 8634112179769926238370) (lf 3342687) (lf 1450033))) (node (node (lf 927837191354318982) (lf 14295867589) (lf 7584211047) (lf 10201096216)) (node (lf 10330573015638421454868) (lf 1728595) (lf 16846119099) (lf 2031802)) (node (lf 125906229469349) (lf 8389369941) (lf 3522845) (lf 125906229469349)) (node (lf 12282405043) (lf 13208364209916567371814) (lf 3506535) (lf 12282405043)))) (node (node (node (lf 1597587) (lf 846776247694688404) (lf 136905372803301) (lf 3416479)) (node (lf 14161240211) (lf 127557309087880) (lf 9445818464107210014896) (lf 117659019165736)) (node (lf 14966595743) (lf 120960574963908) (lf 909407) (lf 14228774996)) (node (lf 26940786663461) (lf 1843297) (lf 3375425) (lf 26940786663461))) (node (node (lf 319495) (lf 136901614280873) (lf 16040943787) (lf 12080021511)) (node (lf 99516071190675) (lf 7315497029) (lf 2056419) (lf 125356405981236)) (node (lf 1335331) (lf 1108003719927611542) (lf 3416479) (lf 126458065109076)) (node (lf 1400875) (lf 1859683) (lf 3342673) (lf 1400875))) (node (node (lf 10268844169) (lf 565315) (lf 139104396091627) (lf 15435874311)) (node (lf 100615985504407) (lf 1827023) (lf 136905708339384) (lf 2031798)) (node (lf 2751766533) (lf 1810525) (lf 3277079) (lf 16644866148)) (node (lf 401425) (lf 13134550210374361710628) (lf 3490145) (lf 401425))) (node (node (lf 3288473609) (lf 14295801989) (lf 1080995317913600174) (lf 116558433779736)) (node (lf 101715094462613) (lf 6107619411) (lf 208915598884956) (lf 14227767363)) (node (lf 1026913085091496068) (lf 139103053766869) (lf 3408169) (lf 1026913085091496068)) (node (lf 12550856883) (lf 9076870068535266394278) (lf 3285391) (lf 12550856883)))) (node (node (node (lf 872488965) (lf 1107986675685277862) (lf 136904835899561) (lf 3539325)) (node (lf 46730922074131) (lf 1695949) (lf 9445818463007429755056) (lf 131952670539816)) (node (lf 1318945) (lf 120960574849172) (lf 141304224686305) (lf 15302516836)) (node (lf 10920688686960707141640) (lf 12986944728738600517664) (lf 3506497) (lf 10920688686960707141640))) (node (node (lf 1368199) (lf 1116994424494424216) (lf 62129722712165) (lf 1523719)) (node (lf 117108257235077) (lf 14832771277) (lf 1126035161941164210) (lf 138550545711156)) (node (lf 11208532131) (lf 53332287348761) (lf 3547567) (lf 123159664394326)) (node (lf 1351106279309082636) (lf 7181492323) (lf 3539285) (lf 1351106279309082636))) (node (node (lf 139277) (lf 1614019) (lf 139104396091597) (lf 2031623)) (node (lf 6715326495144419672198) (lf 62127843418129) (lf 8389615723) (lf 1523791)) (node (lf 55528088969221) (lf 6241869909) (lf 3473689) (lf 138553901154406)) (node (lf 7583703057) (lf 128108474179749) (lf 3375461) (lf 7583703057))) (node (node (lf 10805715081) (lf 8412670172895966150788) (lf 62129856913489) (lf 126454038577176)) (node (lf 828750302635278484) (lf 14698602707) (lf 141304224768221) (lf 15033983072)) (node (lf 1324080283297005574) (lf 139103053717709) (lf 3195179) (lf 1324080283297005574)) (node (lf 1482805) (lf 57731273498665) (lf 3482023) (lf 1482805)))) (node (node (node (lf 10000343173) (lf 1107986125593821334) (lf 16175145129) (lf 3441023)) (node (lf 3556974613) (lf 1925315) (lf 811091) (lf 12483723316)) (node (lf 2214797329) (lf 12617996333166656897094) (lf 141303889133792) (lf 16107823216)) (node (lf 101716168335525) (lf 141302345490653) (lf 3227975) (lf 101716168335525))) (node (node (lf 22541666230281) (lf 9224218816401005428890) (lf 62129722662989) (lf 1695879)) (node (lf 1237015) (lf 15906611405) (lf 16577781975) (lf 1491023)) (node (lf 15235113123) (lf 6241869907) (lf 3162383) (lf 138552827412566)) (node (lf 16040468655) (lf 15369789603) (lf 3539287) (lf 16040468655))) (node (node (lf 1695889) (lf 1613893) (lf 1135037413930598604) (lf 92369177608216)) (node (lf 48930482233367) (lf 16175079633) (lf 16980599019) (lf 15033909344)) (node (lf 99517145063587) (lf 68725987057741) (lf 3244315) (lf 99517145063587)) (node (lf 131953275027600) (lf 1062975421309026468) (lf 3539301) (lf 131953275027600))) (node (node (lf 14027071633) (lf 15503909063) (lf 13577312605488510795824) (lf 98967321215016)) (node (lf 1269787) (lf 51132995510293) (lf 141304224522429) (lf 15436636262)) (node (lf 127005338443943) (lf 53332690034775) (lf 3522861) (lf 127005338443943)) (node (lf 169328347742228) (lf 15638257893) (lf 3391859) (lf 169328347742228))))))
set_option maxRecDepth 524288 in
private def p830222 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x146443b47a3897a1e8a03ec2cf00f9203612c880c80ab00cc02a42e585960b9206cc03501b1036e01a80da81af00d406b4189806e06220c3c037030d062e01b818a871b0b3c1c642fb84b60bea237c2d108dd0f1e12e83c685030964140447185a211c241bc2cf106d22de23383b107cd22d625f88b384fe0fb22a2c54500b50cc61b383308a4b07940f181530a4d001e2928006916312841e648af81a60862456c4e70479168630d85a09157139411d48a98986035410c487390e607ea453c78103fd21be43784ee907320e403381ef006a00dc10a48398db220e2452c65f02aa19d22c2c1550e990cc6055858486570cac25583309147135427745ef897e09fc19845238a4616722a2c5ef0a89228615b82e4868b0d141a3823c913b1b7c1c186dc912b225444e427784ae09da44fc2e90605226613c8898913b125424b82bf08520a8a44dc2bb056e0a1a44cc25f050d225e0ad814d0d25225612b8259050d1fde16882cb092916d62da87f709e9224e174832291230eec1f6488f88220f622c2c58503f520e631c80668b0b161441c84ee911b02fc1be832c86ff0bbc1bf831e9117184427545218c0e1484003453b8c0614ea17bc32f06620bdc1c6456d8ee215b23c4c1fb0b571e2418142958b560a52444c4cf099a221e20d851c8f4708943d1488583660902441c2f10621220618984b5041d21fe10684b5062513ce24e84a109e621f62ee83cc90f71084029828c90f30d6c18148778836134243ac49b060521ce251830290e313cc437c82f0605201e27687b30905177640385dc8ab710f427645558c0a155229bc5370ab515062a0805a8f171e2c076486d87620f922b9c409099114ce299857290d7016c2d686070a7d21a63b6819c8ae318142b8476d8eda15c22d3c5a70529219e068832e90cb00ec0ce48638672048c073486188820f3242fc22b042d2176068821890b7129c42cc4150991215e06882270431215605383048b5305ec10b452b852a14ac2d448538962168a2acc5d10ab11d9e25783bd0ece140a428c76d0aa904a60938128909f0eec25f827f07fe0fc2426c3cd093213b2411c4b704820bcc4114239847608e427388238222040a410c8210a0a0aec411484b82461f04276431586de0c52424c0a703fd16e630d85b880fb043c03e8066862b0bcc18a4847877609b41ff83dc908b0e1c17b832883b307640334843877a0f62420c0b7062520fe025826f0519168e133830e8a47148c2d18294907b0ec41e6483b89aa13b241cc6050c21070e214846f038608ea410c50b0a0e113c22b8820906f044c1a5838c906b0ba4190476b893212741e7876b03f120ce35a81550e9d20c625384ce905f18442d9c6050b6520260868808905b1274277482b84da0f62414c2eb06aa0c1a2d2c3bf07b515962d282948a6b14d42b2442582ce08320dbc233084213420d8c1b7037610940d8482788361322412c4b30621208e26f882189c20a8a3e6c1ab026e06b22f0c7cd0bc1207e3c48304903b12f4267481b82c206a240ac039102920661dd83d88ac3183c2b0481788a60f6a095c3a7075a043c0954583857a0aec281452f83fe14bc2c14815901a133a409c27f097e0cba297c52f0f71204626a844b09d9203e24d84ee901b12e425d8280901712a41ed4809874a04b23fac1bb0fea13b2403c5f70c25201613683dc900705ec0f8821a9003004c3ffc25704b20a323fec76b079d1fee256821c8ff305ec0f882148fef174430a45678a6e159a3fac6130afb17dc2be47f38be6176630785d882e306b40d5813702e11fc60af82088fdf07ac10447ed851e0a3415a82768fb712cc1df87db06251fae17483048abb18242ae47e98b2215ee307857a816302c407c45778c1215da3f3c4b307b91df63be85608fcb108428984d08de31bc400947e385be0a3a3f0c51509a11f7e13683d909660c3a3eec2df07591f6e05880128bb718142ed46d58daa18e400947d9883208b40b381a88faf08943eac4bd09991f4e117841709a11f461df83dc8f9f12ec26647cd8c3617c23e5c05b052a150430485a485430a841bc47c98b3209323e3c25f06251f1620784c88f870dcc18847c18ef609323dfc5970b9f17442e743d787ae0c4a3dec231099d1eee1cb860d8c1a183c2e547b98b2209323dbc2f1065d1ed61f9879c8f671de42f947b18b2a1ebe29985f50f391eb623e85110f5718642f847a983da02cc10547a783a209322f1c6050bc51e96199835d023a0e5a30cc61b0c311e8e0f382188f43138c25b479f8b2609323cec46708f91e6e1c183968f3307243cbc11904991e561be85108f27079c3c8c181042d16ee30285ba8f1f0bcc25b458b8a6e162a3c6c2f106511e2e2c1860f0aa51e263bf85888f0f02c417a83108f0b0d9c27745fd828206b2094c12900cd16862fe84a48a73016c021853f0c0e14e22a3c5a10a5b016c29685468f0705340fc47818a6218423bfc5350b691dce20e87728efb183c2c8477b8b221de6307860c8eef08ac2664775844a132a3b9c22f09951dc630d85e08edf1074265476d8c0a164a294c00700b6149430485408a4f001c29485268ed7161c3b4c5f70bb9166629b85988b63183c2d8476786da0dd4151476586e6140a298c5310b091d8e30785828ec308bc267429f853e004a1a9c35306fe0e5a3afc26d061d) (ReplayFast.packedGroup 6 0x21644b4c4bd0d71259e100823492cb10541ec496384ea00941f0496191b6255c23e495f8a2a24fa3ffc4530a0a1ffc25783d892bb0dcc28a850692b312f40f38225041613fc266487f92ae09320f6c20d10fe07b40f5895890d321a4126495b84da0c4a40bc413102d256613a825689e313c43d9847e8ec310843b049578bca16524aac4bb0f191af6051852f049a006435e41db838204f40d941d983b607624a9c519104d21860aa88490b0e1da443045478a8e0f92446c59911b515662ac85cf01ce22341cb45478a8e09ea15dc2df0521027630d82bb0ca100f601e809d01d925460f881f304ad03060608528929f09b41ee894d89660c4a3e0c7c109e9252e41d87b308f9249621e815510921d8c29885910c22249248ac5fb0c4a120448a85108b9b15542e649499282112c4a3c7690c2613b24a2c3830a2111ee27687b308f5250e21e815509da1e040fc48e38b72186418f88e30a21250622588d8838b07140c3493f897613223bac4bd0ee924f628c87dc927710542684939882a232a49bc4bb08dd232e25e88ca926b034c17c88128fd70cd43f54933844a079c106489f866a227a498c4090d6124be19c8878925b1f0427747978c2e16643cb484b8392212a495c9210f9524a616d8480924f05cc10b43ef880a13041e1818307dd249649084ed09ea135c26c83630f95248e3bc87849243074c48fc11f049924361b1844309d50ed61da890c87ff0eec1ff83da81d303a447d87ca864716e4191491d823e150a48dc3bf04b924660ce81310335245e0bc819a91d323a40cd486b90d60b6a300c7270022002c0078600922b0df416983a89227162c0aa88488fb3114c28140138fb2114c22c871f0022002c00780128fb31d3438b84570022002c3ec4911817e0862487c62d0b4d24360a383cc9217078c0f281530a5124260cc80190335241e016802b01d5241616182c90901240e15482a7061124062e7839a91ff096c12e84b6858f0b0c163839a855b0c0c15683048ad30074003856891fb0bac1c248fb84a6093c18244bf897e0ffc45f48f9807e047c07642eb85d60cf4181426580b615042ce800705da0c0c18282ad04c923de16482c70a211296252861e91eb106c26548f38836133a2fcc5f9090123c62b5817891df119c288488f88ca10dc23e426984d2223a476c7230a16141c227845709c21bda3d6c3f908ce1eb2475c09f0a5d148e291826291d305cc05f821e91cf106c37248e583922392074c02d005603a2472c0a702322382468c8d1065d238e13c846307d907f62cd862d04f607f41f285d50b0d23860a6852e91bf12f426448dd87620fdc1e648db83aa1e5a385c6a70e1523660a883cc91af022406c48d58d820044005800f0be91db63b681988aa316e42a848d3844a12f444a47f38fe611f2468c0d5071a0ca22fcc5cf0bf1233e1dd83fd07b523361fe84ce9197089426748c98142218a237c415099d0a7e1fe83bb112a09fc42783ed006e084c0c28183102611bc17c829f085209c41ec48c7844a079c10448c587da0fc40e2846e918706640ce817300760fc414683af1183097c1e748bf84fe0eec42783ed038a11bc0c38429026e0f6a45ec11d049922ee0e688b987621104459c151079a1e762ec85f30f39225620484ce907b150c2cd827c8df7002c37d482188120fba37bc00b0ded20561c087ca824300fc09080ec901b12fc1f988b28377072c02b81ba8fb3003c2e8479385da0c0a385c011001e002c2f64707814e07ea381c2d50f951bfe33b8573897215ca37dc011001e1b5237bc011001e17da378c15110791bb6214846e8d7b214407646a38972144c343c403099119a634486850a511956088808d01b5194625883108c9310e43e545c78a5a171a321c2f5061d18ee1de84b68c5b078c0f285268c531a4c21e86968c3712c4189460f89821e4a304c2cd0fb1004e32a80128c07192430146018cba18022ffc6290bfd17de32c85f68beb18d42fa45ed8c6217b2303c6430de117ae32885ea8ba319342e845c18c5a1702151c63f0545096601c82588c0b0b344064281859a0a022c6c63f0b1909f6162827c84f70b1413d427d84a209f213dc25104f50a8e31d82a280230044151400b80160a8a007c00f0545004e38180128c071bdc00946018e16004a2ffc669002517de38380128beb1af400945ed8d46004a2f5c6ff0025174637d80128b831a1c009458d8dda004a12cc2590025096e12d801284af095c009425d84ba004a29ec58d0a79095630182548b3f180c2e0456b8c0615aa2a6c6030a99166e301859e8acb18242b240078c12001a02dc60700b5021e2cd80868aeb166c2ba457f8b3615fa252c6050949152630785488b7b17442de45e58bee17d22eac5f70bc9109e30d8426894b180425245498bfe1292213c5eb084d14fe2f6842684ab175412a40878a92021a02dc53f00b5150e2a1805a8f2708843c948098fee22523ffc2571041070e16881c28fb709743ed47ed8ffe1fb229cc02b0a711d9e12e87668fb3096440a407f80fe20221dcc0530fb105e6017817882ef00bc0bb40c3805a030a12ac25507710b7616182dc84cb093c1324385858e0e12131c24f04c5010e0158042808300ac020427d806209f213dc03104f50b6e16182da819300b406440c7805a031a062c02d0189228616588a090ef)) (q (ReplayFast.packedGroup 6 0x18dc36b85870a66160430c82b3043a1ba426a86d30726038c12586df033a1464372843908ea24ac19e8510810f087437484d50dae1b4c31b82290d06089434f822b0cca16ec27684ef05660d3c21a84dd0dc205040a98145119e0d8437186df0a321b9423381d5087e10e41fc824d124224ac2a1811701be038419f83410c5a149c04389148b77185c2b2c5990b16151e490854702a605142a4c5490a1607ea2a4c0950a51151e0ff81f90146142e316854289bb18dc36986d702aa137430b85990b1607fc0fc80a30c5a24842a144dd82aa087437484d50c6e1b4c36b84ed09de10f421d8449069e1b9428c86df066e0ce41a886dd0db624ac17883110b22024c3b181fe8933074c490852f0b22024c3bc831108ef0d3c277443f8b2a17942c887790b1e18640ea821d0dd212f4239818d0c7218dc36986d709aa20ec28e84ef086a0acc21c843d071e1b8446786e307f2119c240851105a60cf43e5856500d2170c1c2841506320f84267828104e208ac02a828e886f0d8445143b7881e1f4216ac1d507e6119c4a5429f83e213040c1821e81af0cbc19481150112035a10ec21d0bc20b54459821d098a131c28986e5031a0fe41fd86e30dc20edc21b829f117d10de45985130dca075410e850b0dbe10dc3128599049a048c4ba44378a161b7c45985130dca087436e889d0c6e1b4c36b894509b6137435c84a5087d0ede45985130dca0b541fc86e307f61b841dd821d098a131c28586df08c611dc1f6827f0dba22742a442d59166087428986e50a161b7c31081d50d7208ac33281230f3e142c36f821d11661ae411586650246144c37284370c42075418c86370da61b5c2b885db0bc616ec3718467049a163c2ca86190bca120423382d905aa151c24c83b7102a14422ddc8b30a261b940ea821d098a131c13f85bb053e230c37046218bc2087221bc21d1166144c372843703aa17864bc8682886f1b7428588b3113a17843108279043a144c37286df0c6e1b4c36b86b90456199409184370f3d16ee10e82250d3e08a40a68682886f048c2dd831f06fe126c311851108ca129421b46238f921892310c21d0a161b7c19b89748bc322cc36e850b113a087426385130dbe1b940e8854905a60a3c01d89730cca048c12685930ae21ae411482250d061a7c0a6819c8a93074435c843f845619940918337086f09343df839a85ef0cbc17b84b511510bbe0eb824c84f7136c36a421d8a1622cc28989690dca1b7c31b86d30dae133c1f984150812108437086e30d06119c0ea821d07060e0413d812505b221fc240427b83aa119c1d885430a8e166c3b8827b0be2178444784a4843b22cc28986e50a1625a426784210d06075420486e308ce105437083b10d720fcc10e86df0c6e1b4c36b85f9087e0bbc25284db086e1eb2177c4dd0a22187431085d50a8e0f9c17781730a92078410b443f8a161b7c45985130dca17e40ea86370da61b5c24086230be614442ec84db09ba10fc46c45f985b217e247ac125049917e609281d70bf20e6a311c6230c42173c2f2839b04961202420c2f1061d1b5626e87ca887f10fc3e54391878212da18dc0b70626008c07c421d8a1622cc28986e512d2133c10e831a86570dbc188421d88121b8c23386df0d72102437183f30c6e1b4c36b821d0be20cac13c86d5082a10842f186e10d06187c1d881d50bc2223c1c884a509ba1442195c31907e618dc36986d706560df420a84210dc21a0c1d881d50902223c16c84a50a8e13742f1861f0a21087636f86b908121b8c1f986370da61b5c3b886190daa0cac1be851109b61374252821d03aa25da36ac6e307e609e41f2841507621b82195c32b12aa034436d83390cc9087624c86df0bc20f9c13c8173042e087425a81f303e2034446883290daa19941a183390db61c0e137830e86370fcc36f86370da61b5c36e889d06660cdc36d8665082a102421086e10dc61a0c1d8846703aa1ae418d8621128a136c26e84a5090217c43b883e702e6085c25a81f303e21b541378840894b0b64381431b88ce0ec42ea85e507ce0f94240888f02e60c6c16c82d5042e1f2c0f084dd094a1442459c96911661b944b888f492ff127c1e8497192e225e611486b888e3072443442b5881e0f6415a8497091a06fc23849718a161b7c34189710cca048c4bc897d839209324bdc41b127d25e635c82250d3e1a0c4b886650b221d8c0a6809f03fd23760aa88dc92e322cc372841b12e6134246fc4b90816132a2f0c5e1090122ce45986830842237a459c8b30d7125be220847c916712f445983f3099125b62d88302917b17ec2cc88bc916722cc25e844110b21b82459c4bd116613224b5c123049922ce0ea841508121b8437183b1116517862f083e490c3126c4a246fb89be1412378c4b90991142e4b7851512da105437d86db0dc2142c21a86f10bbe162c4bd815b109225d2378c3f30842102434186f10dc51bee28a83730a161bec283897904891bee36c84b109c2137c18782bd0df5142e28a850b10c21b6c1b98503094e19442668203048921864b586e112de25c4430897b8d3e25e611286b890c3218420486e290c321844bbc4210d0521861f988e7076221844bac66512e708ac35c49718a2a25b24b7c51511bd25b64b484cc8a171b64282850b09c2137c1ba86fa91bf237c35c496b8a2a) (ReplayFast.packedGroup 6 0x1ccc178873c930b07cc2fb498388320f62421c26d0832210a4c0c1ef02fa085a12ec30f0622009c044825c92f3056c220861e92ef024c2f043518c460d424bac2f512e612d4106497382be059412d49718ef20d3c27a496d806a00dc10d45a983e216a24b4c42f0481251e222883a85170b4c01d828a8223023408847b388ce10f41fa847d0be210ee10b877102e6237a213c43d06b611f43d984ea87d70ec43b884d50f96150c21d8469084e15ac1f5813302ed1fc621a847e857b01340b481ac85730ae4172427784ee0af424b45e1823a0d742f041eb83d61fc2497c43d129516d605083670b6a0c0a485c0a1121524ae12f87ea924f090c043492589c607a4121823c922b1d24289874492170d9c43748618e6a144c39845bd924e16f21a0c43d068221822dec9110b7923d6188830f0166095a473c6111145218621e861f87620fd41e645e18bc20e5a0c5c7cd0315179e21e84d509d6119c2f1c60b0ee2237a2dec38308ce237c2f385e30b7a187c430832091bf0ec41fa83e691b3236446f872b066e1ca246fc339066a1cda46cc66f0ce60ccc33848cd8842014c0d648c580a206b2373c2430dcd230e26183830e79044608880d88047008c13b48bf83e2096245bc0ab013e19ba459c383023a13541b0850a91630eec0b4816104b20fc2214c1ef09720eec1fe83f1118a0fb40c184e5085210bc25b88cf07b20904047802904b51fee25c840b099d08563fd8214913b126c288488d8e46114422c86f690fb1c8c22b844f0ded21d627184e70c011fbe0b187ee8b3b003c00580bc8a4321d427544d990fa204221fc5a706b30d6426c436983fe07e404c80a9093a078c416852709da0d641b4843e84c714842ce826290ff021c3734879844e033c07d410d81fa043407c4871844e06040d580fd01f204340ec47fd86220c3c049825f0ffa07fa436c39d00ea150a40fc56b0a85205604c81fa901f12841e7406d80e201b41cd48098976133a3eac24d0b221de41ad88a28fa31de42d8835b101e24ba3e4c4b91129035e06b839f062101e6091833906b60e5a03bc51905be0a1c147802300aa01dc03c893d07560d0c404411585e212ec4aa87b701ae0454188834307191efe28c893e8f77097c4a640a5812e029400347ad86aa1f2a3c5c09301c9021e04386b88edf1de42b7476b8976037a372c417099d1b8e255831289b31364277435189de13b415983510b4d1a1e25c86868dc312e446646db83a623d236bc519081e1342070c3b11291021e04380e10dc9021e25e8087104d1b4e04f81190f1607fa341c4bd0eed0d7e25e82290edd08760ff81f90147028c31640e1810e12f4264835f04521a0c10e86e90ae6216437180e10dc118de25e8229082e132a2e1c35b0ab116ae11488de8ab3029c2ac86170c22162c2d988728ab3029c41684ef0e0e126c2d5443f8876169a1ffc34f11450d7e04387d48683176c308883a85ab05541e9876b128d092e1fd834081c7056c42440878ab21b7c28c86e501c61eb42ac86df06be092c36d82e9043a1ba426a85190dca0b543328087097a18dc36986d7099e232c114869f0d06249405386e10f7610d4221843907fe1b8c23387bf0b86164421f8763028221223dfc60b0c2e184430c85990b661444175892a8f77075426a883b10e2252c30b835506c611942cc892a8f5b156436f835f04961b6c174821d0dd2146437282d50cca021c25e86370da61b5c1f984cf119608a434f8683014e0fec1fc86e10dc60ffc21a883b0c2e1e7e2cc86d58b162484424890b0e0d0ffe1dd83ff07b2050412f881f03fd092e2ac86df0a321b9425e824b0ab21b7c10e86e90a321b9416a86650452131c34186d5111a185a36ec26d108e0c5c0a0809303fd1b5626a84ef10760d3c21a843d0fbe1b822acc21d0dd20d842ac44d78872135a324c6490f96135e26b84ec8c4311943e5460d83fe14940fd4559871e0d7c18c82d50cca021c10e86e9113a048c26a850b8f7613ba24cc60d09dd11d600f802503510d7e10e86e908ea1b9426a82d50cca146436f81230dba021c25e86370da61b5c20d88cb099e1a7c11486830c421b6c178835f0126028c1888313069e09b427786e10c2e05542c584990a1607e21afc12309aa188436d82f10c6e1b4c36b8559069e0d7c1a8875f0dc205540ff86398a62164c308892b0c4710ec41d455989de156430a462186b6029c27786110c2a16cc2ac82e710f111d623a86dc8bc325b42e5447585aa199425e80e3099e08a4341847511b5170e26a883b09de243421c8355125511d625e80e3099e08a434188cb0d3e087437484d508ea1b8416a86650b2210fc3b18779028213bc424834f0db61376178875e88eb0874374843d01c612f426788cb09aa20ec114869f0c221a0c2ed83fb02aa22c44a140e3898e038a16ac4bd04560b5428c824b0dc90b5611584bd099e239c10e84730a39021e25e808705aa23cc37243938806133a1a0c15503310cfe1fa846710d90cf61fa88b685ab021c25e824b899e038e25e821d0dd2225420a84210dc61b8434180e1887a0b5206fc421099d021e10e86e904561994112869f04521a0c31b86d30dae135426e86e10b7613bc1a7808706c21b7c28c86e503aa037c04980a70db609b418b40df843a1ba426a86d70da618dc2dd84ef09da07fc29785310b26))) (q (q (ReplayFast.packedGroup 6 0x534297885310d2150c054853b00810196032821b0db21c9a10dc01304361c6c1fc81d5092a18fc1688717088a0f5c46d866d03da1c3c1b384f50f5e184a0f6c0b903d90f5e3d8801283db08c43de81ed07ae1fbe0b1816b05ea096a38fc1d50e3d0b46009821b0e360fe40ea899a8437019410d89270e4d0b3611887c88437017c38b801307f6125416682d109aa25241d7840907d9019624a818d00ca1fdc02f86c1044a079c46387ef041605ac10d47f7892a0634360822503ce231c105802502de1ee609b82168eef0ba41c185e08437062410d418788ce0fe40e6849080c71b0403187d70d4d028e09e818680c71b0425e887f03de01940c680a307c61ddc39380631322085c115866d002607540a688528eef004c0ea80a307f21c7e2338491888a252a051c71b00be1c5c0aa80130d8212f40ea88530eee19b202fc3fd1121004e391805f002619b411586c080271fdc345872300be004c35382250d81004e391871f13561464389812300260b2c168805f098e12440e385130e4e135442e87170dd618f4160815501461ee24d5c72300261c7c16582d10836123202fc72300be1b044d4c4bd01bd017e02f89a90e4d12261d883f71291017e39180130e3e019402f82cb05a226ac20184889357217438b868b0e36269e1fb83b1134d26a639180130e3e019402f82cb05a2144c0ee8492934f13544a4485d80be004c38f82cb05a21c8c207849100ca07743fbc7230a4b14944d680de8a4b1c8c24ac4bd0d8112260ee849088bf149442443c9829a07fa14ec1e70446082a14dc4c310b90a5e121820a80271c8c24a84350e3e0a6c14e82970e2e004c300840f031a019402f81dd039226a43fb4297892a122438f829d052e0f2422f89a708061b0425e818d10fe018e0f784e3053601940318241020602340068189043d269e1e4829d052e117c289818d00ca017c4d344958d16125439146d984861b6224ac71f1356125439349ab935626b611486c091230b3416884b9112126ae14e829709d2117c360858d897a1b9210dc21b011216324d2c1e90475122638f8489092a2694032805f0e46144c4d3c1dd0fed269620d8722892b1c8c28989a489131c7c14e82970e4e117c391829d00ca06cc0ed8139035e10d402f82cb05a2103c4d386a709121a2c0ee81c9092a26a628c8713023a0d843e04489881e08bc0d384890fa5269e2078435134e122441d86170afe26ac34589a90d8126ae0e4814d037126a611481a6934f019402f87f703ba26961af86c093471dec41d482d91f220b24d0c1d10fe711044bc83f50fe522d620488b4933f11f43cec4670ea9187e3ce861e909b1d2c0aa86b0853f161c29887690c222132078c409052103662608183001a0a7c10b80f101b103be2608183053e03bc10b4821897220824cec6110942176c1e648f191e2150a4cdc467125d161634b85850d6526663a78759087a1d724cbc6930d361a5c1a0869492cb0a441448409050123ee35981d50cfd234634881d50e8922ae45588d10e960fe43a648d187ee0fec3a948ab8d261a5c1fa869482db05b4010829090a7027c08c852e905b030407347f58a0a0afc28347938ec61de441681fa85430a64150452186de0ddc46a44d3815218b204bc0970f250fae20885bc870305643164351889605443fa4329877a201215bc5b10ef21482152c42b1155027635c84e30da20d8435c84e30da20a941c1809d0246134c28542a58d72138c27284e711aa12bc1c786c5054a1b24134851d13261b3a152c6c50d72138c36884e509ce235415b809d02460a9435f86330d76134c25384b109de142c30586170c2a0df41c0850f0ee216642e78329073a09e413f86cb07620f941fb83eb00ea25aa15bc34f06b6214c361409d81ba1ae427186d109ca139c46a86bf0c6612bc1c7833706721b3c36286c3022a099c429827f013a09e41a782bf056e1b2c049835112ca1b221a8c3370246134c277860b0c2e1dc42cc85370ace0cfc083810b06a20a4401d896b01ca01ac2ddc0850a9f151423bc54f01910d46253838f07e61054204841b08421d343ad851d0ea61a5c26683b10d9a1c74380865309a612c411582250cf21acc19c81550e621ff42dd847681471d8c3bc81ff03f2028c1a8452782a60514293460188aa1134300486587ee0ec40aa85330ed223741e7843504be125c14881c710c920d6119898a8b7b12cc1ec459b929a0f62230c82b04da25321cac3330b790ad622a82b4859318144a9427d86b61354277860b0c32251419985b905d20e0c18f86110b660c0430a85cf106a0b240168397072a01cc2a1859b04fa0a9c02d85ad08ce0b7222dc45b05321182324c1d70c91099647d826490db0b1c4364871880e21c2310c2c90c41129616184a4818300b4060425d89660972131c24f04c522c626188d08cd318ac334481d84522072200c401116101de20d8076932b08a43fd42bd88320af2466c2331199219e261886684d3115413448c3897a230a4c9c4bb10b11bde39186f690eb139443a460580721812140c0390501264609e8188931f0fe40ea8198925716c449540db8fda012605a81650419002600484bb097a12ac05b804904660c6c08680da931b12a420a880480ff014c07e828f00fe03e24c5c41d0a3213424c4c36b06e200422e1c3390b850b5621e82d4930f) (ReplayFast.packedGroup 6 0x1d8c2f2830b09020b642a1439387261472488c2e3051d225632086ef0e1a26d439a4783897a08ac44a400f87060ccc00742f781a20bda07ac0f50e8d0a8605a825881eb03d43aa8783122221fc11181e70172082c373820d0982086410b80cb030a060c2fb8029062e253430d82a10366208a488c9cf0e7a0e0c11181e709821ccc08e835d06660ba41cb85c90b72244419049cf84460d360f3829a847f12dc11f82fb869a0bea3c1c7830d3126d640a84368f071ad408e897d0b221d8c32b87050e4215e618585790ec615ec0e4814d0f06150c0f1805703612056230861681df07c407745bd8eae16f430b84368b7b162c2cc864f0dfa1c641cc40f581ea1d1a230c5990b160e660e9830b936a079440a41d3936e074c126425385520d4c3e541cb8396094a087c4c301a20bdc14d85bd01f103d607a887e81ef05ac0b180f7019617da07ac46101ea02e4185869881eb07bc23080f507c60a6c14086990e7a0e0c087875d023a0d841cc881109ea1d3c21a8445050a1d621ccc4d50c16184430a86190bb6173c47783990eb20b4c2f0874f12830ec41fb89408bc309b42088286821f03d40f7829b0d32118417e8297021d0c5608e831488c321fc230809301ea272c39e873307060ccc2f049cb898603444e049c984860822230c0f51392118435a87330eba079c14d89ca939b1d744e5c27d0e79272607a84610d6a079c419c6e704151186230887e8b7b012c13a446183ee03d40f7829b071b1ccc39e838311c103d6111869901ea0c2e08e86b5012614a207ac69901ea034418540f593921ccc34c80f506170c2c3ae811d086e0c5630b859912f90c2e4e482230d32043e08e897d0b1e164430c87630bb2043a142c41108c1043e39e83830e661ad414283f7021e1d3a142c73d07061ccc35a8657021e1d3c41983b111ba07fc0fc83cf013202a40f182af04c5043e1368317062a0c4c446830b0b7a050420881f90eb2127447740f589861edc178832d06220c4c1a18285071a043c07a48e1866623824e4c2230d321c5c35a49bb83de26ea433c4b504ea219a265c41d0995271e4d9820c8bc30ba42f049c587ae21fa4e1c367114502b61b380ac938307bc10c48738ec616c443949bd83de08ec10b899183822642129c06d0339094612882530de60e0c18f451f8a12141c229851e937726f44dd4325805a00c419249bf88a610441ed49bd843e04f411d49bb843e08ec0e08188852b25f414a811b0a5926e611181e712da090c271829d015e02d447f41d383a6150a4dbc11b0a8526d62938064907b16bc16e42c5858a20f2032c06503f126ce05780b50bed04d609a81788997144c26548e18d6a1ccc007c2e9001d14a60e488e0815b02ac26a8331094621ba041c4d506b613bc30b858b03f207fc04181e3015a14a24d8c4c1030a087a38bc1c9029a0474055852e83e7057c0b285f6812307cc17c80d30e2e02424d6c1eb041626b4104439189be0e424c4c3c3131126be05980bb11fd003e05585e08017002c008800e935b00942fb48578fee215c2fb400f801e17fa4d5c227042926762d482170bee12d423a826f0625266e1b886f69313060c1f8481b82f6206a4c2c04501f925261138181042922fe114876a915f108440e48918a66066a201c51908061342438c8f30a391e363fb88af0bed004e1b5801284eb07cc45f401386e2004c005800f04b21e32139c27504e60a8e151800f0022095a42fc3bf096d2176137825690af060c10b483986ea0db437b47ff84de0c5a3fbc1f113091efe4328586865f00d401c832e8f6300d401b82148f5f07444b5430b89660c2c1ef4013802626222cec0130b390bde00982f68ecf004c438472780261ffa0ecc01303b1002e009800a801f004c007401180260042391c01310711c6e00987668253004c09440678026019a38bc83706591c4e0098345001e002c15188fe8e1f029c43146eb803e0c5a36cc0690a851b061b783770ded06ae03d808103551a9e3c0883a8427125413f82128d17137c27086f684271edc10983f08cdb050446743cd87f60f3231fc40f0f7d10a613f84288c7b09c412b45258a3225ea252c14d0949134e2718508894b027c09181c90a5d0aa61cb82a9073512561e184b304fe204c3c688b1006a0d0c12e401380261c8a205c40b097208cc26740138a4a004a248c515099910fe0eb891e87af130c0f78856824b049417743b5894a0e6a1d4c3f51335004e009868a85a3119c165c1d109210b0625e821b84521b92032c4d303fd004e009872280c7149c316809b03f5017e12583b502f1004e165853100ca1a9c16881530026086c38b805f0e360fe40ea80630e4e1bac31e82c108ce1b044a5843908860b3c33688db013e16440fd87790c5a10fa167c4bd045611ba165c01303aa018c39382cb059e0ea2168c01303aa018c39382cb059e0b441d4c5930c22093408b811d0e260ffc1d442d180ca1a9c00981d510a619b410d871700be1c6c2b88531131e07e40b986c103c212f442f421b80ca1a9c031872700261bac31e82c107f6055421e829f06d226740fc406380ca1a9c03180130a2a1c4c08e81d5049a16442c987630ae2086c38d84b900be1c5c0aa824b03f2214c360817303c2217c336421b8026018c28a871307f20194353811d03aa09342ca85e508ce120416c863d0582)) (q (ReplayFast.packedGroup 6 0xd6c0f788a30c2e166415e865f024a018e0318082857b12f431b82290b5619d410b867702e6179a031c15300c5086e108800909d207ac337821b10c21cc43958123013e14a4346835f0d85086e0f580090cde08440e888530d86056c0a684bd0e5a086c34641eb8422002400784e90ce607ac48a8745014e0464363835f0a521a420f5c0a703a20464429852902b61a4436382c10e81062e38383811091003e00781230672029c004835d10e616442a985cb049a062c0f5422d85b201b41ce834f0a1e1fc4284400f8422002433188b7023a003c2948671117e197a108c7470e660d74004867b0e8e1ccc19c80a70246195c43985910aa6172c12681eb90c60e5c43683830a9a03240f28160831700b4320870f0c4d05c620a83e107b609c448d40cd84da0334423415784da2204066c7ef0625020605b87da801302c400486c680930bcc195400980920a140588081001202e411680cd0d9e102c140807f836e108403f40cd845a02e40ab80cd05ca062a0abc2f10626084410587a903d60594256832f04ad00261428157036e01240ab82850816020411982bd0502147420e84cf0012014c1478393091605c215ec80906021f3a0c5c22d00a60af2040c049050a02c40ab823308161f940c5823300a6108443d828f04ce0202024c04901621b0a2ebc4bb0ec209222bcc1f704910c0620e851c85cb07a412340498092055c142823301621b4413e876b0d8906ae2ed85b312fe0c020c5c4210c110206172805d0102062c0d541618136175a024c2850162055c0b0869d0092021a0b0c157050a08cc05886c30ed6003c36240f982d20582066c22d015e033402980f8809308b412181e903d60a5c02480af0be9057e0af81650be905860b085f4850b02c414286c6872b05cc2318820850b02c434083950e2e02c42bc86d10d3a02e408e8361039209342c8877909ea204421a84450d920a14366410d897204322bcc395016221a21cac0b10d02055c38b80b10af2021c34e80b9072915e6058857891330c5c049852e8af304744be85910ec61afc35d86330af1221e20a882a90e314c4308843690d318cc35d86bf136a1b4241fc27107c11c5e05887170d01031617482ed0189200e1c1860f0e7d1c5e0ab80b10e2e1b0a3fcc13904751c5e05886bf0d7618cc38b86d1136a09f434e86c50462183a38bc7170d3a08c435c84e303d2090c14b823b041202bc05a87ed827217d23d2c7c90d951e2628987c48e4f0b4c44c46d98eae1d2c26a89428c7b10243de406389aa0d6c27786170b16150c03180828c1f12ec444405f87f611044bc805e8baf0bb43c443ed8a260fb20abc0b10d9d043e0ab810e881b058c0b585f687e3066c484804087db103c393439584620cca07ac16301e90cce0f48296838b0fc41f68137038909860f487a0821f09841e740f582d617d2058c0f50162043c25e876085ef079c113805306360af2087c0f500a602c40f380f5044e0c6c15e860f021d0af605c80f9041a012401a815f12e6095c189410f81ea02c408784c30e8e089c18d873d06660e0c0f3822703e61ccc10682e912ed0a861c187a4821f03d411380b106361ec40878281057a0a843a3873d05ee1d52199c3330e650bde3a7873303ce089c1ca875885430af40f38227083e08543f681650359043e11380d1021e0bdc40182a0863702bc06580f8842b089c0ec80cf043102c607a88af0e8e03d40588227098208540c089ab0e7a032c1c185d7081a267210ac0d1129102c607a8227042a12ac26182810c7a196435a87550e7a230c2eb80b10196033c41f80530db102c6029822701620c6c3fc85f6907f1d643b6c467134101962a1815b00c91b6620f81d9107e1b6231ec21509860a0407a874f0e7a230c2eb843b80a60e4e136841905190e3632c874f08320a3440d863c842b1ad407a8227042a014c1c9838d05021ec43aa876d019e21fc0f7898100ce219c21d875890cf107c488476d80a6089c40180f9016202dc2fb46d98f9a20022ebc8e10e650e4e4e280f4842b03d411387b1042a0a043a782bd80a6089c20c881b051a09c44008951047f032c10c42158e9e089c3d8807d844e014c06880fb0432085425a886702fa0cb403e82bc821b0e4c26640f5821a03d425e822b111104ee1b384610c2e228a086c10d01ea08fc12d813b0dbd08fe086869101ea13a425e822b099a24540ea84cf0d5a102420a8743139e1d02086c0f5097a08ac08688cb099a221c07a810d047e096e25e822b03ce25b405c8959041a0c5c188802905ea1ee412d423f81ea0434043813b83ce12f411589b90486138c4e5800d118e04ec09c823e821b03d425e822b0d060434438456d8ea21c5432586f91369043607a84bd0456133c20480f5021a19fc043869501ea12f411584cf0d06144c20a86930d2e07bc21dc12d0bae25e2086c0f5097a08ac2678409021a021c25e822b099e1a0c28986b1082a1abc359846711f60fcc0f7812d0be225ba096c4670875043604384bd0456133c20a86830a260fcc11584bd03de04342c2811d042e05cc0e4876d12f9043625e822b03aa15b432786fd0e32213408e824d0a5e21a42c8809300761d8c07e810d06161b64096456d88ce25340aa821702e6263c2b688de929b119c0ea87150c961be44a649d183aa273e23387f2929b047412685910b2a) (q (ReplayFast.packedGroup 6 0x48407380850182029203ac87f0012011c0368075012e03ac34c82210d9d03ae023806d001201d4092875d06ba05040f48243041e024c49280ff02460724150409790fe05043ae807983d2272203ac141010e07a403a822f044a1b443408243124a083c03c835d0d021b340ea809301fe198c09182a080f30fb40a886c880eb07a40a0820d0412024c121867d0da204643d1835d017e218c2a985550ac2164c08581b5049901b617e800f00da1ad403682fd001e1a7403a86a5001219840238229012e19fa03ac2fd001e01b435a82fd001e01b434f869d03de12f402380090cc201e433f8219017e163435780a100e901e6352809680eb0ce41ad807880db01d4036804701d61b3c3908221012e1a62075c22f044a1afc34080978672048c1ad827d1146185c30885990a6e16cc490896b012e065405280ea80eb002433d806d00120894331406d808e01b40a0807480f3218c2a985b1056e0f2c184406d824a011c0a0806d00eb0ce4091835b09aa21fc0f481ab041a0b1c03c839d01260e0c3e8886f0b22154c176896b10c601d4052406d89d2002413e860f0ce1011e17e800f00360a9c023806d02d20894368416985fa003c00d82a7008e01b4004867d0dd21b440f484bd043202fc050835d10c6173419c812310060e5a052c02d0a9d01b617e82a7001e006c023800902d20294117827d00d905a61ad84d502460ce40d5839d042201d40b4421180f20e0c19c835b02460b1c26a84ef0c2e184429b85b3120e025c14b416989de1dec4b540a58036002433e865f06b60c5445140478d6e0d6c26a80090cc21a7404384bd03de02940b482290c6e086410b89810b521abc0b981810d62179c359841d008d05a60b486b703570d6c26a849882d319fc35b866100f20e0c35581690d6623ec108832c82d31adc03c83830d560ce4091835b0cfe1a9431784731146185c2cc86db03560cb2052c0870d3a07bc25e86b706b6135400486610a3a0294114841d043226042d48047893211cc09183390d4a18bc318807907061aac45480d303b2019c2f68069008e06ac0d681690d5d0296043869d03de12f40528219017e0e142e9853711910e1633f84730d6e0d6c09183390d4a18bc03c83830d56228c30b85990db606ac49b86ae814b1a7425e86b706b6135426384990cfe11cc34e86b706b60ce403c837d07061aac17c88a30c2e184429b85b3012e02942cc8920814b0ce4091835b073a0b4c03c83830d4a1a8431786310a8606ac2a0854d0d5e032443180eb014a00ec097829104e22002196c9930d5d0be617c80d306590a9e004800f00361ad4153867b0672048c32b875d09aa0d6c451850b0d9e1c844e6887f0c2e185446181e7044222a42cc85cf13020864391824d0f5e034c0348051038e1d640f981ab035a104c3a742a78012006c33d8699024607243ea875c835714b42d7835b09aa0e7416e84490356222a108c35b09aa10f41fd84eb084e185428785cf00f1006e108801b054e0e06363832b810e079c2718243124a0cac11d42a780361d1a041c5c70709006e108801b0486021c10886e700370a9c041812306720844043892501fe02841ae82a1020e07440e485630ac215542d985cb01da006c184432b80c6022c25e8225118e1ec4012813911fd0a9e1ae808304221b3c43f8925057a1a640e482a6857b079c1108333011626b2153c92501fe048c05082a1849a1df408342978a86153406488c883570a9c15581aa8423020c00786ad052e19fc108869d010e12f411481ef0087132c10c86b3017e02840e8886310a225aa00dc01b00850a5e041800f0d5a048c19c86a50c5e0634108829711f609342c885930b2e15842aa85cf01420d7447c82a110c616ec08342978672144c050897b0eee1aaa10dc5550b2625f2108c00f0d69020e004800f0cc2020c092c0090cf5024626180908107198c04384bd03ce08943d1821704860a5c1048089026e00942ff40718f9219da036c76b0ce1018e0f382250415010e19c839d01da01c448182dd008614f42d7400f8012084410d800f0e561b0c25e8063112a1a34114815b0dca1cb2031c72b0e6a1b0c04381ef097a225434682291302086405f88710d8619bc39581230e1a1bbc320821d03f2150c25180690e4622a446c872907060c842df85b90a6e172403680ea801f086c108812500c6003c3a486c7097a020c0a686910452056c37287408107212429886111385018e00486730cfa19e413e86710976198c031841d04521ec404385a904fa19c431386670cd607bc4c082191152034c03381d90bfe01a402385fd0105018e1ad88a30c2e166431386670cd6197c36d8062824b0844043821b04220af409284730a3a1d2436384bd03de0cac31b82290b561d0410b8743087a05cc23385e310750cae32386f50e2211cc34888d106030b640a28153060220ec30b85990b1624842a44301814e110c21c82e50b2224842a487cb0a620d5447342e58ec61e4c0fd8355121d0b6626a80a7109214bc298811f0c22228c48684d70f590af6108821b024a029c239851d0b860ce4384865b0e4a1b4425e81ef05b21a6c31b82290b561d4410c8217057a1d5a16cc12303aa25ac29786bd0b22164c0a287630aaa04842a442bd817e05cc233870f11be17542ab412588e61474004866b0cce189c339867d0cc6) (ReplayFast.packedGroup 6 0x192c09d4191845613420a9c33505d2047e26a890a803b007406e801b002a02be1648076808b0fdc1d8858f0b221dc42ec83e903220f3a00ec01500360074331869d046221da00ec01b015e21da00ac01d008a005434d80a70e4a1c2432d819b0b22164c3b185550e0e212414981e303ca054c2a18007023e00fc47c854b01ca0cd4064419b91b61d6a034c919122d007600a801d0d6e234c3684045802a1d6c34d801d0cfa01a402240b582aa020e05581fe80d3075439287090cb612e404386d1045607bc10b86e102e61d44125856f0ae21d8c2c98398808b005400e82cd0d6d005600e8015008a01a435980a70e021c74329869705fe021c366836306aa020c1fe879f0b6e185c41d84351032097c3f580370e75020e35987010e3a194c34b874d0b0a18e4424406991a61b32022c7010e3a194c34b8679059a086a00ac01d002a0114034867f014e1a24342862b09aa021c340808307fa0eec16a836306aa02d441d8649086a19b416c40b587760ff405386170c22162c2d9884902820f7412f87eb0d1e00de2148037109d020e31486931076185c2cc858b0e0e21240f181e502ba10fc334406991a61a02022c2cb002b135400e80150d1219ac0ea829707f61c54370802b84561afa00ac01d003600ac32f86850c56135425c80870d0208ac0f787b10432085c06780cb030a060c2e080670252005403480450a8603f405a867f0c5a0cc2015c1d509aa0074041802b005e189c319822b0dc2192c1fd819b124615ba107c43d09d6185c2ba83f08107007404186630d760b3409d869c8107007404182b70456083a16ac4ef0c2e18442c585b303fe07ec0a084a307ba097c18342b78dc204ec153c24f0df20fec16a420f8cce04ea041c083015f0894115866081071f2400ec0af003a1a6c32d87090e4a1d6c3ab86d1097a089411586b70cfa021c0f780a708ce0fe40ea820f0a860a4c2c385e508fa120415580828527117c383420f823e248401f85930aaa15c447480e48107006c1c781d507f2119c053814d03fe1d8c176401d815e006c1c7820f0c561a1434486970d2a0adc33f830100330744053846709aa00641498363088615643c984f1066a187416b808311dd006616c80a7003a047c12685910b261de415387930aaa135c00086bd00320d54295833508ee039200ec2d908ce13542a1852d0b5e00743e5843909ae184c2f282db08fd0076053835509de185c308858b0b661c1c414801d0c590c0632f822b0d010ade1128680841f02bc10786530e3a1c0415b821a85ff029c26a84ef0f26185c2c886d4856f0894366420f815e083c15b822b030e193c38c86fd0d6219dc0ea830085db15bc2f9819d090200fc435429791ee1eac482420f89aa08c40c3820e815f02bc36880af0d0202bc14b42b78d3a1afc31986bb02750a5e36681870d95083e15b8676815f12f405782970d361a54107846f05cb19fc34a869708ce1a6c34486850c5622ac3148693132e252c41d815d0296075c30b858b0a91083e34b846709aa12f40f3820f09da182c3b8821702e6237c49c8692852f02bc14b875705961d4a153c77909ae0b9214bc2a70eb60a5c26a893901c322ac07042a7815e12f40ea82cb05da1adc23782a685db0b8449c875085c30fe445c42cb89aa0ade46d877b0f090a7e1f982ca815f02bc25e846e815f02bc14f867f0c561a2434d86970d2a1a4c4cb86290752052c41d81d70c161dc413e833c853f02bc14f86b70eb61d5c153c76d0ea10a7e45580af054e1ac43a9874b109a0b5436c843d09e60a7c17f81fe854f22ac057871f052f194c38e8701043704ec359412f8c2e1e12057c939015e24cc0a0821b132d02be49c81e7097a086c32f862b0d121a6c34b86950d2602d405787b30b82075c1b3812f0bce09f640f8176843722ac0f384bd042e086c3ad875711761d4210dc17309aa086c32787190ea61d2c0ea843d06ce1e1440387c10c2e01cc4db85750a760fc210dc4d50e3e0386070874c804f19640b3821503ce083404984130b521e141b386110b66227c39e838b004e0be42fb4215883e076410a817d034d085620f81d9118a019a108c4c30b521e32107c4450d2d077e02987668303060420384c108ea1fdc10b416f830a060c094816f004203f20dec8ed06ea0db437b887d0df506d61408120814b145c05240db88421d8402984ad0c0a036a0d5c83502ce105c37288cd0c0a014c1dc81bd051e065617081de82d307444b7414f8cb226ac07d817d0251050e0f38043115e1d52092c4bd09221b843ab4121883e1f8a07bc1e70cb21d64029841f05be0c6c14781f3050206b4261821481d703dc10640a588a61c6c40b409781f2022c124823c808f1d744d984e30ff1010e2608790804f007c01382ba8037010c004867305fa003c356801b008e1a4438886df0d8e07a412182210e92046426a8367014213bc30b86110b3214dc2b385b3049a042c44f81cf00b21cdc2618219017e14e4072404780860bf400786ad0dbe1b1c0f480470e8d01d60b185a480370bf402180090ce6006c3a484d500db04640e483671259011e11288c7097a1e8c0318217004a022409b860280870bf400780750d6a002417e800f00ea01b402386b70cc21a7c34e81ef097a025c33f82290085025e19c81230d4a1a84050835d0436053c0e481430542))))) (q (q (q (ReplayFast.packedGroup 6 0x21fc36781e90982088c10c82170196060c20689c680e7022400386b50e9e26643aa83fb0cf61c8432b81d509aa20ec40386cf0c2e13040f382230b32093403982170a8605cc1b3853b041d0226003875d000e1d6400381870d31013645582d08033119c49781d5005d00560d08496800f006c00a801d000e006c00a851906be006436540158032001c00a801b009a145431b827c809b039404b804d00320054003819b082e1b2c36683bb088a20ec30b858b0e0e21242518141119e022419a86c5109e22d40bf86ec812f001c00a801905821b2c33182330dc1006600a800700360f8c00c863f050206ac003801b003220d428c835f0cc61b44003801b0032146400a835f0c7e054c362408987b60f7421a825f107620bc42a40198036001c00a84170032145402686370112198c053895f0d9a1b140e8885909520464429824d0282164449583dc811308cc3f0401981120134003801b00560e3c45780188113001c097801b000e005402681f707c6105c4048281115e105c40486b90cc606dc029887b08de20c41478271095a0e9407d80fd0caa025c0448241035204f42fa40198da21afc31986bb003106ae052887703460482026c007002a006c02685150c6e0772026c007002a105c457804d0976133c098c22f0d39013600d8007002a22bc02686c505d20cd4457811f0da10136457804d0cc606ac34e40158262006c00a8515000e086c1af827d00360054003821b083a257c17e83e30502093e20e8515049d086e00a8007043622bc13ec01b0a2a15cc365421b8436066c13bc76d0d99086e10d8014849f0b7c0908953050e129c2c18022845310844af421b800e006c0cd81dd8d3a08bc0d2c4210fc1066e4578006809b08cc1178660802b0134364801b000e086c00a404d802a013400d800704361b42026c015009a038c0cd404d802a001c00d804d034a08a434e41a5883a14643ba81dd0d61013600a81a50976001c20e801b0a3201344c54229800e064400d41a5802a08a4003801b0a321dcc34e404d87c6006c17e828105be0a1c09081a5009a09da114c0070036086e114887683bb14642d5419b8036001c41a851906be198a0c8c22f10ed038e26a80e30a6218443c240878b1607fa00ac015010d02d6330840b0d61005600a80b50263001c45786c8816b02d4072c007115e1b4205ac0e5000e02d4114843d09aa20ec30586170c3216642c588f70d3a18cc35d8130816b039405a843d09aa20ec30586170c3216642c588f70f92193c37e86b102632124383815d029618b42a4891d05dd02d605a800681cb001c072812f846608a433140e5800e039435b87fb0eda1d5a072c007016a001c3fd800701b722bc36540b5831a00be1fa8467087a135441d8341075211ec30581d705861dc419e802f026209f200ac015010f001c015c8af0d9900560158007002a1d44027c1d10f2e251a00ac22f002a10843e488cb0d95005621088cb002a1b42015c007045e0bf406d87c90cfa19e433a8677002b07441d44007802a006c003802b0a2a1a0425e88588057005400d804f01ba00ac33f805f015e1a5a02fc89703a2214a015c04f01ba006c057801b000e14540158086809f005400d80070a2a197c34186808057138c12185050fea039200ac01b000e145400a80dd0056216442d893b097a08d428a89270a0e14143fa836d08a22352015c02b11ca0052015c0070036005406e80af016a021a00ac007003614542b9802b10b2105449d8605002a0b7c0578453051e123424b804f037e077200ac4bd0cc608c434e86cd002a0fe4365402b80360bf402f802b015d017e003801b0a2a15cc04388ab016a04bc0a680ab03fe161c29885330ed217942c9805e825f145433a80c98d061b2202fc51500be19e434186cc80bf07240a68199005e24140e9856b00bd02d628a84e3019214143fa80b481cb117421589a4816b10d40e4845d0856269435786b302a20fec30f80b48193090c35786b311f60fec45c80b592621bc435840ad8d72138c0f489250476141c28287f5068e10ac46a40158036145435f86330d761b2c233814d03aa006c23080ab0bf61894297847d0902045c08d844705a609ec3ca83aa800f006c00a80af000e006c00a887704561b42015c52505260a0400ec41b0a321bc2003c01b002a007401580b501ba01dc003827f0d1e0cd405640078036146434084bd10b21a4c06e807705020c6426a812f014e1a24342862b0b32162c29b87071092078c0f2815d0c5a001c334891d0a960934064806f01c903ce14c82b4816b00ac00a86810036197c016c5190d0500ae00e84d50036005428c82fd08360b7c079802b01ba029c03b80b5005a093c37c8155109216242c3877f10ca1fac37e827f0de502d647b871512261892016c279016a09fc0cd81550436212401686450b020ba419a8322816b006c16f841b0a32066c0aa821b10921efc327402b803621dc01580b50cce08ac35d402b805619aa079c2df083621dc28c8859015e0b24254828f04d203cc49e83ab06860dea05ac01b10ee07dc17e8191046a0a4c01c82970336185c2c580b4852f0b7c20d85191076228c21a834f092e123449e81bf02510a4e16f841b10ee0a1c14780f30046226c49e4191883614640c886270275086e0aa88490a62164c30882ff1242188c1b187ac8337) (ReplayFast.packedGroup 6 0x12f40f3812d0be205a2008c18d03ee011c02b80eb002e00440278733050a079c05c820d002e040c3aa801712da063407b4017897a005a008c0eb031a0a14075805703ce07dc023801102261ccc05c81030419044e0f3896d0dc207b4397401183ce25b40758057031a07dc02380110e661d5405c820d01ef05bc10b401181ee00443e4874a80231f240f380b9041a050414d88cb07e61354274875303aa10f4497880709da118c16986110432176c06583d3079a097c1d7896506260c5c30d804b05e60dc42f581390022116c21940f78f921cba075c05700e219ea02bc4d503ce07dc0238057001203ac0168733017208340a0811309560c4c188825f069e03dc08dc3f707620f3c2ee84ee8227079c05c820d09121d3c081c23f081903ae02b81f7008e03ac25584bd0eb21ccc1fc846703aa02e4497831301ef09b43a740eb80ae13a40f381f7008e25b407580f7041608340b1816b048e270406588ff04ae186c30340f787c613540c6818701c103ae05c81870e61015e33d84bd11e6015a04bc5190999015e0c38678808325f40ce811b0081013e20d88ca808f001c35a887f000e19ec36781e90446011c3ae84d50e42195c3c286170b3215fc2ba804f011e025c26086990e9e085c0e981c908960d440a881730a7606ec02c8041032d013e003887f0d9e19ec023875d09aa1e1430885db0b66185c2cc836703d2088c14d873d05d2000c3ac801b0eaa0a04027869903922504126874f022e0b7c208828704be0c1c04980ea809f088c07b4003809e044c00181030b221d8c2b080070e421c1432b8005800a028408c818b0abe150c02b810502160d5c0804113800e1ad2081c0d5000503a635a85290d31035608c87a6811f08840214073886204fc1e3404f811e001c02780730d32030643f812f124901e635c892503d2138c1218079066608ec012808b0fd901ce039808f800e1b3a039c87f02c2006c0278073124a130413f8935108a040c06a81130bdd01ce0b084c1009e138c0f382fd124a023c25b83bb00060374088821f02e6001c039873c811f023c17d4073800e1c84382865702c20f8c3a783fb00060cd40ea8119018214dc01e80728183000c05083fb05d20cd40ea85b70b7e17ec1568303111e0d5c07487cb0aae00fc448407381420cd429b857500e623e40cc81470181058643f804f0486249407f8007009e138c00181d50eaa119c1fc811902c20284284834f054105860ea843512c103a617488f9055a03a4018831e809f11cc027400388e6000a0a9c4c10425050e0e682e0827b0b1c129407d898601f209ac227030104be12182bc8213130442b40fb89821252073c517037903660f880d8818f08ac2c6403180620b12062c05110cd030e20a87de806b00d412e40a389860be204dc1ef136102262608988810b114c30040698382028a00bc4c10ea9001604d81e503f5000e02780070cf6000c003869910fe1b3c0f7822700861d5423383d705021cf402780470d6a195c382801b015600142c785910ee218643b185b103fe07ec0a0849d11de04f41f9805303520a3c0d6817d03290016003887f0d9e011c35a81ef044e010c3aa83d70502014c0e8876d049a0e3408b80cb01f5000e003867b10fe1b3c02386b50156022400386570e4219ec43f86cf008e1ad438284610b6e02ac0ea839903a609342c4854d023614d400280c701860314001808504f60d9418382b102110016003867b10fe1b3c02386b50cae1c8438281d5049a046c0e9800508c217ec2df85b70156006c1c7812f05d2000c286827b064e0d94162830707c60fe4157899e8007001c17486570e42075433d887f0d9e011c35a824d023615042bb87050732161c2be853303a615ac29d858108c201a41fc814d01ce000c0bc8197002e06c2073c56b0a7618b402085a1026a065a034c0070e42195c02d85ad03aa039c0348041000605e448440e78bf6075400383e308ce267c07382ab090104be2cf833a800b001c33d887f0d9e011c35a80ab000a02262c887630791001600386570e4219ec43f86cf008e1ad438284610b6e02ac0ea839903a609342c0854d0236022409780c3018a001400081e502c20ab42d083570f960ecc132408989360222097c0070cae1c840ea887f0d9e011c35a824d023615142e287050732161c299858103a6118431285b7015607bc271801b071e04bc39e88fd01a2130c4778511043e1d54231846502e6092c3a783bb101a12dc0cc890905ce051431682550b4104be00387210cae016c2d685bf0b6e0ba44498321055a143c16280e78bf6075400d838f07f224a2023c1ef09d21b9c111829d008e0822044c2ad04f501ce08c80a101cd013e044804f000e1d62027c04f00e6001c28d87050cae1c84097867b03a2251c16c861702b205242cc858b123e1522097c87f000e1b3c0f7801b044e010c0978754827b0ba40fd81ff0942078c0f283e507ce0c740bb8569060904be23384d503a2251c222860b0c2e184c30c85990bca23bc126847f06fa045c16983aa81d30bac074404f809e04ba09dc5990f4d04be039818d000e1ad433d86cf04420d340a183e3005e014c140831b071901ce003875d00e6001c34c800701cb1c1432b8721027501ce0398089800e1d72039c0070eb2001c34c82cb000e1a640448073000e1ad433d8755012f)) (q (ReplayFast.packedGroup 6 0xdb43ee811712f9010628b865908d611b40948839075900b600586cf00161d3c01683e30e66000c3ac867b0012089c0298121050203440a7402d8016004435a87330d3205541fb83b107c600ac3ae80830b0e14cc3b4810f11ba0f3c21a825f005a0c64008800b0d6a19ec004873300061d6416f80830a62164c2c385330a2e1c8432b87050156074c29d81fd08c6124c0e38040805b002c33d80090e66000c3ac82df05020a2401d80ce8057004400586b501ca1cca005c00b008e00ac0168233082e182421d402d8056011c008800b009a019c3408009009e00b436880b5018610d4365883b0f021b72033c02d001212f4341822b0a2a049437086950c9e1c6437e809710fe015c12489bc809b002c023802b00120134027c3730a2a013c42c404d801600ac02682cf0da10136005802b00ce1a0400484bd0456031c267804d0d2d019e008800b008e00ac01682cf016a00240c386cd009e031a02bc4b109ca139c139830e809b0fcc168402d805a1ac4370822b0d3900b6004802d00ae1ada016c3e3001219fc0c386b30a32103c06384a9095603cc3af836b01721c2a015c00b005a002401587510a2a0322016c02b0022002c016800900ce08cc0d286d1001220d42058233097a1244026875680cf002c015806700fe0262067c1c90339026600486cb0da214542b9407f80121a0c115851501d5019e01580110016011c016806700fe1a041d8800902aa0fdc35c86cd0da2138c28c83730eca1ff422b844f05e6235203fc01100161db4016406780121a0c28a8519009b1db43ad402b8016013401586c908161d2c00488350e9a119c14f881c8057002c026840b01b6002441a818d005e00aa026c00b008e002403f804d0e961b2425c80090456193443f81ef0432085c06780cb0306061403385d0809b0f8c36486830a3201343a6407f8022002c004809900fe146434386830d9501fe03f86970d2a1e0c07a407f805a055403f87530f061b32033c12900ce02dc4c240998016002404c85190d06269c34040b58c661aec35f809789aa025a04cc3e309aa22ac00c84890d2d00b63578009005a1adc00480578a2a1a0c34e402d805a063441a80b5005e1aca016c69d097a08ac01684cf11f61acc1d48930808f002c02380070d86001c00484bd0456124439a80570e5a1b8426786d70e5e0fcc168873080af001c11584bd0012124439a8057132a100c346873100e3055403f4057800e08ac25e800909221cd43978057031a20d4017873080af001c397822b097a0024248873509aa122434640478022011c354400b8022002c32f88af0cc5013e255875e80171984027867d0cc6001c337807100ae0ddc1b7800b08a20ef4443405780e2001c33784bd0f1219e402b8673013219dc08e84bd0f1219e40ea884704da050444c4099800e19bc0ea83f908ce22f407b847c80e3015c33984bd000e19bc33a80990d4619e40ea866503de040c1bb836f00160e4408e830d00e20932081c675031a229404c86a30cf20fec0ea80570ce6001c337866b0cce189c08e8461049a14bc2ef859101261d8c18b81f904be203a04cc675031a229402b8673097a001c33586670c4e19dc1d883f708c2177c2f488dd079e0abc04c86790153144c4134099823a075419e852f02ea0264054826280af12f4003866f0a2a0dcc26483f300ae19940f784e30a060f5422c84510f1e002a02bc0070cde14541b986ff0cea0634452866b0cce189c1d887fd0962140c21a88dd0bbe162c2bf830b0376150a027c18d0cc219ac333862700ae08d402789b50ce503f61de80b9889a20aa027c0070cde02e402780fd01861b7421a86a681fb001c33784bd009e031c33c81d5017219dc1fc8467129603de21a80c2818f14643e2404f831a19d4452807f009d02e626a866b0cce189c04bc34f102a13ba03fc4d507f6250c21e84a109b1015e331866100ae12f433080970cf2133c1f9866503de085c0b9807f0cea1b84168867680ff075421e824b0ede20ea02bc6730cd6199c31389b4809301241b9851710fa19443b240118022015c33d82230d9d01c62c885d907f6054422080710f760f4a038c5950bca164c2b883fb03aa05440b483950331015e11282310cc5013e05786788023013c00886ce809f013c008805700e201fc00480b9018e197407b869a80ff002443b80fd0d2e037c05c860500fd03f605c80f50d7207a4212868081ef25d4188805301fa0e8c0db40f58d921a04017840b0d9501c602780570022063403882850172031c36840eb8f921d5a063c49109561f0a058c0790da101c60c6804f050a004443b87a5009e015c00880b90d7207a4366820d03aa0fe423383a90d92111407a847d0f0e25c42f9405783ee011c00886c2809f198c008c1f7008e004402b804f0e660bdc34c404f80ae00440fb8047009e01c417b825b0d3501c625e8735092202c2027c1e7097a25b40fb804700ae004403887bd03da0bdc349804f0d2e00bc204869480e31a344ca872f001220d40638731005e1cb202bc0110cf626a432f401183ce07dc023801100ae01c4399875d017220ca038c057031a12f40388491050901c60fb80470022015c03884bd0c7a1d5a038c1e7097a25b4004802d09221cd43ad81ed02861d4202bc67b00e212f402b88f30cf1015e1fc88cb00ae105433a405788ce) (q (ReplayFast.packedGroup 6 0x2401586890c561a1404b8692805702dc2b6802b001102de3a087110dea191c05b40e581ca044c35b87d70da1044e0728009002a135408980150fae0292072c0150a3a106c07286b711961b42072c0150012135407281138d5e19fc00886ac81cb005428e841b1196029600486810d8e00ac36440418012005404384d5000e0102043c0070e69013e00a84730006147402784151326021c052800f01ab15cc13684d109920a0414681a31319029600a84730a3a013c3e98087809e105400a84730a3a002406e808703ee134426484bd0469021e00a84730a3a013c20a808709a2132425e898d04021a72043c0030d521dd4361404f8012013c2108087103a04843684087809e108400a84730a3a134440e8130809f0054239851d0ae6013c08987510d36017e4e88756809f0054239851d0ae611cc455851d009e1f5c00cc6c90da20064365404f88e622ac35b86af00321ac200ac00901ba001c08e851500be021c20a804f12761cc416f80af08a60054052408780be047428a8573000e021c21088af12be0a0406a83730012037436680c585be031206ac5150ae610844af8281049e1cc2043c05f023a14542b980d5000e00240fb80dd015e22ac2c286970e621d343a9837307621ff42588765086a23742ef809f010d017e08e851500be013c079885880bf047428a857301aa017c457847301c9017e004805f01a9049e35f86330d76025a092c4d511ee1c5430e87790ab5048636486bf0c661aec087411d8af2035208dc83b114610d41a780c2822f1d3438086530e3a025a089c00901ea1a2431586850d26043e26a855b0c2e162c2cc8119049a075c03240f5854e01c43258715005b1594016409589ae236c1ac8591012a169a070c4d5000e1bbc38686410ab6185c2b2868d005e1cbc4ca86c281ab002406e80f501c214541b9810f01aa1acc16f80af05920316062812a81ab03d407085150ae6043c358804f0d5e119c1fa800902d2255c06a410f81c20426121887e81c303d407082488207002406e81030d66042405741038d6e040c084c8af0d39040e26a86af0ab6185c2cc800911b619fa070c0e104da040c10082070dc611ba081c415131a253c101846e81c30024058c1190012037407b80b10eb613543668225115e1f2434b80e10ea502c60e8824d0b221de4081822f115e02c440886c88207074412685950bca16443bc85d9128e1d4434d844107f60544029848302d20f4c01d82d308ce097c078875681eb21fc07a8243013103d607a8249127203ba07bc191015d03d6079800904921d844a980070e6a1a34396804d0e6103ce25e80ef800e1b0a01ac2f103de130c3d084e3047604fc21886c103b600d410f40b983ce088405c40eb8d3a039636482770d95032e065872c801f003c35440db800e1cc206bc15510a5034604f8528819f07440ad885281971cbc3b68730819305640a48548818f139431d40b98f5226b205bc009012f20440ad8617012e16642c5824d043a247204ac763012902d625e82f1065e1edc4aa88b101a60d0c1a488410e06095c4a8885e81570bc425d895501ae24fa04ac21d0a4e02543064099800e1aa204bc811039e185c2a1858b0439020e34b89950ea502064838551064901fe38188f480fb1b1445986c680cf0cdc459405382a211c2026c43d1346236a025c4d50236228c12f8617062614dc3c540418e5a1a34008872a80571354008c44b1095002e1b5899a801300240a0800b0cf6004435a802b0cb2012c34c804104da10644028081129d012e0a686b4808f1ad4020c15b0e9d002600586cf001619ec015800900820dcc3c38659008e089c02680530bee012c03e875900ce1d3c20c881a80fb107c0ec87cc80cf002c33d802b00221ad400483730f0e0134113876d02121d52025c12710f1011e005867b00560044004804106e61e1c02687f70bee011c136875f077e12ac25882f3111a14241ef804b0489011e0158011001619ec004804106e6011c3ac851700921f74049811701d1011e020801100161ad434c802b0cf600241b987210cae1c140ea84610d321d3c1fd8787009a17dc2ef804701de0c5c12f844107a5013605b87fe808f17ec2f485df0d321d3c1fd84730eaa1e7421183b1067e120439383ce8087145c3ec404180161b3c0208047001619ec015843b044e196403e887f050207bc021404780161d743a7800b0cf6089c0c6800910fe07bc02380430eb200bc3aa40418022002c34c875d09aa1ad433d802b0e42195c38284610c2e20ec2778359086a0acc1a780410e9e09b43af8787062e12cc25a84ab096221fc05b83df0bee012e09b81391046087a020c62306d214c42c98294805b185c4a3402b8022002c35a867b00121ccc0018759005a00ac3ae8041028202940a686988083002c015875d005a1ccc001875900221ad433d80090a2e114c38d8659010616042c486190efe104416f83d9092e123412f81bf08c604a43ee83ab069e0df4055889d060d00ae005867b00121ccc0018759005a010420886cf00561a641138053103617dc065814e808f089c02983d7008606d2020c411009609c415d402d80161ccc0018759005a010434c867b0d9e1d5432c813503bd0106005802d0eaa1d3c39980030eb2004435a867b00120554015875d0a2e020c298859305be1014020848d10fa) (ReplayFast.packedGroup 6 0x256c28e80bb016608141db82588057005401e80a48033005401e80ee802b004400480dd002a006400f802b005b12ec178832f081215cc13f8813008a02ac04480d310b9007e1788415126e264c13684dd046a0c4c1cf83a101460a4400f80bc8057002406e80af002a00e200cc009002a004406e8099000e1a3400c872f04fe01dc39880e10e5a21fc01b84be8033001c37786410e1a002400c872d0c7e1cc42b281d507f200ca00cc0070dde1904386800900e21cc416f841b0a3221942ca85870a8d0056008800901ba005400c840904fe232c05540198012037407b800100220054009802b0031004e25d82f1065e105449b899309ba055c1cf8013040a0ca2015c011002a12ec00082250f52079c11280010f46085c43f899104710056003800901ba03dc3468731002a1cbc20488cb0d8500560ea83a90d8624e43964011805a00443a4869b002a1adc00480dd008200ac3a881550e7e0cdc09186d1097a00fc204812c809f0024091812f0da500fe34d81550e7e002432d87090e4a1d5c01dc3f707620e0c19b81230da6214c230803f0326174c2f483e708d204f2008c00901ba00540168041002200ae20a826d00421814140860910b2211c40c82350a3a121424383ef02d90086136828d050e01ec02a8021003e253a008c02d0012004434880670d1d004600a802d0056135400486ad00221aba016c009002a0374016804f046a1f2414086d10076105413680451275013e027869b0012037401680af0eb6075400a86b7097a015c3a8841504da21640228281108e0504429405783aa035c004404f897a00b400a8001009e1024030826d1032211c136800901ba21fc0f782a500c6015c30d84e706e21672031c1ef054a08f411d81110272026c0d94061897a013c1f1800901ba02bc00a810300c21a2431586850d26043c04140618012045c07a8008809f00b400480dd050200ec20a826d10b20116146828700f601541d086ea8077002406e80af002a00e608188ab05ca045c1538071024a0754325874b0aca00ce23386171296110c04a402d802a0264043800700121c3437786410d1a0374057802d01b5005600480dd002a00ec01e8033081215cc086851d009e211c0228205007100ce00a803b007a002400080dd050200cc027c0a50da100f625e8225111100ee00a800100120374007803b097210243e4803d108e0eec10281c5007300e4066404d89660f0c03f403d80120374000800f0d021b4400480dd01ee1b34004804d0d9100ee00480dd0002003c07b801505020064019c41504da0a34143803300f6055c05d8054803322ac36880190d261a5401786968033135400c875309121d3200ac0ef0002002406e800f897a231c11281e700c6085c09b800f0f920622007c06111ae1e8a000c00901ba005401d8001097600f4210881d0ec224fc00384f909fa13fc00780c311062104178811504de09fc43f800d817a00340fa808b096e0f1c2188240807b000401d80150012037403e8007001e00f40278235022a1f3c40484ff05062102027c03b000212ec03e8015000e003c054804f10fe0bc4004812303de1e8407d88ab00de034409a406f8d5e1ac435987af12ae01662338168809f000401d807d000e12ec00a80e50e5600f60278992800300ec00a8009007a0634042807d00821a7405b86c702461b1419b838301021b2435f815b013e1b4c42981ff00de162429c85410a6a173c00080590aba0d4c0808104816f108402780d4810b22bc01ec03b00120374042803d082a013c26484d1097a259c4c6404f89fa13fc061403d807a01f434e804f02521a0201ec03b001212f405b80e5007a04c42648513025204d634980cf0d2d04c601e84bd016e039420d840902521a4c34a876d0d2d04a62528008807b021425e80b701ca002409182fd007619fc35586af0d4a1a8419b838302a2072412685910b2616542cb85d90aaa15c42f285cf007a0d4c15481290992144c35983fb0882223c29183d2825307240a883830d4218bc35283f30836072c359888f0f95039601d801500121a443a086ad02aa04a4264851301c904a600a869102aa002420d80e591a2214a05bc32b0075021600a804100fb042401d4053800e1a3201dc03b0842014c40e86d080a700ec2eb803b084220740048015009e01f419b86c4809f00543634041800e003a01dc04f007601043ad808704da02dc13684150012037443f86d1097a07bc42c804505020eec40c8269010a21d43c74041807601041368053016f24dc178831304060922029c579008200ec20a804f00120374029869d0d9a02dc02280390c120a0410180cc816f105441384d104022632029c41511960922022c26d0bc20a34171848700aa258c2cd404180760054003800f008224dc11286c28083005400480dd11b2001c39488b30e5500ee02780150012010407280b70e921d4434d875b0246106c36884bd11e604a417881530eae0fdc1d8852912fa00ec029809304f20c4c12f804482531d44004812302aa1cfc19b812d025104be230803f0ba614b41cd82a9107904b61c1852912fa024c2c785910b2e1d8c2e781f9072e1274251834f104a238a094c75105021d5c1d883f7007705544be80530b2200ec2ec88c1051902de0728015016d04862048152823b1ff430b83fe822710dc04f88a6816f)))) (q (q (ReplayFast.packedGroup 6 0x4001875909aa002436780110d6a002426a80010e42195c38287850c2e162c2b380048023104403686990442059c01384c310161cf421a833505d216d2003c0010e66006c000874f0e661d74004800701c61ad2003c0010e661d7400380010e66000c3ac82df0e9e196443f86cf03d200443aa89a70d32088410888a902ca0852008c27f126a10140448287051e17dc1358022800f00043ae80010e7a0ba40048335023d000600480dd000e108400884bb0ec2004c178893f0002005426e895b06ee0dbc27d88430b39005600480dd000e004425d8761002622bc00082290152045413f80ea8003004400982f1004209b4189809309ba001c21088af09761d8400086d10d3a046c30b858b03f607fc0f0887f0282031c40283e1095e0efc15f87128023001c21080190972004c2b980df003a004413688471032067c27d840105ea1d7a008c0110d92004400c84b90026007405486cd0002005436386bb0c661afc00387610d3a1b14004809d07060cdc091803d03ae0194015858908ca173c09e401d8032004c00384b90ec2004400486d10d8a135400e86c70062048c19b838304da211c28580f9069e190a00ec007003212e4009876100221a7406f8573003a1b34222883b0c2e162c00f86c904da211c36e81a3074203c200fc007003212e43b080110d3a007436686bb0c661afc08780088033001c21080010502004c00f8015003209b41f68393050e014445082b9018500660008013003e004400c802d0d99006600886c90d9600643b6869c80570e0c03285810b1218642e7894509b604f200cc0010026004400c8006803f004c14080110012001c210802b003e1b1c09186d10d8a00c419b838304da046c143861505a62402018c6d10d3a1afc31986bb012e1b2200fc011003d00ae0098281000e1084010826d07260a1c01584ab131a1d7c0d183a109a100ae13684210992133c1d081a30fce1d7a010c01100261b2400f80090da2049c34e401f800e000400cc22f0f521d84256815f0411004e0778011915e001e01080070d01003e1df89ae800f003c00480dd0042004400c8007046a24dc36681d50d92035c34e4007801e004c25d82f1065e00440038937132613744ad820509f602cc0b840078012001c009800f0042037408a827f05e2007a010c013001e001c01081210f910086009800f05e212ec00380110012037401084151326137405a895b11960ddc1b784fb09ee258c2ce82750c750086008800f00260bc425d800110fe138c0f787a100e608ea007c00901ba003c01582350f92004c00480dd001e00ac00386810502008436486c70d8a1a7435f86330d761b2c0aa803a80570044019887f09c600ac20480130002002406e803100721a4a018c00f006619fc00386910d1e0e0c00483370246004425e80a900560f8c04186850c561a24000887f09c607bc11d81af007a075c018813b0b7e174c1bf831f05520e6c09e849b093e188423c853e807b027c091896b0b22164c2ca85970ec615542f285cf00ca08b407640338056102400980110002002406e887f09c600cc01cc26d108e018c40c40338012001c009800f002212f4054802b00720464019873b0d661c04329871d0b0a0cdc1c1804e8067075401e833700661be438a86af013e214c46d86bd028a164c2aa882c80670cdc1c1808103aa25ac1fd858f0b720944019403d8d561ce40aa88ea8073234435688530282055442387408057004425e80010012037443f84e303de08f408889ba801f000400480dd001e1a040158013000e0044000800907021ae404e863503d208ec03480390a420f042178820807307a4351804d09a6070c410403792d61fa40dc4033870616542cb85e50b9e223c1a983b48057002406e801305020084000800f000e0044019802a80431054010403380260044000802d8a2602a425385050a0e113c290402b823222ac36483810d8a18cc35d86cd0d960cdc1c181d508ce236c2fc85950b2e17942e7888f0279007e00380110002002403c83810d72027405681e90476131403982608033144c4bd40138022001c020832b01dd001e00880010012037405785150ae60054009899301de1f5c00380cb013100561b9895d0962137c2708703061e099c1514013802214542b9800700120374057800100a6036c39781d508ce1b0c079800f10b202643f9872c8023005400880130d6e00243a4812301a21a6a008c01500261adc003873500121a6c00880dd0a4a007c016875b00be1d42009c015002600f43684013802a00440008009000e1cd400980b0802b004400480dd002a0064020860f046a04840048019002a0464019802b0d1218ac34286910cfe1a4c21b8361013e044c3c98617029605742c8858b0ace15244b5806b021500ce004801501ba006400880410c1e08d417884bb000210544c984dd12b6147400480dd10fe07bc1a2837904d211542578963047a26ec04680bc8057002400a811901ba0064008860f046a00dc02082f109760004004887f03de00ac13c8032806f1d042b686ae806700cc21b83610c16185c3b8859912d600dc2de86b0806f0fdc1d883e902e6063c0c9821f017e012a019c6470dea1c44356874308c205541fb83b1023900ae0f782f112aa22c441b88ac80330054008800901ba00f400c811500560bc4307899304da) (ReplayFast.packedGroup 5 0x6400a800d0d8213fc280842d091d006619b838307360aa416e400d83de138c17e873d130e005426183110e0603ec0064011800200240678758801f00440f380010e8e002408c800500060bf432c801301721a640e48151049a16442cb85d90b9e003c1a783770d821a2c00b873d130e130c25b83c5135e0244189826f0bed005e19b879a802b0bf439e898709861e82007c0b90d3223b400a800f0a11005632c843510fa1214179807f061e0fbc12f875507ee0f4a008c0010e8e1d640e880030e42195c0048441002602e43d786990b22164c2ca815107f615ec2b885e5037600dc0cc8059026623c2003c0010e9e0014001865906e6004400387590092145c07380930eca10d443e82f3061e1c0c12f895100261ad4023824503fe161c3b483d1075e0ec400b87a0802704240024007800200243a78007019e1ad2003c001000e1d3a008c373001f12c42d1868a800f079c002800100121b9c060887f0d32138c0e8844102a2236c11d8591035e15ec0dc400380021b3c0008733003600043998009014204640018759000e104400284530cb2145c16f80e70e3612344df826907b205040148951001e1ad4122884909c616240218535069e0db408386f701fe25a2007c00500021ccc00187590dce039a003c00700021b3a003c0090002001439980030eb221fc00386b503d6029c02382df0a2e1ad40f784e301ba046442980e9038e107c24b887d089e0db41d380c5075a04ac1c3834b07120a0406c805d1109001e000873300061d6400286e701ce006a002c0010d9e000400286b50012004c3ae874706c2027c21b87930c2e164400e40058012000432c800503ce001c007869904da1d740098747039225ac2c885950ef2179400a875908220d8427a8435002202cc2cd40138002004c35a80190d9d002e25983bd00161d7a009c0130c2e166400ec58b0012000439086570e0a046404f824d03fe073c064401990fe07bc000875d000e001432c80090232003c34c81c9049a16442ca87790bca00543ac82df0822178400c80fd0015006626e875f05020bd42068846802b111427a834f0ebe12cc17a840d108e20143da875480270014003826d00021d74451894710760d3c3ac843507d61d7a007c26d0832059c1ee894f095212bc007400780021d7439086570e0a00243a78007012e1ad2003c0010e9e000436781e700021d7440886110bb6185c2cc844b000a00243cc869901720884047875502320ec4017824d0eb2071c20f8007028207cc10383d105ea1f1a003c1e7041a069c05d80b302f617da002c0010e66006c000875d0e660014003401180ea103441f85f6800b)) (q (ReplayFast.packedGroup 3 0x164c2cb81410aaa173c42380ed07360a04145400f8002002406e80050006001c005874702460bf40f3801301721a640e4824d0b2e173c006834f06ee1b0400b868b0e7a261c261863a801b000400480dd000a000c003800b0a3e138c43f400b84da0dcc005875f062e12d425582f505e622341ef8983081a009411b87b90bed001e00680010e9e001c00786b50e8e002408c809f10fe00442398003000a1c8432b815b03fe14bc2c481cf0b9e00d402d873d002b16b400c400d80021d3c003800f0d6a1d1c0048119013e21fc008847303de000c00287210cae0374074815b083e07fc2978589038e073c2e7805b0b5a) (q (ReplayFast.packedGroup 2 0x27c0094011801e000400480dd000a000c003800b0e8e048c136801105e2137418986c10a02024c009c84301d10046000800f0d6a002406e80050006001c0058747024609b439086570e7a0cdc1c1809f01d21064008875908a60f840a0885303fe073c2c4805b0b9e0052008c09f024609b40e887af10a6) (ReplayFast.packedGroup 1 0x10d9e000400480dd000a000c003800b0e8e048c00786b5002200341b786c1111a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok830222 : (runProg 6 (evenMask 217) (s830222,get4 s830222 0) p830222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h31 h32 h58 h59 h60 h63 h64 h100 h108 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s830222 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1325,Z2677,Z3837⟩,⟨(R u71 Z370 71),Z1817,(R Z2884 u64 64),(R Z3982 u27 27)⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),(R Z2138 u58 58),Z3204,Z4095⟩,⟨Z952,(R u63 Z2385 63),Z3563,Z952⟩⟩,⟨⟨(R u65 Z64 65),Z1422,(R u100 Z2693 100),Z3884⟩,⟨(R u14 Z453 14),(R u101 Z1901 101),(R u57 Z2927 57),Z4020⟩,⟨Z776,(R Z2193 u59 59),Z3317,(R Z4126 u60 60)⟩,⟨Z1007,Z2475,Z3651,Z1007⟩⟩,⟨⟨(R Z163 u36 36),(R Z1499 u95 95),(R u22 Z2766 22),Z3921⟩,⟨Z497,Z1958,(R u121 Z3040 121),(R Z4040 u27 27)⟩,⟨Z864,(R u37 Z2285 37),Z3384,Z4147⟩,⟨(R u71 Z1167 71),(R u121 Z2525 121),Z3727,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1732,(R Z2805 u86 86),Z3942⟩,⟨Z559,(R u100 Z2055 100),(R u121 Z3137 121),(R Z4059 u29 29)⟩,⟨Z894,(R u14 Z2345 14),Z3452,Z894⟩,⟨Z1235,(R Z2593 u122 122),Z3784,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1336 u122 122),(R u100 Z2681 100),Z3868⟩,⟨(R u65 Z415 65),(R (R u100 Z1866 100) u108 108),Z2900,Z3988⟩,⟨(R (R u14 Z677 14) u30 30),(R Z2143 u58 58),(R Z3209 u122 122),Z4099⟩,⟨Z966,Z2412,Z3569,Z966⟩⟩,⟨⟨(R u65 Z71 65),Z1429,(R u101 Z2729 101),Z3896⟩,⟨(R u14 Z457 14),(R u37 Z1907 37),(R u121 Z2936 121),Z4025⟩,⟨Z802,(R Z2217 u108 108),Z3322,Z4132⟩,⟨Z1020,(R Z2483 u108 108),Z3666,Z1020⟩⟩,⟨⟨Z181,(R (R (R Z1552 u78 78) u86 86) u96 96),Z2770,Z3926⟩,⟨(R (R Z519 u15 15) u27 27),(R u37 (R u7 Z1974 7) 37),(R (R Z3099 u108 108) u122 122),(R Z4044 u27 27)⟩,⟨(R u22 Z869 22),(R u101 Z2316 101),Z3410,Z4151⟩,⟨(R u32 (R u22 Z1193 22) 32),Z2541,Z3758,(R u32 (R u22 Z1193 22) 32)⟩⟩,⟨⟨Z334,(R u100 Z1750 100),(R u63 Z2817 63),Z3947⟩,⟨(R Z570 u28 28),(R u57 Z2067 57),Z3158,(R Z4063 u29 29)⟩,⟨Z906,(R u14 Z2349 14),Z3500,Z906⟩,⟨(R u121 Z1268 121),(R Z2618 u59 59),Z3792,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1340 u122 122),(R u100 Z2685 100),Z3876⟩,⟨Z436,(R (R u100 Z1870 100) u108 108),Z2908,Z3992⟩,⟨(R u71 Z742 71),(R (R Z2166 u108 108) u122 122),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4118⟩,⟨Z973,Z2440,Z3615,Z973⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1436,(R u101 Z2745 101),Z3904⟩,⟨Z470,(R u37 Z1912 37),(R u121 Z2940 121),Z4029⟩,⟨(R u1 Z814 1),(R Z2221 u108 108),Z3333,Z4136⟩,⟨(R (R (R Z1049 u5 5) u23 23) u29 29),(R u57 Z2490 57),Z3708,(R (R (R Z1049 u5 5) u23 23) u29 29)⟩⟩,⟨⟨(R u100 Z186 100),(R u37 (R u1 Z1672 1) 37),Z2784,Z3930⟩,⟨Z529,(R u101 (R u71 Z2000 71) 101),(R (R Z3104 u108 108) u122 122),(R Z4048 u27 27)⟩,⟨(R u22 Z877 22),Z2332,Z3432,Z4156⟩,⟨(R u32 (R u22 Z1197 22) 32),(R Z2566 u58 58),Z3763,(R u32 (R u22 Z1197 22) 32)⟩⟩,⟨⟨(R u7 Z341 7),(R u100 Z1754 100),(R Z2858 u127 127),Z3952⟩,⟨Z578,(R u121 Z2093 121),(R (R Z3182 u30 30) u64 64),Z4086⟩,⟨(R Z915 u86 86),Z2366,Z3510,(R Z915 u86 86)⟩,⟨(R u121 Z1276 121),Z2644,Z3826,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1390 u95 95),(R u100 Z2689 100),Z3880⟩,⟨(R u14 Z446 14),(R u101 Z1892 101),(R u57 Z2923 57),(R Z3996 u60 60)⟩,⟨(R u32 (R u14 Z770 14) 32),Z2170,Z3307,Z4122⟩,⟨(R Z992 u28 28),(R Z2459 u64 64),Z3619,(R Z992 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1494 u95 95),Z2755,(R Z3908 u29 29)⟩,⟨Z482,(R u101 Z1934 101),(R u121 Z3027 121),(R (R Z4034 u27 27) u29 29)⟩,⟨(R u65 Z843 65),Z2236,Z3351,Z4141⟩,⟨(R (R u22 Z1098 22) u30 30),Z2511,Z3716,(R (R u22 Z1098 22) u30 30)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R u101 (R u65 Z1698 65) 101),Z2796,(R Z3934 u60 60)⟩,⟨Z541,Z2031,(R u57 Z3111 57),(R Z4055 u29 29)⟩,⟨(R u22 Z881 22),(R u14 Z2339 14),Z3437,(R Z4162 u60 60)⟩,⟨Z1215,(R Z2588 u122 122),Z3776,Z1215⟩⟩,⟨⟨(R u71 Z366 71),Z1765,Z2875,Z3956⟩,⟨(R Z596 u108 108),(R u121 Z2106 121),Z3188,Z4091⟩,⟨(R (R Z943 u23 23) u27 27),(R Z2379 u78 78),Z3521,(R (R Z943 u23 23) u27 27)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2654,Z3831,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1326,Z2678,Z3854⟩,⟨(R u1 Z395 1),(R u100 Z1847 100),(R Z2885 u64 64),(R Z3983 u29 29)⟩,⟨(R (R Z647 u69 69) u78 78),(R Z2140 u58 58),(R Z3205 u122 122),Z4096⟩,⟨Z958,(R u63 Z2388 63),Z3564,Z958⟩⟩,⟨⟨(R u65 Z65 65),Z1423,Z2695,Z3885⟩,⟨Z454,(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z4021⟩,⟨(R u32 Z777 32),(R Z2194 u59 59),Z3318,(R Z4127 u60 60)⟩,⟨Z1010,Z2477,Z3661,Z1010⟩⟩,⟨⟨(R Z164 u36 36),Z1533,Z2767,Z3922⟩,⟨(R (R Z514 u15 15) u27 27),(R u37 (R u7 Z1962 7) 37),(R u121 Z3041 121),(R Z4041 u27 27)⟩,⟨(R u22 Z865 22),(R u101 Z2304 101),Z3385,Z4148⟩,⟨(R u71 Z1171 71),(R u121 Z2529 121),Z3752,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z331 71),(R Z1734 u36 36),Z2806,(R Z3943 u27 27)⟩,⟨Z564,(R u100 Z2056 100),(R u121 Z3138 121),(R Z4060 u29 29)⟩,⟨Z899,Z2346,Z3454,Z899⟩,⟨(R u57 Z1244 57),Z2594,Z3787,(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1337 u122 122),Z2682,Z3873⟩,⟨(R u65 Z418 65),(R u100 Z1867 100),Z2905,Z3989⟩,⟨(R (R u14 Z678 14) u30 30),Z2148,(R Z3210 u122 122),Z4100⟩,⟨Z969,Z2415,Z3570,Z969⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1430,(R u101 Z2736 101),Z3899⟩,⟨(R u14 Z459 14),(R u37 Z1908 37),(R u121 Z2937 121),Z4026⟩,⟨(R (R Z805 u78 78) u96 96),(R Z2218 u108 108),Z3324,Z4133⟩,⟨Z1021,(R Z2486 u108 108),Z3670,Z1021⟩⟩,⟨⟨(R u100 Z182 100),(R u32 (R u31 Z1614 31) 32),(R u22 Z2771 22),Z3927⟩,⟨Z522,(R u101 (R u71 Z1988 71) 101),(R Z3100 u122 122),(R Z4045 u27 27)⟩,⟨Z873,(R u101 Z2317 101),Z3424,Z4153⟩,⟨(R u22 Z1194 22),Z2560,Z3759,(R u22 Z1194 22)⟩⟩,⟨⟨(R u7 Z337 7),(R u100 Z1751 100),Z2833,Z3949⟩,⟨(R Z571 u28 28),(R u57 Z2070 57),(R (R Z3179 u58 58) u64 64),Z4082⟩,⟨Z910,Z2356,Z3501,Z910⟩,⟨(R u121 Z1270 121),(R Z2620 u59 59),Z3801,(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1375,Z2686,Z3877⟩,⟨Z440,(R u37 Z1875 37),Z2909,Z3993⟩,⟨(R u71 Z746 71),(R (R Z2167 u108 108) u122 122),Z3301,Z4119⟩,⟨Z976,Z2448,Z3616,Z976⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1440,Z2748,(R Z3905 u27 27)⟩,⟨Z476,(R u37 Z1913 37),(R u121 Z2942 121),Z4030⟩,⟨(R u1 Z823 1),Z2224,Z3335,(R Z4137 u60 60)⟩,⟨(R (R Z1072 u69 69) u86 86),(R u57 Z2493 57),Z3710,(R (R Z1072 u69 69) u86 86)⟩⟩,⟨⟨(R u100 Z187 100),(R u37 (R u1 Z1677 1) 37),Z2790,Z3931⟩,⟨Z535,Z2011,Z3105,(R Z4051 u29 29)⟩,⟨Z878,(R u14 Z2333 14),Z3433,Z4158⟩,⟨(R u32 Z1199 32),(R Z2567 u58 58),Z3764,(R u32 Z1199 32)⟩⟩,⟨⟨(R u7 Z343 7),Z1755,Z2859,Z3953⟩,⟨Z589,(R u121 Z2096 121),(R (R Z3183 u30 30) u58 58),Z4087⟩,⟨Z917,Z2367,Z3512,Z917⟩,⟨(R u121 Z1277 121),Z2647,Z3827,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1391,(R u100 Z2690 100),Z3881⟩,⟨Z450,(R u101 Z1895 101),(R u57 Z2924 57),Z3997⟩,⟨(R u32 (R u14 Z772 14) 32),Z2172,(R (R Z3312 u96 96) u127 127),Z4123⟩,⟨(R Z995 u28 28),(R Z2460 u64 64),Z3620,(R Z995 u28 28)⟩⟩,⟨⟨Z141,(R Z1495 u95 95),Z2758,Z3914⟩,⟨Z486,(R u101 Z1936 101),(R u121 Z3028 121),(R Z4036 u27 27)⟩,⟨(R u65 Z847 65),(R (R Z2248 u36 36) u60 60),Z3353,Z4143⟩,⟨(R (R u22 Z1102 22) u30 30),(R u121 Z2516 121),Z3719,(R (R u22 Z1102 22) u30 30)⟩⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),(R u101 (R u65 Z1703 65) 101),(R Z2801 u86 86),Z3935⟩,⟨Z545,(R Z2033 u36 36),(R u63 (R u57 Z3116 57) 63),(R Z4056 u29 29)⟩,⟨(R u22 Z882 22),Z2341,Z3439,Z4163⟩,⟨Z1227,(R Z2589 u122 122),Z3778,Z1227⟩⟩,⟨⟨(R u71 Z367 71),(R Z1787 u36 36),(R Z2880 u64 64),(R Z3957 u60 60)⟩,⟨(R Z597 u108 108),Z2112,Z3198,Z4092⟩,⟨Z945,(R Z2380 u78 78),Z3528,Z945⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2660,Z3832,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1328,(R u100 Z2679 100),Z3861⟩,⟨(R u1 Z398 1),(R u100 Z1848 100),Z2887,Z3985⟩,⟨(R (R u14 Z673 14) u30 30),(R Z2141 u58 58),(R Z3206 u122 122),(R Z4097 u60 60)⟩,⟨Z961,(R Z2404 u15 15),Z3566,Z961⟩⟩,⟨⟨(R u65 Z69 65),Z1424,(R u37 Z2710 37),Z3886⟩,⟨Z455,Z1905,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4023⟩,⟨(R u32 Z778 32),(R Z2195 u59 59),Z3319,Z4128⟩,⟨Z1013,Z2481,Z3663,Z1013⟩⟩,⟨⟨Z178,(R (R (R Z1547 u78 78) u86 86) u96 96),(R u22 Z2768 22),Z3923⟩,⟨(R Z515 u15 15),(R u37 (R u7 Z1971 7) 37),Z3085,(R Z4042 u27 27)⟩,⟨Z866,(R u101 Z2310 101),Z3386,Z4149⟩,⟨(R u71 Z1174 71),(R u121 Z2532 121),Z3754,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z332 71),(R Z1735 u36 36),(R u63 Z2808 63),(R Z3944 u29 29)⟩,⟨(R Z567 u28 28),Z2061,(R u121 Z3149 121),(R Z4061 u29 29)⟩,⟨Z904,(R u14 Z2347 14),Z3456,Z904⟩,⟨(R u57 Z1245 57),(R Z2615 u59 59),Z3789,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1338 u122 122),(R u100 Z2683 100),Z3874⟩,⟨(R u65 Z424 65),(R (R u100 Z1868 100) u108 108),Z2906,Z3990⟩,⟨(R u71 Z736 71),Z2150,(R u63 (R u31 Z3227 31) 63),Z4114⟩,⟨Z970,(R Z2432 u127 127),Z3613,Z970⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1434,(R u101 Z2738 101),Z3900⟩,⟨Z460,(R u37 Z1910 37),(R u121 Z2938 121),Z4027⟩,⟨(R (R Z808 u78 78) u96 96),(R Z2219 u108 108),Z3328,Z4134⟩,⟨Z1022,(R Z2487 u108 108),Z3689,Z1022⟩⟩,⟨⟨(R u100 Z183 100),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2780,Z3928⟩,⟨Z523,(R u101 (R u71 Z1997 71) 101),(R (R Z3101 u108 108) u122 122),(R Z4046 u27 27)⟩,⟨(R u22 Z875 22),(R u101 Z2320 101),Z3425,Z4154⟩,⟨(R u22 Z1195 22),(R Z2563 u58 58),Z3760,(R u22 Z1195 22)⟩⟩,⟨⟨(R u7 Z339 7),(R u100 Z1752 100),Z2839,Z3950⟩,⟨(R Z572 u28 28),(R u57 Z2074 57),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4084⟩,⟨(R Z911 u86 86),Z2358,Z3508,(R Z911 u86 86)⟩,⟨(R u121 Z1271 121),Z2641,Z3809,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨Z35,(R Z1388 u95 95),(R u100 Z2687 100),Z3878⟩,⟨Z443,(R u37 (R Z1888 u5 5) 37),Z2910,Z3994⟩,⟨(R u71 Z749 71),(R Z2168 u122 122),Z3302,Z4120⟩,⟨Z982,(R Z2456 u64 64),Z3617,Z982⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1441 u96 96),Z2753,(R Z3906 u27 27)⟩,⟨Z480,(R u101 Z1932 101),(R u121 Z2944 121),(R Z4031 u60 60)⟩,⟨(R u1 Z827 1),Z2227,Z3337,Z4138⟩,⟨(R u22 Z1088 22),(R u57 Z2497 57),Z3713,(R u22 Z1088 22)⟩⟩,⟨⟨Z188,(R u37 (R u1 Z1678 1) 37),Z2791,Z3932⟩,⟨Z538,Z2025,(R u63 (R u57 Z3106 57) 63),(R Z4052 u29 29)⟩,⟨Z879,Z2335,Z3434,(R Z4159 u60 60)⟩,⟨(R u32 Z1200 32),Z2568,Z3769,(R u32 Z1200 32)⟩⟩,⟨⟨(R u7 Z344 7),Z1758,Z2860,Z3954⟩,⟨(R Z594 u108 108),(R u121 Z2100 121),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4089⟩,⟨Z921,Z2369,Z3515,Z921⟩,⟨(R u121 Z1280 121),Z2648,Z3829,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1392 u95 95),Z2691,Z3882⟩,⟨(R u14 Z451 14),(R u101 Z1896 101),(R u57 Z2925 57),(R Z4017 u27 27)⟩,⟨(R u32 (R u14 Z774 14) 32),Z2175,(R (R Z3314 u96 96) u127 127),Z4124⟩,⟨(R Z996 u28 28),(R Z2461 u64 64),Z3632,(R Z996 u28 28)⟩⟩,⟨⟨Z155,(R Z1496 u95 95),Z2764,Z3918⟩,⟨(R Z487 u78 78),(R u101 Z1937 101),(R u121 Z3029 121),(R Z4037 u27 27)⟩,⟨(R u65 Z849 65),(R u37 Z2278 37),Z3359,(R Z4144 u60 60)⟩,⟨(R u71 Z1161 71),(R u121 Z2519 121),Z3722,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 (R u65 Z1704 65) 101),(R Z2802 u86 86),Z3936⟩,⟨Z546,(R Z2034 u36 36),(R u63 (R u57 Z3117 57) 63),(R Z4057 u29 29)⟩,⟨Z884,(R u14 Z2342 14),Z3443,(R Z4165 u60 60)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z2591 u122 122),Z3780,(R (R Z1229 u86 86) u96 96)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1788 u36 36),(R Z2881 u64 64),Z3958⟩,⟨(R Z598 u108 108),Z2117,Z3199,Z4093⟩,⟨Z948,Z2382,Z3531,Z948⟩,⟨(R (R Z1312 u28 28) u58 58),Z2675,Z3833,(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1331,Z2680,Z3866⟩,⟨Z410,(R (R u100 Z1865 100) u108 108),Z2899,Z3986⟩,⟨(R (R u14 Z675 14) u30 30),(R Z2142 u58 58),(R Z3207 u122 122),(R Z4098 u60 60)⟩,⟨Z964,Z2409,Z3568,Z964⟩⟩,⟨⟨(R u65 Z70 65),Z1428,Z2722,Z3895⟩,⟨Z456,(R u37 Z1906 37),(R u121 Z2935 121),Z4024⟩,⟨Z791,(R Z2196 u59 59),Z3321,Z4129⟩,⟨Z1018,(R Z2482 u108 108),Z3665,Z1018⟩⟩,⟨⟨Z179,(R (R (R Z1550 u78 78) u86 86) u96 96),(R u22 Z2769 22),Z3925⟩,⟨(R (R Z518 u15 15) u27 27),(R u37 (R u7 Z1973 7) 37),Z3096,(R Z4043 u27 27)⟩,⟨Z868,(R u101 Z2311 101),Z3390,(R Z4150 u60 60)⟩,⟨Z1182,Z2537,Z3757,Z1182⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u100 Z1749 100),(R u63 Z2811 63),Z3946⟩,⟨(R Z569 u28 28),Z2064,(R u121 Z3150 121),(R (R Z4062 u29 29) u60 60)⟩,⟨Z905,(R u14 Z2348 14),Z3458,Z905⟩,⟨(R u121 Z1265 121),(R Z2616 u59 59),Z3791,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1339 u122 122),Z2684,Z3875⟩,⟨(R u65 Z431 65),(R (R u100 Z1869 100) u108 108),Z2907,Z3991⟩,⟨(R u71 Z740 71),(R (R Z2164 u108 108) u122 122),(R u63 (R u31 Z3231 31) 63),Z4115⟩,⟨Z971,Z2435,Z3614,Z971⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1435,(R u101 Z2742 101),Z3903⟩,⟨Z469,(R u37 Z1911 37),(R u121 Z2939 121),Z4028⟩,⟨Z811,(R Z2220 u108 108),Z3331,Z4135⟩,⟨Z1023,Z2488,Z3696,Z1023⟩⟩,⟨⟨(R u100 Z185 100),(R u37 (R u1 Z1666 1) 37),Z2781,Z3929⟩,⟨Z525,(R u101 (R u71 Z1999 71) 101),(R (R Z3102 u108 108) u122 122),(R (R Z4047 u27 27) u60 60)⟩,⟨(R u22 Z876 22),Z2329,Z3427,(R Z4155 u60 60)⟩,⟨(R u32 (R u22 Z1196 22) 32),(R Z2565 u58 58),Z3762,(R u32 (R u22 Z1196 22) 32)⟩⟩,⟨⟨(R u7 Z340 7),(R u100 Z1753 100),(R Z2856 u127 127),Z3951⟩,⟨Z575,(R u57 Z2076 57),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4085⟩,⟨(R Z913 u86 86),Z2361,Z3509,(R Z913 u86 86)⟩,⟨(R u121 Z1274 121),Z2642,Z3823,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1389 u95 95),Z2688,Z3879⟩,⟨Z444,(R u101 Z1889 101),Z2911,Z3995⟩,⟨Z758,(R (R Z2169 u108 108) u122 122),Z3304,Z4121⟩,⟨(R Z991 u28 28),(R Z2458 u64 64),Z3618,(R Z991 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1446 u96 96),Z2754,(R Z3907 u29 29)⟩,⟨Z481,(R u101 Z1933 101),(R (R u121 Z2945 121) u122 122),Z4032⟩,⟨(R u65 Z840 65),Z2230,Z3339,Z4140⟩,⟨(R (R u22 Z1097 22) u30 30),(R u57 Z2499 57),Z3715,(R (R u22 Z1097 22) u30 30)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R u101 (R u65 Z1692 65) 101),Z2793,(R Z3933 u60 60)⟩,⟨Z540,Z2027,(R u57 Z3110 57),(R Z4054 u29 29)⟩,⟨Z880,(R u14 Z2336 14),Z3436,Z4160⟩,⟨(R u32 Z1202 32),Z2583,Z3775,(R u32 Z1202 32)⟩⟩,⟨⟨(R u71 Z365 71),Z1763,Z2865,Z3955⟩,⟨(R Z595 u108 108),(R u121 Z2102 121),Z3187,Z4090⟩,⟨(R (R Z938 u23 23) u27 27),Z2372,Z3519,(R (R Z938 u23 23) u27 27)⟩,⟨Z1288,Z2651,Z3830,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1393 u95 95),(R u100 Z2692 100),Z3883⟩,⟨(R u14 Z452 14),(R u101 Z1899 101),(R u57 Z2926 57),(R Z4018 u29 29)⟩,⟨(R u32 Z775 32),(R Z2191 u59 59),(R (R Z3315 u96 96) u127 127),Z4125⟩,⟨Z998,Z2464,Z3645,Z998⟩⟩,⟨⟨Z158,Z1498,Z2765,Z3920⟩,⟨Z493,(R u101 Z1939 101),(R u121 Z3039 121),(R Z4039 u27 27)⟩,⟨(R u65 Z856 65),(R u37 Z2281 37),Z3382,Z4145⟩,⟨(R u71 Z1165 71),(R u121 Z2523 121),Z3724,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z322 71),Z1712,(R Z2804 u86 86),Z3940⟩,⟨Z553,(R u100 Z2054 100),(R u121 Z3136 121),(R Z4058 u29 29)⟩,⟨Z892,Z2343,Z3445,Z892⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z2592 u122 122),Z3783,(R (R Z1232 u86 86) u96 96)⟩⟩,⟨⟨(R u71 Z369 71),(R u100 Z1799 100),(R Z2883 u64 64),Z3981⟩,⟨Z599,Z2135,Z3200,Z4094⟩,⟨Z950,Z2383,Z3534,Z950⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u100 Z2676 100),Z3835,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p830222 ok830222)
