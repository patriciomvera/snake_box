import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1855046 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 125908377247941) (lf 3391845) (lf 9518817198302440767492)) (node (lf 99516339626117) (lf 119311441764505) (lf 126455112319016) (lf 99516339626117)) (node (lf 55528894341157) (lf 128108608643239) (lf 15436636262) (lf 55528894341157)) (node (lf 12148170915) (lf 1040487) (lf 12148170915) (lf 12148170915))) (node (node (lf 13221798021) (lf 14832771277) (lf 12214919222) (lf 13221798021)) (node (lf 10330573015638421454868) (lf 14967070931) (lf 139649520484396) (lf 10330573015638421454868)) (node (lf 56628540153895) (lf 136904835916005) (lf 15436734566) (lf 56628540153895)) (node (lf 1499191) (lf 8658083903) (lf 1499191) (lf 1499191))) (node (node (lf 1187975) (lf 14698602707) (lf 100065759117336) (lf 1187975)) (node (lf 10478164982626875818004) (lf 8265136760400524181660) (lf 12214403126) (lf 10478164982626875818004)) (node (lf 8560081976655523119240) (lf 1941739) (lf 15302656100) (lf 8560081976655523119240)) (node (lf 1581237) (lf 3408153) (lf 1581237) (lf 1581237))) (node (node (lf 7674638256168252833928) (lf 119311441748119) (lf 117658213859356) (lf 7674638256168252833928)) (node (lf 123705863938193) (lf 15772459235) (lf 139650460008506) (lf 123705863938193)) (node (lf 16040452263) (lf 16040960233) (lf 16040452263) (lf 16040452263)) (node (lf 140200551866543) (lf 3440955) (lf 140200551866543) (lf 140200551866543)))) (node (node (node (lf 1597573) (lf 963883583311200390) (lf 3482023) (lf 1597573)) (node (lf 7822122132367603810436) (lf 136904298930389) (lf 100067101294636) (lf 7822122132367603810436)) (node (lf 125906229436579) (lf 1044962122311188646) (lf 17047249022) (lf 125906229436579)) (node (lf 12282388627) (lf 843831) (lf 12282388627) (lf 12282388627))) (node (node (lf 1368199) (lf 15906611405) (lf 1695879) (lf 1368199)) (node (lf 88520954912905) (lf 1567303803656044572) (lf 13087703092) (lf 88520954912905)) (node (lf 127005875314855) (lf 136904835915945) (lf 17047347326) (lf 127005875314855)) (node (lf 104465887019174) (lf 17114579134) (lf 104465887019174) (lf 104465887019174))) (node (node (lf 1433735) (lf 1531274456747122708) (lf 10201194520) (lf 1433735)) (node (lf 2080595991) (lf 140202833862815) (lf 15033876534) (lf 2080595991)) (node (lf 32438613270563) (lf 1941677) (lf 126459138850916) (lf 32438613270563)) (node (lf 1417373) (lf 3391773) (lf 1417373) (lf 1417373))) (node (node (lf 12013756563) (lf 972895731106496662) (lf 139648446742556) (lf 12013756563)) (node (lf 123708011454609) (lf 15772442787) (lf 116561118134336) (lf 123708011454609)) (node (lf 35737416605737) (lf 130857723297968) (lf 35737416605737) (lf 35737416605737)) (node (lf 7084410014100092207262) (lf 3547567) (lf 7084410014100092207262) (lf 7084410014100092207262)))) (node (node (node (lf 1597587) (lf 1925325) (lf 3219847) (lf 1597587)) (node (lf 100615582834835) (lf 1008925627905638552) (lf 11543314476) (lf 100615582834835)) (node (lf 125906229469349) (lf 66527500755045) (lf 15301640264) (lf 125906229469349)) (node (lf 20669964324) (lf 16712007896) (lf 20669964324) (lf 20669964324))) (node (node (lf 92919001325701) (lf 1958095) (lf 15301927012) (lf 92919001325701)) (node (lf 972865490711134344) (lf 123709890928845) (lf 116560312827956) (lf 972865490711134344)) (node (lf 8486285992611741450374) (lf 16712016041) (lf 126458065109076) (lf 8486285992611741450374)) (node (lf 172627486793770) (lf 3482023) (lf 172627486793770) (lf 172627486793770))) (node (node (lf 1187857) (lf 121510330785989) (lf 126454038577176) (lf 1187857)) (node (lf 12819095707) (lf 9371954918371161129118) (lf 139650191573046) (lf 12819095707)) (node (lf 1417261) (lf 16040943847) (lf 139653412798566) (lf 1417261)) (node (lf 35738356244527) (lf 3457321) (lf 35738356244527) (lf 35738356244527))) (node (node (lf 46732801155093) (lf 48934106603593) (lf 102265856147496) (lf 46732801155093)) (node (lf 11208532131) (lf 1603340847951945764) (lf 126456722931776) (lf 11208532131)) (node (lf 11879702697) (lf 1859795) (lf 11879702697) (lf 11879702697)) (node (lf 1441222253865205792) (lf 3391829) (lf 1441222253865205792) (lf 1441222253865205792)))) (node (node (node (lf 11074084997) (lf 1925315) (lf 10470088732) (lf 11074084997)) (node (lf 118209782210711) (lf 6376104027) (lf 15033794604) (lf 118209782210711)) (node (lf 125906229436549) (lf 66527500738601) (lf 14227767375) (lf 125906229436549)) (node (lf 12148170917) (lf 16712007896) (lf 12148170917) (lf 12148170917))) (node (node (lf 24740957888517) (lf 1008921229322190992) (lf 17046683655) (lf 24740957888517)) (node (lf 32437539397651) (lf 15101304989) (lf 126455917625396) (lf 32437539397651)) (node (lf 10920940892388331913224) (lf 15772442795) (lf 125358687682646) (lf 10920940892388331913224)) (node (lf 1532085) (lf 3244303) (lf 1532085) (lf 1532085))) (node (node (lf 14026940553) (lf 990909030104334484) (lf 98966515908636) (lf 14026940553)) (node (lf 35736342732825) (lf 1013431976714764448) (lf 15033909306) (lf 35736342732825)) (node (lf 12819243183) (lf 140203773485287) (lf 12819243183) (lf 12819243183)) (node (lf 140200686117047) (lf 3473717) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 117110136283283) (lf 66526426865689) (lf 116559507521576) (lf 117110136283283)) (node (lf 1351717) (lf 1062977070778040484) (lf 14228676692) (lf 1351717)) (node (lf 106114751733905) (lf 1040505) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728707) (lf 3539285) (lf 1728707) (lf 1728707))))) (node (node (node (node (lf 1106053) (lf 125908377182341) (lf 3457381) (lf 1106053)) (node (lf 117108525670533) (lf 136904298930391) (lf 136350717116456) (lf 117108525670533)) (node (lf 99517145063587) (lf 127008828350631) (lf 16643981379) (lf 99517145063587)) (node (lf 12148170899) (lf 1040471) (lf 12148170899) (lf 12148170899))) (node (node (lf 188423) (lf 15906513101) (lf 12886007872) (lf 188423)) (node (lf 10330573011789929414664) (lf 999920078253867162) (lf 100067638165556) (lf 10330573011789929414664)) (node (lf 100616656707747) (lf 128108608659625) (lf 16643981391) (lf 100616656707747)) (node (lf 105015642841255) (lf 140203773386943) (lf 105015642841255) (lf 105015642841255))) (node (node (lf 1302673) (lf 14430134419) (lf 102264782405656) (lf 1302673)) (node (lf 10478164982626875768844) (lf 123710025195735) (lf 13893025846) (lf 10478164982626875768844)) (node (lf 1044928033423917192) (lf 15906726117) (lf 15436873830) (lf 1044928033423917192)) (node (lf 1581213) (lf 3424537) (lf 1581213) (lf 1581213))) (node (node (lf 1812127763) (lf 122610110881943) (lf 15033663516) (lf 1812127763)) (node (lf 106113677861009) (lf 15369789603) (lf 13087801408) (lf 106113677861009)) (node (lf 16040583343) (lf 16040960209) (lf 16040583343) (lf 16040583343)) (node (lf 140200551866527) (lf 3408193) (lf 140200551866527) (lf 140200551866527)))) (node (node (node (lf 1204359) (lf 1035941177349128326) (lf 3228023) (lf 1204359)) (node (lf 1237015) (lf 123709622493337) (lf 102266124582956) (lf 1237015)) (node (lf 99517413531813) (lf 1071984270166769830) (lf 14227767368) (lf 99517413531813)) (node (lf 6863008549520194945170) (lf 712759) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 1630343) (lf 1712335) (lf 14228185172) (lf 1630343)) (node (lf 720660063086346376) (lf 15101305051) (lf 12080185396) (lf 720660063086346376)) (node (lf 127005875298467) (lf 16712016101) (lf 117661971955796) (lf 127005875298467)) (node (lf 104465887019158) (lf 140203706269886) (lf 104465887019158) (lf 104465887019158))) (node (node (lf 1695903) (lf 1531272257522401300) (lf 117657945423896) (lf 1695903)) (node (lf 12819112095) (lf 140202699612375) (lf 125356540198966) (lf 12819112095)) (node (lf 58827831877675) (lf 15906676941) (lf 136354743648356) (lf 58827831877675)) (node (lf 864793395117523100) (lf 3522845) (lf 864793395117523100) (lf 864793395117523100))) (node (node (lf 1220629) (lf 999917878962077846) (lf 94569274638376) (lf 1220629)) (node (lf 7084274890716363292816) (lf 8634112179769926238370) (lf 117660629778496) (lf 7084274890716363292816)) (node (lf 26941055115281) (lf 130857723101360) (lf 26941055115281) (lf 26941055115281)) (node (lf 9371810785588751483038) (lf 3195211) (lf 9371810785588751483038) (lf 9371810785588751483038)))) (node (node (node (lf 1597603) (lf 1794255) (lf 3416479) (lf 1597603)) (node (lf 100615985504407) (lf 1117012018962530456) (lf 13892943916) (lf 100615985504407)) (node (lf 125905424130181) (lf 57731273498697) (lf 15435874376) (lf 125905424130181)) (node (lf 20669964308) (lf 2040040) (lf 20669964308) (lf 20669964308))) (node (node (lf 92919001391241) (lf 15101206733) (lf 15436144742) (lf 92919001391241)) (node (lf 972865490711117960) (lf 15101305045) (lf 117659824472116) (lf 972865490711117960)) (node (lf 1384489) (lf 1117020816129425576) (lf 136353669906516) (lf 1384489)) (node (lf 172627486793754) (lf 3514795) (lf 172627486793754) (lf 172627486793754))) (node (node (lf 1140957193) (lf 990910679573217476) (lf 136349643374616) (lf 1140957193)) (node (lf 12819095703) (lf 123710025212121) (lf 12482838586) (lf 12819095703)) (node (lf 11068532859376786292772) (lf 17114718443) (lf 139654620758136) (lf 11068532859376786292772)) (node (lf 35738356244511) (lf 3522861) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 99516071190675) (lf 48934106603545) (lf 13087604776) (lf 99516071190675)) (node (lf 12013838499) (lf 1603338648727093284) (lf 136352327729216) (lf 12013838499)) (node (lf 12953460911) (lf 1859763) (lf 12953460911) (lf 12953460911)) (node (lf 106115624206496) (lf 3424597) (lf 106115624206496) (lf 106115624206496)))) (node (node (node (lf 13221568645) (lf 1925339) (lf 11275395112) (lf 13221568645)) (node (lf 6715326495144419672198) (lf 6241869851) (lf 125355869110316) (lf 6715326495144419672198)) (node (lf 8412490009117514285188) (lf 57731139051561) (lf 14228774996) (lf 8412490009117514285188)) (node (lf 12148170901) (lf 1941725) (lf 12148170901) (lf 12148170901))) (node (node (lf 42334217805837) (lf 14430150867) (lf 17046757502) (lf 42334217805837)) (node (lf 50031738724379) (lf 14832804045) (lf 136351522422836) (lf 50031738724379)) (node (lf 128104447402149) (lf 1071986469458690218) (lf 126458199326806) (lf 128104447402149)) (node (lf 1532077) (lf 3260687) (lf 1532077) (lf 1532077))) (node (node (lf 11879587985) (lf 990910679573102740) (lf 102265050841116) (lf 11879587985)) (node (lf 123705863954589) (lf 1013431976714698912) (lf 125356808634426) (lf 123705863954589)) (node (lf 16040468655) (lf 140203773485231) (lf 16040468655) (lf 16040468655)) (node (lf 140200686117039) (lf 3506485) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 99516071190661) (lf 66526426767385) (lf 117659019165736) (lf 99516071190661)) (node (lf 29140078370853) (lf 1044961022799544484) (lf 14362894422) (lf 29140078370853)) (node (lf 11879653521) (lf 991335) (lf 11879653521) (lf 11879653521)) (node (lf 1859779) (lf 3359067) (lf 1859779) (lf 1859779))))) (node (node (node (node (lf 1204357) (lf 954875284410613892) (lf 3539301) (lf 1204357)) (node (lf 117110136283269) (lf 123709622509721) (lf 139649252048936) (lf 117110136283269)) (node (lf 125905424130211) (lf 1071984270166999238) (lf 16644595832) (lf 125905424130211)) (node (lf 12550856883) (lf 1040439) (lf 12550856883) (lf 12550856883))) (node (node (lf 1122439) (lf 14832738501) (lf 1597575) (lf 1122439)) (node (lf 10330573015638421438472) (lf 1810525) (lf 102266661453876) (lf 10330573015638421438472)) (node (lf 100617059377319) (lf 16712016103) (lf 16644694136) (lf 100617059377319)) (node (lf 105015642841239) (lf 17114710238) (lf 105015642841239) (lf 105015642841239))) (node (node (lf 1433745) (lf 8043744303020015894674) (lf 105563317338136) (lf 1433745)) (node (lf 10805813403) (lf 140202833862875) (lf 116560447045686) (lf 10805813403)) (node (lf 1044931881915957384) (lf 1941733) (lf 16644833400) (lf 1044931881915957384)) (node (lf 1482925) (lf 3490073) (lf 1482925) (lf 1482925))) (node (node (lf 10134659219) (lf 999917878962176198) (lf 126454307012636) (lf 10134659219)) (node (lf 123705863905425) (lf 15772475619) (lf 12885549120) (lf 123705863905425)) (node (lf 1450033) (lf 16040927409) (lf 1450033) (lf 1450033)) (node (lf 140200551833775) (lf 3440961) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 1335431) (lf 12175328519692063703106) (lf 3252619) (lf 1335431)) (node (lf 47832447000599) (lf 136903762026649) (lf 105564659515436) (lf 47832447000599)) (node (lf 95119098552453) (lf 1071983720075411622) (lf 14362001480) (lf 95119098552453)) (node (lf 1482805) (lf 13798732086665336766518) (lf 1482805) (lf 1482805))) (node (node (lf 40134926082057) (lf 1695943) (lf 14362402902) (lf 40134926082057)) (node (lf 972865490711134356) (lf 123709890977949) (lf 12080242740) (lf 972865490711134356)) (node (lf 127005875364007) (lf 15638241449) (lf 15034122324) (lf 127005875364007)) (node (lf 100617260679318) (lf 3195139) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 1695919) (lf 12544200349672429617172) (lf 15033630744) (lf 1695919)) (node (lf 14966595743) (lf 140202699579551) (lf 126456051843126) (lf 14966595743)) (node (lf 58827831894059) (lf 15906676909) (lf 139653278580836) (lf 58827831894059)) (node (lf 1564735) (lf 3408169) (lf 1564735) (lf 1564735))) (node (node (lf 29139004497941) (lf 999917328870719638) (lf 98967321215016) (lf 29139004497941)) (node (lf 8265006124671624773784) (lf 1876069) (lf 15033958464) (lf 8265006124671624773784)) (node (lf 35737416605713) (lf 130857454665904) (lf 35737416605713) (lf 35737416605713)) (node (lf 1581121) (lf 3244363) (lf 1581121) (lf 1581121)))) (node (node (node (lf 873787397950718084) (lf 1925327) (lf 3383707) (lf 873787397950718084)) (node (lf 118209782161559) (lf 1117015867454570648) (lf 116559775957036) (lf 118209782161559)) (node (lf 99517413499013) (lf 57731273498665) (lf 16643981384) (lf 99517413499013)) (node (lf 169328347742228) (lf 2040024) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 684626317392527492) (lf 14027432081) (lf 16643981319) (lf 684626317392527492)) (node (lf 1269787) (lf 15101305037) (lf 15033860148) (lf 1269787)) (node (lf 10920940892388331929636) (lf 1925227) (lf 139652204838996) (lf 10920940892388331929636)) (node (lf 12819325099) (lf 3547567) (lf 12819325099) (lf 12819325099))) (node (node (lf 10805715081) (lf 990910679573217428) (lf 139648178307096) (lf 10805715081)) (node (lf 14966579351) (lf 123710025212113) (lf 116560715481146) (lf 14966579351)) (node (lf 11068532859376786243596) (lf 17114718439) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 69823350956091) (lf 3375413) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 117108257235091) (lf 48934106505241) (lf 11274879016) (lf 117108257235091)) (node (lf 15235063971) (lf 130307497681093) (lf 139650862661696) (lf 15235063971)) (node (lf 97318390276241) (lf 1728691) (lf 97318390276241) (lf 97318390276241)) (node (lf 1614019) (lf 3473749) (lf 1614019) (lf 1614019)))) (node (node (node (lf 11074183301) (lf 1053962173398220994) (lf 11543830572) (lf 11074183301)) (node (lf 7895918115861830975622) (lf 1558297154291458074) (lf 126455380754476) (lf 7895918115861830975622)) (node (lf 8412526040113556504708) (lf 66527500509225) (lf 14362001487) (lf 8412526040113556504708)) (node (lf 12148056213) (lf 1933532) (lf 12148056213) (lf 12148056213))) (node (node (lf 112709673787525) (lf 14698586323) (lf 94568200896536) (lf 112709673787525)) (node (lf 837756402579759250) (lf 14832803997) (lf 139650057355316) (lf 837756402579759250)) (node (lf 792726454291169416) (lf 1941613) (lf 136353804124246) (lf 792726454291169416)) (node (lf 1532061) (lf 3277079) (lf 1532061) (lf 1532061))) (node (node (lf 14027071633) (lf 1761367) (lf 13087506460) (lf 14027071633)) (node (lf 123705863954585) (lf 1013430876934635680) (lf 126456320278586) (lf 123705863954585)) (node (lf 12819226795) (lf 140203773452463) (lf 12819226795) (lf 12819226795)) (node (lf 140200686117023) (lf 3522869) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 117108257235077) (lf 123709622509781) (lf 15033761832) (lf 117108257235077)) (node (lf 55528357437477) (lf 1062975421309026468) (lf 1835203) (lf 55528357437477)) (node (lf 12953460881) (lf 991319) (lf 12953460881) (lf 12953460881)) (node (lf 1613893) (lf 3244381) (lf 1613893) (lf 1613893))))) (node (node (node (node (lf 1335429) (lf 1026932878448541828) (lf 3285391) (lf 1335429)) (node (lf 6641530511650192507012) (lf 136903762043033) (lf 98967589650476) (lf 6641530511650192507012)) (node (lf 99517413499043) (lf 1071984270166999206) (lf 17046683715) (lf 99517413499043)) (node (lf 12282388643) (lf 843863) (lf 12282388643) (lf 12282388643))) (node (node (lf 1237127) (lf 15906480325) (lf 1105992) (lf 1237127)) (node (lf 119307280507029) (lf 51133398294557) (lf 105565196386356) (lf 119307280507029)) (node (lf 127005338443943) (lf 15638257833) (lf 17046683727) (lf 127005338443943)) (node (lf 105015642742935) (lf 17114710206) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 1302663) (lf 1744981) (lf 13087473688) (lf 1302663)) (node (lf 10805813397) (lf 140202833862871) (lf 117659958689846) (lf 10805813397)) (node (lf 1044931881915941000) (lf 1941709) (lf 17047486590) (lf 1044931881915941000)) (node (lf 1482909) (lf 3522841) (lf 1482909) (lf 1482909))) (node (node (lf 10403111059) (lf 999917878962176150) (lf 136349911810076) (lf 10403111059)) (node (lf 123708011454617) (lf 15504007331) (lf 13893107776) (lf 123708011454617)) (node (lf 35737416622125) (lf 130857723298000) (lf 35737416622125) (lf 35737416622125)) (node (lf 140200551833759) (lf 3522881) (lf 140200551833759) (lf 140200551833759)))) (node (node (node (lf 1335443) (lf 1679555) (lf 3449251) (lf 1335443)) (node (lf 84023517546408279781031942) (lf 136904298930329) (lf 13087637548) (lf 84023517546408279781031942)) (node (lf 99517145063557) (lf 1908841) (lf 1835080) (lf 99517145063557)) (node (lf 169328347742228) (lf 2039929) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 92918464454789) (lf 1827023) (lf 1835143) (lf 92918464454789)) (node (lf 972861642219094152) (lf 14832853205) (lf 13893009460) (lf 972861642219094152)) (node (lf 6715398561535624495238) (lf 136904835899561) (lf 125358553464916) (lf 6715398561535624495238)) (node (lf 104465886920854) (lf 3416479) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 927837191354318982) (lf 119311307530389) (lf 125354526933016) (lf 927837191354318982)) (node (lf 10671579287) (lf 8265145767599913156766) (lf 136351656640566) (lf 10671579287)) (node (lf 837765199746654370) (lf 15906480301) (lf 136354877866086) (lf 837765199746654370)) (node (lf 35738356244535) (lf 3424553) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 46731190542357) (lf 1777753) (lf 100066832859176) (lf 46731190542357)) (node (lf 8265006124671490523280) (lf 1603340847951945796) (lf 125357211287616) (lf 8265006124671490523280)) (node (lf 11879702701) (lf 129757943038128) (lf 11879702701) (lf 11879702701)) (node (lf 1441187619047604256) (lf 3375445) (lf 1441187619047604256) (lf 1441187619047604256)))) (node (node (node (lf 10000343173) (lf 1794243) (lf 10201653272) (lf 10000343173)) (node (lf 118209782145171) (lf 1794139) (lf 117659287601196) (lf 118209782145171)) (node (lf 125906229502117) (lf 66527500738633) (lf 17046683720) (lf 125906229502117)) (node (lf 169328347742228) (lf 16712007896) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 24740957921293) (lf 15101206673) (lf 16644104312) (lf 24740957921293)) (node (lf 32437673631771) (lf 123709890863261) (lf 125356405981236) (lf 32437673631771)) (node (lf 10920940888539839889416) (lf 15906726115) (lf 15034138710) (lf 10920940888539839889416)) (node (lf 12819325083) (lf 3211535) (lf 12819325083) (lf 12819325083))) (node (node (lf 11879456905) (lf 972894631594852500) (lf 94568469331996) (lf 11879456905)) (node (lf 14966841503) (lf 1013431976714764496) (lf 117660227125306) (lf 14966841503)) (node (lf 11879686315) (lf 17114718383) (lf 11879686315) (lf 11879686315)) (node (lf 140200686117051) (lf 3391797) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 117108525670547) (lf 48933972287513) (lf 13892911144) (lf 117108525670547)) (node (lf 15235080355) (lf 1062977070778040516) (lf 1597512) (lf 15235080355)) (node (lf 11879686289) (lf 15168323762) (lf 11879686289) (lf 11879686289)) (node (lf 1630403) (lf 3490133) (lf 1630403) (lf 1630403)))) (node (node (node (lf 13221666949) (lf 6241755205) (lf 12080701492) (lf 13221666949)) (node (lf 1253401) (lf 14967087323) (lf 136350985551916) (lf 1253401)) (node (lf 1368103) (lf 15638257893) (lf 15302516836) (lf 1368103)) (node (lf 99517749035156) (lf 2089087) (lf 99517749035156) (lf 99517749035156))) (node (node (lf 9961593105864873607174) (lf 14295916691) (lf 98966247473176) (lf 9961593105864873607174)) (node (lf 1286173) (lf 14832738461) (lf 13087719478) (lf 1286173)) (node (lf 1044931881915957412) (lf 15906726117) (lf 139652339056726) (lf 1044931881915957412)) (node (lf 12953493661) (lf 3375385) (lf 12953493661) (lf 12953493661))) (node (node (lf 14027202705) (lf 122610110882003) (lf 116558702215196) (lf 14027202705)) (node (lf 123708011454623) (lf 15504023779) (lf 136351925076026) (lf 123708011454623)) (node (lf 12819226791) (lf 9372022478413690945710) (lf 12819226791) (lf 12819226791)) (node (lf 140200551866551) (lf 3359035) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 117110136316053) (lf 136903762043093) (lf 125355600674856) (lf 117110136316053)) (node (lf 55528894308389) (lf 1892455) (lf 15302418532) (lf 55528894308389)) (node (lf 12282405043) (lf 991287) (lf 12282405043) (lf 12282405043)) (node (lf 55531042054213) (lf 3514795) (lf 55531042054213) (lf 55531042054213))))))
set_option maxRecDepth 524288 in
private def p1855046 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x87e124821f049502ee05d82a7053a0a64124462d88ee0024009801107d518ae1ec85690c53142428a4627870614f2214c009085113f627384fc8c0f03ec303462587b60ecc2eb4623869a0e7230dc61b04d10c5618a82f089ff12bc27f462180ca027230fc0d908c51876261801300120044211461b81320b44132461982be04c2209c41305e118461c384508a130c6c0ff82f281eb03d41bb4505871614f2254c009095105ae0b5803702a91406008840a89ff004c0088009083513f600980110012107227dc38908a105260a481b089f30a0c2c244e384d6099c01582410486004c0fc448f89c6123a27bc325072510a6009842889c71134141838b089512fe0e084b48953004c008842485f70c8416f82fb05f2089c01a448f87121614228447381fa04e222ec541063211f2223c35905ca0cea218c45504f6145a217c44d04f6143a216c2e106ed08a6114822704b110ae1bc85d902560fea214c0110831109e0fa8258802b10bc00a4417882e111a212c437097d108e21084a8883b108c247441b883e11ca20cc42b09f11056216845c882310cc20a440d88321042205c43108190fee21d840a87d7106c1fd43e9883a0faa116c42707d10876214821c83ef00ac0fb4209845a0822105c22d04150876212821c8027004c10e400980120872008c0110439005627e8014888f111c00a44bf8a0a0052254c4bf0029123e271801488e712a400a445d89f6005220ac5010029104622e8014881b13fc00a440b8a1200521fdc47300290fae247801487d313dc00a4217842e00520fbc1f7002907e60fc8014841f083c00a41f583ea00520fdc1fb00290e36206838c87a710441f543b987d20f4a14ec41505390e36205838c853b0fec14e403f877200fa2eac0090ba917be0f386108ac707ec2b14311847a17ba102c31105e1023e011808e819b08bc066403583ea0812012c025006908e61158238813b009c04e409b804e026a098c029026104be014812e85a308bc168424583f20912103c1f5040d0eb60fd83ac85d707ec17542cf845e0b3a104c1f704110d7e118835e841707dc10540a9804a02a2033c02700cd07ce0ec81f287770eec01f4617805e04f22d0c1b307aa0f7e20a83de80b7016c2d04615812e06aa0bbc2c5075105be0bb816f009d184e04c81aa8c230b241d4460f853e0ea2306c35706d5182e04a826a880f0d4c1d34221844208a41b543bb880e0eea304c37907d9181e07f849a8c0b0df41bf84c68b7306ac0d480930b7117661bc85d88c07040407d847e8c0307940f3804e8bff0b7c2fec355060917ee17383768bf30d1c1ce45f784d209ac12082d08beb15441c484d08be714fc1c584d08153015400b80a9006915de0c98577049117c615e825904b608ec14a43d780da0f5a090c31502420f3417843d7814a0f5c0c945ef855e0a8a2cfc1ad0356057c2cf42ef84e207fc125840305dd17b60ff85168bd7047c0d6459d83fe0bba1e8c59d07a117a614183948bcf03fc2a6440f824616221e3c28907290f0e20783c2876b0ed41e343b7876e00fa0c7c18f07ae02921d8c3b107a100e601c8138879f103c1e745e5863e0be201cc039079d15e617984030495100604b81ac87db0dfc268420d87da08321f8c57907e10f3620083cc8bc708cc16e45e183fe092a2efc2870729177613b802d0149176e14783948bb30dec2a845d780e2092a1ffc12303510f161ff83c48ac70b842b145d58ba2044c0a182f905f6089c00d82048aeb03742ba45d3812a06b2090c315024204d20cbc2af0ba505e6038819681c7038c0bc81f2819b033402d804e8ba708f412c45d18226080c17d45638ac60e722e6c3530b99173e161824104c917361a083668b97118c1be846106f611941bc84690b930b1c0bec355074903be0be8173009d034606880bc81db03b402180ee8b8f01c40c945c585e615ae2b581908b8712ec07f854a87e7103c1f943eb87d608322e0c111033d0ebe1f183af07e2092a0f0c1e103c6013a2dfc2c707510e6619883988b7b0df429b45bb83b6077402745b9824a013a2dbc2df05ed104e19e839c8793104c1e445b5867a16ce152839c8b630b5c16e80cd01d516be1138225073916b61a2839c8b570d541d345a986920e722d3c1cf09b1169609181870359168e0ec83a6881306542b582f28807100c20483f48b4305642cfc0cb009d05c60b8804e8b3b0ec41ec43cb876a0f2a200c4130801166e1a282f889f313e400a45998856146c0274597858e0e922cac32b0731164e19083908b230cac1c9458f85d20dda2c6c27f0729162e01f820d076e10441f54589835206b4069809c8b0f144c2c2c3250721160e15982548b030c841c9457f847609a2067c17f0355019e067806701350f761da83dc8afb08ec132457b86c60b6a1ebc3d70af3104c1e0457787660f6a03ac075047e09522bac0e5009d0fde07d819087670ecc1fb428d851a0e522b9c23705b515c61c3850c8adf0014007811a875b03d417540b986620e4a01cc40f07c9000606180c1007202e405b8001007e0eb420883b68adb0644178856b87b215a6204840287cf0ed41f3456783b2077c0e5456588260fc22b1c2ab056a08722b0c043008a07a22afc3450abb0acc1ce455b846e05ec1b6455988260f5a2abc0e101b6013a2aac3270252051210cc2190029) (ReplayFast.packedGroup 6 0x27c0948113004a152c18a8120804b0c8c01243d786f204141c1853d0a660f5c13e82b30cc216b41cc43d786f204142a2401f84a6007c12a43d1855e0aec254439984a609542d785e2820b0e641c18381020a14ec1418542820b0e641098383020a0a0c17c847a820b0be41e8402585be04142ea802487a3084c23e439984260e042c2839909010eee13b850e876309dc1dd4195865211d209bc19507b60f641e283b1026e028a181c50d0a560fd429c42f38a920fd4289422b81b20f5a109c22b07060e0418183d10a76150c31a821306561522109c38107060f4410985430a7618d4187828301fe06541ec856905e607f422d853107ea161a109c06b00e2084a1e8c38307a216141ee8537051214ac28683f509be14e21eec28304fe14b428783f509be15021e8c1fd0b0a09bc1ee828304fe0f4429643dd84de0e0c29b82890a560f462eb831587f20f742e3430384560e0c1c2838106f215142a7853d099e0c541e885330cc2160c12984770312025c089857f06060dda23bc01f084a061c2fd43d186f2171c1ed83b307a207f413085d687a30de41e8854b080b0fd428a43d186f20e0426f854e862b0de41c1853d0702153c2a2826f04fa14cc28a83f50a960a762e383db0766175c0fe84de84570de4152822b04de0a742a282b3047e14ca14ec26f054a0e0c14e853704fe08fc296429d84de0a9414482830a5608fe0388576845708ac15282b307020de411f853300e215dc130c2770a2908fe2c385850a6201c413b857684630f4409c422b87020de42a185850a89085612a801f0c71084e29d84d50a61083629c834d092d07ae29982bd08cd04860ff85d6809b08fc0fc404b8a4a083429482310456012c1b3832507021482025c5250426085414e847702660cf4109804d00960d242498393064a0834090831502fe0e540dc81c103d6033c0d48131001e03dc0788377033e09841278244862b14842578315080a0f741fb4121864a148424984c3024207040b484e68987189425741218986048424944778cd211da102c1010ad60812334c0b90a4b149410683790a51189607f856b0629108e1418142877b0e0c25943bb80e20922111c36d04460da2182c1810845023e1dd83bd011d04be185830505ce168c312812e8c8f0b1c14282d88b370f3c2cd4473863611ca2f2c28f0731167e157839c8b3b00342ce45838476160a014c02900560c2a2cec00f0c8d146e293851a881f195c2cf4105864604121c8c00d081d05d60158390821b05d40864313862616722dbc2df0bc910ae215860889bf0d142db429986920a62254c5250951082e015820a82f305e426f46638a52002433143d187a20642333c07b0ccb043c0cf46638a52004c00883fa8cc314cc11d853c8c2f0c4c17845f183121092041c0830849043608686168b13020c2f841f1864607c2104c6570b11050e0158208804b015c0128142881f003c2074207840e096226dc05709b5197e121809704d9136e26d81428cbb09141bb465b874e0e9406b82ce8cb308fc32c8375033d1966081810f03f1195e01380290359051609281e5035104fe09f80190289103e0c3840e87ff061c1ff4655825206b2329c103021e0fea328c25504a601e40fa422f83b60d5c1d3420d846208bc1d2414d8372070426f81d509e500fe106814d007d160e13e85828257061c09581ac802f02b400b80b08c9f061c0fb44018a820fd618d83f480af04fc02b814282270624200410585be044c08281f7061119362d682a50aed18f611d827d056618f2325c52506860d2c25446498a4a0d1c1a084a881370874008801303f207dc20a82c704da0994142809a8317004c0088009043a062c0fd463f812a0a042bf462586ba076c1d345ff812602c2204c25504a601ac0fe84088bfb04a40d445b7863e16da1a8c35105ca0c1a2fbc31f0bfd13761aa83a501ae0e9a26dc19f002e009226ac23b04fe09520afc32506aa16ac2fe830b05ce057c097448b847609fc321857f0916035412a82d1853e0b420c7c06d01b2063a1b2c3650b450cbe197839287eb07fc1fa44d3802e00740a144a586520c2a0bcc17909b1122e134826501aa019404d447184d609a42fb837501ae184a22dc23b04a5006e03e8257003602ba221c2af04a90c5607f831485f30ca41c9417987260f1c26a830f0c4a13741908329072a134c26d847104de0a3c0ff844307ea12940bc81c508b6122c07e82f88c4b17a41c384d687eb01c431f43f187e202820bcc1c703921294245810102f10be617c806f04950be61fa8569061e0bcc0ff84d285ef0be417b80210c9105e631281788c9316bc01a46478302103a322c1110659166e1f281ee83e30b7c1844039807207c2196c32d0b35190e13f857c82c3057c0b083a682e305ec0b8439187220c9410546418ab2171a31fc0ff081118f612982550bc7007c10342b18562178a31dc17f035918e60c3818903e9048607e8120880f077c203435b86b60e9a31bc309060a0584097463585060e42319c24b07e2028a2eec06f01b21772318c17f033d18be13982488bd70de428b458b86a60e9228fc2e702560c1a28dc4390a0e162a211c18308451406120837688bf072422f44298a3610a2153c40505e10a761a2829c826f04dc04585ea853b147c1a380130012140214cc345093507ee0fc81fb06ed)) (q (ReplayFast.packedGroup 6 0xbfc0368025013e06342918503086a10dc03b825d010e16fc1c68533039a077c257851507fa01c42e3817900a209dc1ea83db0aee0f7c1d981b10366087c14d803f016e0aa203bc06d026e01a409480770a66171c1ed83b300da14540a1812103e2152a03bc06d023a01a4094818d0b56050c1aa82610aba0c341d2837105ce0b14254834f0452159c03b808284c30d64172830c826f00940368553026e14d403882790b8e15dc1ed82a50766145c090809a826f0094036855306fa14fc08e8069056609f411d81370731088e2ec8552828318242a9413f827e0dec1be853a827f14f41c3854e80d70dcc0948309027e01aa09bc32305be17440ec8376823b04dc1bd854306fe1324034832f04060c9c1aa8029031a04a428f8351060e0b7c10683a502f60b2c1b68369044601641a48009023a0502101c32706aa1814094814306150806035837683bb0aec13d41d9825201ac0f841d7859a099a0c7c24306ed01ae0c4864e80d301b4012806b00d2120c242837d06fe11ec23781d90b7e0982051c27d0402116a034c26100d601a4051818f06fe027c0c681d7010e16fc0ec84cb098a0fd426041d786fa0dec101853a831f01a4036809f031a152c0c7853d010e0fda0c7c06d070e0e2c2a7818f099d028e035826100d201b401285530a9a0df407f83190a7e028c0c9c2b3047609f4204406983260c0c1bf837b038603ec20282c70b7e0e940ec81dd03ae133416f83590c3a0aac1208501054601a405e440586fa0dec302853b03b2168c0bb8359069503ee15a80fa86970024008801308290c0e0c9837d004a10ec30485d90a7e0b7c10a853505e701c413c864c842b0acc11d827d06ee085422d419380da00940c9855284f7004400480130029080e0c786048403080c100821d0022004c0fa4261865e04dc1bf837b00d6150c264818f83b216aa0bec0110026002420840fb86960e72063c2bb055e0d4c254406b84c2031c0c7806b06fa11ec163837b02fa1202063c261018e063c035827b04f20df404f818d0a16021c28640c784c2063c03580c706fa13ac163837b02fa13c2063c18f04c2031c123837d06f601ac07d82c70b760e941aa82f281f7100418140c784c20df41bd818f00d6027c0c6840506f6027c0c680c706fa1434181831d005a15741a480fb092d101620080c7858e0e9404383550a61021e163823b04fa0acc2c18267003e0b6403280c7010d10060a185f70a7509860368483031e0634130854b0b860bc41fbc4050a650f1615a82ab09510bc62ae8191067a0f642b482f1069b0c6c28a4261831e01ac03684830327064c299826100da064c2dd853283271574325834d02ee0b14188849f039a02d40db83f70b4205e20c7c18f026e14b423e83c50326143a1e2c27906f60a742a1422b830e17c20c7c47d031e04dc0e4c37b0a85063e04f8137085e08ac2a084ed0a1e117407f802d031e118c0e480fb093108ae04f8137085e0dfc1be806d05be13b428784c90a6e00b411d8377030e062400a820304561624231413780da1512035c09f00da00942a98485086201ac29a85bb014501ae012832f0a2e00b40368553063a027c218802500da154c1be853f04fa08ec2ec860908760acc2c1845b003e01ac31c8377026e0b7c2f3432f804a151a13ac027005609a2106c4af07520e9c166819586ae013a0c9c4010a59028e209851680db00941ca806d09ee065413a8193014617a427685430712132424e832f0419028e1ca802509ee0654036858709ce09d42eb807103b2064c13785c707b60f141d981210aae0cbc2ba802d0146022c22f449d83b20ea4131845f835606bc0c3840382c204c2189c31308060482209c4850a9a0fd429a420d8a5a0c5420941938a1e0a0c2b8406d872a064c27b8275041a0cbc03683db0766104c14185d70242155a106c39509ee09d40c9820d00da0f6c1d984130506175c24e8574882714b40908540841b0e5427b8275032609bc1c9830f08260a0c1068575005a03ea209c52d08fa01c42bb802d054a03ec22f427584fe0f1c2b541958a8e154414185e28327064c2b885e90a1d064e1c9830f072a16040ca850f078e0a0c209830280db171c0c981910a5e01b408082748bf715442f1c3870a7d08c62a18389099103ee07d81690461175e29883870a5516ee038864c8b670d54183412184ee048224ec57107ea155a22fc623093109d622f8494841b0bb424e8275070e14ac0388277041a16ca13ac53104ea01c41a685b38b6615da209c50b0a2201c42e3827301fe0f642bb8569054a104a2dcc355061514960a185f689cf139c292458789d611961c384f088c311841c384648ae315c428942758a2609d429d457589020e1c23d456b8a86158e1c385368aaf14e41c385488a5308f431644e78712139a292c4cd0a430e2c29d449d892e0e1c24e44e7870e131a17ec6030c0e11aa128c37104a20bf2271c3290c69026e2d6854c8097012c04d418b8096062a238c04b08e105c602581708013012c004401180960042261c04b09c5004e025801280b7012c02d44af809618020f0c04b03c1124e02585ba88ef012c2dc416f809605ba207c04b081d03be02580ee87bb012c2b143d7809615d2027c04b009d084e0258556820b177428b402587ae04141bc821309060e042a783830a7a0e14267851504ee) (ReplayFast.packedGroup 6 0x9dc18a85e0844b09dc06c806f07e21782111c33705d5087e13885e0842b0ad42fc420386560d141ee82f6807f0ffc01f41158c9212a415a839c821704441a283dd0659041e03484828207041c0858103021e0fa2083c46b022a041c1f5408f8bba143a011c023011d0806193835e827300b418e8138806b00d42d641fd830601cc0cf41f7847a110a0eec34104f507660e3846283af1354105864304d2035416841bb855e07720c9c1c7096904b619082df0c6e0c2400380f105f5024e0b8817b0126103c2ff411d8376121a035c17f012a02b4095806a821b071424c40af837212d2056c09500ab02bc0568055081d0406081810f002903fe03d819e81f707e421340cd8c3218ea05bc34709fd00d626f8225006902c60fb826c806b137c1a28035004216da035c07300f61092034c103021e1092018c079010a07ea012c6270aa5007600d83bd0979006e012801d071e0dec1bf801b027e176422884cd012a07c42a1401b803a00c400d80690b921812034c03100361724035801b006200741be8025089604a41aa832700d2156c1b9813680d7006c0358031003a0df42e4847a803700741bf84c901f600c40588095016e03fc0948113035a0dcc1ba8187019a006c08e8129006214b428780150a82000c0ff84af0b8a04340808498823b0c3c2d9401b812a0a0431f801b03ed03361b98129019a076207fc06b08f902de2d5803080fb0024009812c80d700c407f85c901fe01ac05b8025089a1504140852d00fa143a07fc06b003a00c41be837b004a112c058828b0a56143403e84010a7101f600e831d023901ae03e806b006200741bf80ff058e0e941ac835d0326009c04a83d70c8e0aac15a861c83270b1c133826b048200ac1eb8647056a002426140ff803a0df40eb852b032614e418c80ff0b8a07fc28641d780fa00741be855d067a064c29c831901fe15b20c9c525006101f603e80b7003a04cc22e854101fe17140ff850e80fb02c405b806b003a0dfc2648031003a04cc04a845d0a8214b407f823b0c7e1714133840903fa0b2c15d825704f601f41728200816f00c41aa805f868a017a058c5bd003901ae012801d06fa112c01885c901f500c600e837906fa14fc01284550c1200c405884848063025421d8129064e00c403540b1803a0de4058854d01fe0c640eb837d0a7e064c29a80b70bd5075e00e81af86f2151a058c01d06f20df429f86090a8e0b7c21d821509be02c42d78007006902c616f843b068a137c2db802107f618e40c7406b822606b40c383fa803b02c400e84cf071614f41c4854f004a114c0358545058e10dc1d2835906ba0f5c1e2864682b70b2c1d2405f863e137c1b383690b5e017c11c40b1803a009405884e70bbe13ec22040b185f202c2096c011082d02c600e806b0162177c096404b8012012a096c4e70286057a092c3cd0a1102c6012848f088100760358025025a114c0ad81af012a0074058802508a606c40d740b1824a009422981af012a10dc0eb8033016203942a241d7812a04dc027837503ad007600e81b1850a15120d7c545004a114c09f84370bde06c401981710aa9007621b81ad035e007411541b1825204dc027837306ba01a20adc12d00d6056c0d8802508a602542a281f1858e0a14105826a836304b40ad806b004a114c04a84370a8a0b1c14285bf074a099c0f2835904820f5c25482b50c8d06361b3805f06d1056e096806b031a120c0ad85c30a96151417885330c5606420adc525027d04de32b84af08ed04b609685e9025a009427b85db024104b627b856b004a177c22641218c22112a08ec0ff016f07fc2e240878cae12bc0d481ab025a024c027406b80d6021c2a98385099d021e08e80b709f2021a08ec5f507020e1426640b78a8e0e1426440878be60e141c184c680d7009404380b70aa610dc22983810706153c29e8129012a06b41158327006300c409481af035a01ac269805b0155033619185d4803b00c400b80af00b6007409e40b7819a1794066802500da138c05b40cd819a03ec143809508e20e5c194820a81f7009422640cd85f201da043c087090603ec2a9818d019a152c2e1819107b215a408e86290a6504762a983830a7a0d340c940cd804a114c1c1853d050a0e042a7843705be08541a284df063e16dc0108035056a08cc1b782dd05ae0d9c0ad80cc81f7021c2a240b788aa0e0c225408787260e540438287064a01da043c393004a0c9403640778bf60e041c1853a80db11541c08450807f08ac30a8424804b00fc03b837b010e152401285310b8e0f6c1d981210a25009601f811d004a01b4111813f058e09f4105857c810f00fc03b837b023a00940368223027e027c0c6808705e614c203bc06d00ee152c01f811d004a088c09f809f031a021c29985c707b60ecc0908514810705dc254407780da00fc08e8025044604fc04f818d010e03ec29985c707b60ecc03b8343073a0a941d8851480ef12a415585ac807f00fc03b808306fe13142e383db076602dc2658121098102de01f807701060dfc26282790539020e012806d007e0504267806d071614f41aa8597023901de012806d007e05040c6809f023a01dc043860480ef0094036803f0282063404f811d099e0e2c043853c80d3050c1864051864e16e201fc11d026e00fc2e4820300d100fe08e81370342))) (q (q (ReplayFast.packedGroup 6 0x2243184029804607b4014804b09cd00be0bf8145086e183c0d583a9074e03541a9804f005e0b3a011c09b00ae019c011808307c60f942ac83c30142022c04b81c90b8e12d40bf86550101020e04d805700ce036405f801d048e07bc0b281c90b560d541d28083073a0d1c0ee815b0b79025e0338057011f0dfc264408387460a7c11082c080cf015c2a24061873a16b41a0864904820b2c15183a9036e0344007818905d6140202bc08304f2015c04d806f017e091c0f68215011e025c2d5835503ca077c1d282c500c20d0417280bb073a0b540a1836b061a055c0d18067029d025e04d80bf00ae023c09f406180c205fc0c284ff0aee072c15285a8811f085416385bf0b16023c0308011002600241ba81a50161023e2df81df03ce02d2041c057013602fc04b809b017e015c041853d00de036400e8649022a02641ce8353046e0a941b5816503de023c1f140978106091c04f82ab058a025c1ce4083842a020c16385bf0b16079c08a80b5855602d2041c40703be020a05ac2410b920b1c151820b0cbe02f202bc057016a181205dc341088d02d60f6804a80ef02d41ce404b8b7e0b1c1d281630b16172410a804b03d2034c105826d06ea0904030404b842a0b1c2c585bf04ba078c02582ab048206dc1514057813e01dc16385c90b160454155820b00ad02be0f382ce8137006c04d4097812e0e92054c2b9073a06f40548341015e062c06d82c5017605da05ac5bf058e02d406580bb874a058c0f4407780ee14f2057c2b9073a06f4054834103160b1405740b5858e02be2bd83a48137026c05784b480af09041658056815f026c22c82b9073a107c054834109fe0b141d2835706c6084c16d409b81360762052c0cb03d1026e0e3809b08ce071c2f484f708c1026e0e385ca813310dc029c4af013100a60ba815f06620d5401485ab094a156c09381e109ba07a2012c33f05c20ddc19d8245001e053a011c2790a890076012802300a6097400e4053814a014c00f8025039a0e6c0dc84e1039e1344067808b0a2e089404d40a580a601bc00f802304e600941ce82a5014a15dc25e40a580a601bc00f802304e600940e681b909c2073c26880cf011602841e0808f8aca18ba029c025003e11a4011825d038e0072011c025003e008c01bc01b0979008e012801f0a8e009400f853f0bd2154c012801f038e11a403781cd011e05fc13c8023038a12842ec85fd090a0d142a6831901fa17b42bc402384f2009400f81c708d201bc0dc84e101b2074c0e8808f0342149c1ce81c5054a0ad415584a10cc60cd401b80a500460fe41244037877e0f041e48565018602ec01d80370a35008e03780d9076a0f2c05080c10186014c011408f803e009429f85470bd2009400f8140804b006c0124081811e11f2012c081004902a61a382bf0739028e2d384c8812f0d8c14982d680c308740304081839a0974123809f0b5600fc09f406781ee003c32e4025839a00941d383530a6e05dc10a834a807f0e9c1d48067072a0e4c16983610739009601f81cd0b7e12d40e681cf004a16fc2d581c880c3004411540258b7e01840128544805f05fc0d58097005d01862df84c8807f073401f80af09b100fe2df84b30372135a01ec213056e15ca017c613026612a401f810702e208d401e802f033e018404080ec81330ea41d382c90329019e1488394804b033c1d482630729007e1bc8001803e032400f8545003e1454012814d038a071c24f846701b2026400f8025038e119c06c81c5093e05340338515013e0e7c0f6854b006a120c00082b3047609f42c1863d04a60ac40ce82110466089c05485b1008a05ec0a3820106d5000600f80250a2a05340dc8179038a127c0e3846701b2152c0338523086a140c299827703fe01bc05a816702da028c152824d07de0fe41ef83cb0292000205ac06f03fe09dc06c83af03dd028e2a5853303fe06e40bc814d073a192412082c3054602d40d983e107e6092a01ac02d006902661a2810b090605a40f783e5078617742ae853280ef0e2c26740678c4e007e05c801f070213dc2a1401f8bd2164400f40398a6e0e2c264401f803e00941cf801d0072019c1e3850e80cf019c23e802d038e187c2a080350219019e1e38039813e00e4148839f0b0a01da01cc39f036100d60b4859b08e5007e01281d502f200e404f839f00ce06e401a827f003e17a42c9820b0915007e11d827f030a0ddc16f820b003e0acc051403580360e0401a84b880cf07540338178807302e40dc8039003612aa01cc3a10372006c01c809883af11f414482b30aba0e641a383410a51019e0dc839f003900e623684b7063600b401c81bd01b2116202bc26d00ce0a8a013c1330caa04a41938097004e041c02b403981fa00e2032c08500f2005200fc23b04ea061410581d70afe190c30d8065053e116c00f837705c607d2051c23b0b9e10b4051403982d200e211cc01f0ca106c627b85e900ed008601081f48193006c25d407b86c60e72012c01b004901b600d843e80d701ec08c819e804b0e7c1c0838500da12ec22980250a9e133c0d8806a80db0e7c27b806d0bbe01da031c2ad0951008e0648063004508ae004801303f506ee15981ba84530bb414c4175884605d209ec17f06090476019813c813306e408e4027804e026402740a181b201bc050407180e2) (ReplayFast.packedGroup 6 0x132400d84b5007211340d7817f002a0bb40a8807f033e15bc02d80650cb600f42cf4065807a0d4c0dd839c80b70a04056403d868e077411e819701ea008201cc1af0072005423e81690c3e00f40f781cd06f6030201ec01508fa03f41f283cf0272143a01ac0a10749008e01a850e802b023c00d84b5002a008c0cc810101220dec0694015803612d401180bd09da07f401e819f0cce005400f8547011e04dc2d280830066029c02d403d803612d40bf808e8073006c0c94023804606ba013c2e30c89008e00d84b50046071c0dc80bd09da1134003852d004e16740474027803612d40c0800f04760ddc17481bb073a0d1c0ee8027059602d2011c08f003612d405e84ed089a001c296806502fe00f40cf80150072008c0d74039803612d40bf80bd09da1134003852d033a04440808077035e0ddc04d80d504360d4c04980390cb502f600d84be816b03441d44097816a061c1bb4093874e0e941b4818d01ae01240ac804f03d1017e050805e809717a425a40038006012a026c003009900860018020805f000c017408d800608e203bc0030cb1016e00180928063000c0184053800605c2028c00300b5013e00184ae8093000c0f040478006124a021c00302dd010600180ee805b000c027402b80360dfc20d8003027a07ea006c00d0006001c20c821903750036001820f042e086400681c1083a001c20c80fb033608aa006c01b0835002e1ab81db0755000e0058003001a005402880430092011c020800d0006002c029826f05060a2414784150b3208b420b808d000e107403b83eb005600b420581ff07ea18cc20d806f037e1032029c05100a602f2028c051086d009617f80968047008c012407180e20092017c2ff005d02ee05d802481ab0bfc11140d38caa0092067c12b0049021e0438024819b0bfc09f405f80be0092064c2ff0241031e27b80248187149401240c18b56009205fc2f9004902f62c28024816b0b9c01240b182520092057c2ff066502a617f813081430d54012409d8602009204dc2ff0759026616f802481170bfc1054089864a0092040c581004900ae0288437008606840158133071204b4219407780a202e421b40538712010a028c37f0087010c00d841e80871084001813d0cad0096012801b097100960dc8051038213c402180010aa200942668543056601dc2904051838213c4021854f0a62001c0454043804a0dfc2664025838213c40408531000e114404d8543011205fc2198099042a014c11b804500860394028817d080e0d041a985cd06d607140b880250665026604a81f08103020404d81c70a8605fc159839d03720d1c1a0817d058a05dc11e80988137154400f84f081330ddc0f3831105d6003c05e409782fe003c04880cd0355022e22885db0a8502262a18089078e14c2044c3950a860a3c2288007038213c2041c1870246047409b40818abe150a038c32506aa04ba036c01b094d01a627685e909d613dc2324067838201b2031c17f0b8101860008535000e1152026c19902320424026842c80af06d40ae814e80a30b1415585728097046408481f8807b05fc332402981e203cc0d44023825200f40898142803b001c00e8023005211e41a4839d0aba167c15d862d06a6162c1d380d70b1a0b3a014c0b90045009e1658310804700740038533069215742a2401d803a008c0138028807f05fc007820901e203dc318824f06ed00be0bf80310c62046c00284030411009e05c801c8047001c00e80b908f10076011801d0906009c0038533005e15142ae856702ee1922017c0070a6607b404f817f086e1674018819f021e044432c803f052a05fc21b859d006219640cf8111021e00fc12a81f707a200bc057858a807f0acc10a8206807b04a40284027803a008c24180070a66009c2b385ab074e031c0304027886e08340bd8045047605fc1bb802700c20f441cd835305d20da4018819f00d200e609d81128047008c241800708f200a6014828908f900a62ca81d6804702e426781ed0a8a012c282401d800e00740e380b908f211b415e839d067a16b423f82fd03220f642b484750c2e13dc240401d803a151400385330aba10dc0298649068201141628022803b00740e38029057a16b415e803d03da02a401c403d84fe08ec1cc4029838e001c0f680a90a5900762a28007017e07ac26781ed037a01dc2824007800e007c01b801f000e00740148485038e11a40e280d9094205a40f783e507860412014c01f000e00a413c809f0a8e042c0e3854d08d201bc01e817f0a2e0c5c0ff85790bb203e4094832709b500f6003801f07da00a6003801f0aa6007c0038547000e06c2011c437042600f40318572800f008c27b80290046026c05c8007096a143c01f847c800f00a401183bb00ae02e404d80bf013e036400e8247000e022c05083c307ca07bc23e81690219015e02b84f70045015e1188029804600a413982770bd21432014c02309ee015c0148023013601bc05c806700e2144c23a8511095618942da857680e301bc03885dd078215642b285c7043e12da038c46d00e211fa033c023048e080a02bc0290046026c05c85e90966143423d803f8bba19041e04029804613dc01180290bd20e4c04d80bf048e027c05c832b000e00fc0f381c50c4202742b78630800f05fc06781ad03ca04c4007800701e2)) (q (ReplayFast.packedGroup 6 0xa00cc02300ee13f2007c353074a0d041a9801d014600ec2e6836b00a6003c05d833b05c202ba007c33901460d4c1a0803b06d6010408a8019007a03e410d83a7004a015c0f4800f030e017201dc341014e0e7201bc02300ee0d2a00bc04b0975000600084f2800b001401b80170c1100160028454806f00742a94027811602c2002c005006e11a406c810a800b00fc01b8469003612f4027801d0aa600142428507087206e408c8027007a13840e0854d067a0d1c1a084f501fa198c14b82a702d20f9c1dc81ef02d605540a981d303a2041401d814b01dd00fe00d80590979007600e80690382006c025401d803a010a014c59f0052003200ec01d003600fa00ec01d00b601a400f8007024203d202dc01b038200fa006c01300190136026852e801b0044004800d082d013602684ee80870e3c090839500b6018200cc0430031015e0a8805680cf0d2400c405d848a163a02cc1c50031007e02c8455003e019c222405980ba01641c9845280bb01741ce834706820d8403e809b0749017602e80f900b2114c064808880c70dec01a405d804601dc03e405986f211541bd837d089601560498034809f043429a404d800e113a025c0c700960e1c259403f872a00fc25380b9045e11b406b804d009e128a01fc01d087e001c01f84b080a30d0405b404d826601cc1c480708073036c03540338386071c036402586a60cec0da83a680330064244837f0049006600d848703820062005c00b01ae000a014c2bb0739006600d801900521252018c17f06ee00bc01e80330062035417a8258806705fc00780f7041100a6012837b06fa125c11d80d1005100660128487006603ec246801f094200e40ce80188073123400f84a101f605fc07f81fd07d200e424b8095019e022c076403986fa0092019c0fb02fe1234099801f0942051409b8667006600e40fe808307d100e6081819d012202940554029805e025c046801b090d009624f804d0102127c028803f092a00e4026802508d600a4248849b07ea0704243404d893e00e4014805104de00fc24a804d073a0704152823f090d013619e849f00a2013424b803f092a124401c802907260c3c114849b05de0c4c0378487037e115a028c395093d013e0f98365072500e624f8029013e03ec0908494805310f400e849e804b02fc24f4021813602b200cc02102fe00642e9837d092d0066012856f01e2046c00c802902c202a2014c17f010e03040508035034e0154055802900a2017404e836c805305fc083810104be0912012c029004a026403180c2805300e408b810907d100860bf807f033e0084014804f01c2017c01780b300b20392010c17f00fe067c02f80750041005e00e80170aa501560bf80548043008403c40ed817a03b2041c187010605ec09b40dd809e0ea2058c0d10476043a052c0e101ba00b2042c151039501261d283a9009e01240b180a480f300bc12d407580be01d2031c183031d00de0e38036804f00bc2d640058162115408f811d000e14d4002854d00c6021403c80270019048601f8394800b04740588455000e14d4176802f073a0d1c1a08663047a0014329839901a20482002c00500f2081a090c11f016218c4042807907220fea08fc0b9028102c605c855306f60df430480b10a7e05fc2e94075805e01d208ec1c109e9046618e8516822303d400d84b080d701ac01640f5822203d429981c109d2007c29a803501260df429540df8046037a08ac15906b5044e03b839c822303d41bd8532821f024c13240df80ee10a2021c04306d5035e06b80df005903d6063838701ea14aa056c023000501ce0268142802f006c1be8017097a14fc070817f012a103a00bc01b06fa12f429f80bd0c1205fc2e98095015a005c039842a821b001c085c4f50036070425e410782fe0dda077c0ef07a5041607783b6815303c4054410185420dda07dc43d000e1232079c0b5008d039e074805d01cd03be07780f281f3024c2c540ef86f603ba07ac04d072903ce2918395003612b402d803f089214640e0800709c903be077852701420e9404980c70a460df428e40ef803612b400f81c109c903b6049860a80070b6c00140e985b2000a073c2d70005039616e800281c3039400140df81d2000a06dc0db0005037606e800281af037c00140d381ce000a068c27d000502f61428002816b08dc00140a785aa000a051c2c90005026e162800281270b1c001408f8466000a03bc2b5000501ae070800280cb0b4c001405f8516000a02dc28f000501361418002807f0a24001403d873a00be159800280470aac001401d8bb6000a00ac5bf0007005400185910a8900560018545002a11342ef8563018d00560018545017a13b4000801b096a071424c80b90a82151c04f80070a5a06e400a8395018e163401f802e802b000c2a280bd09da000400d84b5051a11340e3861f0a8e005423e80a300450056099801c8007006c25a8003038213b2001c01b096a04340d78003002a150401e801b096a05fc1a285ad03760134128842c8007000c01ec4c90712005402f85408007000c296403982fe01aa001c0150a82001c226801b096a05fc1bd837d013214dc1bb80950486033c00180ff0055005601e852d06fe132400d84b5007211340bf801508fa03f40b485bd063202540d6811f0a1e049409a403d86fe) (q (ReplayFast.packedGroup 4 0xc002801d06f20002003c003000a0de40e0801b002d000e00180070382002404d801b00a100260048003001603cc00640098736001e001800f003a004c001801101a600740078021000e01dc00484a8800f000c0038011003a16b400580a3008200b41b5836f01420e8c07180ae8023000c007801d0022004e04780b5008e00541ce80230049004600181c1007a003c00380d70042004403b801b09fd004600e800b01ca024c149400782e61832001c0030226001a004c009002600440154007801e001c0048011003a12a4009802a800f000c011839c8007001c1bd8003003a192404d802301d2039c0244007868e003c00e803500aa026c00c4003801e007400180930136001c1a380198c920df41a54007800601941ce4003800602d406e8006801b01ec1d54007806a00741c4837b099d000e1d48003003a018c27940038032003c00e800d000e007c05e80e10006008403b8025806e0df4254400d8032003c006805f01c2037c001400d801e00340148110801b00640228035001e007419e8345068e019c00680210072009401380f50a6612c4102804c804f06dc18840258ac20444013823d0062021200cc00f00320444017803d00be000c1a380cb01d6031401983110019006601a801d0032001c00f80bd0199006600780190092) (ReplayFast.packedGroup 0 0xe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1855046 : (runProg 5 (evenMask 217) (s1855046,get4 s1855046 0) p1855046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h28 h48 h58 h59 h92 h94 h100 h120 h122 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1855046 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1755,Z3776,(R (R u1 Z18 1) u5 5)⟩,⟨Z483,Z2253,Z3994,Z483⟩,⟨Z882,Z2624,Z4094,Z882⟩,⟨(R u121 Z1270 121),(R u59 (R u57 Z3010 57) 59),(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨(R u65 Z71 65),(R u101 Z1933 101),Z3906,(R u65 Z71 65)⟩,⟨(R Z569 u28 28),(R u101 Z2313 101),Z4016,(R Z569 u28 28)⟩,⟨Z926,Z2675,Z4123,Z926⟩,⟨Z1341,(R u59 Z3218 59),Z1341,Z1341⟩⟩,⟨⟨(R u71 Z319 71),(R u121 Z2102 121),Z3943,(R u71 Z319 71)⟩,⟨(R Z675 u30 30),Z2377,(R Z4038 u100 100),(R Z675 u30 30)⟩,⟨Z1019,(R u126 (R u120 Z2781 120) 126),(R Z4147 u48 48),Z1019⟩,⟨(R u126 (R u94 Z1539 94) 126),Z3433,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩⟩,⟨⟨Z386,Z2200,Z3972,Z386⟩,⟨Z799,(R u121 Z2519 121),Z4064,Z799⟩,⟨(R u71 Z1174 71),(R u120 Z2886 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1594,Z3593,Z1594,Z1594⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1813 u100 100),Z3830,(R u65 Z23 65)⟩,⟨Z488,Z2261,Z4000,Z488⟩,⟨Z899,(R Z2644 u123 123),Z4102,Z899⟩,⟨(R u121 Z1277 121),(R u59 (R u57 Z3014 57) 59),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 Z1939 101),Z3920,(R u71 (R u65 Z126 65) 71)⟩,⟨Z583,(R (R Z2353 u48 48) u62 62),Z4021,Z583⟩,⟨Z952,Z2682,Z4131,Z952⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z2140 u41 41) u58 58),Z3949,(R u71 Z328 71)⟩,⟨(R u7 Z716 7),Z2418,(R Z4043 u48 48),(R u7 Z716 7)⟩,⟨Z1028,(R u126 (R u120 Z2794 120) 126),Z4153,Z1028⟩,⟨(R u126 (R u94 Z1546 94) 126),Z3452,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z2220 u123 123),Z3979,(R u65 Z430 65)⟩,⟨Z804,(R u121 Z2532 121),Z4070,Z804⟩,⟨Z1193,(R (R u120 Z2907 120) u128 128),Z1193,Z1193⟩,⟨Z1600,Z3620,Z1600,Z1600⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z1892 101),Z3868,(R u65 Z32 65)⟩,⟨Z522,(R Z2271 u100 100),(R Z4005 u100 100),Z522⟩,⟨Z905,Z2649,(R Z4108 u100 100),Z905⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z181,(R u101 (R u71 Z2000 71) 101),Z3928,Z181⟩,⟨(R Z597 u92 92),Z2366,Z4025,(R Z597 u92 92)⟩,⟨Z966,(R u120 Z2691 120),Z4135,Z966⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z3335,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨Z334,Z2148,Z3955,Z334⟩,⟨(R u71 Z745 71),Z2432,Z4049,(R u71 Z745 71)⟩,⟨Z1076,(R u120 Z2833 120),Z4161,Z1076⟩,⟨Z1555,Z3512,Z1555,Z1555⟩⟩,⟨⟨Z456,Z2225,Z3983,Z456⟩,⟨(R u65 Z840 65),(R (R Z2563 u49 49) u58 58),Z4074,(R u65 Z840 65)⟩,⟨(R u120 Z1215 120),(R u121 Z2942 121),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R (R Z1632 u28 28) u30 30),Z3708,(R (R Z1632 u28 28) u30 30),(R (R Z1632 u28 28) u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1899 101),Z3898,(R u65 Z64 65)⟩,⟨Z538,(R u37 Z2278 37),(R Z4010 u48 48),Z538⟩,⟨Z910,Z2662,Z4114,Z910⟩,⟨(R u94 Z1319 94),(R (R (R Z3104 u92 92) u122 122) u128 128),(R u94 Z1319 94),(R u94 Z1319 94)⟩⟩,⟨⟨Z264,(R Z2059 u100 100),Z3937,Z264⟩,⟨Z605,(R u126 Z2371 126),Z4029,Z605⟩,⟨(R Z996 u28 28),(R u101 Z2745 101),Z4141,(R Z996 u28 28)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z3385,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z2168 u122 122),Z3962,(R u71 Z367 71)⟩,⟨Z770,(R Z2484 u128 128),(R Z4058 u48 48),Z770⟩,⟨(R u71 Z1163 71),Z2843,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1586,Z3568,Z1586,Z1586⟩⟩,⟨⟨Z476,Z2239,Z3990,Z476⟩,⟨Z864,(R Z2589 u122 122),Z4086,Z864⟩,⟨Z1225,(R u59 (R u57 Z3000 57) 59),Z1225,Z1225⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3715,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1758,Z3780,(R u65 Z19 65)⟩,⟨Z484,Z2255,Z3996,Z484⟩,⟨Z892,Z2636,Z4097,Z892⟩,⟨(R u121 Z1271 121),(R u59 (R u57 Z3011 57) 59),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u101 Z1934 101),Z3910,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z570 u28 28),(R Z2325 u125 125),Z4017,(R Z570 u28 28)⟩,⟨Z945,Z2677,Z4126,Z945⟩,⟨Z1378,Z3257,Z1378,Z1378⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z2106 121),Z3944,(R u71 Z320 71)⟩,⟨(R Z678 u30 30),Z2409,Z4040,(R Z678 u30 30)⟩,⟨(R Z1020 u92 92),(R u126 Z2784 126),(R Z4148 u48 48),(R Z1020 u92 92)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z3434,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z2203,(R Z3973 u48 48),(R u1 Z398 1)⟩,⟨Z801,(R u121 Z2523 121),Z4066,Z801⟩,⟨(R u71 Z1175 71),(R u120 Z2888 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1595,Z3615,Z1595,Z1595⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1814 u100 100),Z3853,(R u65 Z25 65)⟩,⟨Z493,Z2262,Z4001,Z493⟩,⟨Z901,(R Z2645 u123 123),(R Z4105 u100 100),Z901⟩,⟨Z1282,(R u59 (R u57 Z3015 57) 59),Z1282,Z1282⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 (R u71 Z1988 71) 101),Z3922,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z593 u92 92),(R u126 Z2358 126),(R Z4022 u100 100),(R Z593 u92 92)⟩,⟨Z958,(R u120 Z2684 120),Z4132,Z958⟩,⟨(R (R Z1390 u92 92) u123 123),(R (R Z3261 u125 125) u128 128),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z2141 u41 41) u58 58),Z3952,(R u71 Z331 71)⟩,⟨(R u71 Z739 71),Z2420,Z4044,(R u71 Z739 71)⟩,⟨Z1032,(R u126 Z2796 126),Z4155,Z1032⟩,⟨(R u94 Z1547 94),Z3458,(R u94 Z1547 94),(R u94 Z1547 94)⟩⟩,⟨⟨Z440,(R Z2221 u123 123),Z3980,Z440⟩,⟨Z805,Z2537,Z4071,Z805⟩,⟨Z1194,(R (R u120 Z2909 120) u128 128),Z1194,Z1194⟩,⟨Z1603,Z3663,Z1603,Z1603⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u101 Z1895 101),Z3875,(R u65 Z33 65)⟩,⟨Z525,(R Z2273 u100 100),Z4007,Z525⟩,⟨Z906,Z2650,(R Z4109 u100 100),Z906⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z184,(R u120 Z2051 120),Z3930,Z184⟩,⟨(R Z598 u92 92),(R u126 Z2367 126),Z4026,(R Z598 u92 92)⟩,⟨Z970,(R Z2697 u100 100),Z4137,Z970⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z3337,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z2164 u122 122),Z3957,(R u7 Z335 7)⟩,⟨(R u71 Z748 71),Z2462,(R Z4053 u100 100),(R u71 Z748 71)⟩,⟨(R Z1098 u30 30),(R u120 Z2834 120),Z4166,(R Z1098 u30 30)⟩,⟨Z1556,Z3534,Z1556,Z1556⟩⟩,⟨⟨Z469,Z2227,Z3986,Z469⟩,⟨(R u65 Z845 65),(R (R Z2565 u49 49) u58 58),Z4076,(R u65 Z845 65)⟩,⟨(R u120 Z1217 120),(R u121 Z2943 121),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z1657 u92 92) u128 128),Z3710,(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1901 101),Z3900,(R u65 Z65 65)⟩,⟨Z540,(R u37 Z2285 37),Z4011,Z540⟩,⟨Z913,Z2663,Z4115,Z913⟩,⟨(R u94 Z1320 94),(R u126 (R u94 Z3204 94) 126),(R u94 Z1320 94),(R u94 Z1320 94)⟩⟩,⟨⟨Z267,(R u121 Z2093 121),Z3938,Z267⟩,⟨Z609,(R u126 Z2372 126),Z4031,Z609⟩,⟨Z1000,(R Z2748 u125 125),Z4142,Z1000⟩,⟨(R u126 (R u94 Z1535 94) 126),Z3386,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z2169 u122 122),Z3964,(R u71 Z368 71)⟩,⟨Z788,(R Z2485 u128 128),Z4059,Z788⟩,⟨(R u71 Z1165 71),Z2847,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1588,Z3569,Z1588,Z1588⟩⟩,⟨⟨Z480,Z2243,Z3991,Z480⟩,⟨Z875,(R Z2591 u122 122),Z4088,Z875⟩,⟨(R u120 Z1227 120),(R u59 (R u57 Z3001 57) 59),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3733,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1760 u100 100),Z3783,(R u65 Z21 65)⟩,⟨Z486,Z2256,Z3998,Z486⟩,⟨Z894,(R Z2641 u123 123),Z4098,Z894⟩,⟨(R u121 Z1274 121),(R u59 (R u57 Z3012 57) 59),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u101 Z1936 101),Z3914,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z572 u28 28),Z2329,Z4018,(R Z572 u28 28)⟩,⟨Z948,(R u120 Z2678 120),Z4127,Z948⟩,⟨Z1379,(R (R (R Z3258 u123 123) u125 125) u128 128),Z1379,Z1379⟩⟩,⟨⟨(R u71 Z321 71),Z2112,Z3945,(R u71 Z321 71)⟩,⟨(R u94 Z681 94),Z2411,Z4041,(R u94 Z681 94)⟩,⟨(R Z1021 u92 92),(R u126 (R u120 Z2790 120) 126),(R Z4150 u48 48),(R Z1021 u92 92)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z3437,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z2217 u123 123),Z3975,(R u65 Z415 65)⟩,⟨Z802,(R u121 Z2525 121),Z4068,Z802⟩,⟨Z1182,(R u120 Z2892 120),Z1182,Z1182⟩,⟨Z1597,Z3616,Z1597,Z1597⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u37 (R Z1888 u5 5) 37),Z3854,(R u65 Z26 65)⟩,⟨Z503,Z2265,Z4002,Z503⟩,⟨Z902,(R Z2646 u123 123),(R Z4106 u100 100),Z902⟩,⟨Z1288,(R u59 Z3024 59),Z1288,Z1288⟩⟩,⟨⟨Z161,(R u101 (R u71 Z1997 71) 101),Z3924,Z161⟩,⟨(R Z595 u92 92),Z2359,Z4023,(R Z595 u92 92)⟩,⟨Z961,(R u120 Z2686 120),(R Z4133 u48 48),Z961⟩,⟨(R (R Z1391 u92 92) u123 123),Z3319,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z332 71),(R Z2143 u58 58),(R Z3953 u48 48),(R u71 Z332 71)⟩,⟨(R u71 Z740 71),Z2427,Z4045,(R u71 Z740 71)⟩,⟨Z1038,(R u126 Z2797 126),Z4157,Z1038⟩,⟨Z1553,Z3509,Z1553,Z1553⟩⟩,⟨⟨Z452,(R Z2222 u123 123),Z3981,Z452⟩,⟨Z807,Z2541,(R Z4072 u48 48),Z807⟩,⟨Z1196,(R (R u120 Z2910 120) u128 128),Z1196,Z1196⟩,⟨Z1606,Z3665,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 Z1896 101),Z3881,(R (R u65 Z34 65) u69 69)⟩,⟨Z529,(R Z2274 u100 100),Z4008,Z529⟩,⟨Z907,Z2651,(R Z4111 u100 100),Z907⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R Z189 u100 100),(R u120 Z2053 120),Z3933,(R Z189 u100 100)⟩,⟨Z599,(R u126 Z2369 126),(R Z4027 u48 48),Z599⟩,⟨(R Z992 u28 28),Z2700,Z4139,(R Z992 u28 28)⟩,⟨(R u94 Z1475 94),Z3339,(R u94 Z1475 94),(R u94 Z1475 94)⟩⟩,⟨⟨(R u71 Z365 71),(R Z2166 u122 122),Z3959,(R u71 Z365 71)⟩,⟨(R u71 Z749 71),Z2463,Z4056,(R u71 Z749 71)⟩,⟨(R Z1102 u30 30),(R u120 Z2837 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1557,Z3563,Z1557,Z1557⟩⟩,⟨⟨Z470,Z2232,(R Z3987 u100 100),Z470⟩,⟨(R u65 Z847 65),Z2573,Z4078,(R u65 Z847 65)⟩,⟨Z1220,(R u121 Z2944 121),Z1220,Z1220⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3712,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 (R Z1904 u69 69) 101),Z3902,(R u65 Z69 65)⟩,⟨Z541,(R (R Z2299 u41 41) u61 61),Z4012,Z541⟩,⟨Z915,Z2667,Z4116,Z915⟩,⟨(R u94 Z1331 94),(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),(R u94 Z1331 94),(R u94 Z1331 94)⟩⟩,⟨⟨Z286,(R u121 Z2096 121),Z3941,Z286⟩,⟨(R Z646 u69 69),(R u126 Z2374 126),Z4033,(R Z646 u69 69)⟩,⟨(R Z1017 u92 92),Z2753,Z4144,(R Z1017 u92 92)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z3427,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩⟩,⟨⟨(R u71 Z369 71),Z2170,Z3967,(R u71 Z369 71)⟩,⟨Z791,(R Z2487 u128 128),Z4060,Z791⟩,⟨(R u71 Z1169 71),Z2850,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1589,Z3570,Z1589,Z1589⟩⟩,⟨⟨Z481,Z2250,(R Z3992 u48 48),Z481⟩,⟨Z877,(R Z2592 u122 122),(R Z4090 u48 48),Z877⟩,⟨(R u120 Z1228 120),(R u59 (R u57 Z3002 57) 59),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1712,Z3745,Z1712,Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1761 u100 100),Z3823,(R u65 Z22 65)⟩,⟨Z487,Z2259,Z3999,Z487⟩,⟨Z895,(R Z2642 u123 123),Z4101,Z895⟩,⟨(R u121 Z1276 121),(R u59 (R u57 Z3013 57) 59),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 Z1937 101),(R Z3916 u100 100),(R u71 (R u65 Z125 65) 71)⟩,⟨Z576,Z2336,Z4019,Z576⟩,⟨Z950,(R u120 Z2680 120),Z4130,Z950⟩,⟨Z1384,(R (R (R Z3259 u123 123) u125 125) u128 128),Z1384,Z1384⟩⟩,⟨⟨(R u71 Z327 71),Z2117,Z3947,(R u71 Z327 71)⟩,⟨(R u94 Z690 94),Z2414,Z4042,(R u94 Z690 94)⟩,⟨(R Z1022 u92 92),(R u126 (R u120 Z2793 120) 126),(R Z4152 u48 48),(R Z1022 u92 92)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z3439,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z2219 u123 123),Z3977,(R u65 Z424 65)⟩,⟨Z803,(R u121 Z2529 121),Z4069,Z803⟩,⟨Z1184,(R (R u120 Z2906 120) u128 128),Z1184,Z1184⟩,⟨Z1598,Z3619,Z1598,Z1598⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 Z1890 101),Z3861,(R u65 Z31 65)⟩,⟨Z519,Z2268,Z4004,Z519⟩,⟨Z904,Z2647,(R (R Z4107 u48 48) u100 100),Z904⟩,⟨(R (R (R Z1309 u25 25) u28 28) u30 30),Z3052,(R (R (R Z1309 u25 25) u28 28) u30 30),(R (R (R Z1309 u25 25) u28 28) u30 30)⟩⟩,⟨⟨Z179,(R u101 (R u71 Z1999 71) 101),(R Z3926 u48 48),Z179⟩,⟨(R Z596 u92 92),(R u126 Z2361 126),Z4024,(R Z596 u92 92)⟩,⟨Z964,Z2688,Z4134,Z964⟩,⟨(R (R Z1392 u92 92) u123 123),Z3331,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2147,Z3954,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z742 71),Z2430,Z4047,(R u71 Z742 71)⟩,⟨(R Z1070 u69 69),(R u126 Z2799 126),Z4159,(R Z1070 u69 69)⟩,⟨Z1554,Z3510,Z1554,Z1554⟩⟩,⟨⟨Z453,Z2223,Z3982,Z453⟩,⟨Z810,(R (R Z2562 u49 49) u58 58),Z4073,Z810⟩,⟨(R u120 Z1212 120),(R (R u120 Z2911 120) u128 128),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z1627 u28 28) u30 30),Z3707,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1898 101),Z3896,(R u65 Z63 65)⟩,⟨Z535,Z2276,Z4009,Z535⟩,⟨Z908,Z2661,(R Z4113 u100 100),Z908⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z3102 u92 92) u122 122) u123 123),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z261,(R u120 Z2057 120),Z3934,Z261⟩,⟨Z602,Z2370,Z4028,Z602⟩,⟨(R Z994 u28 28),(R u101 Z2732 101),(R Z4140 u48 48),(R Z994 u28 28)⟩,⟨(R u94 Z1476 94),Z3384,(R u94 Z1476 94),(R u94 Z1476 94)⟩⟩,⟨⟨(R u71 Z366 71),(R Z2167 u122 122),Z3961,(R u71 Z366 71)⟩,⟨(R u71 Z751 71),(R Z2482 u128 128),Z4057,(R u71 Z751 71)⟩,⟨(R u94 Z1104 94),(R u120 Z2841 120),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1583,Z3564,Z1583,Z1583⟩⟩,⟨⟨Z473,Z2238,Z3989,Z473⟩,⟨(R u65 Z853 65),(R Z2588 u122 122),(R Z4080 u100 100),(R u65 Z853 65)⟩,⟨(R u120 Z1224 120),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3713,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u37 Z1910 37),Z3904,(R u65 Z70 65)⟩,⟨Z546,(R u101 Z2304 101),Z4014,Z546⟩,⟨Z917,(R u120 Z2674 120),Z4121,Z917⟩,⟨(R (R Z1338 u92 92) u122 122),Z3211,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 Z2100 121),Z3942,(R u7 (R Z317 u5 5) 7)⟩,⟨Z652,(R u126 Z2375 126),Z4037,Z652⟩,⟨(R Z1018 u92 92),(R u120 Z2780 120),Z4146,(R Z1018 u92 92)⟩,⟨(R u94 Z1538 94),Z3432,(R u94 Z1538 94),(R u94 Z1538 94)⟩⟩,⟨⟨(R u71 Z370 71),Z2197,Z3971,(R u71 Z370 71)⟩,⟨Z794,(R u121 Z2516 121),Z4062,Z794⟩,⟨(R u71 Z1172 71),Z2858,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1592,Z3589,Z1592,Z1592⟩⟩,⟨⟨Z482,Z2252,Z3993,Z482⟩,⟨Z879,Z2594,Z4092,Z879⟩,⟨(R u121 Z1265 121),(R u59 (R u57 Z3003 57) 59),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1726,Z3763,Z1726,Z1726⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1855046 ok1855046)
