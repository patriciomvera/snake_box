import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126458870415456) (lf 286725) (lf 286725)) (lf 11745452199) (lf 105785658228184424395685918) (lf 3490135)) (node (lf 1187857) (lf 1423172670715281452) (lf 8389501029) (lf 12482723847)) (node (lf 10805813389) (lf 98531217785703672605851654) (lf 2072701) (lf 105564391079976)) (node (lf 30239724216359) (lf 186923151433810) (lf 3195163) (lf 116561118134336))) (node (node (lf 2483134469) (lf 97318524526761) (lf 1585320401323032608) (lf 3514795)) (node (lf 11879587985) (lf 69823216705567) (lf 7449960495) (lf 15301927012)) (node (lf 35736342749209) (lf 745551) (lf 17249067199) (lf 105564659515436)) (node (lf 26940786663433) (lf 123709622493385) (lf 3375405) (lf 15033983072))) (node (node (lf 22541666164741) (lf 34638307680279) (lf 7449927751) (lf 3408249)) (node (lf 954848893111255172) (lf 1581121) (lf 1657385143260282928) (lf 109961363914776)) (node (lf 123708011454621) (lf 5436448781) (lf 3195139) (lf 12214362166)) (node (lf 129204227498147) (lf 14967070875) (lf 3277117) (lf 125357748158536))) (node (node (lf 253969) (lf 136902151184537) (lf 991273) (lf 3383707)) (node (lf 153933305790472) (lf 680003) (lf 1892535) (lf 1278019)) (node (lf 11342749859) (lf 1827023) (lf 3211535) (lf 109963645616186)) (node (lf 792728653582860428) (lf 139103322218701) (lf 3227975) (lf 16912449615)))) (node (node (node (node (lf 1204357) (lf 126459138850916) (lf 1204357) (lf 1204357)) (lf 16040452263) (lf 123710025195679) (lf 3178845)) (node (lf 2214731785) (lf 35738356244535) (lf 68726792233005) (lf 1105987)) (node (lf 4228128799) (lf 4899528773) (lf 1711436586065559612) (lf 11274936360)) (node (lf 96218610196643) (lf 120960776315076) (lf 3244321) (lf 126456722931776))) (node (node (lf 1351813) (lf 97318390276241) (lf 9445746397716005126304) (lf 3391851)) (node (lf 10109185075051814371347) (lf 106115691405487) (lf 69826438324271) (lf 16912449543)) (node (lf 53330676293657) (lf 1695949) (lf 141304359002305) (lf 11543371820)) (node (lf 6789194545579406164104) (lf 136904298930329) (lf 3522861) (lf 15436636262))) (node (node (lf 79791760605864921497911300) (lf 1396149973036613654) (lf 843877) (lf 3506553)) (node (lf 30238650343447) (lf 1441187619047702576) (lf 811091) (lf 117657945423896)) (node (lf 2885984291) (lf 7315628109) (lf 3350935) (lf 13893025846)) (node (lf 129205167022243) (lf 68725987057755) (lf 3326271) (lf 14227767375))) (node (node (lf 647215) (lf 94905178124558541550665770) (lf 7449960547) (lf 3506559)) (node (lf 1269787) (lf 1613893) (lf 3080313) (lf 1695900)) (node (lf 15369281699) (lf 6510223433) (lf 3326223) (lf 117660227125306)) (node (lf 1062946280693858444) (lf 139103053652125) (lf 3244363) (lf 117661971955796)))) (node (node (node (node (lf 1335431) (lf 136354877866086) (lf 1335431) (lf 1335431)) (lf 35737416622121) (lf 9371954918371161129118) (lf 3244383)) (node (lf 5436088337) (lf 35738356211759) (lf 139104127590605) (lf 1695879)) (node (lf 6375596055) (lf 4899512329) (lf 17181941980) (lf 123156577386536)) (node (lf 127005338427555) (lf 1540282755446358038) (lf 3227941) (lf 13423370312))) (node (node (lf 188423) (lf 864788446912544912) (lf 6778560549) (lf 3441009)) (node (lf 1286291) (lf 140200686117023) (lf 7449976913) (lf 10470227992)) (node (lf 10625756967207516225552) (lf 1925327) (lf 141304224751841) (lf 123156845821996)) (node (lf 1400875) (lf 9150562459341049888920) (lf 3473719) (lf 16913031292))) (node (node (lf 7379382255801213173892) (lf 101717107875993) (lf 843817) (lf 3375485)) (node (lf 84023517438318590189256710) (lf 106115691389105) (lf 2089209) (lf 136349643374616)) (node (lf 11476983971) (lf 15906611405) (lf 3178761) (lf 125356540198966)) (node (lf 33538393350181) (lf 68725987057741) (lf 3440961) (lf 15033172047))) (node (node (lf 1433745) (lf 12752216234) (lf 16040960235) (lf 1277959)) (node (lf 120407194837147) (lf 117111747322053) (lf 8389615723) (lf 15302099044)) (node (lf 11342749829) (lf 1008921229322190992) (lf 3227927) (lf 136351925076026)) (node (lf 7449485359) (lf 69825498701915) (lf 3211601) (lf 136353669906516)))) (node (node (node (node (lf 873787397950718084) (lf 139654620758136) (lf 873787397950718084) (lf 873787397950718084)) (lf 4362477613) (lf 53332690051105) (lf 3375457)) (node (lf 11879456909) (lf 69823350956063) (lf 1067481769849749676) (lf 14362402902)) (node (lf 10671579287) (lf 972888033719779464) (lf 1720444884832075870) (lf 138549740404776)) (node (lf 8486322024707295297670) (lf 999917878962077846) (lf 3326247) (lf 14228676692))) (node (node (lf 1237127) (lf 3691405331) (lf 15369535652) (lf 3391859)) (node (lf 1745049) (lf 140200551866543) (lf 7449747505) (lf 102264782405656)) (node (lf 123708011454623) (lf 1053962173398220994) (lf 1157564759124410560) (lf 138550008840236)) (node (lf 10994736881380318601250) (lf 6376087579) (lf 3391803) (lf 13893173320))) (node (node (lf 95118293049477) (lf 12416524441) (lf 827465) (lf 3473789)) (node (lf 1253401) (lf 1153027619828400288) (lf 2089191) (lf 11544002604)) (node (lf 24741763391493) (lf 778319) (lf 3195149) (lf 139650191573046)) (node (lf 90673421238057828838834188) (lf 123709890977949) (lf 3547567) (lf 15435874383))) (node (node (lf 1433759) (lf 35738222026797) (lf 1941613) (lf 11543085063)) (node (lf 981871590655615122) (lf 7822338331541218279556) (lf 8523833435) (lf 17046929534)) (node (lf 15369347237) (lf 6107619411) (lf 3408153) (lf 13087801408)) (node (lf 7449468967) (lf 69825364451415) (lf 3424597) (lf 126458199326806))))) (node (node (node (node (node (lf 286739) (lf 136354475212896) (lf 286739) (lf 286739)) (lf 12819226795) (lf 105785658223678075989245982) (lf 3539287)) (node (lf 1140957193) (lf 1423205656064114732) (lf 8389501005) (lf 12483354682)) (node (lf 14832345229) (lf 8486466157489704943750) (lf 68726792364093) (lf 11274838056)) (node (lf 56628540153895) (lf 186922681647172) (lf 3277083) (lf 117660629778496))) (node (node (lf 4630814725) (lf 106114751783085) (lf 9445746397716005191888) (lf 3539297)) (node (lf 7674638256168252833928) (lf 69823216672815) (lf 8523735143) (lf 15436144742)) (node (lf 53330676293663) (lf 876623) (lf 1153061708313116862) (lf 11543273516)) (node (lf 2751782921) (lf 136904298930389) (lf 3391789) (lf 15301640259))) (node (node (lf 22541666230281) (lf 1396149973036711974) (lf 61029808365639) (lf 3424633)) (node (lf 1237015) (lf 35738356260913) (lf 1007715) (lf 10201194520)) (node (lf 123708011454609) (lf 6241755205) (lf 3227907) (lf 13087719478)) (node (lf 129205167038635) (lf 122060556427418) (lf 3309885) (lf 126457259802696))) (node (node (lf 385041) (lf 136901614182553) (lf 598057) (lf 3408255)) (node (lf 1261025489527685128) (lf 811075) (lf 1761463) (lf 1597596)) (node (lf 125905424130211) (lf 1958095) (lf 3244303) (lf 12482895930)) (node (lf 1062946280693907620) (lf 123709890863261) (lf 3342663) (lf 16913129596)))) (node (node (node (node (lf 1335429) (lf 136354743648356) (lf 1335429) (lf 1335429)) (lf 16040583343) (lf 140202833862871) (lf 3277149)) (node (lf 3288473609) (lf 35738356244527) (lf 139104127639781) (lf 1597575)) (node (lf 6375612447) (lf 40136939708425) (lf 1711436585126035516) (lf 13892911144)) (node (lf 127004935774371) (lf 1761367) (lf 3293473) (lf 136352327729216))) (node (node (lf 1613957) (lf 106114751766673) (lf 7181459491) (lf 3285391)) (node (lf 1269907) (lf 106115691405471) (lf 1076488969238724782) (lf 16912539772)) (node (lf 53330676293649) (lf 1679555) (lf 141304358969569) (lf 13892943916)) (node (lf 792726454291169416) (lf 136903761928345) (lf 3359031) (lf 16643981379))) (node (node (lf 110512261177481) (lf 855785096552431766) (lf 6913040457) (lf 3539321)) (node (lf 47830836387863) (lf 1441187619047702560) (lf 811059) (lf 123155503644696)) (node (lf 2886000675) (lf 14027432133) (lf 3416479) (lf 116560447045686)) (node (lf 1053937981860438178) (lf 68725718605909) (lf 3350935) (lf 14228774996))) (node (node (lf 9961593105864873607174) (lf 94905178124558541550665754) (lf 7449960491) (lf 3539327)) (node (lf 1270046982769172498) (lf 46734412161093) (lf 17249018041) (lf 14228357204)) (node (lf 11611218085) (lf 6510223377) (lf 3457297) (lf 123157785346106)) (node (lf 3288719403) (lf 8265136760400524181660) (lf 3260747) (lf 123159530176596)))) (node (node (node (node (lf 1335443) (lf 138553901154406) (lf 1335443) (lf 1335443)) (lf 4362477615) (lf 9371950412022486253726) (lf 3277151)) (node (lf 5436219409) (lf 35738356211743) (lf 139104127590573) (lf 14227767303)) (node (lf 6375858207) (lf 119310502109321) (lf 16980476124) (lf 125355600674856)) (node (lf 127005875298467) (lf 1540278906820018198) (lf 3227943) (lf 1597519))) (node (node (lf 319495) (lf 864788446912512144) (lf 13134568224772871192612) (lf 3457393)) (node (lf 1745043) (lf 105015911309487) (lf 7449976881) (lf 92369177608216)) (node (lf 88521357631641) (lf 1794243) (lf 141304224751809) (lf 125355869110316)) (node (lf 58827831861283) (lf 1794139) (lf 3506487) (lf 17046683715))) (node (node (lf 1155085) (lf 12953526441) (lf 8121016393) (lf 3391869)) (node (lf 84023517546408279781031942) (lf 141300197744825) (lf 2040039) (lf 138548666662936)) (node (lf 93469629776035) (lf 15906480269) (lf 3211529) (lf 126456051843126)) (node (lf 90673421238059478307651620) (lf 68725718556749) (lf 3473729) (lf 15034081376))) (node (node (lf 1695889) (lf 12752216218) (lf 15906726059) (lf 1278087)) (node (lf 102814874558611) (lf 125907840344261) (lf 8389615707) (lf 15436316774)) (node (lf 15369314469) (lf 5839167571) (lf 3277079) (lf 138550948364346)) (node (lf 3154468903) (lf 69825498701911) (lf 3342673) (lf 138552693194836)))) (node (node (node (node (lf 872488965) (lf 139654889193596) (lf 872488965) (lf 872488965)) (lf 35737416572945) (lf 1585320401457348688) (lf 3408225)) (node (lf 14026940557) (lf 34638576148511) (lf 1135037413930401964) (lf 15033171975)) (node (lf 12819095707) (lf 972891882211819656) (lf 1720444884832075838) (lf 139649252048936)) (node (lf 1384489) (lf 123709622509769) (lf 3424553) (lf 14362001475))) (node (node (lf 1368199) (lf 1515685) (lf 129757741613220) (lf 3539315)) (node (lf 1286277) (lf 140200551866527) (lf 892977) (lf 105563317338136)) (node (lf 88521223381137) (lf 1679437) (lf 1157564759124213952) (lf 139649520484396)) (node (lf 96218878664867) (lf 104576584825608357357961242) (lf 3522875) (lf 116561655005256))) (node (node (lf 112711552966797) (lf 16711622825) (lf 827433) (lf 3506557)) (node (lf 18143619768329) (lf 1597507) (lf 2089175) (lf 12215091254)) (node (lf 55528357437477) (lf 909391) (lf 3244301) (lf 105565599039546)) (node (lf 97318390292621) (lf 139103053766813) (lf 3178821) (lf 15436734566))) (node (node (lf 1695903) (lf 68723839311931) (lf 8389501035) (lf 11543830572)) (node (lf 10805813403) (lf 8412670172895966150788) (lf 8523833403) (lf 94569274638376)) (node (lf 15369281669) (lf 5839151123) (lf 3424537) (lf 109964048269376)) (node (lf 7449600047) (lf 69825364418591) (lf 3359063) (lf 136353804124246))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138553498501216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452267) (lf 123710025195735) (lf 3359067)) (node (lf 2214731789) (lf 1423205656265465900) (lf 8389500973) (lf 12886007872)) (node (lf 990879889489084556) (lf 1646665) (lf 1711436586065690716) (lf 13087604776)) (node (lf 56628540203047) (lf 186923151433796) (lf 3326235) (lf 123158187999296))) (node (node (lf 1122437) (lf 106114751783081) (lf 8302034753247350751392) (lf 3391845)) (node (lf 1204243) (lf 69823216672799) (lf 8523735087) (lf 16643981319)) (node (lf 35736342700049) (lf 876635) (lf 141304359002361) (lf 13087637548)) (node (lf 26940786647049) (lf 136903762026697) (lf 3440941) (lf 15302418532))) (node (node (lf 40133852274697) (lf 1396149973036711958) (lf 61029808136231) (lf 3449251)) (node (lf 30238247673875) (lf 35738356260897) (lf 1007699) (lf 13892780056)) (node (lf 1335331) (lf 7315497029) (lf 3252619) (lf 109963377180726)) (node (lf 102816082649251) (lf 1810525) (lf 3326269) (lf 136352864600136))) (node (node (lf 647185) (lf 9150449853405433495704) (lf 7449976939) (lf 3441023)) (node (lf 153933775577096) (lf 1614019) (lf 1144050660230742198) (lf 13423050824)) (node (lf 11611185315) (lf 1712209) (lf 3260687) (lf 13893058618)) (node (lf 1062946280693907596) (lf 139103322218653) (lf 3162443) (lf 17046683727)))) (node (node (node (node (lf 1597573) (lf 138553766936676) (lf 1597573) (lf 1597573)) (lf 1450033) (lf 140202699612375) (lf 3162463)) (node (lf 5435957257) (lf 35738356244511) (lf 130307900350637) (lf 13422878792)) (node (lf 2080595991) (lf 5436416071) (lf 141304224653533) (lf 116559507521576)) (node (lf 100617059377319) (lf 47834326425623) (lf 3326241) (lf 138551351017536))) (node (node (lf 1105927) (lf 106114751733905) (lf 1876069) (lf 3375473)) (node (lf 10403111059) (lf 140200686117051) (lf 1144045712696787118) (lf 17046683655)) (node (lf 10625612834976808763408) (lf 1794253) (lf 141304358969537) (lf 116559775957036)) (node (lf 828755251310133384) (lf 8265118743802991411352) (lf 3408183) (lf 16644595832))) (node (node (lf 110512261243017) (lf 12416639145) (lf 991335) (lf 3187075)) (node (lf 47832447000599) (lf 1441187619047604256) (lf 679987) (lf 125354526933016)) (node (lf 87650737709102135901454371) (lf 15906513101) (lf 3482023) (lf 117659958689846)) (node (lf 1053944579064422562) (lf 53332555767885) (lf 3375425) (lf 14362001487))) (node (node (lf 1187975) (lf 94905178124557991190806554) (lf 7181459499) (lf 10200743943)) (node (lf 1270064574955216914) (lf 55531042086981) (lf 140754200232120) (lf 14362574934)) (node (lf 95119098552453) (lf 101553310987325458780586000) (lf 3358995) (lf 125356808634426)) (node (lf 3288719399) (lf 1826911) (lf 3342667) (lf 125358553464916)))) (node (node (node (node (lf 1597587) (lf 139653412798566) (lf 1597587) (lf 1597587)) (lf 35737416605737) (lf 1843297) (lf 3318163)) (node (lf 82209907429036952849055752) (lf 69823350956087) (lf 130307497500845) (lf 14228185172)) (node (lf 12819112095) (lf 972891882211819716) (lf 140754468831452) (lf 126455112319016)) (node (lf 6715398561535624495238) (lf 1540282755446259734) (lf 3260711) (lf 1695939))) (node (node (lf 581639) (lf 3959873587) (lf 15839568068) (lf 3482023)) (node (lf 1286297) (lf 105015911309471) (lf 909393) (lf 94568200896536)) (node (lf 106113677910173) (lf 1925315) (lf 141304224555201) (lf 126455380754476)) (node (lf 10994520702001000833058) (lf 6376104027) (lf 3522871) (lf 17047249022))) (node (node (lf 1207006482650996740) (lf 12953526425) (lf 6912811049) (lf 3416479)) (node (lf 6715326495144419672198) (lf 1153027620231119024) (lf 2040023) (lf 139648178307096)) (node (lf 1351717) (lf 663631) (lf 3227913) (lf 136351656640566)) (node (lf 90673421184014633310388236) (lf 12839492374438441861196) (lf 3506497) (lf 15301640271))) (node (node (lf 1302663) (lf 104466155389082) (lf 16040943787) (lf 11274616839)) (node (lf 120409073885339) (lf 125908377215173) (lf 8389615675) (lf 16644276344)) (node (lf 125905424130181) (lf 6107603027) (lf 3326231) (lf 139650460008506)) (node (lf 4228243499) (lf 53332690001951) (lf 3375445) (lf 139652204838996)))) (node (node (node (lf 2483101701) (lf 4362477609) (lf 1585320401457348640) (lf 3440993)) (node (lf 10805715081) (lf 69823216705591) (lf 1957999) (lf 15033491552)) (node (lf 14966579355) (lf 647245) (lf 1720444884831944766) (lf 100067101294636)) (node (lf 26940786663461) (lf 136904298930391) (lf 3457321) (lf 14362894422))) (node (node (lf 1630343) (lf 1507492) (lf 129757741613220) (lf 3252619)) (node (lf 1745053) (lf 9371810785588483047582) (lf 7315529777) (lf 10201096216)) (node (lf 106113677893777) (lf 5436448837) (lf 1157564758855778496) (lf 102266795671606)) (node (lf 102816082665643) (lf 14967087323) (lf 3178813) (lf 117661166649416))) (node (node (lf 918820095555379332) (lf 16711622809) (lf 8120999977) (lf 3539325)) (node (lf 1261025489527685128) (lf 565315) (lf 2089143) (lf 12483526714)) (node (lf 10773348921001831055364) (lf 1712335) (lf 3326221) (lf 12482797626)) (node (lf 130304007577771) (lf 123709890928845) (lf 3227973) (lf 16643981391))) (node (node (lf 1695919) (lf 68723570860077) (lf 68726792478821) (lf 12214255623)) (node (lf 10537361549) (lf 1630279) (lf 8255266875) (lf 100066832859176)) (node (lf 1368103) (lf 1744981) (lf 3490073) (lf 12885549120)) (node (lf 11879702695) (lf 105784551419033653416149022) (lf 3408215) (lf 138552827412566))))) (node (node (node (node (node (lf 1106053) (lf 139653010145376) (lf 1106053) (lf 1106053)) (lf 12819226791) (lf 140202833862875) (lf 3490139)) (node (lf 5435957261) (lf 1564735) (lf 68726792429613) (lf 1597447)) (node (lf 2214846491) (lf 44535120453701) (lf 1711436586065690684) (lf 109962437656616)) (node (lf 88859811084653856798556166) (lf 14564368581) (lf 3178785) (lf 125357211287616))) (node (node (lf 1155205) (lf 106114751766697) (lf 9445746397716005191840) (lf 3359083)) (node (lf 1812127763) (lf 96114251522628260181950494) (lf 69826438324327) (lf 16644104312)) (node (lf 53328528744465) (lf 12175328519692063703106) (lf 141304359002337) (lf 109962706092076)) (node (lf 10920688686960707141640) (lf 136904298930377) (lf 3457325) (lf 15435874371))) (node (node (lf 40134926082057) (lf 1396146124410372118) (lf 130857387475110) (lf 3473785)) (node (lf 47830433718291) (lf 35738356162593) (lf 1007667) (lf 116558433779736)) (node (lf 2617548835) (lf 5167947789) (lf 3285391) (lf 12214460470)) (node (lf 129205167055019) (lf 53332555817045) (lf 3277119) (lf 138551887888456))) (node (node (lf 647199) (lf 1531963) (lf 7315742763) (lf 3473791)) (node (lf 10805780617) (lf 1630403) (lf 2039929) (lf 1278031)) (node (lf 125905692565667) (lf 6510223437) (lf 3293455) (lf 116560715481146)) (node (lf 1062944631225090188) (lf 139103053717661) (lf 3195211) (lf 17047347326)))) (node (node (node (node (lf 1204359) (lf 139653278580836) (lf 1204359) (lf 1204359)) (lf 35737416622125) (lf 140202699612319) (lf 3211615)) (node (lf 3288604689) (lf 69823350956091) (lf 139104127639725) (lf 1105999)) (node (lf 4228112407) (lf 5436416069) (lf 17181941996) (lf 117659019165736)) (node (lf 127005875314855) (lf 1540282755446358086) (lf 3359011) (lf 139650862661696))) (node (node (lf 73735) (lf 797232803100295312) (lf 7315693637) (lf 3408241)) (node (lf 1253523) (lf 140200686117039) (lf 909421) (lf 17046757502)) (node (lf 10625756950164884619280) (lf 1925325) (lf 141304358772929) (lf 117659287601196)) (node (lf 828759099802173576) (lf 9150593986187843240088) (lf 3424567) (lf 16912449603))) (node (node (lf 6198790635083801870468) (lf 16711622839) (lf 843849) (lf 3219847)) (node (lf 47832447049751) (lf 1441187618913386528) (lf 1666398938913718322) (lf 126454038577176)) (node (lf 11476967587) (lf 15906480325) (lf 3547567) (lf 123157516910646)) (node (lf 1417261) (lf 68725987057749) (lf 3408193) (lf 14362992726))) (node (node (lf 1302673) (lf 105015911211163) (lf 109412288176133265261609002) (lf 10201653272)) (node (lf 102815008792731) (lf 97926681079912863791333380) (lf 8523849851) (lf 15033663584)) (node (lf 125905692598437) (lf 123709085524113) (lf 3211543) (lf 126456320278586)) (node (lf 4228259887) (lf 53332690034775) (lf 3178833) (lf 126458065109076)))) (node (node (node (node (lf 1597603) (lf 138555109113976) (lf 1597603) (lf 1597603)) (lf 35737416605713) (lf 53332690051153) (lf 3342687)) (node (lf 9731940489) (lf 69823350956079) (lf 139104127393965) (lf 14362001415)) (node (lf 14966595743) (lf 936859236700815496) (lf 2089087) (lf 136350717116456)) (node (lf 8486322024707362447494) (lf 12617996332616565440534) (lf 3309863) (lf 14227767363))) (node (node (lf 1122439) (lf 3691405347) (lf 15839568036) (lf 3359091)) (node (lf 1253509) (lf 140200551866551) (lf 909361) (lf 100065759117336)) (node (lf 123705863954589) (lf 1925339) (lf 141303956119745) (lf 136350985551916)) (node (lf 10994736874783114616866) (lf 6241869851) (lf 3359035) (lf 13422420040))) (node (node (lf 95118293082253) (lf 16711688377) (lf 991333) (lf 3441021)) (node (lf 7895918115861830975622) (lf 1153027620231119008) (lf 2039991) (lf 11275567144)) (node (lf 24741763391523) (lf 647239) (lf 3178765) (lf 138550679928886)) (node (lf 90673421238059478307651596) (lf 139103322218715) (lf 3522881) (lf 15302516836))) (node (node (lf 1433735) (lf 12550750362) (lf 130857723322538) (lf 11275395112)) (node (lf 120409073868947) (lf 125907571875973) (lf 8523833451) (lf 16912711804)) (node (lf 11611185285) (lf 5704933395) (lf 3375385) (lf 12885450816)) (node (lf 4228243495) (lf 69825498701855) (lf 3391829) (lf 123159664394326)))) (node (node (node (lf 4630585349) (lf 4362477585) (lf 1585320401457250336) (lf 3490145)) (node (lf 14026940553) (lf 69823216705583) (lf 8523735147) (lf 15301640199)) (node (lf 1318945) (lf 745549) (lf 1720444884026638398) (lf 102266124582956)) (node (lf 22542605918217) (lf 136903762043081) (lf 3309867) (lf 15033172035))) (node (node (lf 1122313) (lf 1499191) (lf 1892455) (lf 3375481)) (node (lf 1745029) (lf 9371806279240076607646) (lf 663601) (lf 13087473688)) (node (lf 123705863938193) (lf 6241787981) (lf 3187075) (lf 105565330604086)) (node (lf 102815948431523) (lf 14832853147) (lf 3195197) (lf 123158724870216))) (node (node (lf 918828891648401540) (lf 136902151184553) (lf 991305) (lf 3359103)) (node (lf 153933775577110) (lf 581699) (lf 1892567) (lf 12886179904)) (node (lf 95119098552483) (lf 1695943) (lf 3162383) (lf 13087752250)) (node (lf 130303739076749) (lf 139103322218709) (lf 3211591) (lf 16644694136))) (node (node (lf 927837191354318982) (lf 68723839311917) (lf 68726792478765) (lf 12214919222)) (node (lf 14832345243) (lf 56630687899719) (lf 8255135803) (lf 102265856147496)) (node (lf 30239321546787) (lf 1531274456545771588) (lf 3522841) (lf 13893107776)) (node (lf 12819243183) (lf 105785658228184424664121374) (lf 3424599) (lf 125359358771296))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x193e35f80188c9b1eb400c463d8e86006231dc779003118e63ce80188c6b1ea400c46338dc60062314c7a50031189e3da80188c431c1400c46158e4a0062306c7910031181e3ca80188c0b1e4c00c45cb8d0e0062199c33300310b9e173801885b70b6c00c432b865600622e4c5cb0b9117162e585c48b33172c2cc458d8b9616322c2c5cb0b0915762e5855c80d71854035458b8c2a162a2c9c63d0b25164631e85908ae318f42b845e18c7a17822f3c64f0bcd001632780048b7f193c2df45598c9e15622afc64d0abd1766326860c8b5317642d4456d8caa15b22b5c6550ad516e632a85b88acf18842b346018c42180204ac6350129163e31a863288df198423743bb8cc20eea0a6c661029902a633080a8899f18ec267456d8c72133a237c62708dd15ae314846e877718141dd45678c0e0eea0a6c58f029902a62b680a8812b15ac04a406b8ace01aa2afc55f00d5158e2b1806a85e321fc17848ad8062237a43cc36311592126017884884c3098443c4865891e230215ac2350569100e0268864830f00cc0c342ef85ba0bba200c35908050ff61ac83fc87ff0d641ff4049805e0122180c03506010db61aa836c85f30d6420040d38062034a068c03101a1045e1b0811685cb0b9417c404f806e013a1b8c35d06e1035e01c80d6832f00ec0cb44ab86c612aa0cac03b0329066601d819888230d8420844ad86c612b2209c36108250c0e1738302804b00dc01248b581fe22d208ec3610239035601c80d48acb0dcc06683908a83159403540058a82001243ec3cf120516ee2ec85ba8b6f19842db40a1814221f2482c4ef1207152c28246378cc218da480c1bf04e123fe42c863e91fb03b400181b69147228c28446838eca1a0a47dc1c304e1161e2c3806a860f106c183838e825b01ac09685878abe19342c348f989de1422315c17d04851596315856491ef0efc13942fb85ca0bea47ac28704e123ce1b9838091e3072413b4877845a21da477c5fb0c7d23b61b9839291d713bc474c54b0a111a0e341807e8bdb057c0df81e08bbb06fc0a943ef86f20fbc1c7455589de1472073c63d0bb9014631e8554804b027401280e700a10c9e2f6832691cf038c41882ce90d7097c43548e58c3a1082471c3cf070120e641c864491c313141c048df819203142a248bd84f622f2451c8a30701191606682448aff08ac111807e8af719142bd454f8a9e15fa2b0c56100d523763fa859d817a1be22a6c54d0b39236e22b880e91b318fc274459b8c8a166a46bc17304a608f246ac84d0841234e12d823c91a30da421045e98bd20c9a425c0b50df117de42585f68833106406f48cf8252037a466c2e90709232e02380e491930bcc21a45eb84f20b222a3c3270a8e17aa463c05b03d1231606f86490afb18842be48c385ee10e2418c8310af523060e181e6917f060c12148bd89ea0a2428388bb90760b2245cc0310066091a45bc4c30a0d17ee33085fa916b02ac1df80f88b8f01ac15385650c56171a08bc117014201fa459c0b90dd5179614a82c88a7f14fc2f283269163128c1f9851e915f13bc28348ad88e212b410588ab840a09c21e0c08b01120b3208ec11d07821042454c3730721229e27d8268914b131c28e48a38cae17e632285f8856b0a7412242b3856601fc07782b504e50ace0de82b2914302d436b489f8a52143a44ec6c7113702f435845e78bce0c9a159c2b304e122662928510912f09e43b94895900a09fc398487390e613a215dc2b9057601fa2bac1bf04ed15262ba83270a9217b2155c2a9055522361f9851c822b09cc13b811511190886110807e831b0634159824a91271b5c05a86b291230abc158807e911f0eac276488d840601fa445c179092610da444c165047908c60b58230910f05cc11e4885875221b2441c87b06320c6c179837090e720cc167448789de121c28342f185e221ca440c2f508710bc618d831905e20dc243fc2e505ce0c62155c2ab00fd21f60ff811500fd21ee1ae835f063521e61d5886a8b4f18d42d34877844a01fa312c6550c4921d60b0823c855b0ab4139487386360c641a582fa90e30dcc1c145818c9e16022d1c6550b4521be0b781aa8f331e6400c486d8a6213b2435c53309d921a634a87cb00fd1d7e3af86830031219e12a82590e01219612c817303591656315859490c7096c276486190b2186242fc29d0a3916ae2d586610aed217603583270ac2193c2f3485b90760b3a426c5d50c3f188430f465f859a213432f45b58a9e16d242cc6610cbd190e322864281ab046405680d490af19942d7c6450b5d215605886e490a719942ffc6450bfd214608d83c2909f04a4166484d8cc21732425c6550af118de31b84ce909301ac024855f0c9a1542423c0cd01bd21160b5805703d115a603585490ad1210e0bc8436908304a416541e583d207940a781cc907b04a441e483f90760b2a41ec2cb0a1220ee2e786538caa194a41cc5cd106f19842d54835859620ce32188318c8a17422a2c00500d6150432785608a8700142a285428baf153c2eb482f8caa17da416c005064e150c31e85e89057141c2a5c6530a961904274482982d608f2137c26f03c904de09f813700fd209e0a781cb066b0cd400c43f5819e0fd41498825872213341224823889a1d4a410c4570ea1207e3b88737103b09e414482190591) (ReplayFast.packedGroup 6 0x205c498875691bf05dc0b288de9263116c40686f70a9a05ec0b488de8cbf014c32f8930926b107c25c851e92670dd41e3838085430a8428e49318eaa1384495492f82d2102a03cc07900de08ca496c48b0a2524ae22888109253102c37a49278926144a339c00d0ce5249626b871c8f4b1dfc3d247b1801a1ec2491c031005e0382490c2970532158a32fc65f0a21247e27d828f1119247623884aa92271c9c48986e4923704a437749178e92005c00680150c79197e029865f09ae1cf248ac373119e0e4442ac5fb0aed197e29980530cbe135c39f465f8a4a14c4142821d09a6135c3a9874f0eb204a4147865f0dc51e8627d888c8f3305ec46147438026002c06046e389f605222dec8550c091536127823c873b05e411e42bf88b61d42142c4d70d6d0526251851a80a7014c15f87f30da61dcc40b8285029108be2b185e1060105260a484d1103505263b9822f02922012117c29d09f608bc21384d507da1ff428e88530ac908be1ce83a70ffa1f1c066879882931dcc28b878d04ae08fc0a481cf05b208bc16b4149853a08d43f086a902921d0a142c8170f1a08d4296881b053a13ec29b8805122a15320a4c235053a13ec0a485b30b5e15f433289190a3a0fdc2af806b0a8216f42cf8583050a1e8215fc0530dc60afc3b8487f801a21fa371c0530dc61e2c48b829d103214a42884917922e14423d4c00d0f5106de03585410b3e160c0db80ed04d9245e368878b0a6a200c294891710312466021812701c9245e11a84fb122e19ac2da8645117e244248bc51d0a360fcc25189118ff6137c408490988b6202a371c0530dc502a61bb80c50151241e006890891fb0ddc1c046e38dc60a7428885330a4a1e3a371c6e30a211e9600b8015001a18ea371c5330f4a14943c7823509f6245437148c189461c923d0c4fb0b5a16bc2dc866504d6229c28e851b077211ac47e46e3917e134c3c4453b88c61dea0a4c181094a090c42b851a80a705243b886d1102e14ec39b86f5051217ac2e8857b0b9a216441b85d30fba1eac28880531032149c40181290512233c3d080e48a77052411f82c104ca1bd4444840b817602c4326414991821dcc0a487390dc61b4a0a4c6f701761fcc14482350da6052420586450ffa0e7c29d440b8da616cc2be840b100a0e741d387fd0f8e033402380e0881716cc2be86d30252102c06688ce881715f43fe839f122105260a481cf051208d4369874305121b4c2d988370c021734483881b11ca201421383ed081615943fe491191961f1a483c5af0cca0a2427d89070a3a20141f6842682931bdc05d81cf051208d436981490c8a22fc3fe85b189be204a2a6c8bf09a6204a29dc4630f8d14ae20a853a82930a2436988370b9a052440d852b11ca20120a4c5af0cca20dc2e685b30c0216c42a685ad105e16e414486d30fc21aa427d851b0a3a0524483c5af0cca0a2427d851d0a3620dc2e685b30afa16b42dc82350da61f84354812907ee0fc4166821b042201ac2a0859f0b062444136846b036e051446fc0b10ca92306460809511be144429286d509f614c43658289120e24562d786650a36147425183f30e49241e1448235120d237e46f8510922722240588604921f2224486c0b10c71237e2928531039e237c14485ad0b6216cc41b85af0b7220bc2a686010b9a1994486890f11ca201a487c28909f6146c28e88e5121d244607680c501bd243e1ad84fb05121a6c0a4c21d094a128c24f82cd024204942af806b0a8215a42ed859f0c26178c0a483fd06e603341c984630601052611a831f076a0ee413681b7000205fc0a481a7008e116c1778384921b23943f548b989a620023bcc36710b91b8e14482350ef217aa029c2890dc608d432284fb056a22e428d851d018a03240294909802a005c30648c191822422485c4d30d45242635a86b9042a09e411a82890592173441b8907917e240e26986ce918314442988903012b1144269876e80a70d6c27d8215118203a41dc810501da014c2c185810a82183c0218125012a0dac1fe49038512240c2e6883711bd240e2f5873111cb04a410e82cc91bf0a2411a87429183085413c82c904d616e42e745eb842a17aa441c25709d921fe00b80150ebd1ed626986f28f63005c00a86288ce7005c339479d83021e723d6c4630f890afe3ad82bf0ee51e6602387988f53005c00a864c8f4b14cc29887848f43010c0208235106e090c371879d82fe22b23ccc0e10b560ad23cac5b30c020e4a3c9c57b11c91e4636c82790db91de62e688370e87191445f872589a613543fc4705887210dc172c34f05c90afe2998510845f07fc15f806f045d1b8e11a818104851afe3ff845d0e211a5638487030a891a2e109868788f6217233dc5690c2d09d633d82728447088c11582ab00fe03bc13a467b81ee0cca339c0150c7119860de81bf0c0e01fa178c88305e1006634e80188cab1aac32a464f8cde193a326c6a70c9918f633f863c8c771a1431d46398d2a1e6231ac6990c7118ce35186348c5319cc31946278d4218a2310c6af0c4d185633b86208c1b19ec30a46058d1a183219cc6910671172e3478604805b00b42e542e7807a0b9a16dc68905b50c0e1af83028c0f1a44303430186ae0b7c18043398d160ce200bc017067100360068338802b005419c40198f42006232ac7b10031)) (q (ReplayFast.packedGroup 6 0x21d4506c0bb0c4109d61548277029e072a07bc3f31345002607b801300120cdc13a8a0d04ed28be048808f09810e1e245850e85cb218c0b9802b087210dc1c382e4805700ac21c4a2d89de1462515c6f10176189a514c0bf0c51289e43a80b10176181a512c0bd0dd1288e05e86f081af121445740ad815a035a436c3a710d912c61e783f309de195c30e86650a0a106c2588584944305840b88620943f02f43144a1d874e279a11dc23b0dd5189e31380b10de1286e36d80b1047a05844d04a1992ae1ac250bc3c50a21285639c85250e75284e3c082190e5928463c482190e69283e3c382190e65283610181ca941718ec05886de941312043664a0792ba15841fb851c940b02c43754a03817a1b7a08cc779097211ba06bc11901ad1ec637487b091ff13a414a88fe94031f7c24584910f51233627486410ca620bc1e788e31312131446688e8921f131448783c293ff080c103815293d305a411e476d89b618d23b0c0950ee21db44f48641105e02543b8876108c21bfa3b0c0950ee211343b7845f0ec205cc21c888105d21d9c43889fe8edb115c3b649ff89be1da24f4c09509d21dc24ddc08d0112107a078c0f10785025604a86ff04b608f404a86ff02c226ea345c2930d160f244f449fd89e211fc283468b8a12142c279868a8ebf08f40b0875e93df27bc30149fb843e1a2e241868a93cf097c4f34545830205fc2a249f984ae08f21cbc0cd0c8a13341cb49f782520f3c20e49f58252223407189f38a9e19aa4f8c4cd0725218628e886108390bfe06682ff11d927be2a780e093db0f2c42e49eb9356091a06ec04301b927a61e889e493cf14dc27647938f2603924f1c47b13c52796109868b10ba278e278850693c3129424f885c93bf05b402c81e903c211cc0e649dd843a0b3a4edc82f11c5276613f82c893af12e43bc84f70a3526fe2d985af0c0219944df49d58abe155c02a49d386d2107a4e8c5d704320b324e6c4931399174e16685d30981272627b89c8939f0dcc1c749cd82de10da4e5c29704260b324e4c4f910b9271e2b085bf0505271635c80b50db91de61b587789387033432284cd072127060d280e4937f0e44262888c909b213416649bd905e17f24ddc75f0db926e61c8885501bd26de1ef85310a2117de13d85f68ba7163c2e949b584b620a24d8c201136126ce0798272934719144d18564936305440e549af898e146a4d6c1c902a526ae11b8239000926a642d850a934f095c1ce4467819a119a4d2c57b0c3917de13f871f0dba08f40b2875e847708ec2a6458587e61462233c3830bee0382053c26b014e09a4135846701da161419349a38c0216ca4c9c6f30176264a4d0c6db017618f24cfc0bb0c0922fe14e82350f42215c322483d879e20f2371c235053a22fc42b86e2933b02c4310499b89d219044ccc82f10e1265e27a88e9879e23a24cac4f51055264e37980b10c65264632184e884570b5c16c822b112123fe47f851c820f0a3408382ca921b02ec4864107820e09aa14dc23501920a6a2e5c0b10176172a4c7c82f0a9e25824c6c3cf11d5262e06480de93132384282498782520b3a4c2c04705dd260e14e851a93030a74136497f8d5a1ecc42e497d843625ee09282ce92f3127c28d410d821a09aa4bbc6ef12eb02c405d801892e70f4c241850492e308f44b7c17b02f205a44b6c60d01621b624b5c2e105ba0dfa4b4c3750701233623c8503119a10ea4b0c923129621723eac7290cf21c8c42e469f8faa1e8c34f885c80a7014c4b386ff0e1a1acc38c89610a2120ce27488330591258638c89610e0214a429a8711089a13a438a863f10b21c6c27d84df0e1e223414e84e10df9258638c84570e260b0433a870909ce25a428b84fb051e13a429e863f0c96190420a88590bae20bc14f851d0a3612dc1668961024a18224b4c71b0a4e1c44094851309261bec10c827910e5259e2308052918b2314274479d84861e7412244ff824a158a27ec4c509fa13fc1a1832692cb02ec32a4963906613a24b0c28d02420b3214dc29b0489257e3f18017001a005432a490f87da147211dc1770476243a339c7cb0ce5257615282a30ac11d7e05880bb0ebd256e021812501c925661da838107ab0d0c1ea4957816202ec32744a1800a150c2b084a10bd118de31b82350e8125561e3841c92a700c401780e292a315f432484e8929f0cfc19e83848c170d541ac841e86870e041a1838287ab151c30583d48c130ed42af85410c12184c1fe837310e20e041a183d4929b0ed41fe494b85c20b741c1494982420a3416541118242044406f43b586ea0ed41c043bb86ea0f1c1f883ba8bb7157c2b085db000a0ddc1c0838306860bba4a3c587026125061ad83590a3118de17082e30c6d0a8627d83f705410a7e27d829f094a146a029c0530dfe1c6438b84d70dfa250428849318e1624c24a0c6b30a6614c429287010e221c6c09484eb1281251615a89438b56233a4a0c6d70b2a09e449bc6fb111224da49fc0bb0c2924de11e8177126d245606683f31229165627d8289046a0b2c2e688370b6e216415a8243114e09ac32f851d0a36031406481f902960ee407681870b2a160a49ec24f04f2153437d86d7005202c444486149277113c38a49398e2a1124389493781621852498c00d002e005430a465f851e1b8a029c0530cbe) (ReplayFast.packedGroup 6 0x9e02e8a5b04be134c3ed80730fa6009c3f1886d066101ce03d807280fb0fcc4df407b84c201f43bf881506be0d7422787b906521b14094807b0f960e9418d84d7007e1d24066829501c627cc458407b902a01f43bf8261089e1ee419486c500f60fcc14a856510a622c2194c70b075621ea118c1af046206b212fc25b0e1501f601387e30e16097c194822880bb01743ef807300ba1f7c385825b00ba1f7c03e826189aa1f3a114c5330a1d01f602e87df102a08a43e9807d0e9218fc42c85fb004e1f8c38583f31162113c14a87b90efe21ac13083a50d8a15943e5422980ba1f7c3858229143a0cc622787b88453009c3f1805d0fbe13543e7807d0e922054251863f10b220dc3bf82950a36131c44286450d8901f602e84d70fbd01ee26b874880e7134c3ed405d8c96175c31f80730efe08a423b874900ba1d9440e872b06620834374870b0eca08d4144883700fa02c44bf860711120964362864500f61f3c26d87e68663192c2eb80730efe08a423b874900ba1d9440e872b004e1f8c144863f059a1ba405a86c502521f4c03d8361149101ee41b8289046a2164385865f0fb6137c3e786450d8a0964414405d88ee009c3f185130a2201ec493805c831f007c424407b8e160ca412c86c5004e1f8c3bf87490c96153c03d87e70a4e1f4c09480df019a136c3e7407b80fa01ec1988517057a09c44d8818e86531c2c198832910520f9a23bc0270fc61c2c1988329049a20a428983e7847a05cc24c436385120b22114c07304521d941b187cb078a1dfc320882f0c7e216447987cf09b61f9c26f865f0fb508a632585d706c61f2c1e2877f0c8220bc385807d00f608a43958829049a22d447982730f9e136c15e42298432009c3f18a61050e0b3437483e50fa604a41144363804e1f8c1f386e886c3149c3f3418f889a0d8c3ed40fb803a2122013c0270efe01ce374870b04a6289a013c0270fae29c403984d30fbd01ce013805d88ae1f5a013c2c10e161a4403e807b00e60d741b0802704f609fc02e87650e561ba43ef882902e6289405880bb049a1f2c33088cd04ee09c43e980ff01f60af42908428804f14043858331065205cc013849b086d009e0c7874914e6192c2eb80270eca0a244ca81dd89760b22013ca7514e6192c2eb870b04b21b140c7874902e60774013847908ee0ba421c41dd841a0b2421b828703b929ce5398a5a88ef18fc3208837105e194c28388af098e1f9c26d87cf10e219143e58287120211da4caca73132a1f7a53ac8290e1529ce3858a6582e6234a02ec70b04fe26d439540278e161a4403d8073065207a40f180270cc202c402e470b94ca1c2a0c7c18f0fae2994385824d110d063e0c78a7188921f6a0c7ca650e16063c1b14a6f8906142a536c0bb0f6129ae10e82c894cb299423087de84eb09d413941dd83ba09c2534c47903a9299e1f988a894cb134c22887da94c702c43d84195909e173441b85fb138505460a8819494c301ec45a827282db060c124402782da009c0f44a4f846a293a52fc24d105121ee026887a94bb085c42e4a5b89d21f7a52cc2870591294e0948835906a13a249dc24d04791dee28b82bc8a97152c45745ed8bca20ec457457584ae27a223bc0b3017e181a159c239018a091a114c0b50d8908861f483db002d07f6129887483bf09fc4ec883b090d065e12d88748327043c06f416783fa065a03cc4590ef5016e03c857500b606fc13b80ef03be059c49c4079832608840af81bf00b605940f0807909b2294c4804193837e064c0b28152844715d40df805b02ce088c52b82290e32077c07782768453116c4064223837e016c0b281e6844300440df805b044605940f0405b80b624020afc18b02bd077e00885ed045208820b3c16703be079a105ca5108b21c4a0efc48d1275016e0df80110aea016c02b801705560aec13b811b05660af44ff820b03be11da52bc497091e005a49dc495002d1c1e49d8706927324e452ac45b08a22022529c1bf002227fc0f082230579294622d84630f810d4628783510a21293e14e82428aeb03d42ba4a4d925a144c2488916949702c44d089e90ea2286c22d86fc94930f9428842a981622682093c0f50209037609380dc838f0aa40e38270931320bc3298988948f03d41394a4588e609c2521c08d01c929062a0857301a5161e40782950ea104be2c3812e947f146c24f89588bbb02c443a896482bf057c2ee4a3381c616ac12449e581ea0f0a4ebc35513ad25664a589588013003c004436386be0d8c2234307879e13bc284865110b216142fd837307e60e3c32b85f906fe196c30f8307111a07ec454810f06b600c420e841b0122158c2f084a30601278610f89e48bb7252c2ed411986aa0462345c2c30d1518261ac860892b30d644ac44a186b612824efc35b13c11de61aa87788a8b00cc2a242f190f60bc24bfc00b13bd259e3f2897e92af066c4b346958cea1a52054c23901510eee27c83ba921b02f44864907816a255a43fc72b120d209e3b2887e8f531f7c3d44303807a0c0a3b8c0950ee100564d9882704e100363f3800d0029205626884d3102a1144268871b09a228cc37c44cf8c8a16d426741c3838609da51ec09f009d28ee247850e947320c406f40158fce005c00a8620946f113c3e04119897a046251ac5d1059928ce12d8a318162))) (q (q (ReplayFast.packedGroup 6 0x175442c882f0af6187c2108a43084222cc171c953070a23844a782dd14b90b0e4d5879c83b30b8c1478287077e04a44a8856f0b8a18941e683c5052e0a641478287025213a432586490a9e16a430f860b12aa0b0c10b821501ca006c0ec897f11f61b720ecc2710a2606c423c81d892ab13a432585a90a9e0f140e7828f050e04a443989551232039404187a312fe23ec3c84955825213a4324861f0c16192c2d4854f079a0f1414b8299051e0a1c072801b0f461d8247dc6ff0ebf09343af401b803627523d1c2710a2606c453445c5877e0b8c14782870b8a18963b886f50a7a25522e2c12912a213a432586490a9e187c2108a430b8915be53383bf02522544171828f050e14042b787710e6e23ec30387488adf04a427486490c3e10741f984210c8220bc47e864b0a9e0a6414782950b8a023404980e310e6034c14185bf0add171609484e90c92187c20e83f30c16190441788fd0c96153c14c8295092724842b887a285c70b8c37a82e3077e04a428084e912a218fc325864910b2175c30f82cd0b8a22cc54283cd0dc224d2171c3bf0a7a0b8c3d586a508661cdc10c8129059a285c09485d50c3e0d9c45985cf105e173442c842106d6238452e44338a2228ec23b42e38a7a04a427489510c7e192c320864910b2175c312861f059a22cc55583c5079a145410c8479150a24d41718723092610ca555c12909d2192c2eb82cd0a02171610c833d89d2192430f812908421904417864b0bae0b3431f8859150a20d419e84b90a350cf64b584c5067a17123d1c0d3119d10ce16e84330f45275e09189d70a36171627d84f709f20a0c2e2832692a31a944a8895295530a6414a812909d2192c324861f0c8220bc2a7841d084223f41f9836b124215c406980de926b0b3410f893493cb0f6c4f24aa790ea241a552c38106e6138c3644aa1852a0a121dfc3bf0f6a2a843598aa50d61228617588a0954b065c4834aa195420efa551c5f907012a863da890388a2240a1dfc7b50a7a0efc50b8aa0877f0a1c14786b904e6143c2888351077e29142bf4aa18da213a4320882f0c7e21641c084c506e6052436484df0d9d2a76248851294bb146c54e851c8bb727f452e40038bb6000c06983f310e201741774a9f895217a2539c04101c921961ba837701d91a76288835114e5016602d869d06c2070c43280590669049e1ed812694e723dc1f54367879a0d9c210441793be22845398213082e174a49ac9cb059a22841fb8934953b0fdc4ef4a9b87d2125c28944a7894e061a54cc0050aa7154c0244a9793ae146a541c4c509ee2562249c49315052a560fc89c891c720d437a40d1879e23e432d861f0246195c2fc82950ca2216432e85d7106e289409580d1099a238a549c0b50db12a4613f898c951f13543764a8d816a18a2545c29509d218fc42c8837144a192430f8641105e192c2eb812b0246034612180d104892a26251851e82470fdc09149d7859a10840f889d6825704ac16680930841224612c887511211f3e12c88750f9d2a1e43a86908f6b1ed405a813a8ae702bc314413b84b204ea068ca8507021314068851b0ae607e42a04a8586b60d6428f4a838a7a1452540c21d090217b253fc88912ed1c2e38586ee81f309c407c827694fb21fc496873294f71ce413d871e887b08e42a242f785ee10f2450c9df1392146a3dac7b5114129ce28f851d09f2277a068c37306ee034207cc11b01f11ed605a87b514e529e611e80af016e29de0b286288f6b11443da41c381e6070c5314a75935e090a539c0b50dae29c623086f494cf0f143a44a6180de017a52dc16902f6193252bc0b50db5289e0468420909b087442689d2944b00c40198248943b08540ef433d867a0dfa4f9c21513b11c2e3a483e907b61c2c1b048cd811e23324dfc49d02fa111a4cbc7550e9626343ab499582f605a430a497f852a0a3c39e49558a22143c5228476923f113c39348ef87e61fe2466c093083d22ce1f889548fb70fcc3ed48b182c205c400c48a982c205c431c4891815e02dc31c47b98c92187c31f88590fb61bda09dc8750f7104ce099813a910b22a443dc8ef09d121de05a86de90d705ec0b48018903b02d437747e7816a1baa3f1c0b511651f7e05a86f68fb70c1c1e78555058a1072170c2df05c21e6c1f9838e8faf00c401a83948fa7124c21d47cf815e02dc31d47cb8ffa299c3f947b9815e02dc314477f84f6265a117c357045d1d96018803511da1a5a3a4c53d0a211cae3fe891f0ee51c2e24586e98a7a143a091c12308391b1605a86f48d2302bc05b864c821b02f43f840a7821a029a330c8750cc208f22bfca6d002e15fa330c0290c99181e23b86f4892b125424687a88aff298c32744bb8522084c164413b827601fa03dc51106a2143c37c807b0e7512661ed83e9122d11de1ed83e90f5109b6245843a83c309b40d881e087cf29b453180170c690d865318a6d002e00621afc0390076092a1aec7eb07ca1baa19fc511091e0f6c339416f82de10e2198c219130d08860f9885c804f009c110405b804e016a194c02710ed0c6e0138a568447009c111422b804e08aa15dc0270afd005e01380168143009c05042ab804e0aea130c02711210456013811484bf009c155407f804e01fa09bc027026d01ee1ed848f001901ce39689270fd9017620e833f083d) (ReplayFast.packedGroup 6 0xcf619e885b025222e440b88ff89d22744325485b8da62a44368433d90b604a44a8833d09de0f3c41e88fb84f6048c3d1c4e911a91e863d186f4824721841f8863f0c96190432488590bae20bc30f896b02450cf609489510f5e1f8440b833d09d20f341e3863f0c961e84324485b8da61dfe36886b50efe1c9635c81e10d611c2e3da808b0e4a1c2c47d885b0e322a4438b485b8252085446083cf04fe216c47c48fb851e23ec1b486fe91f704a44a8828f11821de446ac6f50e6e1e8c3b84779879e13bc0948297053213a443e86410c9220bc30f896b1166108423d87789183118440b470b851e1b4c38586d08f271a5435847258f6a022c3c98724917313bc13f883c915b09ec3b847a380b6102a3c9c12912a21e4c38c87170e061c2427783cf09d221f4430863f0c96192424183f10f4321642eb861f12691e4e094895108c208743d58817109e13bc1e785cd0b9e21840f888590ca60fc44b98a5c8e4b1b4c368877f0e17263435886b904fe1a5635a81e180b6241a091c123152d022e0f0808b0dde1a54374c19712e91a5604581e10e22175622888b88b8b0fa454e45bb819a0f064f788ec877f28e416641e18116200c1df84e90c8220bc31f8859106e1a6c3cf87d10a0207841e0874f052a105e20b8125024212a62dd851b0a3a18240fc84a9048613344ac45bb898e1314541824306862a5428f44178e9e0a542748641105e192c2a785d70d361e7c3e88501059a083c10b897701ca037c0a280c9115a182400f88ff098a0e0a1e0c3c107ab093443a89768783200c38586be83ff131427b84f907aa23820f0c08b10060efc2748641105e192c2a785d70c7e216441b869b0a021cc40f0874f052a07660ec876b09f60a6c527851b0a3a07e40ff82bf824a18220ffc69b01ca0f0430441e181161cc40ec876b051e022c39881d90ed6297c38886ef10060efc3da84e90c96175c28081e1059a047c4ab83db07d20d8424786e883c3200c274863f10b213ec28e873114be1c44320882f0c96153c34d850104360844088860883b31bbc080c05b12ed022e0ec83bf0116040408dc287052a0a3c04a82730156078426b89a10db6065c07a86fd149a0afa080c11b012a135c09482790596175430f88b30ba215ec27d85cd10b2146c1508a850b9e20bc14f8367020212fc2ca86fd04b6286a08dc417122a08fc0948219059a173c2e885a30af6039401f856b03e20dac25f8083078a1e8c28984790ba6075425181b104ee046c15e820703fe0b6c12d81ae882f04a410c82cd0ba217542bd861f01ca032c0f8836b13760f141f9851308f223042e940cb825217442bd80df0baa187c1b388b312a6173442c85830196096c26b8a1a81970f142898479150a04a426b87410dfa114420b87530196137c3a645838baa187c09482e28ad704a42e8857b01be03242ea861f06ce22cc2e68859150a173c417803305c60f1428984791296105a161ca850f3a0b0c2638a06811707640458287052a0a3c04a84b984e602ac26b871d120226820f0c0ff09ae1b6a045c1d9077e022c25c81e0897f04a448c821b0af628d2022c4fb0252087c16685cd0ba221642bd87a10cbe14741f6804489730f1428984790252087c1b582cd0ba617442ea84a30af6187c20f83ed07e6011607280df1232011406185c505b71c5426f870e83c31ed41df81d901160f1c1e683c50972014e27d80530b9a173c2e88859105e15ec54282a10a360a7c080c49f12c1014e27d81290a02210416689cb041a087425f8053032e096c50d803302022974335854f0b6a0394527803f02fa06a4014816b12d9040637080b101760b6a029c4fb04ce014c33a86fd0dae1bec3818709020208d44a280c9018a02c405d8a5d0a821854335858302ca16ec07681e0897f15ac49e44b9878a025428984790252135c25e82cd0b9a174442c857b12a6037c25c8a85078e0f3409484bf122a032422884170f4e137c3cd44bf950a04a43a0841708a2032c39244bd812a087425cc36907ef065c12d89b5097a08f21b4c6d70df6016c058893e811704a404582eb0782253c09542eb8ba217542bd861f144e03920f8c21f06d62354166408b8252022c33c80330ce219f41278889016202ec016408b8116025409484bf059a13ec43083f707e20d641b486190c46186c42c854f105e146c072838503e2158c02882dd85ba007c10e89df05d601221b4c08b012a04a427d886107e60fb421084b904b615ac50d894501860da42e2c25b032e2a3c05d80b105ce244c31a839f073115ae0cb854d14be12f6014896c897304a40458095097e140425e8129059a210427d886107e20d6410e83670dfa1c0c4eb89450cd6198c062854f105e12e4072801f070912f609484bf059a210410e893c8973108416684fb10c20fdc1f88359042608741b384b9097a15a434a870313ae0c9c2158663036615aa25fc5d50c3e0b8a045c1290b8a228447d84bf0126022c3c9494f934a039247dc679136a087433a48a187ee048c430861b105e238225fc5c5025212fc30c86230c3621642eb854f105e2a1442080e5070a238416e801f10c2146c1f888fb03e2228442444bf825212fc21048fb84ce140410889c685c7108445985cd0b9e174442c882f0af60b8a019c031005e00cc5194625843a1bf22e2c129059a15be2e685cf0ba2)) (q (ReplayFast.packedGroup 6 0xc127825b01961bf407b80310e3204a41b48219059a15ac175836b078a144c16d84790946174a071c12903e2160c4e5855f0aa20b3443083f101c61864311861b10b2153c417851b01ca0b741c240e3825207c42c189cb11a20d9c49a866b0a9e03ec07240cb808a024c065809509f604a41278003002a038c47285cd0ba220dc2bd8a4f033e0392071c4bf0cfa1d0410e884f0b9a160c42c83c7079a2972065c0e3008a000c00a84bf019615ac1338841109e074425e40cb808a024c00184bf01c6093c12d80cb0c4a213a071c0450126093c0018031002a1aa43d787e10eae078404a81290e4a22cc25f80e3079a1a5442781a5033a03942d58a4e83c300c404980450006093c3ab81290f5e1aa439288b30fc2005425f80e3079a1bdc34a89151082213c0e8873881c712fc09481e10b06039442785770af220dc42c882f0586008c1c2405382060f6c013831b0382079a022c7b50126096c48186b280670f1402283c7079a014a001c031002a1ed4147803301c61ae43b8897f0d02093400186fe81c70b0428b80150062038c0198295050a04a44a882e3060e0eec1268747068a1d521ddc12912a2145c16087170e120d165338aa8867b03d449843078eae093438c42e38a2e00540188287052a038c142812912a20b8c001827305821bd407f8748800704a427480030c92187c30542e3825225443f08817000704a4274864b0a9e29cc324861f0c8220bc14c8297052a0a3c46588cf123203944908561034a039c2b885bf10e6000c0ad8282850b0b043da86d30d6e1b442748641105e299c552421589d2192c075c54f119d038e14a828f0a2e0254019825b049e1d5c37e86db050e09cc07a80ff097229340ad858680630f3c2778015012603ac094821512a200c441e88b911f500c600a809301d60854071827f052a0a3c018821b0dfe09344bf421b86d209341084031851e1e8c14c8297052a0f3c277863f0c96190432488590a9e20bc30f87db1232233c47e89410061038e14c8297052a08541e7850106fa23ac4cb87dd049a038c38b4215879e13bc12d824f042a20f445c827b127a025210ac295052e0a644bf87470dfa038c13f82118e3a1b6c0c6c0b100b62682071c129079e0c1c47c865d0cae175c2a785f912fa261c47e81a50062038a075c5010f6a03ac04985010319078625f81a50b06213a075c85b0efd034e13f80d184f62352049c0150067055411e40158a2e0b041be808b002a00cc049825b049e1e8414a87568127145c160837d011600cc0498719014b177437b40938a2e0b041be808b002a00cc04986f701a2029439c40d1812a03442f585cd10b2135439540a591be08f2049c51705820df4045801500661ed436980d102521f843d786a9014a0f1c1e686f7016208f40148655097e088c39c8215109e1a5404940a58a2e0b041be808b002a00cc3da86d301a204a43f087af0d52034c30c86230c361c9442c85d70a9e20bc166821b042a084411e87390052059432a88a1119e2384052888d0061034e28b82c106fa022c00a80330f6a1b4c094841d07e61e72068c2950127135c3ab403180622902046c27f0bee08f41b480290c4d00ce28b82c106fa00543da8033052a0a1428b82c106fa00542738033051e1dc414c8295079e13bc09480eb01a627dc21083f305c6024c04681e1068a034419e41e183c20cf413f8509107625f20f0c23d02f207840728579105e2624217838485c727dc1f983cf0252182c14c829509de0b8c13f85090cba195c2a785f912a623f424942e393ee0fcc171833d068b20a426a870e85c727dc1f982e3067b135439742e38a2e08f40bc845b03c3135c2c340d3879e13bc30c86230c3621642a7882f0ca625044b588fd11f2141413f823d005225bc49988f3119e0e1417180d3068a11f42a440eb852a0f3c12d824f0dfa078430c86230c36153c417865311fa246414a83cf09de14143a387410cfa0a6414b828f0ac2160407583bb12e61a1a0f0c295049e1ee44fb40d184fe142441d89868067145c160837d002a1ed401981e104b60cf4068828480670f3c277851705820df400a84e7107a22e413d8771006608f40148627127b0da43e5c4bf0b062392313c82910ea25b2171c6f10e66016c31340338a2e0b041be801509ce13bc41e827b0ee222e412d83690252145c160837d002a1f2c01983cf05c6186c392882f12d50b8e1e782e290a7016c51547cb849e04a427783cf10c21ee61f984d50e991e8600a808b049e07843ab80f70f3b13543fe42e3825208740f882e3059903de1f980f70aca1de642988a48e4b04a430c8623106e21642eb854f109e29cc161470b8536215c15046958b9a174434a857b14e50b0e10d821105851a5642c88370f3a0b0c2638239046e146c2a18a9e83c300543da86b31542078219ec33d0d61078604580150f6a1b4c0c681e10d610cf613f86950bed078611e890702ca05a435a8a1d0d99063612787b50d6e1b4c35880d104fe09ec35a81e10129030e3d08736802b1ed4045870b067a0a1c14a828f0e4a073c42d8015079e09fc47c865d0bae0cc200ac6ab102e1d5c3b984e9049a18fc2fd84e30ffa1f2c1f980c30f72063411e802900291c9614782950e4a04a44a8893d0ef21cdc52f8754927b0a3c39c87730dee245602d891381622592392c7250d69) (q (ReplayFast.packedGroup 6 0xc4274863f0c96190442c85d70a9e20bc32989410aaa146c4b9849f094a035c0a5c111076a258206bc125043e0b32018c01d011a0774068819b00661eac35287dd0e6e05ac06b877104f624ec3aa82350b2a048409281e1106e16dc0188a4f0296229a0f0c5cd0ca20782018c23509de20dc2db8859056a09ac45385550a360a7c062803081af02340ee803301850236068828f044613a4320865301ae02344bf8a5f0e3d0236068801d044613a4320865301ae0a5410d821103360934046421b89de13a4320865312e6035c31f885912820a6414b8295033623ac1e58251043620a2128c4e90c82194c4f186790e461f544f0812510e5088e14a80330eaa025612684e110221124443880a803b034400e80950446077613f81dc8447096405a88290db1077610c88bb01ad02560018415003a13bc33686c3012a1ae413d822303ba141a04ac0d10d6200cc0b8844d08ae117c36786cd0d8205cc21b8439120e0bcc0c5815f135a126a00ec0d1051e0a541e684e90c82194c06b8095138a066c3c98251003a08f21e6c29500661b443aa824d150d07760ee85cd10b212bc28d40d1806603444608718834b146c28e84a50c110346277803308fa034433a87030e2e13a431f864b0c8221642eb882f0ca6035c4b983690dfe0a3c13d851d076a0f32068c42108c213bc10e8033091e03442e685cf10b2194c28d80d711aa09ec0d240d193e60344164448f90220a54270875488fb224c233c461086700cc36880330d8910be3ef86d2884300cc228844d0e2d105e53b86d8879b0b2c28d8121024a277a18dc31b0cbd00ce0198a6507990fc64cc866285d70bac37243cd87e2134c40483f100060f34019825b10da28da1f8c003079a00cc224845904b6134c43687c281ef048407b43cd8066096c0cd82c1136a0f344068733141e023424285ed09ae1d421e6c9b504b6066c160844909a6135c4098a110ea6120404685ec8067000c019853106d60f1e26989388777124443f43b98a620dae524836a86ef292437843458f220ddc28883450a1d0dde1f084970a290d16247834486d7143c288835109160d161eb87b08637215c15a42ed86e6119a0cfc6f3033e1cd2175c0b1133d0b8e058805b05bb02ec31a42db824213fa161c9130ded0a8648a8738850b1bc44298732831b063438e422389de194432e88590bae146c2aa82c905961294085821f025d076636c825d14f1069625788ae812b295c35b403389a607640d28033012a1c520f8c36d0981025638487030cea13bc12e824f0d661bf414a81490cd6198c2eb865301ae078413d8369012907862778973052a179425d82cb0a12278c10f812113d9077e1e58375114500ce0d2824f08a21d4c379803304fe09ec39a819f0129070e1ec83e3038500ce14a87a70fb2087427785e50bda17342e78483090a20dc2db86530e6a14241e581df006602520efc19f0de506960d281d98e32114440941a589ae13bc0d286fd0e2a0a540a486630ca6035c0e8c9370dad069626b84510ea606940dbc80913d2264a0d2c6f3052a08740ef8a810e6a17dc0cfc05b13250676011892882e31b14368401d815e00720b0c44f1021035e13f80d682570f4c2f3410187961422049c6d702e218a2045c1731329007600e816b02c205c4306401d8df605dc0b286148007000c16085170f6a1b2c00e810106fa04ac402808b02aa024c38888d3100613a4320882f0c7e216441b879f0d361f4411e824d082e1d3a095c101003a000c04987110f6a1b2c3cf869b0fa209fc37786e9100613a4475864b0c820f4c1e585d70ca62764165820f0242176a080c00301261c4414a83d50e9d007600180930e221ed4365869b0e62040440184e90c7e192c320883710b2175c2a7882f0256007452f81d90e9d007600180930e221cc408088030f6a1b2c27486410ca604ac32585d70f3e1a6c3e884ef003a1dac13d894911d6141c16483cb13f504ae14a8a5f0e9d0406001809301f71c440cb897681ef04942b040e381fe23c2049c0030126032e23088028127000c2ea4045844625da019c235014e0ad2018c46b077206da011c169086d007600186ef002b04043984003800600cc011812912a20054274863f0c8221644178a851296024a00ac5170582005401880030066008c02280cb025225443d587dd0e2e1bd4205814510ea09343aa80e30e6e03dc2e685d101f621642bd83c7079a037c07280c5003a150c2f4812389ee25e207dc1290add03de094884103a20b32071c53d0865032e09489510f5e1f8440b84e9012704a4324861f1166192c2eb863f10b2024c1e689348127190441788e10245011600a80030066008c16085170062011453387ca808b04a440b84e90c96175c2a789c1109d008e16085170f6a00cc36880310da6008c35986b1154e093435b8a6709d219044178381099a2a2a011c2c10a2e1ed401980310d62241c01180450d71008e16085170f6a005401886d30066000c36886b1120e13a4324861f0c8220bc32585d70c7e216427d82a10bd6146c35a8a67028a24cc36186bd0cda0554095838507020ba401183770fa600142a186cd0ac20bb454f40458da61d2407f88f1004d00ce065809304b6011407b8095049e1bf438584fb0e121c0c33a80310e3204a400180150f6a0df42ca80e304f200ca07bc093008a) (ReplayFast.packedGroup 6 0x1eaa24bc2cf0b9e168c14385d10af60a441498496893f136c3fd449784e206c40eb801b01c90a9e1e98489135101860318061054d124e3d584d70e81123e3ac84d7103111fe244850a88fb21cc233c21907690fde26d872e876b000c1da81ef10e60ee640a80c2876b0ed41fb83690772043c06f857b0ba22772219c4db0f3507fe27983cb03fd0ee61da83f706d20ee410e82cf0b9e174441786530af60404205c9e3060625821fbc3f701850fc64b680bb0db10ed61da810f11890ee64ad883112f90ed643984e90c9619042a7882f0ca6254c4a5837582020c0c4f043658d5a136c34b430387a629ba080c4f3020106260c48152857b27fc15e42f794f609fc44b42518006046a117c45700f90686274807c832b003c003864e82371f9c36340a589c21dba04fc0b314b501f6018840a809f008c52d82f70c9900fe38b824d04a100ce066803e806300cc2338030807f0fcc1dc403380660c1c018c4d5007e00c426b807d09a6013a03ec7110e1e1bf41f983f0809f00c406c80a500fa0c0c52a83a5009d01f603e83b509be046a03ec031076a00fc21984d700661fa403e874a807f00fc26989b702360ed201fc4d5007d01f606683f3052a01f41248245013e131c117409f8342065201fc4d300620364052803f074a0c0c49c804f85ea0c6418a809f017e013a01fc36509ae00cc3a5870d043a00fc1ba88ac823700cc08d442182e622021f8c295019a0ee603e86450ef2270a052c3b9014a10821dcc3f1014b02941dc846784b6066c0cb80bd047a02cc04943b9814a00cc183c6eb017602c40cb8638843711cc13b40a589aa029208dc4510fdd029608d821b0062029418384d30e0d0c1e1dc83070f7a1efc1f984d7043a06543a243078772134c18340a5814a02f452886d6886700cc3f543078e0e0c1c228812911de213208dc11b0435108600187f0882f122423f83268437086c205c0030fe20fc605e86f486cb00cc3f9421b843600cc14fc29f0fe50c1e3df84551001086e10d8a65060d0d7e066835e860f0d941f8877109ae0c1c13d821d08c600fc3a243f189ae0fc413f84d3033e11441b44405817a1b621afc8370bf60d7a1f8c4d309de0fc438a86fd09460a5428d866b0bae179410c836887e3114423187c2879b09fc38e43b580661c321bac0330e960dd413f81dd0e590dd610e803e86cb134c01987bb089e1fba14fc0bd0ded086e14f8a2304350d7e4f88644867b02f405980bf082d0c6e0598a28853f086c22484d3053d0c1e05e86d6853f02f4379424b817a1bba117c295019a27d210dc0330f7611643f6420f819a20dc14c89bf049108063b381dd8dd6063e02d890c814b00cc10087ba807f13bc14a85e50b9a216428d84af0bd900c601880b908661f9c018c4331139000e01f8031014a000c147897f0ebe1b72052c031007e08bc37f828f000500c601f80a50007083c2748641105e192c2a789231296083c274864b0bae035c31f8859150a1904417854f0006105400e8501010600c2052c0a5003a00fc0018287052a138436d83e5148e0526526882081ab04940c740a5803a00fc10784e90c7e216441b8003045e140406c80a5150a03540a4824d1046289422687a703b9052643a844d132503562268714814b139c28b8287052a09cc052821b09c61b6c06a83e50292144a10dc273015a139404ac27104e6093404a823d10ea0d7c01480ab066905261388a451046025652f824d1362092a01fc03f09be007404a80330dea1d5400183e5102205243b8865f0cd6175c40f892702c311244054149803a0254019875500061bd41f28811094600fc14a851308f2030c10c81490cd6199c2eb858f059a130408f816108920d943e2880b0736086c50041498dea128c28f844907da202c4f28a00807f025401987550006105414a820f045e1c5c00e87fb019a00fc21f86f507ca05243b88235056a268c2d988370b5e0fec30085cd0cca23b406b881f053e273401a84591015052628085170a2621e437a87fb019a0dcc3ee87ab0816062c22382fd072617f42ff882f0cca020c51f851c807f02540198755041e1fec0668811060600fc18d8770807f007404a80330eaa000c10780cd052a204425182990aee1bd41f2851308f218b42fa84150fba1eac061808301c208640a4803f09820fc40b0836505d20c5c3e2425184a21c5a14cc83710b226bc3224095806608bc04a8716852f1bd4128c0b10cc108be2308033041e08bc37a80d903360b0413280b1047a296c484422f88c21384019892a805700ac382413b82761b5a107c22f016a083a117c4670dae04ec107c4670d6600cc0b8844d08ae1b3c366817309be10e436482e91335060642c8837094a060453a41ff86ea159a017c20f03fd006e017801a83ff09fc2ed408389de07fa00dc083003500d601a822e84170f6c4934201860a082a0a8c20102a1088e36884610d65086e2028424834b29f42e2873281a31bc449386d8814b118422b86d70e260f9413985c5125a0cf2046c4df0edd00c628e811103490076019801d102e00c43f087af0d52034404680a503ba1d5a0f0c9ab04890776274864b0bae035c2a78003082a0774090898a83bb13a4320882f0c7e216441b84a8814b007405284e11025029600e8033089a205a046c19b052a0c1c0524031885e0076277801d011a))))) (q (q (q (ReplayFast.packedGroup 6 0x143c47b84730f510a2e06684d10ea90856288850f08e212620fac049029b053426e81f483f7049410f887283ef20bc30441f580421d5c066829305221aa40fa841509d2192c32088850a9e20bc15f80de83eb00843ab80cd042a20120a6c02102fe205a024c049051205320dac5271491044e37d845711161c4a046c02109b61ff2028c40d13c901260898769011a1dc2000c06b0b3e1504309856300a203944998119080206d44e980010091044e26e8113050e136c3fb874d05220a4c13881b103ea13443fd41f582521f3434b800308c207d20a4ca4701de22d40a441f590e613a410f863f0c961904324854f105e187c08cc5410c2624cc072894b0802107c4e98849003e0e0c26284c90231044e010828709b61ff429383510a1e14441388473022506e6230871882bb05743ee41938d3604a44a8411387ae0f9a087c38b0eca215449141098212064a052c10f02262212010c021000606e4052877505160a3427480030eea09ec3d987e50d5a07d2052c1b903ee0294145828d09ea09ec153812508ae13a432586410a9e20bc32981010a0e278c181869f090a1f5423081fa854f09ec43984f504f613a432586410a9e20bc32981010a12141c1e9821f08c2086422b847b0d3e1f540fdc179047a09343848960811b113404640a5804207dc0dc844d014907de0dc84db09d218fc2fd876503ee09ec27a828b051a0a2431b874703e907de0dc84db09d218fc2fd87650c96153c01087630eba1cf43b48291052603340fa82c501bd07d632586410bae194c08089e3060621744f0897a837306e40f8c00303a7205440c41b980421dc41448003102a069e26e875482b7116c405849503390086010815b0fba05fe001881482b70084143815a82bb1f44094860b132218720adc32306420c74034806700ca0d6c1aa815b0faa1b9c48085ca82b7086424284c1132218c20a5c87b139d036e02d80618176267202ac0bb11e618d2010c02104fe0a1c0018061050e008402a815b136609fc0a54055850e00841628055019a09fc46280030771015613f800300a90086143800301b6018414380db0042056c4d9814b8296137438e415b89ba1b6a0abc4610dad052e48084dd1341008601082a7052204ae27486410ca60404417864b0a9e0494090840a81b7008415382c70252049409082670006036c1c584e90c7e19042fd86530eca04044fe8063092e171c0fa84e90c82194c03189fd0202192c2d481250006052c3d9812a8297049426e84e90c82194c03189fd0202192c2d487410255036e01082a7058e0494143800304e206c406d87b30295036e06d814d89b613743a6414b89d2192c32085a90ca604044fe806302570c9c2ae848503fd036e01082a7024a0484001829109d21904329810113fa018c4b384db0f361a5c42e406387a611fa010c00300420ee202ac05500c31cec37c89011366283202ac3f71202136c37689b305b9008615382c7025204940908003004204ac03184850926099c18785c703ea07dc1b98055020227f428583d30bce17a4030860f01ce16842d283ff0bf6166c2fc8391071e036c43881a708620c240ac82ee80ab0dcc32e86570a9e16a42fc81d703a6056c0ac815700aa0f4c1a3837e80ab01542ad80e70a86031c438898501c1018e13383650b8e07d40fd8433090a052c08089fd0606179c19385f10aba07fc2d1862f08c6018a0a5c6590b1e19742d481d70982118c1a0836d03fe15742f9412b80420a9c1638129024a0484133828700060a44095814b061e27f408080cd0a8201ac2af86130b3e155c1ff85650c0617f42a785b50b5220bc0a6848912c105364fe85070a16131c1e9824703fe05fc0dc412b86ca15042b185690ac2184c17c8365086609cc13880e9036207c4095823702ae05fc0e985a10b4e053432c88b680430a9c1638129024a0484133800305b612140ae8373061e171c010810113fa0c0c24981f503f60c9c29f85470aba17bc30981ff07fe16842d185fb0c5e0e3c260830d00c500860fa81fb090a197432b86590b5217e42c781d703a61304010834100aa15642f882cf10e10c3e40a86a482bb0a1c242826706ca10cc2e3827303ea03a40ae810113fa0c0c28385e70a7e13142f8855703fe16942d185f90c5e0b3c1c141ff83ae074c010805482bb07d40fd84850ca2197432c865b0b52163c0eb81d3098200841a080550ab6155c2ac85910bb217c417c806303fe116429f815d09e210ac23742db854e0b1c094812502420a1c14882db029604044fe8303092e180c4c785fc82970e2c1488129024a048400186510bf615943b285410c260ffc18f832505220494328865d0cae17ec2a785f90296159216dc003024a04841b282db01ee0d94242843304e609c407481b102560c3c08089fd0606179a187c001090a197432b85a90bf2075c4ea83d3068e0e120f8c417020207fc32d412b83e204044fe812b0a1507c6328865d015216a42a181d70042074a031c06303f607c2167c06303f61304187836c854f0ed423e8467059e173c329810113fa0a9c242848e80c3099c14382710362124c0eb81d3064e0084030449780060a4c2b280cd07fe23b430782df0bcd123e001848e886710cc3d9448f859e173c2d1828704e206c40eb81d30042099c24b848f094a0c9c030c55d0b92018402a44a589a2) (ReplayFast.packedGroup 6 0x115437d401580060054017871b08c2031a017c003002a00bc05686f8805f000c00a80c70f661f94356800d0eb213a432585d70df200bc16487750432052606d873a818f00540f840598852109c1b783b080a3043c0668373001a0e444dc89a30c0617f40928239046e153c2da882f01c20924438894b003e001418881a30aa5008641b816c8037028404e81ae802b031c00a800d123620d40bf86f4802b031c0068149002a1184529801a802b0034529800d002a1184280879f0fa21a6c3a78711004200bc27487f70ed6192c02885d7059208643988a9b02d601620a4c4dd018e052400a85251006003400a852502520b2c2e8857b093e211c3aa4149802a000c40a850f0a220f6c500880b09b2112440840c7802a149c52480c709a21bd2063c0150a4e292400684e90c96175c0a48461018e0b220a4c0150a4e292433885010db600840f740dd819a19141fa824901ba10f2095c9430c8903962e68a6a80f727bc2b240158006205400a404b907e141a00dc3d50e21005626e801500361aa440b87570043033400684e9110a18fc3258641106e175c417824905960b240f68121024a04a4304401b802a0e2c0068003003613a431f864b0c8217ec2eb86530eca0b2c16481010242049409480210e821d1c1ba4021871617ec3b28837019a0d7c2b2824906ae0ffc0f6867a803700541b9800d0fba1eac3528755003613d411a8645099e16b441b85b90ca6173413481010a120b2c164894903d611b41e9812510b9006e35287ab0fba00343b8801b0aca012c01084c70c8a16b441b86530b9a0392010c0210a0d012e24288d48043012c006865d0042175c06b404b801a04a441e82cb098e20e2010c0cd001a000c328865d106e175c12482cb059204840f685690c2e077c1ff401b8d4a1eac3ee800d0c0617f42eb865305960b24090801b0185005600a80210d521f843d788170eae00be11a800d09d218fc3258641106e16dc2eb882f048a090c14d82cb059203140f6812501ee15a42c084fd04d603b443283b70701008600a84f5001a136c3e6879b0ff61d3427482350c7e190441b85b70ca6091408085070a120d240534015801a04ac010801508f200bc37b881709d2192c2eb82c904320a82017c00d005e1d5403d86da805f00bc00684e90c7e192c32088370bae153c417865305960b24080850b0a0e0484092820d07a6131c2788219048605f40f689610faa1a3c230845f08ae0aac1b487b7050a012c437412b801a1dcc3b8875d0d021d8c274864b0c82175c32980e585960b240908374802b0054010407b831a0864419402f801a1a9c3ee87ab0d4a0aac04080c30432121416485cd0b9e20dc2d1865302020c0c4f18507064e131c2ae8245048607fc0648220802b075c24f800d09d218fc3258641106e175c3298a2505960b2409080150dee1b843738374802b003424f84e90c96175c164820d002a1aac1558219043a1ce44228368802b003424f84e90c96175c16482cb0252048431f8837144a1904329802f02ba1e7c00d8014805f003432585d7059208341658121023e18fc41b8a250c82194c26d87cd0f361a64155801b0e5e016c05d80570c6a09bc0e181048043008400686f70dea1b9c27488e30c96175c1648213025500860eb89b30042240405d876c8043003401082cb0592048401784e90c7e190441b8653144a086439c87230e520dd2017c2190e6d00862e8864309d2127a00dc063020200ba006c17f0036000c37c881901ca000c010801b1036003403d851281cb0254056c24d1461003600d80031032008440d82870eb20a243ba8a47148a00342e288da812b118438d407b8036000c143875905121dd403d8272811b105429e407b81fe1be2024c27900f5006e02481490006006c40a808d0dea0254133827903ea044c3c84095850e0b1437a84e90c96153c1c580d90dba09cc05680e5012a055a0adc527068902360ad84dd09b202341448822811b137400d814902b613a4162864b0a9e0234423873c811b137400d82c502b6052427480490c96153c423808c82b7000c024801b102a05843b8827905121cdc3aa8a5f02b61c5a0b0c003050e012440a8273148e136440880ff0a2628040b041f585121b6a0f7c4db0dd9044e52f84610225056e0ad845b0416202a0ebc4db0e9905362308821139a1bf20a4c4db09a213643fd844d0ff10236143814904e501260a6808c8037012400d81f4818f0864052c6d914be1b5a00dc4dd00360e2c0eb852709d2029431f864b0c8217ec2eb854f105e1d940fd81ef018e07ec1c584e90c7e17ec3b2864b0a9e19040528021052203342b288cf03ed07be274864b0a9e246c072c8470db5031e3a3874f0252261c0f7856101ca031c46740e581621d0405d863d028a0394438801f0009075e00d828703ae136410a8289019a0a3428883510a1e0f6c44283ed0a4611c425588ab104d0a361be869d0db908563a7812909d2285c324861f083a1b6c1f682150a450a2e066888483af006c1438a4909b213a431f85fb0db60a242b283ed0dba148c1388475040a12aa00dc4dd050e0a2c14685250a4e1d54401828905220a4c3b8827103621bd4523801b039224a200dc6f502521f7423b87a90a260cec54d84790e6e0cc410c85cf11ce168c00d81d6851b0a1c268875505121dc413883510a22)) (q (ReplayFast.packedGroup 6 0x49434c410d807a00e41cc83ed0c7e216408f807700ea01b426d86af023a03c4341812b021904de03a806d00ee047c0788683121e04ae1438272824b192c2a7863f0bf6047c0088007001e0494094c90d0c5104962b280cd08310486008800f000e2a3208fc67f09c203a426b844d0d4d046631d81138022001c0078629002202d40ca800112190446434810f817a0044003800f0c51043626f84db01d22a243574109802e0732075c25f00fe03bc13940e98de603ac07440f785460602078c4fb10bd03ae07582571022094c230871481930324325854f0c7e17ec41b80df0212042c41240eb836e10b43798457102202c449c80bb032e18ca074c0e9016a1b3a074c789000202f43f7404d809a06b206ec4fb1305036e1f983730aca276c2fe40d789de18fc325864110b2175c329851b059212cc45740d587e60e52069c89b019f000c36340c784be2912056c07d0fea000436a40a587220e3c067803480c301f439b85330e410156440816902f60b9a024c27f025221cc27482170c9619042eb86530d16210201fc6eb15360cfc2874021891a10da00ac4810fd9003628b88150dea00040068021002900b628b88148043000412d80b1047a02f44544015817a1c32006c10d000300b4273800300020054006877504f6206c02482c10a7a000c000800d0eea00b400a827b103609e439d86f907ca249c46d400d8002000c37c800300020034056871b08c200b2006c0030002036c0008003005a003439d8021100e04a447f40218002000c39d8021103600b400682c107ca13a410c864b0bae0b3408f8095017602c403084571442203c2e2892d002e291c0938a6105790086001800100420052016c0030002074a010c27f0291000600a802d0002008401f815b123600543c881cf001a000c36e86e10ce21b9c27486ef0c9611842eb80a5059a035c02a86da8153079402b807e808b103c078400180420054000802d007e118402281130df6093402cc875017625b2000c02d004200fc2738015058203640da800102521dac13c84e90e62190454d8a7f105e09940b580a9078a0f6c1c2836105d209b402c40a9924e016622b87fe800300fc0168021036a016405484e90c92187c305800d0c96175c166854f12a6035c320882f000611844a5800100aa0532000c015008a000439e4059804200fc01681b5001a1dac3a7823509d218fc41b864500b102a60068015008a1184001871d0e6219e439187290e3e13a432585d7059a035c02a404584f21d82016c4dd004200fc01680451236149c1b5806b88ae1bc2022c03f001a01ac01f8267005a011400688ff01521b6c000c21f04261184273800303260574274863f0c961904324854f105e187c06f80c9019a0002054c02d0dde0116010803f0a4e0dac22b8376805b008401f802d025206d402283db148e1484288404589d219044178045078a23cc02cc4db0fed011622b87ff0b8a24b41b0402d804200540da82670a0200fc0068059039e016c05d82830b8202c42e582a9008a00b4274864b0bae153c06b82cd119e084c064854080b300840da82670a0200fc006805900d7258c1664059802a0864109821f0e6219e439482830e3a170427485410c960324075402180421bdc01f801504fe1b6402c8a5f02ad016600a86db00b20494090803f09d21904329882f0c96153c31f88370dce19c4370800d00d6092412280e1098e132c2668239046e25cc1c083830796140c00f882d03c2128407b81f308dd01ae01f80cd00a301443764059807e13a4325854f01be03340f74051889a137c379402180b200fc0dc80150042014452f82f680b3005413d80210ec1015627486490c3e0d9c11a863f106e090c0f6829b00d6165c3228641105e192c2a78933023221740d9805480a3008402887730eae08d401f800d09d218fc41b86450ffa11342d840558c7e20dc121844d030d014600a827b0ec1008601f802100a2016c26d84e90c8220bc05d80b1003219541e7805480a300fc00a889509b6137427480dd00a2192c06680ea80a30f343ab4021807e00340548051039e016c05d80b106d20164199832b066a136c26e84d907ce245c274819f019a008431f4059807e073c1b484e70582036426e8265073a11743504051807e139c00a837d0582036406984db09ba0374132812b016208f405d8051018e0fb40a7827104ee148407f80588153005426d84dd09b204ac06a80a907c60f6405d80b101fe031c478801681ab066c01f800d039e016c171819f0b96033402884e90c7e192c32088370bf6153c417824905fe037c070811110e2061406a40a9802a1374095819b002a136c06e80cd01a600fc273800d06fa036405d80b1021e014406383ed028a016429084e904e609c431f864b0c8203a407781c506be02a42a7882f00fe0b7c07088710102007c1858a9880b3136c0b082b9055604dc02c416189b209c429181c9038a12aa063c0c7058504ae108827f0ead03763fe827f0e5d034e007800700221aac063c27f0c1900fe0bf86f5007e1c5c3d587dd018e00340da88030252087416685cd0ba220dc2fd857b14e6136c3fd80dd034d00fe00188150dea031c0cd800d036a00fc40187550252136c3fd80cd01a6030c3b882350255034e066800d04320efa063c003018e205440b40c7802a000c40a80d2805f) (ReplayFast.packedGroup 6 0x1a405880bb0c76065c3c5816500a6249c025c4570f0d011605a8069016202ec1be8001019e193c36a8165008a1b4c029892711321b3422b86d0808b011423c80b5000202ec058864f00b61ae40b2804b0d66015c2a684610da1015e35984f504f611e40b286b70152015c2d686530a0d015e35b8235051218ac0a9404b80ca13d413d80010cda065c36885070ca2197441b85b70bae297c35b8289046a032c47482430096041c04781ed025d011605a8001017602c4327805b0d72011407d86d300ae083452f86b70046282445e405780ae039207dc16500a6144a072c001016a088a02bc045017602c405a80010c9e05941be80cf0daa153402b86d30a4a014c28840578002016c35c86b70d6602a402b81e6815313d413d8235051206c4072405783b6015c0a9816702da08ca022c0b5000202ec058864f00b605941be80cf0daa078c0f488c7037607040818109008a02a2072c2690b6e0392034c6b500021c8201bc2530a52227c16a82d7044a00dc0bf852280cf292c36d4055822a015417a888106320c540b9817b017228f2032c1ad0fba03ec1918321063a01a403380650892114434f8a650e1106b622680fb835e1df40d9835906ae056c0ae812b0f9a1f943a380fb052a06d433586690f9216d43008397035906d61ac8357029506be0d781b380761f720d7c32306420c74034806700ca118422b870911ae1a7a0d6c0b90d8506060c0835c834f10541f540a7884a029a0cfc429014d050e0a180a6827304e4053419987b2029a0cac3d7014d064e1b780a683231024053418d880e029a0c5c3e3014d06261f080a6827f04fc053418587ca029a0c0c3df014d053629380a6828314dc05341378a5e029a099c3a3014d04860a080a6823f14c405341198a6a029a08ac3a1014d044e24888c882030e9c05340fb852a2a12065c27b06c5029e4bb80fb1006029c22f87be814f004c07d8803014e21ac45886be814f029c38880fb0195029e40e86cb014e1ffc44087eb0002235c3c240a781f6115c401406389d21904329863f0b6e20dc277823504fa0a7415a88af0202018c05340fb8226092c3f5800101f61ffc3c28257022903ee22d80fa80ab02cc02a41178336003208ac9e912ed044e40e86ca8223007c139410f819a0ad207cc1c5031103ae00981bf00b603e2003c00701d5031e00380c6821b001c099401b800e006a054c0070151039e00383288143001c115407f800e0aea03bc007066501d6003833480db001c050403d800e098201bc007022d00b60038114803f001c12f4019800e01fa008c1290241003e314864f000202f431c4007821e001c008800f005a00640a68604803301b403b807510d20044003800f0222006400f811f01ce18ec29685330c42195401b839f075618d406d864e806f0444036803d006e001c17840e782220432016c011001e001c07380070022003c01681130c69020e22a803a805b0044003800f023e01b403b807510d2044400c801f005a205406d86290caa143c288848b010500b60088007001e0464302806d022200b401e803705f60dc418b411987160044007800700da01dc03a8869000218ec06c8111003e0c141d688828223007c0088007001e04641d38605026e044430a4137803e0044007800702320ea4327806d00ee01d41d18869000218ec29b83a7026d046600f81190a6e220a08cc0070022003c08c401f803e1a9a0bfc43f123903a610780e882cf10fc0b3415f82be03a20b6c19101d105860c580e882bb1364074415b89be03a2095c4e101d1049621f8198823b111c074403b89a603a2016c02d069a0d3c01e8037029a0c5c346402d8022001c007811d0cee00b431d81250cde007c353826300ee01b401d8037046104960088007001e007c03e800d0c41043600f86a700da00f401b8011000e003c17883a5021900b60088007001e00b400c801f0d4e047c036803d006e044c34c814d0d1a0bc41d283ab0c72065409586af01b604920a6c01f0d4e113c4854113803e1354353402d803e1a9c26a811d0cee007c3538011000e003c089802d0c76052603e8814805b007c35383a307ba0cb403a8537005a104c1c4834b0845044e00f86a70022001c007863902260e9c1d4819500021a1429b81378d1a007c35384d305ca03a422586a08227007c353811313ce1a12094c0010251047608e812b803e1344353411d865e01dc256811c824b08a4355411d807a00ec22884470d45044600f86a708aa242a086c639075600040ca408387b60fa419c4039879625a200fc06d00ee01d40888007001e004400f80390eda188201cc10d003e1a6401e803901060e641cd868d08a60472041c4e90c8220bc08684150d1e1a24041801f0d3218fc42c83ed0a32128c08e401f8022003c003801f0c760004090c9070c51039e3148011120d007e0088007001e18a405a8195023e13a431f85fb06e603341c9810d0c8220bc325854f0582105406483830686037c07083090112007c098858901ce115c177410d800e003c0088629016a043434c844d023b137c351410d80220434003800f09ce0e2c50f83ae821b043400884e90c8220bc31f8859000e003c03a803d0072048434c839907da18a426d890d0d5e04742088381077a04da090c011000e003c4798128821b0044090819509d2001c0078019021a))) (q (q (ReplayFast.packedGroup 6 0x1cdc26a84ed0e5e0e94396804b0e7200bc0268737124a036c40a40818e6e0c1448f803a80e727a41f8403f809a00fc37d806d0e6d012e39b804b00c301fc399404b8a02012c36c850f0a220f6c0304071832a1442030c48b077500be39b8061028201c4276873702021c9c01d802f0e6e0404030814105ca1cdc08087270e66112c01d40718e6e095c030c04d01b201760348051880a1cb2026ca930d69012e39b873900c2285201fc07d022e1cea01cc9bd072100d602586f7006a1ac406684e90c7e20dc15a86dd047e139c01c82c1052a00041af829904921bac22280d704fe1b6401f80bf016609940af812880731b7c01c80478de2235c0ab4039808e1b6401a84e90dbe012c37b86410ca60014243845d0d621b5c1298875047a024c05980ab00721baa023c0350d620334274863f106e0ad436f804b0dee13bc3208653000a073c02385070502170c2c5804d0de2117436b82531051013636f864b0a9e033446b86d701c2037c06480430261011e066863f0dbe13bc325854f0bf6120424186f111ae038402686d70086011c1bc83f901ee1144052404b89d21904417800500961b7c08c8511078a23cc0c0404b806a1ac406684e90c7e20dc14a835f0532092417e844501d100d600386df01b202e4128400784aa02dc057862913d201aa002c3f3006a0a2c003814b000a10ba01ac007053e1f8c44e80cd09d2001431f85fb01a900161f984e90c7e216451680850bf602241c582e10c92187c32086530c9616a441b84ef08be0a8c14e8295006a01c4039805107a20f24002838d0ada021c23483010bc2012a002c7d70722091c1bd84450602177c2f185bf00ae166423584650a0e0a040ea8147030e0564002403585460a942208034800f11840478085052a001c0aa823d10ce1aec12986b2800f023c226808505460a9414a83f3071613a431f86490c8e17ec42c861f0b1e0b843eb80070b0a131427c84f7071e0204038845f0602177c02b805d069228ba040c091019d001e1f9808509d218fc2fd87d707160b84324861f011e113415182a5052a117c003803507de0272003c085053a1d8427486490c3e0fcc04284b500e6020420d83c5095e12dc22b82870142001a065c175118502860d88270800f021432585a9050e145c27381d501a214440468271148e001c0de81a480e301c420e409d93be0246065805c811f0fcc06684e90c7e17ec1ca82fd106e0214044824702fa113442c8391098a161424e811c811313341208390810f130c2218584810b23641f988370bf62164446851f114a131424e8243071e05f417e8445023901ce0428087083d01c6048841a80a30fcc466403f91120c6a01cc0010dbe01c401f80390df100fe15686dd04fa1b6401f80a0807313a4320882f0072194c00084ef00a101c600084e90c8220bc01c86df026e1be4277865300a325cc026805080bf037c07280e0809b192c2a7863f10b219c437080cd0192037c0708089011e277c151851a8093237437c884b0daa00043c7825314610056038844d02ba1fd400a807300e2012408387f309de1cb43f9848508c21c34415827f00bd0126038810900e605cc11e807100e6005422f87bb009a1b1c0b9843708720d3c39686930f2e0934129874b0f0201243f9848b013a19ca026c17304b2230c02680af02c218e204ec51107b61baa04bc10109d901fe224803a80e70264038c7f1060e1c34036c4510075014e11e80b1115100b612982d505ae04e40734015805a11e428787f31086005201fc139028601fc01e82d4805b00b401f87f2805b014c3f8802d03ba1d9c27a84610e1a20ac13d805f91ae1e02029c02d03ba1d9c26b874b00a61c3412d886305ca13544478101102a1fa445f86c680a707743b389a70f02087445e402d805a1e0404c87f104ae2224502863902ee08f2016c7ed005a08bc3fa402d83ba1d9c13d84f50a0e19742eb87ed08ae00b43a5828914d6003408d402d84761fc2013c13902860062005c0f5148e002c013802d024d009e00580530e5a09fc3f9802700e6038c08240278fe609dc03882c100da043409f809d00be072c4d88027029e144411e80970259026622b87ec812f139c15b808c80bf017c13b400b80a61cb413c876704ee002c02fc1c91219002e029872d04f21d9c13f87f304ee080c0e589b1004e002c0a78513047a02d41a9805f0132025c08a812d89ce0b040d5826480e7049c08283e90ce5014e0c7876704f61fcc486816500a601ca08ac24d021311843864073839e115c039410783021442081c2010e5900c6132870109ce00c207dc4610fe1038e071890c81cb0224047406588c21c02031c06500c501260328048819f01944e440cb80ca04b2054c0650a89023e032894680b701944ae405780ca179a025c0650bd101160b4892880231e94531801714da0042011c0b500d201140118701016202ec31d805b02ca1d6c230878b0a9a205401d86e30e7d008e02b8479008a02c405d863b032e1e2c011804a80af02d402286bb00d202c405d863b032e1e2c0cd805b0eb605143bb80570f1a13d4054878714be1cfc274864110fa20bc01c808f0f1e136c3c1887105d205ba054c19708ae1e2a047c065046a0a7448284e907a618fc320883710b220bc14d8a4f0c8a037407881f9129a18443078593094e179a02bc0b5008a) (ReplayFast.packedGroup 6 0x17c00c400f801e1e92047c7a9120a257a029c091014a020c13b403780e20f0c029877b006d023601d84510e02065c018c03114150136151804c800f041400340898316001a043c0ff000d021609e8006810703d4003407f81fa001a03dc0ef000d01ae079800680cf145c20940258562009202fc2af00490176294802480b314b4012404d9246017a009c01301850116001800a8087002c3c04037831a009200ac14d0049002e00a87f1089a002c017c15d0049005640a800b8016010c03e400b8016174432181a080171fcc11787ed058201743868015125a144c2488011006e0284003802f0ece1fcc03e800b14b2291a01bc02f020500560b980150a1a10da017c07d006e09e400382c109ce00543f980990a2e0234017403780fa0a3c01b8a5300d500de03e87f3006e118438680151122021201bc7f300fa00dc3868099051e011433585d70592001c10c802e808b0b04147865f013e04ac10c80490592173441b82b502b6016201bc517006d010e27382c1002a145c2808538804f0b040038043016a009a021c0bd0fd9010627480e90c7d00de23080371212066c1e3803780ce00dc020853b08c615d4175404188c200dc00d8007125e00aa01bc01b08c2019c228806d00fe1d5402287b503361d54368891100f61e6406687f1060a0094023864d0e8600dc17e8301023a178c0a8858d008216cc2be860101c2037c2b2804302160fcc0984041949e020c1244037819a1a943d588ed009a180c02180410b6a0acc01b407b8f32021c1048205008e296c03d4087895a11c40ce408391ea1dc203fc451025501ee0a9864c80f304d400340718332001a035c7b501a5019e012805d88c201f200bc0170f1901663f480cd0e95014e0c88850807b00f43c14051830a001a024c73f00061d2a01ac07d0f1500a611a83fd0c1e160402b80ed08d62602006c02904ba0032014c4e7005200d438040318176001a014c9f9005200c430a80478162001a018c9e900fe1c4a006c4e7049e095c0188701001a009201ac1490e2d00b6002870e804b074c024809480470484003401b817a001e01186f508c21b5c00386eb00461bd422b845f0de210843724007800e000436f80230dea115c02340078d62001c37c802502b9001e00d80230dea007400386de803700b436f801b004a00d409586da806b1be401280230dea00d40ad86ec8037008c37a84610dae094c00d402d80021ac409d802314e10096011844d0de9008e01d802308a21b5a011c059004605cc4fc402389ce052436f40178da600043f9400f802e003a009c07f0026095c0388050802700b4009801500461b7c0168013002a008c0168013002a00040ec86b0802713ac00984d700cd004e012801300e2241c2b980711431009600980bb016e1ac2009c013004a022411e401380fe004c028c9711455009606c802d004a0304038890d004614b429986210caa036c26a8634805b0cf44fc80a71405003e5318a6d001d00962688024804f014c3c34025804a01ac02884ec804b01ac0128071020227e401485bd02660404013402580a201ac0538025012e01e2012c06b09ce00944b8805c804b01ac028809700a201ac012802d0e26020c3e0402d80d625c2013c051002a029c03d805100d6020c0e88025810e00b404782d9004e009410381a8814f139c0a4406b89ce09740358257014e1e0412b807a814f095c501405189ce014403e88dd09ce0504028807d00461be2028c14110ee139c03d8a03015a1e02025c1cf009500be028802e814b03ac01740a1839e284a010c021005d027e4e6802e813b073c13a4009839e0022049c1cf093502460df802e811f089c017408982ee00ba043c16b005d00de01b824880f7008c36f407380f61b44042807308ae1b32042c14d02321b54040c0d30d7501ee08f807b0a2101ce288838700e501ee0c286b080e706540c4857e80e32224017404588c2060c01d804480d702b403e859c80bb203c03e878680b70dcc06687950c8901160228908809b02f402e40458346060c0cd8045065a0cdc026850108c624443e2805b039e126c0ce405b805e1bd40bc8439110202d417480850fe10136022806b103201f43c581a30306066c488804d0fe2016c1f980610446033403d405b902e01f43c5811900e1013640b881900fa0df402686f4808b0114231805b0f890116022806b1032060c3f88073079e24442588373154501ce40b8a0103060114035881900fa1e2c0cd846312221f140898061009e144c11181a7006622fc14389b30ee101160d18183033601cc3f8846312221f1402287a901021f14027843505d22444057808585da088a040c17d08e2047417e86f5016a16ec111404585e6011421c407388c601543e2406b83060572034c00102e1018612a89e90d2101761e087f080b7027c440405380021b3201ec6c900021fa2006c00d0d6500de152805b015227aa00dc15d0a52014c26e81fd006e00f4157812500350166378806b00fe1bd2029c2d705b20ac40734051830a249a026c0bd009a1c343c080150a6603ea026c78104a6014a017c02f00a1012e24d843a807f0fb4053402f809a00fc230802e807f036403486fb04a6012a017c737009a036401f802f0a5a0172025c0590db100be025803f0e6e00bc295825700e6018201fc737007e1c8412b80810e4e)) (q (ReplayFast.packedGroup 5 0x243ad810f02b600f2004c079013e006c01580a9014e014404780110012020c03b8273010a03e401b4001805e000400b400f86e603341f6803910e1000600780b3000a003c000801b0f6a025413280990061000605884610002011c04540018e06007400d8485004601ec043834f012613a403189050c7e1bfc1e28859047a031c522821b0056064c00f82d100fe02b400080a2803b02bc010807b010e11e41a787b508c213bc1b4870312621acc37f83b309d2241431f83d3106e16dc42c8028801f003c00d8089008a1e32007c00500360224024801b008613bc02f8079010e0d3c23c802d0f6a008400e8081001e02443bb84e907660f4c31f88370b6e216401480530eb500b600d804300be11e42a5827f0f9e020405a84e90c96153c31f80cd051601041fd804c800b00cc016800500361fc4034805d0a2202ac3034033800a00d404487170f5a001401a802d0eaa0184368815b0ff622fc0198771050e09cc041806b012e013a016c00500361fc4016806980d21e2a016c02f000a00b440b407d80fa24a2016c005005a0184368402d800a1d5400d87f101b62442002c02f005a0012032c04300060192002c01b008601240028003016b056c3c140b388c21bf2016c08902b6118401640b18036042202fc07900f500b601686fc8003017c00040af92de000204fc09f000101860308000815b1e64000404b80960002055c387000102a60658000814f044c000402180420002027c04f000100ae0158000814b296c000408b8116000204cc9e90001025e5008000811f24b4000408991ae0002043c439000102160b1800080fb05a4000407b886e000203cc173000100fe1798000803f0a1c00f8555032600fa014c10f05360ad407880dd018a00a202cc07d00f5000604c800080830d7c17e8040804f0f140448071010e23c40474001804e000403e807b08b6112401d805580aa009612982968003025c04c800100aa094c0128059052d00961298085045a039c012807905ad021616a82d9010a009204bc45b004d000600d80970f6a009c02184570002028640a86d08133115c0134097804e115c03d4055801a1c5a029c0530061005600a805480f702343c5406d82320152013c06d1016009c3c3807b04a6025a03dc06d101628ac23088750e250066088807b0031025e230871280db025c0368712812f065c515405580a2144200bc4610e32025c04c845f0f8e115c406805511ae005a04bc45f0f8e118438c8457101a11342018161012d0266226815b0ffa04ac3ab8005005d025e05787990ca90256069800b8002002a048c081000224143c6405f88720c4c3824025804a) (q (ReplayFast.packedGroup 3 0x240ad87fb07f2268a004c30500021d540038771053a08d4368881709de006c3f887ab02b61fec322805b0b5a16bc18086530cca177c4b9812300ad001e00080030e2e1eb40008007007e01f404340078002205c0098035000e1214002802302b602b43d481c7003201bc0c980670012086c522806b014a01d411e802705a6067a004c001008e013a003c001006a1b4419b832d003600043f88755000a008c03880130106001c0888273013a026c11e804b05a60ba40cf800f1221000e0008025006900060028001002a0014000806d0006006c0324003805e0014000806d0036012402180030f9e01cc274863f106e) (ReplayFast.packedGroup 2 0x1ed400080070036002c00280a080030004001808d089a1e2a002c0030002113402c4003800a0224001800c800b00040028007889a0002002c45100a9000e2288001807604ac0178001000a00d403687b50002000c38b87ad00021d540038771053a08d4368801b0fe2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h14 h28 h44 h52 h56 h58 h59 h64 h74 h90 h94 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4148,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1167 71),Z2407,Z3722⟩,⟨Z334,(R (R Z1521 u14 14) u26 26),(R u56 Z2764 56),Z3907⟩,⟨(R u74 Z689 74),Z1788,Z3158,Z3984⟩,⟨Z922,(R (R (R Z2140 u10 10) u44 44) u58 58),Z3443,Z4070⟩⟩,⟨⟨(R u1 Z41 1),Z1209,(R (R Z2461 u44 44) u64 64),Z3763⟩,⟨(R u71 Z368 71),Z1569,(R u56 Z2810 56),Z3928⟩,⟨Z764,(R u37 Z1879 37),(R u123 Z3244 123),Z4002⟩,⟨Z976,Z2260,Z3527,Z4090⟩⟩,⟨⟨Z155,Z1353,(R u52 Z2600 52),Z3859⟩,⟨(R u74 Z488 74),Z1606,(R (R u56 Z2883 56) u64 64),Z3948⟩,⟨Z800,(R u37 Z1909 37),Z3319,Z4036⟩,⟨Z1056,(R u101 Z2317 101),Z3602,Z4108⟩⟩,⟨⟨(R u7 Z304 7),Z1439,(R u56 (R u52 Z2665 52) 56),Z3881⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),(R u123 (R u121 Z3040 121) 123),(R Z3966 u14 14)⟩,⟨(R u90 Z892 90),(R u101 (R u71 Z1999 71) 101),Z3384,Z4053⟩,⟨(R Z1123 u94 94),Z2369,Z3645,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4153,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1174 71),Z2412,Z3742⟩,⟨(R u7 Z339 7),Z1554,Z2773,Z3913⟩,⟨(R u7 Z713 7),(R u52 Z1821 52),(R (R Z3181 u58 58) u64 64),Z3988⟩,⟨Z944,(R (R Z2164 u105 105) u122 122),Z3471,Z4074⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1220,Z2485,Z3803⟩,⟨(R Z410 u10 10),Z1581,Z2821,Z3935⟩,⟨Z777,(R u101 Z1889 101),Z3294,Z4006⟩,⟨Z1017,Z2268,Z3534,Z4094⟩⟩,⟨⟨Z164,(R (R Z1366 u28 28) u59 59),(R u56 (R u52 Z2648 52) 56),Z3863⟩,⟨Z499,(R (R Z1628 u28 28) u64 64),(R u57 Z2926 57),Z3952⟩,⟨(R u1 Z817 1),(R u37 Z1913 37),Z3328,Z4040⟩,⟨Z1067,Z2332,Z3612,Z4114⟩⟩,⟨⟨(R u7 Z316 7),Z1469,(R u37 Z2712 37),Z3885⟩,⟨Z599,Z1712,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3970 u14 14)⟩,⟨(R u90 Z899 90),(R u56 Z2028 56),Z3390,Z4057⟩,⟨(R Z1128 u94 94),Z2375,Z3665,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4159,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1187,Z2432,Z3753⟩,⟨(R u7 Z343 7),Z1558,Z2796,Z3920⟩,⟨(R u7 Z723 7),(R u52 Z1834 52),(R (R (R Z3207 u94 94) u122 122) u125 125),Z3992⟩,⟨Z956,(R (R Z2193 u44 44) u59 59),Z3491,Z4080⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1232 u120 120),(R u52 Z2557 52),Z3828⟩,⟨(R u90 (R u74 Z472 74) 90),Z1589,(R u56 Z2862 56),(R Z3939 u14 14)⟩,⟨(R Z782 u14 14),(R u101 Z1896 101),Z3302,Z4010⟩,⟨Z1023,Z2273,Z3577,Z4100⟩⟩,⟨⟨Z189,Z1428,(R u56 (R u52 Z2654 52) 56),Z3873⟩,⟨Z515,Z1637,(R u123 (R u121 Z3026 121) 123),Z3957⟩,⟨(R u65 Z849 65),(R u101 Z1939 101),Z3351,Z4044⟩,⟨Z1087,Z2343,Z3616,Z4118⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1495 u89 89) u94 94) u125 125),(R u101 Z2729 101),(R Z3897 u14 14)⟩,⟨Z629,Z1749,(R u57 Z3110 57),(R Z3974 u14 14)⟩,⟨(R u90 Z904 90),(R Z2061 u120 120),Z3425,Z4062⟩,⟨(R u7 Z1139 7),Z2385,Z3690,Z4137⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4166,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u56 Z1197 56),Z2439,Z3758⟩,⟨(R u71 Z363 71),Z1563,(R Z2802 u120 120),Z3924⟩,⟨(R u71 Z742 71),(R Z1868 u116 116),(R (R Z3232 u59 59) u64 64),Z3997⟩,⟨Z969,(R Z2218 u105 105),Z3506,Z4086⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1251 57),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3835⟩,⟨(R u90 (R u74 Z482 74) 90),Z1594,(R u56 Z2869 56),Z3944⟩,⟨Z794,(R u101 (R Z1904 u69 69) 101),(R Z3312 u120 120),Z4015⟩,⟨(R Z1049 u5 5),(R u37 Z2291 37),Z3591,Z4104⟩⟩,⟨⟨Z290,(R u90 Z1434 90),(R u56 (R u52 Z2659 52) 56),Z3877⟩,⟨Z546,(R Z1658 u94 94),(R u123 (R u121 Z3036 121) 123),(R Z3961 u14 14)⟩,⟨Z876,(R u37 (R u7 Z1973 7) 37),Z3373,Z4049⟩,⟨Z1101,Z2359,Z3620,Z4122⟩⟩,⟨⟨(R u71 Z330 71),Z1502,Z2753,Z3901⟩,⟨(R Z647 u69 69),Z1760,(R u57 Z3117 57),(R Z3979 u14 14)⟩,⟨(R u90 Z908 90),(R u57 Z2076 57),Z3433,Z4066⟩,⟨(R u7 Z1148 7),Z2394,Z3710,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4150,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1169 71),Z2408,Z3724⟩,⟨(R u7 Z335 7),(R (R Z1525 u14 14) u26 26),(R u56 Z2767 56),Z3908⟩,⟨(R u74 Z696 74),Z1817,Z3178,Z3985⟩,⟨Z926,(R (R (R Z2141 u10 10) u44 44) u58 58),Z3446,Z4071⟩⟩,⟨⟨(R u1 Z45 1),Z1210,Z2482,Z3764⟩,⟨Z386,Z1571,(R u56 Z2811 56),Z3930⟩,⟨Z768,(R u37 Z1880 37),(R Z3261 u125 125),Z4003⟩,⟨(R u52 Z980 52),Z2261,Z3528,Z4091⟩⟩,⟨⟨Z158,(R (R Z1363 u28 28) u59 59),Z2606,Z3860⟩,⟨Z493,Z1608,(R u57 Z2923 57),Z3949⟩,⟨Z804,(R u37 Z1910 37),Z3321,Z4037⟩,⟨Z1058,(R (R Z2325 u105 105) u125 125),Z3603,Z4109⟩⟩,⟨⟨(R u7 Z305 7),Z1440,(R u56 (R u52 Z2666 52) 56),Z3882⟩,⟨(R (R Z571 u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),(R u123 (R u121 Z3041 121) 123),(R Z3967 u14 14)⟩,⟨Z894,(R u101 (R u71 Z2000 71) 101),Z3385,Z4054⟩,⟨(R Z1124 u94 94),Z2370,Z3651,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4155,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1175 71),Z2414,Z3746⟩,⟨(R u7 Z340 7),Z1555,Z2784,Z3914⟩,⟨(R u7 Z714 7),Z1822,(R (R Z3184 u58 58) u64 64),Z3989⟩,⟨Z947,Z2170,Z3473,Z4076⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1222,(R u57 Z2506 57),Z3823⟩,⟨(R u74 (R u65 Z418 65) 74),Z1582,(R Z2855 u120 120),Z3936⟩,⟨Z778,(R u101 Z1890 101),Z3296,Z4007⟩,⟨(R Z1019 u116 116),Z2269,Z3572,Z4097⟩⟩,⟨⟨Z186,(R Z1388 u89 89),(R u52 Z2650 52),Z3864⟩,⟨Z500,(R (R Z1629 u28 28) u64 64),(R u57 Z2927 57),Z3953⟩,⟨(R u1 Z823 1),(R u101 Z1932 101),Z3331,Z4041⟩,⟨(R Z1072 u69 69),Z2335,Z3613,Z4115⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1470,(R u37 Z2716 37),Z3886⟩,⟨(R (R Z620 u5 5) u14 14),Z1723,(R u123 Z3085 123),(R Z3971 u14 14)⟩,⟨(R u90 Z901 90),(R u56 Z2031 56),Z3395,Z4058⟩,⟨(R u7 Z1132 7),Z2377,Z3666,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4160,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u56 Z1191 56),Z2434,Z3754⟩,⟨(R u7 Z344 7),Z1559,Z2797,Z3921⟩,⟨(R u7 Z725 7),Z1859,(R (R (R Z3209 u94 94) u122 122) u125 125),Z3993⟩,⟨Z958,(R (R Z2194 u44 44) u59 59),Z3501,Z4083⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1233 u120 120),(R Z2566 u58 58),Z3829⟩,⟨(R u90 (R u74 Z476 74) 90),Z1590,(R u56 Z2863 56),Z3940⟩,⟨Z785,(R u101 Z1898 101),Z3303,Z4011⟩,⟨Z1041,Z2276,Z3578,Z4101⟩⟩,⟨⟨Z247,(R u90 Z1431 90),(R u52 Z2655 52),Z3874⟩,⟨Z519,Z1639,(R u123 (R u121 Z3027 121) 123),Z3958⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1941 101),Z3352,Z4045⟩,⟨Z1098,Z2346,Z3617,Z4119⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z1496 u89 89) u94 94) u125 125),(R u101 Z2736 101),(R Z3898 u14 14)⟩,⟨Z631,Z1750,(R u57 Z3111 57),(R Z3975 u14 14)⟩,⟨(R u90 Z905 90),(R u57 Z2067 57),Z3427,Z4063⟩,⟨(R u7 Z1141 7),Z2388,Z3696,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4167,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1199,(R (R Z2456 u44 44) u64 64),Z3759⟩,⟨(R u71 Z364 71),Z1565,(R Z2803 u120 120),Z3925⟩,⟨(R u71 Z745 71),(R Z1869 u116 116),(R (R Z3233 u59 59) u64 64),Z3998⟩,⟨Z970,Z2254,Z3510,Z4087⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u90 (R u74 Z1328 74) 90),(R (R Z2592 u113 113) u122 122),Z3841⟩,⟨(R u90 (R u74 Z483 74) 90),Z1595,(R u56 (R u52 Z2872 52) 56),Z3945⟩,⟨Z795,Z1905,(R Z3314 u120 120),Z4016⟩,⟨Z1050,Z2299,Z3596,Z4105⟩⟩,⟨⟨Z293,(R u90 Z1435 90),(R u56 (R u52 Z2660 52) 56),Z3878⟩,⟨Z551,Z1659,(R u123 (R u121 Z3037 121) 123),(R Z3963 u14 14)⟩,⟨Z877,(R u37 (R u7 Z1974 7) 37),Z3375,Z4050⟩,⟨Z1105,Z2365,Z3632,Z4123⟩⟩,⟨⟨(R u71 Z331 71),Z1504,(R u56 Z2755 56),Z3902⟩,⟨(R u74 Z679 74),Z1763,(R u57 Z3118 57),Z3980⟩,⟨(R u90 Z910 90),(R u57 Z2080 57),Z3434,Z4067⟩,⟨(R u7 Z1149 7),Z2401,Z3716,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4151,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1171 71),Z2409,Z3733⟩,⟨(R u7 Z336 7),(R (R Z1526 u14 14) u26 26),(R u56 Z2768 56),Z3910⟩,⟨(R Z702 u94 94),Z1818,(R (R Z3179 u58 58) u64 64),Z3986⟩,⟨Z935,(R (R (R Z2143 u10 10) u44 44) u58 58),Z3449,Z4072⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),Z1213,Z2483,Z3776⟩,⟨Z387,Z1572,(R u56 Z2815 56),Z3933⟩,⟨Z775,(R u37 Z1885 37),Z3291,Z4004⟩,⟨Z982,Z2263,Z3530,Z4092⟩⟩,⟨⟨Z159,(R (R Z1364 u28 28) u59 59),Z2613,Z3861⟩,⟨Z496,Z1609,(R u57 Z2924 57),Z3950⟩,⟨Z811,(R u37 Z1911 37),Z3322,Z4038⟩,⟨Z1060,Z2329,Z3604,Z4111⟩⟩,⟨⟨(R u7 Z306 7),Z1445,(R u37 Z2703 37),Z3883⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R u123 Z3050 123),(R Z3968 u14 14)⟩,⟨(R u90 Z895 90),Z2011,Z3386,Z4055⟩,⟨(R Z1126 u94 94),Z2371,Z3661,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4156,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1182,Z2420,Z3750⟩,⟨(R u7 Z341 7),Z1556,Z2786,Z3916⟩,⟨(R u7 Z716 7),(R u52 Z1824 52),Z3198,Z3990⟩,⟨Z948,Z2185,Z3475,Z4077⟩⟩,⟨⟨Z88,Z1225,Z2541,Z3826⟩,⟨(R u65 Z424 65),Z1583,(R Z2856 u120 120),Z3937⟩,⟨(R Z779 u14 14),(R u101 Z1891 101),Z3297,Z4008⟩,⟨(R Z1020 u116 116),Z2271,Z3574,Z4098⟩⟩,⟨⟨Z187,(R u90 Z1422 90),(R u56 (R u52 Z2652 52) 56),Z3866⟩,⟨Z503,(R (R Z1631 u28 28) u64 64),(R u57 Z2928 57),Z3954⟩,⟨Z833,(R u101 Z1934 101),Z3335,Z4042⟩,⟨(R Z1075 u69 69),Z2340,Z3614,Z4116⟩⟩,⟨⟨(R u71 Z319 71),Z1473,(R u37 Z2719 37),Z3895⟩,⟨(R (R Z621 u5 5) u14 14),Z1729,(R (R Z3104 u116 116) u122 122),(R Z3972 u14 14)⟩,⟨Z902,Z2033,Z3401,Z4059⟩,⟨(R u7 Z1135 7),Z2382,Z3670,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4161,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1193,Z2435,Z3756⟩,⟨Z360,Z1560,Z2798,Z3922⟩,⟨(R u71 Z739 71),(R Z1865 u116 116),(R (R Z3210 u94 94) u122 122),Z3994⟩,⟨Z964,(R (R Z2195 u44 44) u59 59),Z3503,Z4084⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1248 57),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3830⟩,⟨(R u90 (R u74 Z478 74) 90),Z1591,(R u56 (R u52 Z2865 52) 56),Z3941⟩,⟨Z787,(R u101 Z1899 101),Z3306,Z4012⟩,⟨(R Z1044 u5 5),(R u37 Z2278 37),Z3579,Z4102⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u90 Z1432 90),(R u52 Z2657 52),Z3875⟩,⟨Z540,(R Z1654 u94 94),(R u123 (R u121 Z3028 121) 123),Z3959⟩,⟨Z864,(R u37 (R u7 Z1962 7) 37),Z3353,Z4047⟩,⟨Z1099,(R Z2353 u14 14),Z3618,Z4120⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1497 u94 94) u125 125),(R u101 Z2742 101),Z3899⟩,⟨Z635,Z1752,(R u57 Z3112 57),(R Z3977 u14 14)⟩,⟨Z906,(R u57 Z2070 57),Z3430,Z4064⟩,⟨(R u7 Z1143 7),Z2389,Z3707,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u56 Z1200 56),(R (R Z2458 u44 44) u64 64),Z3760⟩,⟨(R u71 Z365 71),Z1566,Z2806,Z3926⟩,⟨(R u71 Z746 71),(R u37 Z1873 37),(R (R Z3234 u59 59) u64 64),Z4000⟩,⟨Z971,Z2255,Z3512,Z4088⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z2593 u116 116) u122 122),Z3854⟩,⟨(R u90 (R u74 Z485 74) 90),Z1604,(R u56 Z2875 56),Z3946⟩,⟨Z798,(R u37 Z1906 37),(R Z3315 u120 120),Z4034⟩,⟨Z1051,(R u101 Z2304 101),Z3598,Z4106⟩⟩,⟨⟨(R Z295 u69 69),(R u90 Z1436 90),(R u52 Z2662 52),Z3879⟩,⟨(R (R Z567 u10 10) u28 28),(R u37 (R u1 Z1666 1) 37),(R u123 (R u121 Z3038 121) 123),(R Z3964 u14 14)⟩,⟨(R Z888 u26 26),(R u101 (R u71 Z1988 71) 101),Z3380,Z4051⟩,⟨Z1106,Z2366,Z3635,Z4126⟩⟩,⟨⟨(R u71 Z332 71),Z1509,Z2758,Z3905⟩,⟨(R u74 Z683 74),Z1765,(R u57 Z3123 57),Z3982⟩,⟨Z917,Z2117,Z3437,Z4068⟩,⟨(R u71 Z1161 71),Z2404,Z3718,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4152,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1172 71),Z2411,Z3739⟩,⟨(R u7 Z338 7),Z1553,Z2771,Z3912⟩,⟨(R u7 Z707 7),Z1819,(R (R Z3180 u58 58) u64 64),Z3987⟩,⟨Z940,(R u74 Z2158 74),Z3469,Z4073⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),Z1219,Z2484,Z3801⟩,⟨(R u1 Z398 1),Z1579,Z2817,Z3934⟩,⟨Z776,(R u37 (R Z1888 u5 5) 37),Z3293,Z4005⟩,⟨(R Z991 u28 28),Z2266,Z3531,Z4093⟩⟩,⟨⟨Z161,(R (R Z1365 u28 28) u59 59),(R (R Z2643 u113 113) u116 116),Z3862⟩,⟨Z497,Z1614,(R u57 Z2925 57),Z3951⟩,⟨(R u1 Z814 1),(R u37 Z1912 37),Z3324,Z4039⟩,⟨Z1064,Z2330,Z3610,Z4112⟩⟩,⟨⟨(R u7 Z315 7),Z1447,(R u37 Z2710 37),Z3884⟩,⟨(R u74 Z583 74),(R u101 (R u65 Z1698 65) 101),Z3052,(R Z3969 u14 14)⟩,⟨Z897,(R u56 Z2025 56),Z3388,Z4056⟩,⟨(R Z1127 u94 94),Z2374,Z3663,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4157,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1184,Z2424,Z3752⟩,⟨(R u7 Z342 7),Z1557,Z2788,Z3919⟩,⟨(R u7 Z722 7),(R u52 Z1830 52),(R (R (R Z3206 u94 94) u122 122) u125 125),Z3991⟩,⟨Z952,(R (R Z2191 u44 44) u59 59),Z3477,Z4078⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1231 u120 120),(R u52 Z2553 52),Z3827⟩,⟨(R u90 (R u74 Z469 74) 90),Z1588,(R u56 (R u52 Z2860 52) 56),Z3938⟩,⟨(R Z780 u14 14),(R u101 Z1892 101),Z3300,Z4009⟩,⟨(R Z1021 u116 116),Z2272,Z3575,Z4099⟩⟩,⟨⟨Z188,(R u90 Z1424 90),(R u56 (R u52 Z2653 52) 56),Z3868⟩,⟨Z512,(R (R Z1632 u28 28) u64 64),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3955⟩,⟨(R u65 Z843 65),(R u101 Z1937 101),Z3339,Z4043⟩,⟨Z1076,Z2341,Z3615,Z4117⟩⟩,⟨⟨(R u71 Z320 71),Z1487,Z2722,Z3896⟩,⟨Z628,Z1735,(R u57 Z3106 57),(R Z3973 u14 14)⟩,⟨Z903,Z2055,Z3424,Z4060⟩,⟨(R u7 Z1137 7),Z2383,Z3689,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4165,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1196,Z2437,Z3757⟩,⟨(R u71 Z361 71),Z1562,Z2799,Z3923⟩,⟨(R u71 Z740 71),(R Z1867 u116 116),Z3211,Z3996⟩,⟨Z968,(R Z2196 u59 59),Z3505,Z4085⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1250 57),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3833⟩,⟨(R u90 (R u74 Z480 74) 90),Z1592,(R u56 (R u52 Z2866 52) 56),Z3943⟩,⟨Z788,(R u101 Z1901 101),Z3309,Z4014⟩,⟨(R Z1046 u5 5),(R u37 Z2285 37),Z3589,Z4103⟩⟩,⟨⟨Z287,(R u90 Z1433 90),(R u56 (R u52 Z2658 52) 56),Z3876⟩,⟨Z541,(R Z1655 u94 94),(R u123 (R u121 Z3029 121) 123),(R Z3960 u14 14)⟩,⟨Z865,(R u37 (R u7 Z1971 7) 37),Z3372,Z4048⟩,⟨Z1100,Z2358,Z3619,Z4121⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2748 u113 113) u125 125),Z3900⟩,⟨Z644,Z1754,(R u57 Z3116 57),(R Z3978 u14 14)⟩,⟨(R u90 Z907 90),(R u57 Z2074 57),Z3432,Z4065⟩,⟨(R u7 Z1146 7),Z2392,Z3708,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 Z1202 56),(R (R Z2460 u44 44) u64 64),Z3762⟩,⟨(R u71 Z367 71),Z1568,(R u56 Z2808 56),Z3927⟩,⟨Z758,(R u37 Z1875 37),(R (R Z3236 u59 59) u64 64),Z4001⟩,⟨Z973,Z2257,Z3524,Z4089⟩⟩,⟨⟨Z141,Z1341,Z2594,Z3858⟩,⟨(R u90 (R u74 Z486 74) 90),Z1605,(R u56 (R u52 Z2878 52) 56),Z3947⟩,⟨Z799,(R u37 Z1907 37),Z3318,Z4035⟩,⟨Z1054,(R u101 Z2311 101),Z3599,Z4107⟩⟩,⟨⟨(R Z296 u69 69),Z1438,(R u56 (R u52 Z2664 52) 56),Z3880⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),(R u123 (R u121 Z3039 121) 123),(R Z3965 u14 14)⟩,⟨Z891,(R u101 (R u71 Z1997 71) 101),Z3382,Z4052⟩,⟨Z1121,Z2367,Z3644,Z4127⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1515,Z2762,Z3906⟩,⟨(R u74 Z685 74),Z1773,(R u57 Z3124 57),Z3983⟩,⟨Z919,(R (R Z2138 u44 44) u58 58),Z3439,Z4069⟩,⟨(R u71 Z1163 71),Z2406,Z3719,Z4147⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
