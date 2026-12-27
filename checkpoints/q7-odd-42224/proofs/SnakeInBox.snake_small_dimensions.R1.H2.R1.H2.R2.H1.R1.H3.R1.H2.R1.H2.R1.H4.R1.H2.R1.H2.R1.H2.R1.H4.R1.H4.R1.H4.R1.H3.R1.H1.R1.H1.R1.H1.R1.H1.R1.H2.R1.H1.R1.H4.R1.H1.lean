import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2446896 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408231) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 17047715966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1630279) (lf 136904835916005)) (node (node (lf 385041) (lf 15435874311) (lf 385041) (lf 385041)) (lf 129205167055019) (lf 101553901283135817486237712) (lf 13577312605488510992432)) (node (node (lf 117108257235091) (lf 102266661453876) (lf 117108257235091) (lf 117108257235091)) (lf 3959873587) (lf 136903762026649) (lf 2089209)) (node (node (lf 102814874558611) (lf 17047249022) (lf 102814874558611) (lf 102814874558611)) (lf 12685058221) (lf 1585320401323032608) (lf 3359031))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (lf 12148121765) (lf 876621) (lf 15906726059)) (node (node (lf 2214731785) (lf 13087473688) (lf 2214731785) (lf 2214731785)) (lf 130304007577741) (lf 14698569875) (lf 2056371)) (node (node (lf 7822230220957683957892) (lf 12214362166) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996881045) (lf 14967070931) (lf 3285391)) (node (node (lf 6936696433977169445004) (lf 15034081376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823216672799) (lf 15772442787) (lf 3408201))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (lf 15503515811) (lf 6241787981) (lf 139104127639725)) (node (node (lf 1812111379) (lf 102265050841116) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 121510599237829) (lf 16980599019)) (node (node (lf 118209782210711) (lf 12482838586) (lf 118209782210711) (lf 118209782210711)) (lf 104465887019174) (lf 139103053766869) (lf 3260687)) (node (node (lf 14966579355) (lf 126458065109076) (lf 14966579355) (lf 14966579355)) (lf 12819341473) (lf 1062977070778040516) (lf 3375445))) (node (node (node (lf 684626317392527492) (lf 12214919222) (lf 684626317392527492) (lf 684626317392527492)) (lf 127554490237064) (lf 647239) (lf 62129856897071)) (node (node (lf 29138736029715) (lf 100067101294636) (lf 29138736029715) (lf 29138736029715)) (lf 11879702701) (lf 119311441649815) (lf 16980353213)) (node (node (lf 88520954912905) (lf 14228676692) (lf 88520954912905) (lf 88520954912905)) (lf 7010609527555859234970) (lf 105784551419033653416149022) (lf 3359011)) (node (node (lf 10805813401) (lf 16913268832) (lf 10805813401) (lf 10805813401)) (lf 1613893) (lf 1071984270166999238) (lf 3342687)))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 1335429) (lf 1335429)) (lf 55528894275619) (lf 98531217821735768159698950) (lf 16175145189)) (node (node (lf 647215) (lf 16643981319) (lf 647215) (lf 647215)) (lf 1053944578930204834) (lf 1728595) (lf 16175194345)) (node (node (lf 86321931657349) (lf 12080242740) (lf 86321931657349) (lf 86321931657349)) (lf 12550840499) (lf 1117015867454570648) (lf 2072825)) (node (node (lf 120409073868947) (lf 14362001480) (lf 120409073868947) (lf 120409073868947)) (lf 16980091053) (lf 1859683) (lf 3440955))) (node (node (node (lf 10000343173) (lf 3391859) (lf 10000343173) (lf 10000343173)) (lf 15369412773) (lf 12175328519692063703106) (lf 16846250155)) (node (node (lf 5436088337) (lf 116558433779736) (lf 5436088337) (lf 5436088337)) (lf 6936768500368374268044) (lf 46734814781461) (lf 137454121795762)) (node (node (lf 47832446984211) (lf 13893025846) (lf 47832446984211) (lf 47832446984211)) (lf 846776247694688404) (lf 16846119067) (lf 3416479)) (node (node (lf 8117414155484147122316) (lf 15436734566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12819325087) (lf 57731139264549) (lf 3539273))) (node (node (node (lf 1237127) (lf 3473791) (lf 1237127) (lf 1237127)) (lf 127005875298467) (lf 100344827939109294114897932) (lf 139104127590573)) (node (node (lf 10134659219) (lf 10469629980) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 990910679573217476) (lf 17114816731)) (node (node (lf 1253401) (lf 117660227125306) (lf 1253401) (lf 1253401)) (lf 3691421721) (lf 139103053717709) (lf 3424531)) (node (node (lf 8191210140627843104918) (lf 139652204838996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1548465) (lf 1062977070777794724) (lf 3490133))) (node (node (node (lf 42334217805837) (lf 1597575) (lf 42334217805837) (lf 42334217805837)) (lf 32438747504683) (lf 1695943) (lf 110620845065368920025317422)) (node (node (lf 46732801122323) (lf 11543314476) (lf 46732801122323) (lf 46732801122323)) (lf 1450157) (lf 999917878962176150) (lf 69827243663423)) (node (node (lf 972865490711134356) (lf 15033983072) (lf 972865490711134356) (lf 972865490711134356)) (lf 9224218816401005428890) (lf 122610245099679) (lf 3211559)) (node (node (lf 15100813465) (lf 136354743648356) (lf 15100813465) (lf 15100813465)) (lf 55530236715013) (lf 1071983720075411622) (lf 3473761)))) (node (node (node (node (lf 1335443) (lf 3211631) (lf 1335443) (lf 1335443)) (lf 55528894275589) (lf 44535120453701) (lf 1925227)) (node (node (lf 1433745) (lf 17046683655) (lf 1433745) (lf 1433745)) (lf 59926672416811) (lf 6107619411) (lf 1007699)) (node (node (lf 117108257235077) (lf 123157382692916) (lf 117108257235077) (lf 117108257235077)) (lf 12282388643) (lf 8255152219) (lf 2040033)) (node (node (lf 1286173) (lf 16107044936) (lf 1286173) (lf 1286173)) (lf 139100905971869) (lf 7181492323) (lf 3547567))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (lf 125906229436549) (lf 1925325) (lf 62129722712109)) (node (node (lf 10805715085) (lf 126454038577176) (lf 10805715085) (lf 10805715085)) (lf 8707709974640019669132) (lf 1531270608053633044) (lf 16712007896)) (node (node (lf 87421443301523) (lf 125356540198966) (lf 87421443301523) (lf 87421443301523)) (lf 4228309015) (lf 53332555816989) (lf 3522821)) (node (node (lf 4228128799) (lf 16644694136) (lf 4228128799) (lf 4228128799)) (lf 17114325175) (lf 107598382910851810972958756) (lf 3260747))) (node (node (node (lf 40133315338245) (lf 10201653272) (lf 40133315338245) (lf 40133315338245)) (lf 11208532105) (lf 14832738501) (lf 9298240007368016167084)) (node (node (lf 10403111059) (lf 123155772080156) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 990910679573102740) (lf 9372081034554964132026)) (node (node (lf 2214797321) (lf 131953878499386) (lf 2214797321) (lf 2214797321)) (lf 1531963) (lf 8265136760400524181660) (lf 3490073)) (node (node (lf 53328528777241) (lf 131955757547606) (lf 53328528777241) (lf 53328528777241)) (lf 565315) (lf 61029942616135) (lf 3424599))) (node (node (node (lf 95118293082253) (lf 1695879) (lf 95118293082253) (lf 95118293082253)) (lf 58827831877675) (lf 53331750395977) (lf 9372026984762366017742)) (node (node (lf 46732801155093) (lf 123156845821996) (lf 46732801155093) (lf 46732801155093)) (lf 1450129) (lf 123709622509781) (lf 1720444884831944766)) (node (node (lf 1269787) (lf 15436636262) (lf 1269787) (lf 1269787)) (lf 12685107357) (lf 1843297) (lf 3178801)) (node (node (lf 6644080675) (lf 136354877866086) (lf 6644080675) (lf 6644080675)) (lf 97926090784102505085681668) (lf 57731273498697) (lf 3228003)))) (node (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (lf 15369281699) (lf 12101532530700077023240) (lf 109412288176133265261609002)) (node (node (lf 1695903) (lf 98966247473176) (lf 1695903) (lf 1695903)) (lf 59926672416781) (lf 14698586323) (lf 679987)) (node (node (lf 117110136348821) (lf 136351522422836) (lf 117110136348821) (lf 117110136348821)) (lf 6863008549520194945170) (lf 14967087323) (lf 3187075)) (node (node (lf 10477894764999764770828) (lf 14227767375) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 69823216705591) (lf 15772459235) (lf 3211591))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (lf 56628540203047) (lf 1925339) (lf 62129722466349)) (node (node (lf 11879587985) (lf 139648178307096) (lf 11879587985) (lf 11879587985)) (lf 7449485359) (lf 119311307530437) (lf 8523833403)) (node (node (lf 118208171548823) (lf 16912924726) (lf 118208171548823) (lf 118208171548823)) (lf 105015642841239) (lf 53332555702301) (lf 3227913)) (node (node (lf 10805829783) (lf 17047347326) (lf 10805829783) (lf 10805829783)) (lf 140200551833775) (lf 128108474425541) (lf 3457357))) (node (node (node (lf 9740205138888510980100) (lf 11543830572) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879620745) (lf 14832738445) (lf 1957999)) (node (node (lf 14161240211) (lf 136349911810076) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 1540278906820018198) (lf 139105067180253)) (node (node (lf 119307280507029) (lf 1597512) (lf 119307280507029) (lf 119307280507029)) (lf 11585104751532957843482) (lf 69825498701915) (lf 3391773)) (node (node (lf 88521357631641) (lf 125359358771296) (lf 88521357631641) (lf 88521357631641)) (lf 1614019) (lf 13208337187768711561254) (lf 3359067))) (node (node (node (lf 112711552966797) (lf 15033171975) (lf 112711552966797) (lf 112711552966797)) (lf 102815948431523) (lf 62128917192777) (lf 1974385)) (node (node (lf 46732801122309) (lf 136350985551916) (lf 46732801122309) (lf 46732801122309)) (lf 3691421747) (lf 123709622509721) (lf 17114587327)) (node (node (lf 10404224882845128286226) (lf 16644595832) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100906021045) (lf 53332555735073) (lf 3391797)) (node (node (lf 12013838499) (lf 16913399920) (lf 12013838499) (lf 12013838499)) (lf 125907840311429) (lf 66528037642341) (lf 3457381))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351717) (lf 56630687899719) (lf 15638257893)) (node (node (lf 647185) (lf 15436144742) (lf 647185) (lf 647185)) (lf 129205167022243) (lf 123709085556881) (lf 13577312605488242360368)) (node (node (lf 99516339626131) (lf 12080144436) (lf 99516339626131) (lf 99516339626131)) (lf 3959840803) (lf 136904298930329) (lf 2089201)) (node (node (lf 120409073885339) (lf 647240) (lf 120409073885339) (lf 120409073885339)) (lf 12685058205) (lf 123709890961617) (lf 3424567))) (node (node (node (lf 4630814725) (lf 3506545) (lf 4630814725) (lf 4630814725)) (lf 11611185285) (lf 745551) (lf 16846282987)) (node (node (lf 3288473609) (lf 10201137176) (lf 3288473609) (lf 3288473609)) (lf 103915460010125) (lf 8043744303020015894674) (lf 1859795)) (node (node (lf 1237015) (lf 13087719478) (lf 1237015) (lf 1237015)) (lf 103366241173668) (lf 16846151899) (lf 3293443)) (node (node (lf 8117288054694580748428) (lf 15301640271) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11732412989545260630046) (lf 8634112179769926238370) (lf 3424585))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (lf 12282355879) (lf 6241755205) (lf 139104396091621)) (node (node (lf 5570207763) (lf 10469531676) (lf 5570207763) (lf 5570207763)) (lf 7449600047) (lf 121510599237781) (lf 16980599003)) (node (node (lf 6715326495144419672198) (lf 12482895930) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104465887019158) (lf 121510733455517) (lf 3293455)) (node (node (lf 12819095703) (lf 131955623329876) (lf 12819095703) (lf 12819095703)) (lf 1564861) (lf 1062977070778040484) (lf 3391829))) (node (node (node (lf 1155085) (lf 12482723847) (lf 1155085) (lf 1155085)) (lf 127555161342088) (lf 778319) (lf 69826572574767)) (node (node (lf 46730922074131) (lf 102266124582956) (lf 46730922074131) (lf 46730922074131)) (lf 1450159) (lf 118211661586583) (lf 1139548160517701820)) (node (node (lf 119307817394325) (lf 14362001475) (lf 119307817394325) (lf 119307817394325)) (lf 9224227824150620029098) (lf 105785658223678075989245982) (lf 3178789)) (node (node (lf 10805813393) (lf 139653010145376) (lf 10805813393) (lf 10805813393)) (lf 46734412161093) (lf 1071984270166999206) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3359083) (lf 1597573) (lf 1597573)) (lf 29140078338053) (lf 963883583311200390) (lf 16712016101)) (node (node (lf 9961593105864873607174) (lf 16644104312) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944579064422562) (lf 5839167571) (lf 16175194289)) (node (node (lf 99516339658901) (lf 13893009460) (lf 99516339658901) (lf 99516339658901)) (lf 12148170915) (lf 1117015867454554264) (lf 2072817)) (node (node (lf 981871590655615122) (lf 15033172040) (lf 981871590655615122) (lf 981871590655615122)) (lf 16980091037) (lf 6913040483) (lf 3522875))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (lf 15369281669) (lf 1695949) (lf 9224444023324234498218)) (node (node (lf 5436219409) (lf 117657945423896) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488486564) (lf 51132995510293) (lf 2039929)) (node (node (lf 47832447049751) (lf 116560447045686) (lf 47832447049751) (lf 47832447049751)) (lf 103366241058964) (lf 9224371956933029675162) (lf 3449251)) (node (node (lf 8117414157133615890572) (lf 16107044943) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 17114325179) (lf 59930162274341) (lf 3162443))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (lf 127005875364007) (lf 14027432133) (lf 130307497500845)) (node (node (lf 10403094675) (lf 13892812828) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 990910679573217428) (lf 17114816699)) (node (node (lf 2214797335) (lf 123157785346106) (lf 2214797335) (lf 2214797335)) (lf 8120623157) (lf 121510330736797) (lf 3277077)) (node (node (lf 1318945) (lf 123159664394326) (lf 1318945) (lf 1318945)) (lf 1548449) (lf 1892455) (lf 3539285))) (node (node (node (lf 86321394720901) (lf 589831) (lf 86321394720901) (lf 86321394720901)) (lf 58827026571307) (lf 1827023) (lf 110621361574202983892762670)) (node (node (lf 15944596496389) (lf 11543371820) (lf 15944596496389) (lf 15944596496389)) (lf 11879686289) (lf 972895731106496662) (lf 69826438225983)) (node (node (lf 972861642219094152) (lf 15301640259) (lf 972861642219094152) (lf 972861642219094152)) (lf 9224227823600260169882) (lf 8265145767599913156766) (lf 3309867)) (node (node (lf 8264866511433774596240) (lf 16913301604) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 55531042086981) (lf 1908841) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 10773132750418740527108) (lf 12101532530700077023300) (lf 7449976939)) (node (node (lf 1302663) (lf 17046757502) (lf 1302663) (lf 1302663)) (lf 24741897609229) (lf 5839151123) (lf 1007667)) (node (node (lf 117110136316053) (lf 125356405981236) (lf 117110136316053) (lf 117110136316053)) (lf 12282388627) (lf 8255168603) (lf 1974497)) (node (node (lf 18143888236565) (lf 16643981384) (lf 18143888236565) (lf 18143888236565)) (lf 139100905906333) (lf 6913024035) (lf 3178821))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (lf 8412526040113556504708) (lf 1925327) (lf 59930565189677)) (node (node (lf 10805715081) (lf 131951596797976) (lf 10805715081) (lf 10805715081)) (lf 8707709976289488437388) (lf 12544200348022960848916) (lf 2056315)) (node (node (lf 100615582834835) (lf 126456051843126) (lf 100615582834835) (lf 100615582834835)) (lf 34638307581975) (lf 51133398294557) (lf 3547567)) (node (node (lf 6375612447) (lf 2064463) (lf 6375612447) (lf 6375612447)) (lf 17114325151) (lf 13134550210374361710628) (lf 3342667))) (node (node (node (lf 40133852209157) (lf 10469212167) (lf 40133852209157) (lf 40133852209157)) (lf 15637733541) (lf 15906480325) (lf 8855504637150434525356)) (node (node (lf 12013723795) (lf 125354795368476) (lf 12013723795) (lf 12013723795)) (lf 16040452263) (lf 1761367) (lf 16980599021)) (node (node (lf 10330320810210796666888) (lf 136351925076026) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11584834533905444192282) (lf 9298167940976811278492) (lf 3522841)) (node (node (lf 53328528777233) (lf 136353804124246) (lf 53328528777233) (lf 53328528777233)) (lf 581699) (lf 61029808365639) (lf 3473751))) (node (node (node (lf 112710479126669) (lf 14227767303) (lf 112710479126669) (lf 112710479126669)) (lf 10994736874783114616866) (lf 62127843418185) (lf 8855513644349823500462)) (node (node (lf 29139004465157) (lf 125355869110316) (lf 29139004465157) (lf 29139004465157)) (lf 1974449) (lf 136903762043093) (lf 1720444884026638398)) (node (node (lf 32437673631771) (lf 16107044931) (lf 32437673631771) (lf 32437673631771)) (lf 16980091067) (lf 53332690051153) (lf 3211569)) (node (node (lf 87650737709102135901454371) (lf 16913317990) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 97926681079912863791333380) (lf 66528037642343) (lf 3375461)))) (node (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (lf 99517413499043) (lf 12101532530700077006856) (lf 16040960235)) (node (node (lf 1695919) (lf 100065759117336) (lf 1695919) (lf 1695919)) (lf 11068532859376786243596) (lf 14295916691) (lf 1666398938913718322)) (node (node (lf 117110136283269) (lf 16912908340) (lf 117110136283269) (lf 117110136283269)) (lf 1482805) (lf 14832853203) (lf 3195139)) (node (node (lf 10478164980977407000588) (lf 14362001487) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 69823216705583) (lf 15369789603) (lf 3227975))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10846928735012479320070) (lf 1053962173398220994) (lf 59930162339885)) (node (node (lf 14027071633) (lf 94568469331996) (lf 14027071633) (lf 14027071633)) (lf 4228243499) (lf 119311307530389) (lf 8255266875)) (node (node (lf 118209782161559) (lf 139650191573046) (lf 118209782161559) (lf 118209782161559)) (lf 100617327796375) (lf 51132995575837) (lf 3162383)) (node (node (lf 12819112095) (lf 117661971955796) (lf 12819112095) (lf 12819112095)) (lf 140200551833759) (lf 130307497681093) (lf 3178833))) (node (node (node (lf 9731907717) (lf 12080021511) (lf 9731907717) (lf 9731907717)) (lf 15637717129) (lf 15906480269) (lf 62129856929895)) (node (node (lf 7748434236364146507923) (lf 16912711708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695688749) (lf 1540282755446259734) (lf 139105067180221)) (node (node (lf 88520954929289) (lf 1597519) (lf 88520954929289) (lf 88520954929289)) (lf 11585104749883086422042) (lf 69825498701911) (lf 3522845)) (node (node (lf 10805829789) (lf 126458870415456) (lf 10805829789) (lf 10805829789)) (lf 1630403) (lf 13208364209916567142438) (lf 3277149))) (node (node (node (lf 918820095555379332) (lf 15033491552) (lf 918820095555379332) (lf 918820095555379332)) (lf 129204227498147) (lf 53331750363153) (lf 62129722695761)) (node (node (lf 83417800140907063963435012) (lf 16912842796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959857203) (lf 136903762043033) (lf 1148555359906676926)) (node (node (lf 10404368998033204142098) (lf 2064451) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399599773) (lf 1585320401457348688) (lf 3473717)) (node (node (lf 15235063971) (lf 139654083887216) (lf 15235063971) (lf 15235063971)) (lf 125908377182341) (lf 62129454227529) (lf 3506533))))) (node (node (node (node (node (lf 1106053) (lf 3457383) (lf 1106053) (lf 1106053)) (lf 29140078338083) (lf 98530627489893313900199942) (lf 16175145191)) (node (node (lf 253959) (lf 16107044871) (lf 253959) (lf 253959)) (lf 1053937981860438178) (lf 1080987069898670284) (lf 13577312604388730732592)) (node (node (lf 117108525670547) (lf 13087703092) (lf 117108525670547) (lf 117108525670547)) (lf 3959840787) (lf 1117015867454570708) (lf 2089185)) (node (node (lf 102815008776339) (lf 1695816) (lf 102815008776339) (lf 102815008776339)) (lf 16980091061) (lf 15101272273) (lf 3359035))) (node (node (node (lf 78582687194285503361908741) (lf 3539313) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15369347237) (lf 876623) (lf 16040943787)) (node (node (lf 5435957257) (lf 10201194520) (lf 5435957257) (lf 5435957257)) (lf 130304812884133) (lf 1744981) (lf 1859763)) (node (node (lf 47830433718291) (lf 12214403126) (lf 47830433718291) (lf 47830433718291)) (lf 103366241173652) (lf 14967070875) (lf 3326211)) (node (node (lf 8117414157133615939732) (lf 15302516836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819325111) (lf 1876069) (lf 3457353))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (lf 15503581351) (lf 7315497029) (lf 139104396091597)) (node (node (lf 1812127763) (lf 13087506460) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 119311307415701) (lf 16980598971)) (node (node (lf 7895918115861830975622) (lf 13893058618) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 100617260679318) (lf 139103053766813) (lf 3326223)) (node (node (lf 14966579351) (lf 136353669906516) (lf 14966579351) (lf 14966579351)) (lf 1564849) (lf 1044961022799544484) (lf 3424597))) (node (node (node (lf 24740957921293) (lf 12483354682) (lf 24740957921293) (lf 24740957921293)) (lf 127555161325704) (lf 909391) (lf 69826438324327)) (node (node (lf 29139004465171) (lf 11543273516) (lf 29139004465171) (lf 29139004465171)) (lf 16174686383) (lf 122609976533143) (lf 2089087)) (node (node (lf 119307280490633) (lf 14362894422) (lf 119307280490633) (lf 119307280490633)) (lf 9224227824150620029082) (lf 123710025162911) (lf 3309861)) (node (node (lf 15100813469) (lf 126459138850916) (lf 15100813469) (lf 15100813469)) (lf 55530505183301) (lf 1044962122311188646) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3391851) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 1035941177349128326) (lf 16712081641)) (node (node (lf 1187975) (lf 2064391) (lf 1187975) (lf 1187975)) (lf 1417261) (lf 6107603027) (lf 16175145169)) (node (node (lf 117108525703317) (lf 116560312827956) (lf 117108525703317) (lf 117108525703317)) (lf 12148170899) (lf 1794139) (lf 2072801)) (node (node (lf 981886983952629915) (lf 15301640264) (lf 981886983952629915) (lf 981886983952629915)) (lf 103915996946589) (lf 7181475939) (lf 3277119))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (lf 99517413499013) (lf 1679555) (lf 1941613)) (node (node (lf 82209907429036952849055752) (lf 123155503644696) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8707655931444491223180) (lf 1531274456545771588) (lf 25233924200)) (node (node (lf 84023517438318590189256710) (lf 117659958689846) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1499191) (lf 1810525) (lf 3482023)) (node (node (lf 2214846491) (lf 16107823216) (lf 2214846491) (lf 2214846491)) (lf 12819292335) (lf 13134568226422340206660) (lf 3195211))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (lf 8486322024707295297670) (lf 14832771277) (lf 139104127393965)) (node (node (lf 12013707411) (lf 116558702215196) (lf 12013707411) (lf 12013707411)) (lf 12819226795) (lf 972894631594852500) (lf 16846250171)) (node (node (lf 2214797333) (lf 125356808634426) (lf 2214797333) (lf 2214797333)) (lf 8120623129) (lf 139103053717661) (lf 3326231)) (node (node (lf 53328528793629) (lf 125358687682646) (lf 53328528793629) (lf 53328528793629)) (lf 104466222547104) (lf 61029942616163) (lf 3359063))) (node (node (node (lf 95117487743109) (lf 1105992) (lf 95117487743109) (lf 95117487743109)) (lf 32438613270563) (lf 1958095) (lf 131407411994799)) (node (node (lf 29139004497941) (lf 116559775957036) (lf 29139004497941) (lf 29139004497941)) (lf 16174686381) (lf 999917878962077846) (lf 1720444884832075870)) (node (node (lf 972865490711134344) (lf 15302418532) (lf 972865490711134344) (lf 972865490711134344)) (lf 12685107381) (lf 9371954918371161129118) (lf 3375405)) (node (node (lf 1335331) (lf 139653278580836) (lf 1335331) (lf 1335331)) (lf 46734412128261) (lf 62129454243941) (lf 3514795)))) (node (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (lf 11611185315) (lf 12101424440460528091144) (lf 7449960547)) (node (node (lf 1433735) (lf 85772107743256) (lf 1433735) (lf 1433735)) (lf 59926403964965) (lf 102157552558725185994768402) (lf 811091)) (node (node (lf 99516339626117) (lf 126455917625396) (lf 99516339626117) (lf 99516339626117)) (lf 12550824099) (lf 6376087579) (lf 1144052860462170336)) (node (node (lf 51129505521691) (lf 2064456) (lf 51129505521691) (lf 51129505521691)) (lf 9298010295745849426076) (lf 106993846205060452603936802) (lf 3195205))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 1794243) (lf 62129722662989)) (node (node (lf 11879456905) (lf 136349643374616) (lf 11879456905) (lf 11879456905)) (lf 3288719399) (lf 1531274456545656852) (lf 8523833451)) (node (node (lf 118207768879251) (lf 131953610063926) (lf 118207768879251) (lf 118207768879251)) (lf 11437260579116744491030) (lf 53332555767885) (lf 3383707)) (node (node (lf 6375858207) (lf 2064591) (lf 6375858207) (lf 6375858207)) (lf 105015911309487) (lf 13134568226422339960868) (lf 3391821))) (node (node (node (lf 40133852274697) (lf 10470088732) (lf 40133852274697) (lf 40133852274697)) (lf 11879637129) (lf 13758931085) (lf 9298240007368015970476)) (node (node (lf 14161207443) (lf 126454307012636) (lf 14161207443) (lf 14161207443)) (lf 16040583343) (lf 1540282755446358086) (lf 16980599005)) (node (node (lf 88520954929301) (lf 16912957498) (lf 88520954929301) (lf 88520954929301)) (lf 11585104751532957909034) (lf 1826911) (lf 3195163)) (node (node (lf 53328528744465) (lf 16913186902) (lf 53328528744465) (lf 53328528744465)) (lf 680003) (lf 13208364209916567371846) (lf 3490135))) (node (node (node (lf 112711552868493) (lf 14228185172) (lf 112711552868493) (lf 112711552868493)) (lf 102816082665643) (lf 62128917192781) (lf 9372026984762365821102)) (node (node (lf 46731190509573) (lf 126455380754476) (lf 46731190509573) (lf 46731190509573)) (lf 16174686353) (lf 119311441764505) (lf 14093884496544365527102)) (node (node (lf 32437539397651) (lf 16107724912) (lf 32437539397651) (lf 32437539397651)) (lf 103916399665325) (lf 53332690051105) (lf 3326257)) (node (node (lf 11208532131) (lf 139653412798566) (lf 11208532131) (lf 11208532131)) (lf 125908377247941) (lf 62129454243913) (lf 3391845)))) (node (node (node (node (lf 4630585349) (lf 3441009) (lf 4630585349) (lf 4630585349)) (lf 125905692565667) (lf 647245) (lf 15906726115)) (node (node (lf 927837191354318982) (lf 102264782405656) (lf 927837191354318982) (lf 927837191354318982)) (lf 103915460059301) (lf 14698602707) (lf 2056419)) (node (node (lf 6641530511650192507012) (lf 139650057355316) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557072917) (lf 16846135515) (lf 3227907)) (node (node (lf 10478164982626875768844) (lf 14362992726) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 69823216705567) (lf 15772475619) (lf 3342663))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 11745419427) (lf 1679437) (lf 139104127639781)) (node (node (lf 7674638256168252833928) (lf 98966515908636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468971) (lf 121510330785941) (lf 8255135803)) (node (node (lf 100615985488019) (lf 12482797626) (lf 100615985488019) (lf 100615985488019)) (lf 105015642742935) (lf 12839352759550854397980) (lf 3211535)) (node (node (lf 10671579287) (lf 123159530176596) (lf 10671579287) (lf 10671579287)) (lf 9371806279240076607646) (lf 130307766132933) (lf 3227987))) (node (node (node (lf 10268778629) (lf 12080701492) (lf 10268778629) (lf 10268778629)) (lf 96768164659336) (lf 8707854109071898083468) (lf 69826572574827)) (node (node (lf 1220629) (lf 139648446742556) (lf 1220629) (lf 1220629)) (lf 62125695672337) (lf 119311441748167) (lf 16980484317)) (node (node (lf 119307817394327) (lf 1695939) (lf 119307817394327) (lf 119307817394327)) (lf 94905178124557991190806554) (lf 53332690001951) (lf 3178785)) (node (node (lf 10805829785) (lf 131956428636256) (lf 10805829785) (lf 10805829785)) (lf 1728707) (lf 128108608413863) (lf 3277151))) (node (node (node (lf 918828891648401540) (lf 15301640199) (lf 918828891648401540) (lf 918828891648401540)) (lf 129205167038635) (lf 62127843385361) (lf 62129454063665)) (node (node (lf 86321931657363) (lf 139649520484396) (lf 86321931657363) (lf 86321931657363)) (lf 3557187619) (lf 136904298930389) (lf 2089213)) (node (node (lf 10404369013426501148690) (lf 2064579) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100906021037) (lf 1585320401457348640) (lf 3506485)) (node (node (lf 11476983971) (lf 16913465464) (lf 11476983971) (lf 11476983971)) (lf 954875284410613892) (lf 66527500738633) (lf 3539301))))) (node (node (node (node (node (lf 1204357) (lf 3506535) (lf 1204357) (lf 1204357)) (lf 55528357404707) (lf 98531217785703672605851654) (lf 16712016103)) (node (node (lf 647199) (lf 16107233392) (lf 647199) (lf 647199)) (lf 1053944579064430763) (lf 1080978823360118928) (lf 16175194349)) (node (node (lf 117110136283283) (lf 12080185396) (lf 117110136283283) (lf 117110136283283)) (lf 12282405043) (lf 1008925627905638552) (lf 16980582641)) (node (node (lf 120409073901723) (lf 14227767368) (lf 120409073901723) (lf 120409073901723)) (lf 12684992669) (lf 8302034753247350751392) (lf 3391803))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (lf 12148056197) (lf 876635) (lf 15772442795)) (node (node (lf 3288604689) (lf 13892780056) (lf 3288604689) (lf 3288604689)) (lf 130303739076749) (lf 51132995625029) (lf 1728691)) (node (node (lf 47832447000599) (lf 12214460470) (lf 47832447000599) (lf 47832447000599)) (lf 99517749035156) (lf 14698569883) (lf 3350935)) (node (node (lf 8117414157133615939724) (lf 15435874383) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12819325103) (lf 57731139264581) (lf 3490121))) (node (node (node (lf 1122439) (lf 3441023) (lf 1122439) (lf 1122439)) (lf 15503646887) (lf 7315628109) (lf 139104127590605)) (node (node (lf 82814444134824463330082835) (lf 10469572636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819243183) (lf 121510330671253) (lf 17114816747)) (node (node (lf 7896026205551422750854) (lf 116560715481146) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 104465886920854) (lf 139103322218709) (lf 3490065)) (node (node (lf 14966841503) (lf 16913170516) (lf 14966841503) (lf 14966841503)) (lf 1564833) (lf 1062975421309026468) (lf 3473749))) (node (node (node (lf 24740957888517) (lf 1105987) (lf 24740957888517) (lf 24740957888517)) (lf 1400875) (lf 1712335) (lf 69826438291503)) (node (node (lf 46731190509587) (lf 13087637548) (lf 46731190509587) (lf 46731190509587)) (lf 16174686383) (lf 999917878962176198) (lf 69827243663455)) (node (node (lf 720660063086346376) (lf 15033172035) (lf 720660063086346376) (lf 720660063086346376)) (lf 9224227824150619963546) (lf 140202699612375) (lf 3162407)) (node (node (lf 10805780625) (lf 131956697071716) (lf 10805780625) (lf 10805780625)) (lf 55531042054213) (lf 1071984270166769830) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3441003) (lf 1335431) (lf 1335431)) (lf 55528357404677) (lf 8486466157489704943750) (lf 1117024664621465828)) (node (node (lf 1302673) (lf 2064519) (lf 1302673) (lf 1302673)) (lf 26941055131685) (lf 5704933395) (lf 1007715)) (node (node (lf 99516071190661) (lf 117659824472116) (lf 99516071190661) (lf 99516071190661)) (lf 12550856883) (lf 6376104027) (lf 2040049)) (node (node (lf 981886983952621714) (lf 15435874376) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100905971885) (lf 6778806307) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (lf 125906229502117) (lf 1794253) (lf 62129722712165)) (node (node (lf 9731940489) (lf 125354526933016) (lf 9731940489) (lf 9731940489)) (lf 8707709976289488486540) (lf 1531274456545771540) (lf 16712016089)) (node (node (lf 84023517546408279781031942) (lf 123157516910646) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405335) (lf 53332555817045) (lf 3514795)) (node (node (lf 2214846487) (lf 16643981391) (lf 2214846487) (lf 2214846487)) (lf 12819292319) (lf 13134568226422340206628) (lf 3244363))) (node (node (node (lf 1122313) (lf 10200743943) (lf 1122313) (lf 1122313)) (lf 11879637157) (lf 15906513101) (lf 9298240007368016167116)) (node (node (lf 14161191059) (lf 117658213859356) (lf 14161191059) (lf 14161191059)) (lf 16040452267) (lf 990909030104334484) (lf 16846119099)) (node (node (lf 1677893641) (lf 126456320278586) (lf 1677893641) (lf 1677893641)) (lf 8120606745) (lf 139103053652125) (lf 3473689)) (node (node (lf 53328528793625) (lf 126458199326806) (lf 53328528793625) (lf 53328528793625)) (lf 1597507) (lf 57731273482311) (lf 3408215))) (node (node (node (lf 112709673787525) (lf 1105999) (lf 112709673787525) (lf 112709673787525)) (lf 58826892337187) (lf 1712209) (lf 140203773452463)) (node (node (lf 46731190542357) (lf 117659287601196) (lf 46731190542357) (lf 46731190542357)) (lf 11879686289) (lf 999917328870719638) (lf 1720444884832075838)) (node (node (lf 972865490711117960) (lf 15435874371) (lf 972865490711117960) (lf 972865490711117960)) (lf 12685107373) (lf 9371950412022486253726) (lf 3391789)) (node (node (lf 2617548835) (lf 131956831289446) (lf 2617548835) (lf 2617548835)) (lf 55531042021381) (lf 66527500755045) (lf 3539297)))) (node (node (node (node (lf 873787397950718084) (lf 3342703) (lf 873787397950718084) (lf 873787397950718084)) (lf 12148056227) (lf 12101532526851584983048) (lf 7181459499)) (node (node (lf 1433759) (lf 94568200896536) (lf 1433759) (lf 1433759)) (lf 59926672416805) (lf 14430150867) (lf 811059)) (node (node (lf 117108525670533) (lf 131953475846196) (lf 117108525670533) (lf 117108525670533)) (lf 12550824083) (lf 104576584825608357357961242) (lf 3162371)) (node (node (lf 18143888187405) (lf 17046683720) (lf 18143888187405) (lf 18143888187405)) (lf 1564735) (lf 15504023779) (lf 3162439))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (lf 56628540137507) (lf 1925315) (lf 62129722662957)) (node (node (lf 14026940553) (lf 16912678936) (lf 14026940553) (lf 14026940553)) (lf 4228259887) (lf 121510599237843) (lf 8523833435)) (node (node (lf 100615985504407) (lf 136351656640566) (lf 100615985504407) (lf 100615985504407)) (lf 105015642841255) (lf 53332555767837) (lf 3211529)) (node (node (lf 10805829787) (lf 17046683727) (lf 10805829787) (lf 10805829787)) (lf 140200551866551) (lf 130307766132963) (lf 3440973))) (node (node (node (lf 9739988966106397196292) (lf 11543085063) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15637815463) (lf 15906611405) (lf 9298240007367613317292)) (node (node (lf 12013756563) (lf 131951865233436) (lf 12013756563) (lf 12013756563)) (lf 8781505959783715651750) (lf 1540282755446358038) (lf 16980598973)) (node (node (lf 84122774184073) (lf 139650460008506) (lf 84122774184073) (lf 84122774184073)) (lf 11585104751532957909018) (lf 53332690034775) (lf 3244315)) (node (node (lf 10625473221738958618640) (lf 139652339056726) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 811075) (lf 13208364209916567371814) (lf 3539287))) (node (node (node (lf 95118293049477) (lf 14362402902) (lf 95118293049477) (lf 95118293049477)) (lf 129204361732267) (lf 53331750395921) (lf 9372026984762097385646)) (node (node (lf 46732801187861) (lf 131952938975276) (lf 46732801187861) (lf 46732801187861)) (lf 1466419) (lf 136904298930391) (lf 17114718399)) (node (node (lf 50031738724379) (lf 16643981379) (lf 50031738724379) (lf 50031738724379)) (lf 103916399665309) (lf 53332689952801) (lf 3375413)) (node (node (lf 11476967587) (lf 136355548954736) (lf 11476967587) (lf 11476967587)) (lf 117111747289221) (lf 66527500755017) (lf 3424613)))) (node (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (lf 125906229436579) (lf 745549) (lf 16846266603)) (node (node (lf 1187857) (lf 10201096216) (lf 1187857) (lf 1187857)) (lf 130303739125901) (lf 14430134419) (lf 2056403)) (node (node (lf 7822122132367603810436) (lf 102266795671606) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1387137825643986964) (lf 14832853147) (lf 3252619)) (node (node (lf 121506572230805) (lf 15033172047) (lf 121506572230805) (lf 121506572230805)) (lf 69823216672815) (lf 15504007331) (lf 3375433))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (lf 12282290339) (lf 5436448837) (lf 130307900350637)) (node (node (lf 1204243) (lf 100066027552796) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 117112149942421) (lf 17114833147)) (node (node (lf 118209782145171) (lf 13087752250) (lf 118209782145171) (lf 118209782145171)) (lf 855784546461073558) (lf 139103322218715) (lf 3244303)) (node (node (lf 12819095707) (lf 125358553464916) (lf 12819095707) (lf 12819095707)) (lf 12819341489) (lf 130307497435301) (lf 3277139))) (node (node (node (lf 10268844169) (lf 12214255623) (lf 10268844169) (lf 10268844169)) (lf 127555161342116) (lf 663631) (lf 69826572574823)) (node (node (lf 15944596496403) (lf 98967589650476) (lf 15944596496403) (lf 15944596496403)) (lf 1369121227842879504) (lf 122610110881943) (lf 16980484285)) (node (node (lf 119307280507017) (lf 14227767363) (lf 119307280507017) (lf 119307280507017)) (lf 102816351084699) (lf 69825498701855) (lf 3277089)) (node (node (lf 88521223381137) (lf 136354475212896) (lf 88521223381137) (lf 88521223381137)) (lf 1859779) (lf 131407143526599) (lf 3318163))) (node (node (node (lf 918828892453707908) (lf 15301927012) (lf 918828892453707908) (lf 918828892453707908)) (lf 102816082649251) (lf 62128917192721) (lf 13577312605488510992464)) (node (node (lf 99516071190675) (lf 100067638165556) (lf 99516071190675) (lf 99516071190675)) (lf 3557187603) (lf 123709622493337) (lf 17114800353)) (node (node (lf 102815008792731) (lf 17046683715) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021021) (lf 1585320401457250336) (lf 3522869)) (node (node (lf 15235113123) (lf 139654620758136) (lf 15235113123) (lf 15235113123)) (lf 1026932878448541828) (lf 66528037642313) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p2446896 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ab450b8b1080e71b5c35f84a713da01cc394c6a10e3f08a4191470788aa171a253c6bf094e17f42fd89ff0e0e27ea253c6bf094e2d3238ec4790b01129e1f380730d7e26044dc8ae5087a224c4bf8891136e1acc3508a0b11ba1ab4416882f0e6a1ca441387c30fea1c7410183271592037447e84b1096a083c10386950d3212342478b53094d1c763fa87c316a216cc07a80e70d2a16342c78003095a1c74299871f0f5f1ebc2144b538c6628625a8c7c30fea2a52547ca8f16792d3e2c585ac80e71afc0398b4d8e1227fa5a5c13b09d52d261f385fb0b692cce0688b32968f03dc59f4b4587ce2a525a1c29106a92a5654a85b296830f9c54b4b3f8a6e2cf61f384b48b530e5c1a040738d7e247403985a913ad2cee0f081aa967304fc1a2476f81e212c2397c13b068516a635f89b91126260436186a10d3e0d2c1a7893b117204ec55b83450686091c1d7809d03ce017c0b684f90ada103427740738d7e122c03988dd01ee16a438684af0a6e278a039c6d50dae1b1435f898113722b9444986c30d421cbc1a5834f127622e408480fd002e08fc1a0834503c2070c1d68b33013a01cc0d3472f8daa1b5c36986c50d7e255c4c089b915ca1c2c17d889313021acc4fd834b069e24ec45c81e103560694031845500f205c439788fd13da08342fc86370d5a20b441787350e521e143b7835705360e5c16c83cc955f083418f8779955e1de23e4c15b04b91cbe350869d0b8e170410c825304560d1409980168b531b1435f895705f626044dc8ae50d661a743e087c30f921cd4394872f104e20bc3be869b0d5a0c7c2f585a9040627b432385c2966f08fc1a047b185d20aca390c4290e421ec259ac2cb03fa0a2a599c1bd031d1d463f6875096631a0c2098659080217a258bc5970c062c5a597cb1d045609842e185c508a600b41fe4b2d82760d12595c60304bd2c862a08b208f9b210c3e64b29861e0e941b24b2781962c9628f818a950b0db4542478d8e82204c3c64b238c1608ac1304b1f8d3e2c7a590c499099d2c7e26486c10d860fd421d4b1d84560fec2e24b1b826e027258cc49909912c5e10c85c2908321044218776962b188c35447ab8222133217ac59f04821792173c2f505ce027238cc7190f5610a2253c69b094e16b2589c65f0ab61bca588c58b0b5d2c3e23f868483830704292856c961b122c26b4b0b846a091c4f88b098b16175a583c6b906a92c1634986f096070b4c16482628f8b20cc3e24b0185d22bba57cc27515f10b46168826295ff197c33f4afd8d3a1b8a57dc7ad0851282e1c88a0a95f30ed41b14af7860e0c9257ac2fb063d2bce36286cb0e292bc63bf831e95df085412e4aed84f20da2575c10d0a9a125c2654abb874e2aea56ec55b0de106ee1b2836903762b72574c2e101392b9e081832494170c94191810314152b9636086c3087529de13181f504c91ffe53b87fe95c70e941a14ae18486027256fca49063d2b76166809c95b7165c2e04ad9871e086c1944ad78c92170a56ac21b15911d6641f875895a7165c2e24ad18c86170a567c69f0dc52b3640e872b8e5620c43564acb848e0982564c38f06452b1e07f832686d71b2c1b54ac5847e09723fcc5b30e5b1cb43fc4ac3869624aa560c34b125d2afe1838322957b1f24356872f106d2aee1d4809c95731fe441087c6956f090c55ac3ad068d2ace2c585b315631fd4557c729105e1ab2163c2c703760272556c23f06220d12555c2e30486098a396c31f0e5a1dea3adc7330eb5285e50b87f495530b8c04e4aa790362a9641f87f49547086400b4aa184ca098c0fa8232953f085c19143ab87560d9254ec30b06452a6e1c2832295331cac3f34a97891612c23aac83d0ea92a5634a84b095270e141924a91861a03fc1924a8f8b0229b653687c2951b0ba417988f695170ba4110825c951314dc25a4a87943620ba542c309064525864b080169507126c06d47f790661fda49fc93f10ca005a540c229065529fe48d8709123129f63768a7b94c61f8a53cc1c1031529de421881894eb0e643784a73811610a439e883d0f5929c61a08345038605123f5c7ed0fd529be28086b094db20fc3f24a6b892e13aa534ca631031299e18681070649200e419880294cb0fec2674a6390862102530c833108d297e36286a894bb20cc4184a5b8b2e180c2f14a598bae295e514882c94ab156c2be4a53843e08c400b4a4d8d3a1b043618a4c94a315343714783908e20cc3c14a4d8da6293421d4a4f908e20cc3e84a4d87ea17023bfc7330efd292e24b84e6949328d43be4a478202126c2654a4584060992521c8270d35290608c8328947f044c19547458f3a1c9e04587270e8928f60ee81e7013928ee0fe824c94730bb412f4a3785e6097a51ac72f0f9128ce15982af03ee0a2a518c229064d28be1a58906945b12843544a2b8fe628a642187fe8f03210c3c04a2783f6168a512c00301161c6c41e873c9447000c510c71f0e39287e41087f8943b15042a4843a943720fc3e14a19800610a438e882b0f5d1c9600187270e49285e41f882e942b20bc509c83f0ef1284639d883b0ee1283e1108322941b0c441a14a0b842e089c00b4a098c0a091c1314a07928225344a383e7095910de21b8016847308e433085d6940b11d429c85809407280c4f285f313cd280e2fc85ef13dd) (q (ReplayFast.packedGroup 6 0x1f7a408c5151021259600a8013101925861348a248e8b11843a2840892bb186c33a495b8b8a170c4acc45307f902b6032847b0159248e0de80d1028d241634f84ca91cf0e941b788c585d20f32450c279176a00521dbc6cf0a550dae18783b706d5224e18b831508690bf617e82ff144521ee43a8bab055e1154267487588ae114c26748698d9e20f41b246cb80b602f21d5c6cb075521662c78a4282630c5c24d8131030a036a42acabb013a05fc1b04851862a0da2421c16f02ce13d40a3483f8d4e133a41ec189086920ee1ec84ce802f221c00b482190f6208240fc88f103d203e428880e901b222c406480b90c2202a402c85d100920ce43a89608fe321dc3f847ed91061fb23efc8550fbd1f6643f87d88fab224c3ea47bf90b21efa3dec86d0f7920ae3618b10887721c421d478f90de1e3a1edc04d07b50f3e43383ce8d0f0b543434829809628ea207c469081d102e234840a881b11a420647b990e21ee2204c4610811101e2308406880b1184202440987a61022203c3d3080d10161e98404887721a421d4015802a10ea005c00b0875004e009843a802f25d400b482192d2005a40fc97d002d203e4508016901b25e400b480b9246005a402c905002d1fc64b280168fdb25c400b47df918a005a3ecc96d002d1f564c080168f7f239c00b47bd92b2005a3dcc95d002d1e3e4ad8016886b10d400b43db87b6005a1e7c3cf002d0f761ee8016885b10b400b43d987b2005a1efc3df002d1dd63c787748e9b1e3c3a6408b8fbe022a001c7df000516564158594892b20ac24a479b90561e6a3cbc83d15f51c6e41e871a8f2b20f43ca473190761cc23b3c83b0ecd1e4641d8796804b1e4401240c79066031a3d1c8330f451a6e41f869a8e8f20fc3a3473b907e1cea3c3c83f0f0d02b63f680ac8f6f1fb43ea47a78fda1e9a39fc8210e7d1ed6410881e8f4b2084402476190421e923a4c8430e91145e421851683e7210c0f9469b90521a6a30cc80f0c311d2640586188e8f203430c45958fe2165228bc7d90a2d12563de84948e871efc24a44498f6e112239fc7b908911cee3da844883e71d840f940c78e92031a056c7470159022e3a1808a8e631cec04547238e7e022a012c7310049000e39180028d0f1bdc30d86870ce92cbe0058b2e885311942144b2787ae2d32588c49916b52be62f78b1095b30c3c57c4ad586162b6211dc043047512561ea84948b2b0f5c2ca448188be12021f9c3d107e519a623286688cd71194335456388c6158a2b0c4630ac10fc61e883f080b300fc02c4057807e015a204c0450811101e0228406880b0114202412f808204ba096c04102591d061db8740890b0c2c56a43fd87b20ff2030c04700c1119e2338484828b01240a241478092051a0a1c049028528ee1658a3a8ce711b4339424d809609322b6c46b0ad9128e1ee84a287ff0f641ff467188da19c233ac46d0ce919de2368676944f0f7c51345a387be168a2b7c46b0add15ae235856a881f0f6c207440b87b6102a206c3db0819067e0cf8b26838311ac0e04b098cbe2c225e1c94f0bee25025e0c24704bd1e2e3c586ac977f017c5c24bbd8916049c26b436786ce022a3a0c6cb0df50e8e3a083a295a7180c5694a618b2e170a38dc71b000520c602d825c8f17197c4188a610ddd1e163c8878a858f210c3c240b981720b1a5ddc59b04012ee634b85ae976f04fc1a14a439086290a5dac6cd06c5288613d8200902305ec3d6c00314421d5a214c4290cd21eb441e88109767298c4164bb180ba05b25d7c55509cd2eb60a083429757115c22c82ae975300340248005008e04840b34b73928a2dca5d3cba113092e9618786cd04fa0d8a5d1c05f02cd2e862ff86ac973f12a425648138af6104426a478d90ee1554276475d8116075c39d883b0eb91d063c6808a86cf204c3a0436186ce1a841b0451d8a3a147c1b24b9d9296255c2ad894897370d2c1a7889a9733088c13244a98d2a12a42d94b97826a13a25cac48b095d2e4e3898504972311b423485e695c30d0c1a0813715c12e3e5c28340971b00d40904b8b8be617fc4c74b89872e19643774b878a3614642734b85875e0eb404e4aa9809601342f343bb85e22aa21dcc3b907760272243c467090d2e0e1a589289703017c05e4b7f8be61ab25bec5ff11452dee2fc85ff13192de624584d896ef00b412e4b758a0a05ba5b9c86501392dc611585c296df085413c82a896db09e41004b6b8922155c26a471790761c5c0014b698bf21ab254cc8311066207239cc82b0e711f4654c87d096cf13ac276849d0ad92d9630686b096c7116403d4b618a9a133c26884970a111ece3d9842896bf0c241ba832896bb18b43714b5b8a8214aa5acc24306810cfe19f8251064d2d5e3668b2896ab1a8c2f44b53860e0c9a5a8c3270d4e13325a7c04f040609725a6c5910b26286258fc691095d2ba61f38b4e95cb11e420d4aa388061762529c23f14e10bbe1778ae894230b7c508808a949b07442c04a1d8da61afc4dc86c1130201cc4e48a1d15ca224c34f869d149a0fd458f85c7099e1abc01a89ff14a6247455181011415294e0838a528ea7282c48e47338e661d4a39ec73d0115282e1a788b892ff162c2ea4891870a209e08983248feb091c1a047c380220a2a1c7c38f141d01ce35f8073132d1cd61a689fe894f) (ReplayFast.packedGroup 6 0x79c02f89571a5a25245ce8add0afa2c142bd86910d6e073423784d71702048c031816701ba0c7c0cd8209042203143d6817c9a5b04ec0b3816d01ba13d44a08b3d128d34ae6898d2712a534a638689549a4f17f44a04d258a6215642bd47178e2e1e4c1f84d238c6e238a690c13702d9347e123834706820974099831100ba24fa68ec3e70961346e1048a229a3303dc5a04d1783c6076c04e40a5814602943424d15814a02842bf4a5794ae176a689c70912a9344627986b09a1f125c27984ca9a1b07140a14d0b87c21322684c30b061a24fa683c6f114f615f2682c10d09a1340e49181a49a030e5c0e583cc99ff180435847d1838a051a2aec7d10af5155e2ae855714e533f63d287c699f7198c32e8a7299f300a401a826099ef00b401c826099eb11e42fa8afe99e7181c2f34cf1846a176a631cc63083533be3d3841a99db0f8c2094ceb8fd6204c25646f982762d2c27686a70df20d0a3e8c7d109a925fe2f6865f12fd2c262f68b0899d3182c3584ce782262d42672cc9b09b5338e24f813f062613ac1a28247081933862cd85c50b86191c1fe4cdf89d6139c0e280c9028533765e2868f0ba9336e5eb8cb30b81336630386b099af11e42bf4cd589c21792669c53507c6307c536ca6d0959331e35a8cc699a3122c26a4ccf88261754514879e97fb18bc5fe4ccd892e1322665c65f178a1bcc35a8b4c999311e42c5863507ca2bfc55385ac998f1adc5394cc58ab62d343a28cc387ca104a660c10b064932fe422884b10922a943d387b50b66106c3418203009e0b6412e4cbd8d2a175265dc59d0d5132e62a084ca996f1adc3764cb59006211c376476b88fe1daa522ca450b6532ce01c83fc996311e44a04caf8baa201c40187b7108e1354656c69118d92a3e23c80ef03a214dc5474cab870a2bda654c537194f122c25784d5194b286c3e74a07891612945034ca3820e046c49f4ca1870a1c7a64fc4970d51327612f8261016a018264dc7b7100d32661138217127d323e1938b51061a0c2c6474c978b2e179264ac6a70995324e26785bf0dc532463048ad0991f0fec1ec4c8d89e6292a644c2cb1911322e18b818106c932260fe828497f71c445fd437584420c241ba8322990f00d408f4c85860e0d02571c30f15c5320e202879b0f5d320630589ea97f703bc4f081d10a6e183430589f9132a2fec4f54c7f899231f62658c7b806e0ffa63cc0d3028d2c6e5c283410686092c58d4c778922124c50c4c7586220c4c1ec4c7387e21e5439b4c7187062302637c6ed14d219fa636c55b0dd931ae25a8bf307c629ca634c5ad0d2a12b24accbd712b2171253eca7d0af5319e45e838711bd317e46a811518bd319645f81151015318e3b087c698c30c34185880c8943128418686a898bf235408187ec98bb123c2584c5b8606163c34d4c59860a123c34d4c578b1a16b262ac6950bb1314e3d7858f1445314642988c314e530163cb8c2d180a29ca627c59f0492178a626c3990ddd312e32e86ee98930e0c1c088ba988f0c344054c4587aa0f442564c4388be119433f49a3934625ac43e8a729883196c2ea4c3f8b36171a601cbf5180618d43cb4c3d860e0ec41a04c3b87620d0a61cc6350c5e16ac3d98725091e038c2584c37936a00540058013103d30d62aa86f092db1b0c36088a7001625b2619c3e10b8d191632286430c8e2bee4d680150016004c00b464593ce2694322801500162bea618c2350bad30be36086c3147530b61d0839f0e7925b645386c10d8625b2615c1d30b012f2e3428bcb08fe1cf2614c103022a203a605cc0b06022482613c6fd0e1a278a612c441087e12d2611c3dd07be1aa242cc7b30e321c943c9830310b20fca610c6fd136d307e23a85350af5307625784430961304e386870b13b9145e24681770a66304c28b45619826158260dc3d507a212c260cc6fd0e1627ea60bc6fd1239305632486e29827123428784ae9823123429785590a2d303e0d881b30de1303623284630dd9302e1ea83d71485302632e86ec97df1ae42af8bee97971a1434084751795301e35c839b180b198c3774c0397ea16d41f5879695fb2bf42e34c01833a12d403183e100752ffe116832a97fb18d43d74bfb88f22a3a5fcc39707992fde32f86ec97eb18bc2c685ae97e7123429784ae97e31974317868097df0e74378407580ea28ca5f6c6c10c7a1b8a5eec9db17ba273a5f5c39715912f762458bda92d3002c4b44b5b97ba13aa3ddc63116b5120624087190f752fa63fe85b297cf191c31e8a3b921628ea5f2c61b0ce52f8e1a08345038603240a24be192520054005801310152f7e55285ae97bb05042b684e697b703bc29b84ae97b31ae456e4bd78b2e18042e14ac98d722f12117c22f15912f562f085e505a619d25e9c38b0355293e3768a4f09a92f461f385b2979f14bc29a87b2979b11ec2388b4c979719743cb4bc98b2e1d843da86850d0618b432c85c10bc20f845e3c40108252f1632f86ee97571c8c3cd840696b718e45a64b55837e071c2954965801625925a6c5590abe29ca588cb5509dd2bee00987d895cf123c2574a3b802a004c0058804944b0454081880c930318dc5a4497d8616086c19149798616207a3a7c7610e9d25d61868ae68ed711d4539427380061dac13949718c5a1a124b6c0150026203a4b4c0150026))) (q (q (ReplayFast.packedGroup 6 0x182c5818b23047e08d438489690cbe256423c85710dca2e446a1881f011e0c4c6c9849f0aaa15b4376852310921aa43d285890bad2e461158c7b1b5e1a94353833b0b8613bc316855518dd2c8e3058709167232bc40f8b91164532be59b8219078a097a5c8cb2f00b61a946d74b039556090c1718db10056097a4b4cdad1a72368433c8607048e2e4469586b10dee32bc2f28969160634ba657c04d09c20d141a3831107b632bc6ab4d399b4219e40a48db70d1634e26dbcdb71a8d36ee38489d49b7318dc6878aa715fd36de38489f31b6b1c246d9cd9f13a934e630382470bca179c35286f714e335dc53849599a8e36842fa85fb12b22aa44f24cdb8b2e17845ea84310c36336a4accd470bea17ac6d0867912b236cc12385971a7136ce6a385f51b5936c60488061155525664ac82471b5936be5c28bad013925664ac8dad8e1227ca6d5c3a50681256668885971a562cbc37b8d2912b10ed61878243076a0d02618cc31068136a61c488de9b4f1a9c2734d478e122652687c20d0c6e351a63dc2f100b609925adcd11092e13cc3058607081a32345ad842f0a32343c63d84c89b4336846d2cda506920d3c49b4da592320d3447f4da383aa33ea6d0c1490e1236826b6c6ab14fd32fe2c58849197e1e946b64da19b12246a6cfc5f50cbe293a162c009005233e401b82650b8a0b142cb824c9b3b03bc59f4d9b8b3e09042f149598b2e2562529c01114a5366613887489b2f0ffc2674d958f9a135261acc3509dd364e24f813f09dd2f462f8858b17a134ae69586b088f711ec2bf4aa38be2162c5514d91844e046c5a94d8f87ca0fa450c4d8d868a070c1a04d8b806e0ff2631c3e702a2053463141c1838213ba6c4c8b7069224e26b0c8d3022a358230cc65b04e218626c3c3e708f2318e6318b3c9b0b1edc3fd4d838c6e08343968d469b03012402583469aff17ec1f387c50fee252418e8b489afb126c6bd86a7064d35ee10b822707b935e626684cb08a20ffa6bbc04900960d126bac30d02060c9a5efc81b0d1e2f7a64dc68f0d22176464d84d89ae7097c015826294a70c445294b9985d6016c5cc4b3786222cda6b8c6a3099d315662a84d88fff1ffc3404d6f848e0d126abc337078a098a0a2c0d102892d5e694826090ab0c3c1d2837106860d04121823f1aae0ba4178809d10aa06f45ab82849adb08d469e4d6b845609926b4c217044e1f5254fc30b153d359e08a8d5a9acb0e645ec4d63840608a46a389d89ac31f6408188d29abf0e5c6834d5d8d8a0c241bc836498cb22fc1c889751ab20c2c4058c651ab7089c1954d59917e25d41918325042e3192568c22915a1355e1b88d1707993556387870913f1354e38489c69aa30e645644d4f8996132408383d89a9b0b341424d4b808e012c1314d498efe2bd26a3c58b0bda16ba6a2c55b0f9a298c586833115b91e0e09383991a7e1e0c56e4d43809626d448d8349127208fc121881f027b0c4c5c2813d0139350649a8349122d34fe1808399066934f62c585ed0bad04f609e834289670f541e884b2828b06f40a24d37862209241a245dd8bba10325dccbb9063d347e18883da816b097c05a82609553091c3038d1f1a6e2aa41a083470d4a012420585e49a7703dc07688a89553181c554824705aa177c69cc5e50d17013420545df848e181c2ef8d2f12d21a2c1314aa9848e181c6798aa9081534de68f8247001a34dc2058cf29a6f091c38786f786260d0416a86f7068a03546978b15962a19d268fc2471a3e2ce61898b389a3f181c3588d2b048e347c1318b030d16091c69785e509c234c61e283469a5f1a942ce83410dee19d2695c2470c0e33cc2f184e10d4a0d12694c597045608641ed85e49a3f181c35882471722011c4b484e1068a0d1c18883db195f016c5c24c3993da265c4e48b47123925a602382470c0e2e4467985e50d3a1a942cf83450682308c0e182d500b60272465c8cb12d129b6536857a949f100c2ad8caf0d1e1a545274bbf936218f43238964947b1b143678c368e0f116c383494989621a542d649418b5630e424684b090cb14c42ac857c90c711e42bd40639a5e22744aa8d291296018c29b89470a7214c42968d1312a60d2c48f8d2b0d5a20b441c882f1452298c3bf8aa51a62219418f82f70d261a5c2d785b30c5a0f8443188e307122524371894f0d3e091c26784c902b20d12431c863127a250c31987af05fa0fa44a0494987121bf4371870b12ae1a7c4a8865f099231b427a894890cb25542d28d130406083447182e90dfa1c2c4ab895110ca28f44a74865928a21941238d1f177e0972698cd29129614dc4a385390a6214b44aa80dd01ca03cc18e8d311a6b1c2c4a84c538b1a314a699c69f099d34c6689895310c624f44a185f90d5a20bc5528bf50f5e288c2c785af0b6618b431b83e111c6133c1c48ace9a5f344c1a789529a5b0bc41718b85013a349e09b8346996304ec27a8a6a947b162c32f85d7046a1eb6307825e80c7344c4a98d271a26254c1a5891f069e22744a288650d5a20b441c882f106e1f34531877f0eb6286c3f580630f5a04ec55b8a0d06860c4c49f805d147a34b25cec0dd063d1eb668989531a52252c35688370fd6255437e870b173a2544658857a80c734a44a58d1312a60d2c48f834f113a25144328863127a0e5c5c283b105e2) (ReplayFast.packedGroup 6 0x367c6dc8b0b0d06274c47c82d9167212423d1c34f0bf6212c3d384790fd6335c0a8841b07ce271420c840107c2074446c888b0ae219e40a4871516c204143d1895d822e20323d1c24706222cdc529859f075a125c58a85e8829b257440385fb08f216941a789b1111615c433c814d11f20ba406889530d720bec5fb89f1048e1e8c1cb8b8506721bcc5ec865913a62ce44a0880d0b3e085458085e90402013c2008267169f10643cf82c7160d1e8e33c85710b4a03444a986b917ee27c412382e90bf60d0459b86a50d4e0c4c406822304ba013c01680290f452b3e167896985520e244fe47a38d722fdc4f88479111626bc44489770dda2fbc32c85e90802102c2708419099a1e843d189c514361f9c0788c1f17e6368c66b40d185d226c444583a5061e0dbc1e681b915e62ca41b18ad901a209e404e880d17320d043f7c2470c1d053640385fb08f20d3c6dc89f1048e05344a9874f874a1d3a0a6c637041a17ec23c85710d721fbc66b814d072e1bc23f7c2fb0c6e08342fd834f02921fbc3f287e70efe2a946bf831f0b6a271406e80ed07c227f45b088d8829b0bec1a781cb03a2053446c831f13fa1dec1c587b5079a0b64342495d900e17ec23c834f0292257447c820d1b7227c41238347068a2b8c1cb82f712a61ae4378884d10961dfc3f5831f029a335a4aec95d13a62b8c4a986b912b208d412389f10cbe32d469e495985d226c44458b39068e0d145c2831112b1257617489b11116134c6cf89f1048e0d1c5298345170a0c4c4acc80d1283088c4184807869e264a3a7c30f068112466b9825f042a2032037c06f120d073e2ad85591905053e59b8219016a2e120a5c6b30dc501d631b82db0d0101be0978919121621746d085710cf21b940a4814f121a01bc0e781d102a207540a588bd00ea172c42a84910c5a201c1c5854d0e9e1b8c489860f0d8230bc31b8b0311be0ba403c8a32900f19e438a474f871615343718c2f07ea2d8457e8117020a08644024491923217fc23c8aff08bb207452e8b7e80eb242c42e885b1206242433c86e5122a091c42a890100ea244c301859712822c0c4ae85e280eb1ae42ff84790d5a20b441b87cd14c61e9c603841b08320f943a2855b18da135c2488cfa80df24642ff885b120624240a4806f00ea201c48986ad12b21174200874e92b318dc6d4891a900f24544a0862d100d01d62b886790dca1c540a4891900de245412385ff08f2242c42e85710cf2201c3168941122618dc35688df106e0ba43f585810a5a1b8c3508af30d8230bc1a08b85075a01d24a0c24710ba180c2cb8871162e2cbc2058b391009201e2ff885b1206242422e84010d5a1d3e23c8837106a1e9c3f587b50832104c2c0857f0cfe015422185590abe33ea22ec915048e17fc23c890b10ba216c481890910e2244c3568837106a1e9c3f587b50afe19fc2af86590cba198c2f48cc50d4a027c5c7406f923217fc23c8d9f121e01bc5bf40bb87f6171c57e85990a821524005406f892e21742e5840d0cbe20b441b883514c61fac3da85810afe2bfc34184470aaa15642af862d05b2364c277814100de246c42d890312120dcc1c4890111be301c16e863114e501be29685710e9e246c37186b3185e2f141cb8b37079a20140f583f700de02ec22e474f8b96242c42e86790dca21544808ac9072e2cdc1e688051a2e1c5408b8b0316c20fec307414f825e24642ff847910ba36842b88149094a142c356882f106e20d450d8aa50f4e1fac3da874f121e053c2e58aff081a18b440385810afe246c29685370aaa22f4273838b159d201e23c812f123217fc35688350f6a36842b88149094a142c4178a1b154a20dc3d387eb0e9e243c0a7865f0d060b6457f882d14c6242c42e885b120624240e581cf03a205440a681d5117a106c5f9885507c624046038ac914e60e5c3188c6707991d3e2ff86ad106e1fac41687cd0ab62c340a58cd6829f2454123847910ba240c48484d319c6201c20084090f3221c448983e70e9e106c29a852f029e1e5c317894890e3180c64b48078832104c02783e71226180c5ab474f98c61602097c96912b235b46a38da10ae21b944038caf1b6a04bc2798b5b009221c4026809316cd04be6a980431b3e17d432f8479065a03c45a78c1b1a5e162c66483e712822cf465f84b1199e2bfc3418691091e118431782b50dda2f3c5a6855f0aea1d3402a812f08361d3c0a94b4f8bea197c23c87c70ec2287c3da868305b234bc2c583e708362d3c2d949419036207450d8aa50f4625046bf4caf92b232bc6d048079a8e25646b68da1100e32be3058d39167232bc0248d311a9532be3058709195e355c35283df06820f146b94d578c162cbc40f4807900e197c024887f068e2b8c69e83971a26350e40188471591201e4038d2e9a570bc41718b85013a05041a349599b4234ac3728571009634e45ad8d53048e103438489b512b134ae6958d2f8e1227aa695c9691b42351c02582351ada201e2fd84790ae21b9432f8db51a7a20044038a2914362a943d3881915fe25045ad8d529283162c2fd80f107ce306c667841b152a01142308053041225025c8cb991b5d2c8e353833b09dd25660a48da10c162c0c69c870912d2197c4ac8b23046a2e4434786910d72175c689880110aa286c5ed88da972336846a38d390292)) (q (ReplayFast.packedGroup 6 0x9e4450801518ce2142641c249068131ee1f3892498ef21143774c6b88ae069a5d7ca2914c625fc5fb8401175d314607888b49143003c0048aed06f601e462888a08caf090432b4c6782fe318e00782ef16dd2be650b8af898a3003c0388aba988f193432080149883245c5e28914986713ec3454c2986120c92608c5410a922f82576c37b03061b3c4498aec979f1b145f68bcf0dc5301622d86e2979f191c5f04bcd97662b725e1c489095d2e461fd883e96af2d5c5c84bb5850621425cec5fd17330f9c4a44b9785e60f325c8c1910656089c5b68d58971f01dc1594b6d8616311a5b3c6f105861bb2140c3a705020d8a5b0c22710152d6e385893896af064408a810310160c2c6ac48518d9a214213ac27505512d3e3108bb4969b078c03581aa964f127c5cb46d1984610dc21a86d0964b086c116881e8caf0c542cf821516d9050e24b8a4b19be07146bc80070285073e1e981ce81a3003406846518ca210c432b485987a22162585cc0d180912ce2598c6a95d30f446c74acf8bf6361a529c46317991dae2328cfa8d7b117c3b5455788c6155a28bc6bd0a2d28f62318b4c839f118c0e747838d721e0a09ec00d02791c5e1e8871692cb0024670495987aa31da464c8c918a102b60e980ac91430c5445049538c0634a24a0c00f14a5034636780d090d30bac4a048318be22ba2415c6b718211d160228744904b042c614480793622592401cbc30f4504c608081308f771b3451e47a986123422207c04d081d1036026840c8f47344c4a94771891a123c392879d0f6610146204151870605423a4c58b0916100c1f385d919fa12c220bc4030916162c2f883e70b661fcc3fd87cd0f4e28d426c84170962048c02780dd02d51cc60878671844e0c9a2eec27d06d10ed62018996833f06fc0cf4147811e017c0a3816c83130fa410885b282e3241c6cf890e82a325d454f8d670fa904be4e2849713a503b62c585f10b5d03861d3836903ee0a12068c189062e0044003843910d235341b440c78bea100c037c7cd145232f426c405b8cf21b940a48da1025e01bc1a7888b136203444f4805b12a60e94187815101c22eb459b8341068621541da89f1013a08d4091813f11b220340e880ed003208ac63d85eb1326031c4fe83730d8a0d9459286e2818f11e432f89af111218b457f8819103a208c51487eb0bae335c4328a050b021a5c34a8555164e14dc06389fd138a05c44158bbe82a33684097806f069e03440a889e880b704bc037834f1b4203444f4805b02a1102e189880c82a3274c44589930816367c4f8814d848e21c202dc05b0d7204bc037834f1b4203444f485710cf21b940a480e113e2053432f8bf7046a08fc426884b10921dfc3c287a70fd61e943da85dd132611e42fa8cd715fe175c0a8862d0b1230cc20d45dd85f6080c115880d062604fc24f8343072e0d5c0b88b9d01b5016e037812f069e368406889e9111615c433c86e5029215542ad89d301c2053411f805b045619c202dc12f1b4215c4037834f01a227a42ad89d302921b9433c80e1029a090c2aa89b11116016c6d7840d1645016e0978da10ae201bc1a780d113d2156c4e981490dca19e4070814d047e08d44f8865f0abe15544d7888912ee027c178805b04ca17ac4c984790bba16242eb8a29100620644238aff0d06301c39887710f760b7a2eec1490dca15c46d0812f00de0d3c4d885550ab6274c06889e905e219e4070814d047e016c132888b0bba364c4068b23132611e42f5809f046a27c432f89af111225dc3a4849707f61aa42e3862d0c3e2bfc40c8a2914c6175c6038591169a10f44b286c313f91d260978da10ae201bc1a780d113d2156c4e981490dca19e4070814d047e1554178805b04ca222c2ee8d93101a264c23c809f048626c44d7888912ee271428584e7091212743a485c707c200cc1fc876f08ce25943e087c5017a184453187e70396345c603858111b214e45a64749977e27f202dc88b00b619c62068d93101905364f882fb06a219e4372814d06222cdc10c859b072e08045648267109a1e14583414f8c920aca0a6cb391362222c406822b0b622e141a3814106820274352814d029d16c61788830829f08ac17183ad05ae097401685c70c420a243248714829b08ac33b867105c6186c12e802d0b8d03864d8888b048e165c301814f16722c0c2f1880d1a5219d467b861b0b9103461a789af111225dc0a4880708f217ec0a685550ab6274c3d185cb048e1d3c4a980e111f20ba406840e18c6e08342af85590bf611e417d874901c219fc342866305ba33145a687a10f520f94552858f0b610386412881b0efe2a9418f85af0b6a03842c78d8e8e931ae431b865d0b1a2fd413887490fe51ea631b820d0bf61ea43d0877f154a0c7c5fa85b501c2363a068c55b13a6052423c85fb0aaa1e8c1238b390b4a15c433c86e512b203444a982fb159e20341888b370b3e08545808397075a0804027826704f619d42f48401169d2b3e12389590282048c2fd84791362222c111894104ba2e1404e804f005a00a401383410d4a1a9c56785e90802138420c84cd0f52271439980f11b0e15d40a947a38b4a26c4445867913e210343078db91b262c0c47c82e9092208fc5918b911019053640385fb08f216941a786790dca053442487a50f6a1e8c4f8860f0cbe) (ReplayFast.packedGroup 6 0x386e4fd8d0f11f932a607b8ca89c33367c4e1417182e2245a062c0c51431385e6cf80169c2b1ae43774769842e089c410471b8e361da411d4c4794c6311a709c217044e20ca708c217044e1fc26e8c7eb106d311e3e68a2909aa1a4434a86f1188e17620ecc05d021207626c7c5f71b1d20ee1ee883a83bf017c0ef816683b3059c0ec8dd09b4736046d18346986b12243488c34978703745e184ee98ef1644332869b18ed383e1e983d512c6156c26a4e0d9a9a23ba705c041008a136a704c649187d19c62cf867107bd229e29b88a69c0f20b43564e058212201223dc1d308f533462ad8cd0975711845d54e038a82152425b8cbb0d5210ec005801500260f7a5cfc56d09dd2cf61f38aa514362e7c59e4e0181fe043c4064ceb891621144258a1b0f6e33aa66dc60119b537fe07e8109103d37f607e81090fe137ee10b8227101937ae54f83251bd60c8a65dc6c1197509262cf824899ab004466a4df9820e046c6114df7881a32c26e5c04f02cd36a635282471b9636a26fac8a307ce2b926f9c549156937c647d838711b537be09d84f519622ec468f4dd5806e171255ac00b002a3752125cddd04962ad205cc247017221c468f83448f570fec3d54ded848e2e126f5c035101937a61238b8504c5376e24b84f51bb5379e02e8d789bcb01740b74de38d92159c37d4c838816320c4064de1848e0d1a6efc05f02d937760f381dd0139376e0b784cd1bb300b46bc4dd782762b8a6decdbd11b12b5e11582191019192e1128ad68c7f192c31f880695d713d45754dd58026203a6e9c16902de04e402f809c9ba3077c04e40038cd6000c40a4dcf83be059c577c10901fa2032337c66f1b850bae43482eb15de2032682c54d1a09373632485c6849309242f243b99aee0ee455d4cf9880e1e443c940b980ba091c1a383451b6a33e405c81669b97180c5974dc98c0e10326e3c40b176e20326e2c24706820c4c4ce4dc38d1617a26e0c49b14e12576082895c9b7f19044034dbd8a8a153c403485590aa012c3a74db78c7a171a6dac6a5048e17946b98d1e9b63180c2cb8b1d1b521aa26d7c5491a592dee5bd89e70bfa26426d4c2471a3e21c26d1c2430139356624f86a89a3f0c4c68f4d4b8016004c00a87f09a5b004c0058015104134ae00980150fd9345e1fd83f50876004c00a83d89a1b004c00a800b0fd9338e2cd86a899ab09245384cc5802a1ef2205c311081532f620684e6992f048c623c23518570e5c1a34143892e050c27548519a1a139a314c6290401026604c8850877702641dd4ba78132311a05dc09901752e1604c8d2c90ab026442a413d813204f25c1c0991b5d2c6e04c8d169623026458d400b8132002a009c09900250bbe04c82ee802b026400a4ae181322e1205cc09901710ee604c83b89577026457042e781320b9a0ddc09903752a9e04c8aba813b026404e4a6f87ee13424dcc953165526d61cb86f29363124447c499d8c0626724d6c4c9006e132a4d4c0991a5526862a08549100d26762cb8953165e32724c2c59717da2f524a2c5230d5124a61e3834292171b0436188068f7333541a24543887215042a144418afa11042bf4543938e236c2a58543186d11b62a685410a92232a1bac30f068902664d6809906ea2e9a235c307194111a63038a6e886720c4553867e88572a9468743bd86fa1b8a04cc09913620dd638489b4824f1ae44168a63189903861c88d4a813311b404c89b90762261204dc47f185502662368397105a298c4d6809b01321b94093899d01c2242c1ba8945077a2b244d48247162204ec65e437588da1b94093899d01c2242c1d28b8281c326d404d8099086610ac1c28a9f08d20ef43dd8309150a0dd4192822701c2032c3dc4469936a0e1454f846908d6364c57b8cc5157d049e093870d1369229e24580f7095d049e2368397105a298c3e689a117b22b742ad89450d220e9426b8929024e229c6718c969a1307844624ce399c626d2236c46d130b24a44da89850696242c671c385153e2a443dc89a5844e34a24c2cda9125111b64d689b50dfa26e423689a90cbe17cc4168a2908d211ac4c282351a7a176c4d28ce3114e34245918ca11b45338e23689a919c63426684899c99c711a4235813b16460d0a4c2c9ad136a1bf44dc846d1352197c41683470682048c3538307121626141a788a719c63562236c46908da091c1a086a50bd136a61a688a69b470d3c4854ba7974e26c2664c4f51991368627d8ce88ecb000c3b282129b1f1cac4234d8784062d4a050c0a1083535fe20184d49ab3031c4ce4b1188d211ac2368b1099c711a42358ce29aaf07841e64d4d8ab62c326a5c10b15ed0fb61f68a3c9a731a445fb4d3189360f72694c10f065507ce2c781f29a27048c26d4d098806261267ec133068933ee1bc832499ef0374101832a99c704ec2774b8f84462e3a670c223005e0aca66fc2210655292e27a8a4a990f0e1455f8c8715ed331601a87b8935b33144d64cc98226323a662c70b136932fe3048229146d32f61a788a6894f17bc2534cb5956216ba657c3790645325e1a5890a98d7086410a865298cf20c44744c639a221a2a576cb490bf61fdc40e84790cfd228654c868090a321441bd800f04f222845768b6f0172085463182b102fe31aa576c37b04f22284633836090a30dec007800915da)))) (q (q (ReplayFast.packedGroup 6 0x1bea774cdc91919050e2798d1119d237240a14ee786262eda772c22116a53b8e1128db69b7f19346df4ee188ae195268dc2111a353a9e51980710139051618783651d4e0512255c5350a5e12ac76a4c5b98b60fca100c24104013b7e1f78a18997b142c65e4edd881a13ba72bc91911b20c1c72b4edb91e2262c4ec8ed9841a2d22738c5351ce139ce17c82fb123d283e1838a0e9ca7394c46c4e6f8be6175a727c52d07791896737843b8876004c7274145828a39ca156c61b0c4a0ab253cc52514f13b5e3128c889dab314c2d94ed3860609b45834ed199120d02767c23d0401177636685dc837706a40d2807900e206ea019c45500653b3604c87ec99830e4472d437f95222a7c766837f02163302766c8c11d1a0ff2765c00d000a203a070cd8101c20de471f8d5d15222a7c087883d1ce604dc0c54b058d7205cc2af8b0506ad3b161838ec494bf11dc52f4ec99ace25d454f88329d671a7c36086c31d65297e52f831707b50dde18483769d8f046c083880c9d8b299c6f5437786ee290275fcebf099535e624d8d78807f011401f8418964b299c59288fa9d87299c760c11b103d353e4d68d4e9d7f13244d6810507b13af608d8107002d3aee72083ff08a60ab2714c1011c510ef636283bc9d730fec08884d09d6f00e41ec4eb5899216e43544eb39a2e1322758c105022e203a5d3cba70dc53abe08d8107101d3ab60878231064d3aae5488e95844e3a52754c0450086176249ec9d5027622da1ebc93d0d72302a1e8c3d107ae25ac2fc85b29d4f0d0c1918325153e360409f80351845189e31381ff0b4539ce362837906120d8c6ae8e7306460c9454f8d81006a032c21b4e739cfa32241a34e53953e25d45128e529caf0e444ba8dea9c4303647104e4f801600546114dd59baa256a3b8c77111c5330664c832a86ff0dfc1848cc08ecb043c3d441ef83de1d92398c73111fd382645a8e571231192e301864a8ee31e8c2f585f30bf2253c325894c81d7122c3b8402581d6009263bc6b518ed18663188618843b08747044e4b9c9e392a012c3e9004910a62328428886717d42194c5387ae314a338c6a50ce102e630180b88c331aec30c42c584560b126dcc5ed1b71076600281d89c3b003c70e4c8b862e322a66ac31119a939be1c98e6e86fb0df47394bab808a2eaa5abc38316ad2e8e0f38ba29c0b042c7024daf8a8e36ba2a1c4a50a853a961c28a9e99bf0e0466f4e4188aa39025b6c30716d939e673c8e3e8c97165c3254ea3913239f444b4ea197ce1b8a74fc04902820272530c60314c1187630e85a29d3b08d45844cc58026002c66248cb8d821b0c4654caf91b6040c6574be987a20f5c2d640538d2a175a012c067041e014c0128be89b8f2cdc6e340db831a036a74dc6b90f153a6602f816e9c0b03f47024e9784520ff274ac217103d3a4e35689e89d23087c11880169d1f0f4c1eb85d4988f122c6bf478b8be61e2a3a4c5f10e91295e62385f708061bac52b86ac9d1b089c3ef4e8b86462a44743c221042e089c3df4d7591b635d41958a9f195f3a1c46d43fd861232ba019c03307f93a2624f813f09d13a1e08a881e9d0b089c10b80169d071e143e54e81953e0cac1928227044239fe18687be9cfb0c1c1c74e7b842e089c4074e7987222a7c4124e77857e175a73ac4951485066603281989ce7190413e82aa9ce30fac25a4bc18c0e2f02737c54f1cdb1934371476f8d6e156437843d587aa0f444af876f113d111e22184469a532a7c5488d691a521f52735c0ff021e1f5217ac60705e939a6352832699bb197c5148a6319b92b1e1868ac69ccf2a444104db78b3236da050c0a10afd32e624c8cb89c670cac5338a9f044e207a698cd311c652b463028ad09ccb24d44968d9f124931f663e8ccc9cc72694548880a9cc32a7c4d28e5f9522207a72ec5fd157a2cfa712ce25119d2b462cb8ad09493292425a4e5b953e2a444198e131a5139662fe86ac9caf2a7c700832b064a0c346fd4e559c220caa729cdfb0655394629b87de98bb03a462e4e4f88ca118c3794cfb8456393a170c223042a202a13ac2e104e91cc61bc8309153e33ec39880ff10152d8610b8b609c9f08644054e4d8ab6218a0dfc363037e0da223bc59f062a297a214c6bd0cd210a440b84770e4d38b632f8e2c99db1d146764e4b8ed6331c3774e498de61bc435b876a95cf03a457341bf837e062a5ffc10f17fd28b618b8a2c9c8f023c03e4e458d721e8a6d7c5411b5d390e06e8e3e9c8300cc1ff4e3f861233ea223c4470b6938f61848a5e9c3f029c70f4e3b87de12b2645c18119161a7c06d41c1893e070406d4e399af200e42664e37882e27b2698c05d008e044c1938217045234c46bc4e35905e05bc50d80dd168138ce089816b064e1cc402482171af60f642664e2d9452298c2eb868f17ed18363068e2c9a7334e426b4e318d5a2ecc5fb4c478bee100c6234acb9ba21ab24a9c2470c06254c5654e2f922617f44834e2d85ce098a715c04702d5344e2fb8d1296e32dc41fe85c09c5304444064d138806156c623c6ad188e20b2315c5990c55311e3e68d13188d389e29b857a99cb2a8c2018ce49c4b235446b8d9f118d388e6cf89ba950704cc5414e218a4e128a482c54d072624143714e1f815615fa3ddc6a71a3e2d2a0ddc7bb0375387610a82ef04b9) (q (ReplayFast.packedGroup 6 0x220445881d511aa324c08480fd129e1fb460381ed0eba27cc053821d17961a0c4f28613088a3b7a0eac267138236b44f880dd0d5a20bc50d814b0aea12d458f81cb15e62fcc41a87b5105a298c04081d3051a3c644f789a712de22044f98389118a0e5c37786630ed628442228bca82972bcc13389c11b5a27c406e8f1913de1ab44178a1b17e620d43da88370fd620b45318081134e25bc4408c1f0296072c2bc81d511622d740e988d496bb0e1c649894f0d721bc41cb88c48af31dac3768ef9163e15e4341414b9e3227bc6d689f104ce270435688370fd6307c57980dd105e286c5f988350f6a20b45318081134e25bc440857f08fe27cc766876b071218b40a586ec95e7099c4ed8915138236b44f886ad106e1fac4168a6301022fbc2af894f149a23546498ee8949b14dc526408184ce27046d689f11e3227bc4ed80dd0ae224544d3896f11ea37dc356882d105e20dc3e68a6314361fac5f98d15129e2bcc4f986fd06e627d45ae8f1f069e22c4040855f183e3c6c3cb86b518113c6e4ed89150f32101c6688f1a810322044b789a713b6245478c89ef069e22c4356882f14362fcc41a87b5106e1fac4168a6301023b342ad8f1a9d9b307c791408181023b32791c76b1df21a0278fcf1913de11e44f9837313b62454356882f14362fcc41a87b5106e1fac4d3896f11021a1433f82d905b60b7478f855f19ae072c79183cc9e3f197425985350ed5345613389c11b5a27c44ed80dd122a3c644f78df70d5a20bc50d8bf3106a1ed441b87eb0f4e20e43bf882d14c623d44d3896f11020bec557831f069e0d2c1018205041627cc45889330dfa27d435c8c0717de10344c78d150b121a5425784b10a6e0f8446a85c703c20e2c54c862d079a0b645e54d159e3227bc23c89db122a0bec4d3896f11023164521872514461224245879d0e46273c204813b083213bc2aa8d149bef36b46fb89f09e37273c1a58dd712653b3616e8bca9bef3c645c589ee957b2e2c55e4aaf93b6245417d89e514062aba649c0fd02123b32133c9f304ce324a3d6c8b11e3227bc4ed8f1a84cf276c48a8f1f129e0bec78c89ef1e4e22c40868101022223543f6834b126637dc11f8311139e1eb410c8bbb04ce263c5c586ad1e563cbe4f98f2d8dfa27d2795c479106e1fac41682c70d72156c726835b032a15fa3d6c9db122a1aac06e89ef13ca2da441c877f063e080c10688f505d21eb2793c9db069e245278fc9db122a3c9c458834f1e4e22c478c89ef13b63c7a793c11102021fb479389331e5308fc3a74f2793b62454792c34b19793c8e1a583a512653c7e4f88f1b80b63c6a78ec34f13e10a8e151803104652a661cb83ad15ba1bc44e785550276364c5568a989aaf0dc41d28d569e331c2c4f94ee9869e22c26b5c05d1ad5132e24b84f509950d6e17d835a94eb1ae453a49db9e32276a6eac1d11a0d34ae7748d109a030cac19186a51ba92ae655c898093b7276c65ecdad13e1324e38489f098bf1b0c3608d0c93b7276c499834d11622a4454f89a50fd92f761138a5582360caa526c1cd0af9051629b8a4c81c30384362814493b727cc1c2830706462bdc01a89db14ce34aa4edcd01116227cc1c28af70dfa27d464989c11d4a317c38689cf13b62f740e885370f8a2952649cc931e322bda649cc93129e0e945428ee7006a3bc43f64c939e3a3c7c62f8dad1a02324c01a87ed1dce0e5c1d889f50d7232f4790c9db0e1a27ca65ec9f5093e22c44e085710a6e0744683855519793c7e6808c930022002408f8383153d324e18389f3070a324a680c30713e60e146804f1d9e322afa649c323064a00d45338c929e371c044fa4b05873a2c1278cc38513e53c5e55687ec9a57085c3f64d0186460c94548803519272a7c3f64a9983b21fb22abcbed07f62c840054201953225bc441888113ca0ffc2fd84d1164220fc26784ff0a0213d469586a30d3e126c1ee89db13e2273c30886e3174e11e4356862d0c4223d4416882f106e20d41068a63154a1fac3da82010b5e1a141f2868f05b20b7416d86fd0aae27d466b8d010de12a665f68d2b09322c843618cb919260f8437184ff0a0216f44ed89f108f217fc3568a99106e0b643d38265009e106a54cc6c319721b8c280862d13e217fc54c86ac97a704345e94e698616085c52043f380420fca6cac6051b6a1fd2515c49f026a13aa4b0c3fb046239a42e349598d720d5c583817302ea2582076caa3145603b23fcc20d0ff20c7c1f283e90eee25646ca41bb830606a40dd8077112508062da85ad040608342c587bf040223d278ac1f51b853c4e6d28f1191323c3e5cd88b495332a643424f0d91663c2e1a689349a731f345318d38989b1ae462644dd89ba1a2a5c7c62d171d29563f38a549e13156c26d4f079d62133a14bc2970d0537ce2a08df2969f2a9c5a74f058c8e2ad26b8cd710b8d28c61838a309e070a0c1b14f019562343a15ec39b06aa0af43774eff8d9a06fa77ec3071b192ae655c8b409df7135c26a812b17553be637686f3056e331a70ec23f1c393bd638488f8976f0c1c5db4eed9dda2afa715c0491c5519be122866e9c8f06940d58ef50062391a77bc5ef0fb13bd624d8499031d3bce114860904c93bc60fa81f9068111f620185f70bb111ce239847d1c953bbe142836a9ddb299c7434eeb8d42) (ReplayFast.packedGroup 6 0x178c01d41f18bca00ea062c5e1007502562e58a028127172c33b408d8b96289a026c5cb0b45012e2ce803a8093165c01d40478b96103a01ec5cb0c1d008e2e5840c801f282401d4005800a00f4445400d86120db41d54005800a1c34447400580461aac046809500960d2c023885d0d5a20b45318505001e001400680c5106621b41f3887f0e3e1a9c3d4888f0046013402484ef0aaa29d4210404b911e003c0068005012a20cc41081f10a6e008c1a5885d070a011c356882f14362a9454484ad01ba1a541958a810406110a023c0230696217402580470bd6098c13082f30452024a0f8c005001a003c3ef81f100460d2c0f08047001e01247028166812b008c04a80c5000a003400781f10226023427a887710da2084011832506561ea410e86ad105a298c4478d6506e907c600781f10045110e2d9887e8843003c002800d06eb1bf43ea421d8bfa0872046c00f004602340f8c34d1d9503161c2888e811b008c04a800f001a001404688331042012c023804902da38ac0e581e101ba1f7c29b80c50d5a17ac13082630452076e1798b7a818b0134024882f106e286c3f58b950f1a15f2046c08d004602561a5885c812721fc2fc8886811b044c715402390c2003c002800d00461f541d88d808047023435c8093111e2184011803d11162174025800f00920d141a386a50d421c2c1e183c7110e02541cb804d0096011c024816702da130c371878b0d0e17a4441403d8e12223a011c09310ba003c44780231d960d3c01e402390c201240258093011a0d1c1a286a7111e008c01ec7091115008e1cb800f001a0014419885d007a1f7c5d480f703d2008a01ec047009207840b380dd0e1a008e35c82fb10ce21bc01e800f000a003441081db10ee122c2ad8add109a2114425877f0f0a286c34d87b7063e2c1c1ab8bf3152e30740f88b0d0046185c06241db809a012427785550de2211c52e870b03b6221a04ac34f1d95024e430800516da35da046c861012a024c046804b00920dd45b9421d845221fa0edcba110d900ee01d8f20837709541a3413d822229ba01dc9db122a00ec45887ad1e3900ee4ed891500763c94499403b93e6263c6d689f11e3227bc01d852d08f217fc20686ad105e20dc50d87eb0af6155437e89f50ab6273c658813b027a2f0c4e0418f87121b144738ad91bb9052e26084c702dd02061d2830f06c500ee65e857511aa3c6401d8a0313ca276c48a808111061ab4416882f14c62a940a589c1037627cc0c7834f06960c7445889330b6a16bc57581e10dfa0e2c1f0868f081e27d441f8a99043a0d0a0c7c9f3029627042ba88d50076279478c89ef0c5a18dc0c788f50d7e07061c98a50837727cc796814b138206ec4ed89151e3200ec50186ad106a1ed441b87eb0f4e20bc552882d14c61f342ba88d513ca0204372818f08420f84590883f099e122434f8497139e156c26b8123038223d4557894f06962b8c49941c1872618943208a50831f15d446a803b13ca1aac0408f1913de15c4316863711ea0e4c1de890514a21a8462f86c300f206ac0d4840d03c2076c0c78b3303821422210cf1913de276c48a89a712de22042da8c570b5a0834347898f08f2106c342867f01460ae451e8cd7181e28420ddc14b1382276c48a8f1913de00ec50186ad106a1ed441b87a7105e2a944168a630aea23544f28081134e220c440843d08ea18d4342867f05721084223844313e6083462f88f5072629443208d0d0376253c37e89f517de2844051841b131d108601d89e51e3227bc31a8a030d5a20d43da84750d0a19fc15c84210296270441b87eb0f4e02044d388810af616040d980a70e4e205c335855b139e1d1424b84cf07c2104c4c745759e3200ec50189e513b624542ba89c10d5a20bc50d8b47131d1116391844514e515d64ed89151dd23c644f7803b140602044f984cb139e1ab441a87b5106e1fac4168a63134e25bc440898f1e5a15ce23c8d251c9a156c29c857f08f607343b58ef90d0500ee01d89f2840308946e6403b8296270478c89ef13b624540408883069e0d2c4588933131e2e2c23c86ad106e1e9c01d804f00be106c57083e1107e2aea01dc8830402099c0b3813702660eec1e087ed07f608ac01d8b211b6e133c68686a30e0d0f0610c8ac484cf37740ae8ab68403263c4ed89151106134475c816f07ea31d410081e707822aea0eac3891829052e04084a50296075446a421d834a0f340de83ba83ab1aac2b889db122a220c1a7834b116224cc0f0813d03aa017402f850515c205a40998b370fd9075609e81e116e9052e78c89ef13b62454040853701ee0d3c1a588b1126604f44e78abd172904f6441813b17462ab455b8ddd027a059c02e87ec81033c644f78dad13e22e2c7978267138236b44f886ad106e1fac0a5855b139e075404085810a6e23544ed8915069e0d2c4588933027603f40848f168103099c4ed8915010236b44f88f1913de27043568af313e60e240a5855b139e03744178a1b17e62a944168a63134e25bc440847f0ae612d457383e1043a253c60386bd0e4611144f28649044a2bf2222cd1b17e908764ed8915069624cc6eb8ee883ab276c48a8dad13e20d3c13389c11b5a27c44ed89151e3227bc356882f143603740a58575096a0f84573857715e62fcc41a87b5105a298c04089a712de))) (q (q (ReplayFast.packedGroup 6 0x1c2c4ee89df15062c84080811113de2082541c9d907c22a0c123825d00ba0ffa541c5f90b162ac42d64a6b8ca2224644889de93df08fc12f803d0fdf15dc13bc3110d5106361c489df0d82063413e80811581063632086c103820e2437184390e160ba44ef894b05f60d2c1a7892f115a27bc13b88c5144e0ebc02f818d1c3a052c7718a6b04ca1fbc12e4a6b8406088c18f882101ba0c4c541427785d22abc0f3827705560abc1118b6293e7008c65849ef8e162774509882f13de2dfc32549ef942620bc3858b7b0d590d96501836490230d2c4ef435d9266017c513427385f603e407b80e904e620441ae483d8ca2277c41e8891869e22b241ec65113be2b0432889df13c2309c609870b107a2dfc4168a631122272c4e7c98b137b28a432f85f3080633c406348919bae04ec4a580230d722b245fb83970aaa1cbc5918346907b26f44ef8891158221741888313048e21b44108b7b00ba097411186ad142e20f2448c9bd13be0d2c49785e7048e079c02f83450f1a04ec22189cb0a0a27644c58e351cb120f64ec88f10c6e3b6a32ac3cd06ca05fc1dd4653826e0272328c70913c110ae21588008c432e241a0461f98ba03e462943778226132a13fc4f31a22372453541bf8f9a28a462a41bd821e2a4400b4131862a09fc767409985e22e02002c00512a100460088279013206fa002c005163600e4098893506960d3448b8827116504c601c83a51e52005c5708917069e22cc099810102622e8c6d1418f92a200140c780390d8a1c244fb81bd122e0d2c49a8b2906ee187c00b437781b20dda0dec891037a3c3230fc70913ee0d2c794893486ef00445338377122e2ca44ed4377802e20f406589ee837b1b140408ae103ee2afa0c7cb1b0072063c45988270c42187c04089f11269063e310861f01023c2a01cc315062e005a002c18f0c3e001401c83690612245c0408b30807300140c7861f010210e400389f9007206f477f8377022222cc1848d4086ef1b7441f41bd8a9a045c328403993f2187c0408935000e00e401b802d037a0ddc38489cf122d06f621c8eff03160c240db81bd122e0d240b388b28ca320fc5a68ad8831f001458b865106c227cc0178035031e10bc0c386530ca9063e0028b170ca20d844f98117000e062c0de8ae3031d27ce1b08ae713e61a9c41f88750a3e2bea4f9c3630d3e27ca328c651122e0e9459846518012001c1848ebd06523a441168650966324d4595c34b163735544fb4b178d8a1c244fb8081126a063c71f89f08ca70bbc1544005801218844fc8af30e1227dc58b830f074a2b8448b8b1b1656155c329800513812cae38489f70222270258dc6210c9a3b4258bc62115e61c244fb8009000e24d458b842f08b619341428097059a2c6c0c58d5d13e12c6e38489f7022e06ac0f089e4962f18845798afb093224d438489f7031e155c267865300722d7c4f84b11955e2e0450188c495e715242a08afa95cf0fec229864e95c33af41924adb869e27da0c7c18f0236245a0c7c93502220d244594005800a063a133c00504cd2b660028b4e95a7001475b4ad1800a3a9a562c0051d7d2af60028d4e957700146be460d800a183241dc005107519c6002867090db00144364aaf800a3772554c0051ba5092e002824a8f1b00143c640b9800a02e2553c0051bf126a600289a89537001466446d1800a1b4254cc00517092a5e0028d7a94df00145c14a65800a2c6a530c00518e9179e00285e694bf00146474a5b800a308a41ec0051079224e002889285df001417743d9800a0f621efc00507bd10d60028434886f001421b43dd800a0f72216c0050859289e0028ae09413001455d42e7800a0b9a501c005154d0276002809c93eb270448b49f390ea2bec327851d14c927c61a58916877700141dd49ef90ea2bea4f2c34d1165276e1a58934939f0d2c4fb49c1869e22ca3ddc7bb02762ec24dcc0490aea17124d3c24106e926765ad8934931f157c607857c930b1c3c357860492df1a8454d4851969604ec27c8b9e818f100c2fb865f018e048c6158cdc8cdf214427546278e12207a2e5c5cb0c4d00ee337803a92a73c5401d494f94c200ea499cd95007524562e58be4920b172c76e48f594be00ea46acd9b007518762e5861c916335bc01d47f58fea00ea0a6c14d0075192e325803a911f2f0401d488b95a600ea23bc47700750bd617a803a910f172c712488395a200ea440ce03007519c6338803a90ff254c01d487799b600ea438cd37007521be65d803a90db37b401d486799aa00ea430ca5b007521766d4803a9053371401d48039b6a00ea3f6cde10075092e125803a8f73320c01d47ad9b6200ea124c24900751e366f4803a817302e401d46f79b8600ea234c46900751a1e4dc803a8cef261401d467399b200ea336c7b9007519ae4ce803a8caf172c62046258cae00ea2efc5df0075185e438803a8c1f1bdc01d4607955200ea302cbd50075180e56d803a8c0333cc01d45e999fe00ea2f3cb11007517965eb803a8bc7313c01d45e1979200ea2d1c5cb1005167e58b803a8b3b2cac01d4597966200ea122c24500750906120803a8af319b401d45778b3e00ea123c247007515d6300803a888f181401d44438c0600ea210c6070075103e2e58828881b172c339424d8b9609321d5c5e900750dd62f3803a843b) (ReplayFast.packedGroup 6 0x1a7430581050b8e191c5df834f12d904160828117021a08644ae834f101d118e5318d6488c3182c36086c31a2e1a7c23084cf0a923312230c69d0d821b0c68b84610b8e119410c846288cb040422f899288c71a7436086c31a2e11842e380350f79118636086c30c8e331222fc34f114510963168cf4884714844a2441d8a4e14a435443bf8cc20b6c3414127860e110c114871f0fea091c1df825e811308a45634083810626ca043c49718f9020e386891108ca2294093846112123a941c284250846107404480870106117c41e878f14ce25d44cc88c9028a3744231483d824e1194452846112120e141138abf069a249a232c12708c224247528385152226943c74463824e2dfc47541279842260c41e8909070a260c4418911024e118c41e83231211049e41e890908ca0c1c18489271286049c72c44639222260c441846311d71c2c4d544638bfa080c41e890908c6119422f822111d618dc6378bdf0cfd220e2128423083a022404380831346260c41e89090452220c4a789ab0c5a23c4488c709135d23c641e890908c6119422f85ff18de1ae41fe89428c0b220c1c280490e3e2a042218ea508d60c3416284370c091fe641e87f8915b17b455848818e02261215ec6b905791c6e021871a8e2b07845e945878c6e3b6204cc1e7013115c62b887148a0b15c4282450b8ae2142a0f5c57103d5154e2b885528aa315c42a845098ae21422283c5710a0d119e2b884668adb15c42b6456b8ae215aa06dc58701b514fe29f80da83d307a406d44f189e2036a27cc4f901b5160e2c180da8907120c06d45858b0a036a2b2c56501b51c4e38980da89ff13fc06d45478a8e036a281c50301b51c1638280da89ef13dc06d44fd89fa036a0f2c1e501b51bfe37f80da8e1b1c3406d483d907a036c38689b2907b20f44d78461110222b44d582f3069e22941a5800f124d22b6231845f0bfe22b4356862d105a20dc53187eb136630342bd86b30d7214b44a188d186e61b8a456c5ff159a310a440cc2113651186230883d135d1c4638880da907b1c244d94461910226dc41e8695069e0d2c45289270e060ec44d589830be6118c232846116fe20b43e68a291afe176c4cd823502760d1a440c83d0d1e30344238a5d11022dfc4d5483d910226ac2f9883d145222464168b7e91031c2c4d948798272072241ec46108ca17523e4ca710c1e18021aecaaf04861f2455b400f86ba003a410c28d07023bb2408c31319f91eb610b8241088e28da3b4c30b042e0c9a395c68f19691a1e0f38e98867f0c1c55b8ba3155e289c19f81668ca30c1c45845b18bea100c64d44c58b360f7a25cc5e9186621da1fbc0490d51058e262832681b7036c32889de82bb1a941d5413d860e3ab206dc9e101b624441c28ea502ba058c09e8c1282c7036c488810f1ccd04f609e892f069a22b20aec0db122227841c2832506560c343b4413d81b624444f08385141e2afc57b830708d623c43b489d9019218dc4588b69142e358a06dc9e10ca2277c41e80db11e204f421786c30a8212641a5834f125e22b40ae89d9041a304c33c85f90c6e058c1f081bb956216d20aecc130f5a27cc0ae413d8ca2224406d89e1107a194447889df027a06ec6968d1707ee115422589d9041a2b044c585fd07c22984559827790da179c0f38b80837704f41f088f113be1b040dd804b0e1627741a5892f10da091c3a7894b05f616c44ec8b7b041a18dc2da87fd0efe0c7c06e84b904ee21bc1898a6115a62dda25cc6a70972059474c85e68b63091c3d6849b0d0d06ee4ef81bb102224ba261c9bd1c0d06ee4f98c1302bb17cc4e58c270d5a273c416413d93be04f4478815d158216c426182670e5612f41dd81370376059a395c98b098612dc2a688d11b5e21e44b3899f072e0ec41d28a2713c6252c04f8ba305f604cc19c88810d5217dc2d0882100321b8439587888dc33b4c4ac45b1896e36bc2668101022220842d08276897b1b841e644b78d4e12dc25e816502de137602f84bb944e28220b2c6a7155e079c1d68a08827b277c09e8c13069624bc33c81630936119c25d84d11a0a0444410816502aa2ab225dc4970cf2119c4c5849b0d4e12ec13384dd10420594556823f07162154723815f1532097226ec5ff139601740b3813707761bf44f186ad105a26f42f382470d9600c42d8416580fe208404c8a27166d058e26484cf02c60404088810d02b2119c03f8821141a0264513413d93be23c4218870b02ca1a8c353849b092e27bc216813d1316137456089dd0bfe272c37e89e30d5a20b44de85e7048e024433a83aa93df277421882cd13b217e41a5892f047e2cdc1d883ad0cea3c0437b4871847e2cdc54c83ad144e29dc55780af016e2e020c6caaf02d905964ef831b0992133c0ac810102ca044421682cd031a2a841a583bb125e0ebc50642cd8c8e086461f418d93be00f44388ac082bb1a7c3608daf1a5a13242678159020204442168aad1581036e4f0883d0ca20e2438582e9031a36bc53589ef0d3a1a8434f86c30d8a34b432680db099e1324670810102ca10b45808a77042a09042e3803c81b70ba422a82af056628cc10a8ad3012e0b345238101079a34240ae80da93df06346d783890dc630543268d2d093227bc1118215104204046cb49ef93be2b0424c83890dc619343168c1505d2)) (q (ReplayFast.packedGroup 6 0x24aa240c43f090114fe29f8519093a2e1c277813b0a15228657f8a691591220e0648e1290c305d40bb871890b310e42a8483d8442091c2238a388f6716bc2c4873c8f630d3445447af952220ca376cbb30dd91e5e4e383851cb51e3e024822908862cbc4ad44f789ee1a2a3aec1131c7205bc6ec8b508e9b0e0c4ba473d860e1aa2394c0af04b91c9e1c2832a80b331cc02c427b84f61904155472394460cd2370c6590189014e38480528b530bec07b831f0eee1df45148a63146a229c25789d10d2a197c2eb8c4d178a08d42d48e648107020c370461f8106187a2b9c0830ae5111604184448e43020c5fe448181061202255c08309551c660418a188e0f020c76a46db8106331a36cc08318a50e8e04183a28dab020c3ae40eb810603aa33bc083142119860418ae88caf020c66544b3810612ca322c0831795182e0418c2c8b87020c539454781062162294c0831805149e04187188a2b020c39044b181061e5a236c0830f65112e041872686cf020c1b343f981061cf2045c08301150e6e04187ae866b020c391427798a22712078c72f075e2142029c5c300a61b5c078412d829a091c59c868a820b091c43040538da6014c50e86c30d821acc350869d002600544858a3b15a61704221860904a62bec3c5834b072e0d0467d40f18b86014c50e86c50d661c341158219044a10b407887a311f2246417d81050bd6110c3048253132627dc23c865f1b3e274c59c89370732313442688490f0a1ed41aa8cf505221a0a082c5c312321b143d18053044a23e417d8977020a27141158219085a02fc369870d087a080c50e86b30d3a170422a845108961c2c4fb8277126e016c45a8335063e1ddc5318d6502590cd606e80f707f104b604183990f020b1c531835706aa2fbc53a8c4d178a1454138865910c21ecc11a874d025a0cd213bc5270353190c45a40f180a608ac10c842d0da61c340828a1d0d3a03c448681a90b821154225834f0696151c45441a98886182412982cd130e270c59c8e2281e32874029822b043210b436286b30d4203c448082770bd6110c30486ad035220b213bc6c512021b4c3868a1d0d7e1acc34e85c107c21144483870b122e17fc23c86ad105a20dc53187a70826100433b865702e22fdc1cc85551b2623fa078c6d30d421a74078834f0d5a0d2c2f585c108aa112c294870b0bfe17dc4598277126903c6369870d143a014c1158219085a0414359869f0d421a744168a6308da037407880f70962170422a845108960e6c2938b03112a29940d544b18886182430589db17ee0d2c2aa8e65113604d4482446d905e286c3698053143a1b1435986a10d3a191434c82fb1ce612c41f085c108861824129895108da0d02322c05304062bc441c460b8886094c1a2834102660e5c3c588b28b8708a4029446591421ab21fccb3b11b1014e2328053020a2874361869d19221c245df890b13ee171c2e1894f0e0e112c1fc85eb0c15190e18d805a8c17008c4c986c50f461afc36186b30d3e1b5c3868d9f13a6182c49b85270a16371c27383af0ad9182e23c865f05f60e64626884d10921e143da868319ea0b641598b4311f1119602986a1194229fa230c385157d014e4b780530d861a745f385c3088625bc02986c30d8228ec34e8be70b8e28742e185eb0d5a20b41fc86c512021acc35086090353298c48389170cae0e5c1cc88ff166e0d0c4de842d027e243a029c6c30d821a740298013002a002c1ec86d30b8d014e08286c30d8a1a8434e86470e0e171c2258451069e014c06e839b0a4e34ec0d48894873703741a58b9b08ca0e2c59d40538d8a0e6c739805287371a7438386470b8e112c1a7834b0a520fe450e86b30d42149c648894f11662dfc3c5882d072e26f459b8343115604fc21640538d3a191c2e3834b08c2170c2f583e1020a287436286b3123e248449588e11922253c49a8b7f0f16197c4168839105e0e6c514877f14360c7c62e84b10416081438d80528a8f149c4954529924a228c293c0990a4d06a61c581a903562ccc49445278d4212ea232c8bf01ee24aa230c69d0c8e1c1c1c487b0859b2b0c486411d87321e2a082c6a1020a04746508906823b041423081050d821b0c68b869d0b82171458e86470c8631ac00987bc820b1b043618d170d7e1a7c34e811d0b82171458e86470db6190c36c8c6b0452004c26783db17ce19dc2328104823b1b043618d170d3e1a742218609059a171c32386db0db2004c00a800b099e11943948be7020b04740c88104859b1824221860b0d8208ac10c825304520b340a484650a9226842938c2e859b287436082cd0a8e2bcc02d8df2859b1b043618d170d3e1a842678645059a20142948898859b17ac1a782cc8c8b1b043618d170d3e133c35088b5101a14a606483451b490b3630484430d821b0c68b869d059a171c115821904a6149c4d084651169149e3048443020a064436086c31a2e1a7c350831b0daa133c232811d01920d2c1a2889a88db0e5c3c544658d821b0c68b8a1d0d3e3acc26784ff09ea040470b87f0859b287436186c10b4a191c32286d912da197c75984ff09ea293c6a541058d821b0c68b869f08da133c34e81051196191c16685c70b8200d430587df11b2040408bc34f1129041636086c31a2e1a7408286d30b81041636086c31a2e1a7c23684cf021a) (ReplayFast.packedGroup 6 0xdcc38580390af60fcc04588150536270c00286e315e618443348c6d0d221b6c2388efa85370fcc24584ad10263bea01cc70b06e61b14296803911ae14dc4e180050dc500e60f083cd07761cd40bf8039034a00bc0d341d38e1622ca0cbc0cb0d5a20d43da88370fd60d3406c80a9073e0e841cc83970ab60cbc42983f308fe14b42bf868503a618b40cb829b1139065e316819705371b1446841978c5a23041c58d0911c618dc4a680530dc5032e0658203069a02a41cc848102570e1419583fd06461d9444e40cb869a03640548399072e156c1a5833108821db43e087e30902065c0958d5d1c7e032c4944197870a122c0cb8d350d8a0c246ae83fd1c7e0d8c0fb80dd019600d44128e511729065e1bf85370afa15ec257867d0cf603740cb829b1c7e1dc2240c34b090111062f5855b0f9a298c58684d709b604ac348840118da19641ba84410903250c2ff890688831b141c283091aba0ff471f83630442085c11380cb086e32221f9c8590af90cbe2ad882d0f9a382c2698e0f106e1fac531832f17563bec5b58cad066719743b586bd088215ec29c86d4865f156c41687cd1c16134c70788350f6a20dc3f58a630ae61b5466b43298af615fc0e9853c81b30d3406c41db94c61f342ad86950652135206cc4d301520e641cb81db069634d44a1838506121c7c06c43298d1e174c63641db8152156c5bf85f3105a34e41998e2c81b31b141c283091aba0d8c2e586a901b238844848a97065104ae4808947113a0e140898a6711e102a605481db069a0d2c09586b9065e1ab44168a6307e6249c4888a67070a118a197c5f7120e17bc1978095087f1c2c4f5432f84522a142d1412b8152076c1a6834b15ba1e2c4238d8f14ba1ab4483812b125224441c28a668257228c2f785eb130e26444c68113027a022449740a9869602a448d80a903b6156c09586ad105a1f346238994825702a41a684630916076c2ad8add108a212c3db8b0d19a20cbc2e7869a8153169c1a683850916076c2ad84d302561f043f1882d0d5a2dfc2fb85ef087e211442587b71c1e2c34668832f0b9e31dc34d86b90d6e0dfc29b84ad0af615f40548480887f0e14245855b1aca2b74379837f0d6e1ad433385d10a6e2934653855d095a15f406e80a9087e2a044d1412b8b4e0d341c2848b03b6156c26987cd14c635147078e0b161a33446b286f302560dfc33385d10a6e1ab4417883714361fac256857b0afa02a421f86da8b4f076c1a585a7105a298c58989428b4f1ab42fb890683b70d2c0ed83f3920e246c38589170bfe1acc35641db869a0fcc23183f30d72134c34581db09160d3437283850c0a0dfc29b870b16f61ab44178a1b095e390c50343f389a61a2c0ed848b06960d342ad86e515ba3514422884b0f821f8c41687b70d5a2c34668832f0d360fcc2d388ba87e7122c6758cf907e522ee29b899511b6396445d45a78c0a1c2c5bd44638d7222dc4aa88c306da2a421bfc37f112a39e444e43f3895e12b42bd85a7087e0fca0edc34b03b6243423189070d661ab472c85eb0bfe244c48b8049163a0bcc402824104321672359c34b069a216c481855b105a20dc41a87cd14c61fac3da8d6515ba1bcc480891b0d661a441b9870b09ae245c09586710bfe11e42b98cd70cc614b436a86e310a625c2231c34b1236118c1b989011aca211c52e89070d5a17fc4a144638696246c1a688990202126c4838945099e118c22983f50dc6244c3598bcd1cb12516296867112871c2c48b46718bfe2b2c7264463985e040424d8007099e1c2c48383ff122e17fc3258ea10d5a034441684631201076e0ed834d12220c3408383270452299c1b6838513d625546b2884714ba39644ca41db869a249c4238a5d0d5a24a44e388b70bd6044c338892f044e017458e81db04c924be74a8979064d24a61c28ea5122224245408727044e1f642fe87bc924f359446188f1121224463cb88a89213044c08d8ea5101d23c671f8c990e4d230e74a8a8512a922ee45b89eb1236042c1c18a80872327e41c8891690b302a42bd48538ab6387a3eec107023610b2214c6b90d5a20b45318add0de215643778bef106e1e9c42988c30f16301c32e8e4b0e8a10a466188c68b2f1bf446e870d0d5a20d43da87dd106e1e9c4178aa5105a298c51483cd0e16235c3ee8b370b2e2c2411a8c8506820d1c45e83130372343c3ef88bb044621a41ae81ea8b2f214c13082470fea230464286a517de301c45e88c708f20f9c2c3841b0b2e028c33b47dd85b20bcc17488d7117618dc3428479118d1c9628a87dc8c3b23fc5ab88be84c3091c3a74185861a35620a8c31706ca061404e408d86962474039c15114021c94183826111e211ac23083851d4a27246438af700e6033c06488b1184e1aa430e808d0dc610c442c4905944e2d6453748f1870a299c54f8d6914aa1f52475c9ff11971c24500473587760bc40bf83648e4b098445c893b14021c2439a45338bfa0f9c2d68b990b6a315c34a858f003e039c25687250a6614ec23648a594362a9425684b5091a123c07a84a9040e1c62172ca1b154a31a2130c8a5140104f6114800900ba35ac09e826105ca0932452c3851a510cfe07f8133067d12ee45284ba9193042407e87d4914b0c4418987d48bb7197c514806f19ba325c2ed487f817204cc43f47b18f62))))) (q (q (q (ReplayFast.packedGroup 6 0x120e00786af06220c4c232870b007911964e38111103d10ae389803c852b1abc00787030079079601d830705ee1a9400783bb1532077409b825702ce07941ad85c505290d6e01b8a60852b037414a86fd12350a5617482f3052a0ce637e89f8852b0a5437e89ea852b360c37e88fa83cb0eec0ee803b026e059c06e8d211532095c17482f3060e0bdc352800f03ca00640888109006e171414a89fb123a27b46c188fc852b0c1c54c823505d20bcc16c800f052a245c48988df0cbe17b458486370ffd0a5654c823505d20bcc16c830f05ee003c14a8951151a270c46b89e70d7208342c5831f0eee1df45218a350916274427c8b3f13210a56187800f0cbe0a8c4a688d30d720a544178845067213ec2818c6d13990ce64f485f31d250a56187894d11e61ae443e896b001e197c17b8a130f0e0c7c102898d0bea34bc4f484650c7218c414a886106b50a8e007865f061e0bdc69e858b101220043bf8aa51a1e215c47288e311da1ae462c869b063e123468d872118cd079654c8257046a0bc417482f306220c4c18386a5001e298440280170f7e12ec2e2865f0fb210ac69e403b8076095454c403b86260c4402e803b0e16207a01dc35d06260c4402e8017007607663ea86fd103d00ee189831100ba1ef400785f500be289c01186a700761fc409d87bb068e13bc27d82350aaa102c3568e2d105900ee32f85f5149e100c388840b0d5a176c416400f848e21b400781d9111e09742ce835d00ba017c2f38a270d4a1a9c189831108161fb43ec84370f7a10d42168123026e04ec0ab815f1a96121c04e8de71cb200ec419882d105e12ec2b783e709161f3450d84ad1a9a124a0ecc86d03b2017c12d88030bcd0766436800f048e079404881d9060e1fd419f8217044e2cb41d882d483b307940f38091040621b4007824705461fd45968345072e0ec40998339042a15dc4a986590cea10e430d8623094612dc3c684210bd621fc436800f04c215c40ec84ff02de03744fe89eb0d5a120c41c891d1a92255a25bc7f510de12dc1e186e28947128c3f744838d5a20b453186ef0e561ae46914339848e0a8c59687f507620d14099839703ca079c048809f0f1a10842f5887f040621b4007826115a60b5400c80350062088c365816f08de0ce432c8675086210e42338b3309fe160c0d184830aae1ab4416883514c61ed433f857913da38544a645798af218dc37786b911c5155e48c899313d2274c4e288f90aae23622bcc8dd123a265c4eb89c911fa155e07b8ab8890722144b9899112a2279c48b89d113f6270c47b88d705f6346474180828673079c0b7878d084221b400782470dee0ce4233858486731a8c2268483099e141216ac43707be19d437b42a383ca079c04786a706260c44151813b0fda059c1d880351a3e10d442842a386220c4c35281e503ce0244436800f048e1bdc15183b1067219d40b38035086d0a8e35282470dee0c4c1888ad303ca079c048878d084221fc436800f0fda0f341518b8105aa05bc01a8437085a19d4233870485ab05642c2850508ce113441f41e58f1a10842f5887f040621b400782470bce289c35286a7060e0c4c18887ed15a604dc09d809d0dee00ec2bc865903ca076416a87b9006a05bc2ab89fc85ab0f3456982f70d5a20e4417877f154a092c0b782d50446155c2b884ff13d626542aec91b11f6161c4e345578e1a12f441f850485ab10d42168233071230da125c20301ba00d418f880483b321b400781d883cb04ec091878d084217ac43f886d001e09840f481e102aa099c26681e503b307644fb41e583ca1ab4416882f106e20d43e68a6314362a943f587b507a2092c61c88dc8497092c43988cd130e15cc4dd424b9a9a243c4678989168e27320f2c9ff11b2264c3d189c513a61ae42ad853708f229f20ecc99101721ab44178a1b105a298c123826110da25440ec89d103ca1fd42f38345072e0ec402f813313f6097435c8bd91d0a1bbc48b865905f61bdc2c481fb14860f7c2458035138613fc34341e5932202e4356882f14360764345814d13ce2744436824710721dfc17b86a7060e0c4c1888917002e006402e825d04062b4c01a8031063e27e40f289c31c7220fc13384bd0672059a0f2caa51436221424583e71a3203a425688d70a5a12ac1c581e5035507661238b2d02762ce416a83070622217455b824b1386245c00b89e70f76076427c8b4711ad0b56596813b049637ba05ccb7b0bee053443f8105017221743fa868b00be0b5474f453d84560fec6b844db89360f72249c52d01b511061c28a911d4a1f7c746810f0e4d076e0c383608253124c09484d6832f298c0cb840718da1e6435a84b0832f1ba452181db09b503661a580a881970c241b6871e8153036400280a907320e5c37286ab0882065c1a688b70196236a26dc615080e12063cd839a8883036400280a907320e5c2ad86e50d560cc42208537161a1f344aa87e306da15f42b881cb172d11060548005073225544e3836d14ce2a7c22083091932328c1954441864a044c1a68eae865f2ef445b429b869a22da0cbc36d18e1032e0f080ca81b3001448d40cb879a0bcc2b8408b8092110c58e89a7086900e608d8556800b02a41cb839901b20d3406586ad106e1fac41687cd032e074c4178a1b14c60e7c1d08d350ab6382c2698e0f0d8a) (q (ReplayFast.packedGroup 6 0x3c11188f905fe27fc38189f7007a18dc6b9823501d90bfe26c803b02aa003c10180cd0246274c0998ad713d205944e284ff1b3e121c4fb416588062de46c28bd082ab033409b803b0406003c26e82ff03d205945578155048612f4674860d1c721c0438489d50a06105c251450393da367c4f344bd89ba0bfc0f38a27019a05540b281330076080c00789d314122cdc2058ad30456133425e89e889bb00ec015805f04b6289c358840b141112f620b89c485ff00ec0b78035019a04dc1dd8133001e013417f84d9101a12f453b44d9809a1c0400787091aaa36cc50042ff82de1c0c5b2800f007600d406e80cd026e0eec099812304060cb44bb888913a637ec40689ff080624640f68215043229dc2ad8f0911f227a42f587cf0fa6162c6728aa50f4a16bc0c485d50c26199c3fc82ff0e3512f640682190079033655b8aaf096e05b40668255019a2adc55784b702ce14145568e28819b12dc28080cd0a0512de01d825100be289c1a340cd956e2abc0b3870f0e02003c06689bb094738644e440cd95c61e8c55688cb001e00ec01a84b7094614dc06e86b9019a100c2ad8ca6896f23246fe80fd1c2d128e44388dc819b14dc01d80350406003c3f889d113ae0cfc06685f50b52243a249c5f308f9120e61a84ae88fb197c3c586ad0d1e2962227c5f309850f163568bb317b1099e1c58dfe83cb17cc356882d105e286c0238e6b1192272425b891c808f156c716403b808e00ec37e870113f900ee02388eb008e00ec026c71104a900ee02681e5048600ec557844f008e099c00783c50e161c244fb8d9f13250f1602681e5048600ec557844f008e099c00789fd1aaa0d766cf899484cf36ec4e94047801e00ec02681e504862abc227804704ce0d741e289d6889f04ec6ef8904878b1bf437c89d486bb099c1ae83c1932e1bf44ca435d801e01340f28243155e08d401d81bf02460f020dfc4030bee06fa133c00f009a07941218169046a099c1e28123026e055c1dd82650bd60d7420181bf837e381a1aec1e504860f140268169026608fc3de8111009a07941218169078a055c09b83bb04ca17ac0078267046a261c09181490d5a20b43e68a291a9a1c341ae43c5809a07941218aaf00760f02133c267009a07941218aaf00760f140b6813b13110f1602f89051311099e02681e504862abc01d8267078313740b64267801e17dc355804d03ca090c0b48aaf047e08d40a48133026e04ec19e8157077602743f883cd04ca00dc01786cb0d5a1a34416803d13a21f34514865f06ba175c36f85890b8d05a655786870ca605a20f2c03b1532137412e415982b22654385870d1322156c5bf8d39105905660a586ad1a2620b438984828297344c386404d809a099c007847d0296289c1d883a5078a0f0c02f87a304ba099411f833d0d5e373c5d189ff11b238a425186b90a6e14144fe899300461c2c4fb803d08f2197c2278a7d101a15546c9414b88fa0134133803b001e1cbc0f28243047e0f04099813702be05641dd8265079a1abc28289fd0e161b7c0a5803c88fb013428182558e1a27f20f2ca99068e057c12e404d84ce003c0f2804d09f21c14389870d04aa0f34513805f04ca17ac2494255807612f2026c6ab04ce00ec007804d07760bc454c81370772241411f825502ce14140888422809b0134007802303ca1aac133803b079a289c1d783b100be15c412e8265047e0cf401e816700a6113c52d80cf0d5216dc2dc8afd0202141429f8850889f00dc01786cb08ce113c2268afc809b079400786ab04ce00ec1798b970e061c2c51383af074a017c12e8265047e0cf4304868d02ce2e04017804d0847008c658847c809b008c28286d1019e364c4288439009a108a25ec2f1078a2822232c9d108ca275a25dc6ab0ae20e141c586ad105a20bc50d83c9182e275c4e484b7914e23721e4ca2907922744232cb0913990f262ad8e2d1386235c453891683cb00ec1e1872f0d56079425285050e0a1c4c386899501731cbc00780b9092507961e4800f0d5605240f2846502be097413282350bd600f438586ad105a1f34514835c852b1c4c386829488fb0404151446587860f0601d834285471fc43de8d130fa907961e183c900760794132805f1411079601d83c306860a8c304803b07861cbc1e486ab04ce003c0918133026e057c0ac825d078208d4121814b130e270c28289bb0e0a16c40f289c8829713fc232814b0b8e11f425e869d0b3215c420686fa88fb14642b544658a7a20ea1aec123127a2654201847d0d2a1362151c60900760f0c39783c9001e1aac36f85b7052a04dc0af815904ba090c48a89c709fe15c4151869f0d8e1b2443a8c3685471aa437d84990ad50a563558c3b0ae213fc4e341e594ae1e2a01dc00f0d4a1a841838313061e0c4401d81e504ba09941ae823504860cec19b85eb079a05b40b386af06b60a5430485c7122a1b7c1518464894738a44e242a38dbe0a8c27c870513fa124e356882d090727e45008995137a2752151c4a50dbe15c428286fb1bc6155415186ad106e27e44ca8dff0fd611e471388da85472bbc31f8394852b03743578311060e003c14a842b090627fc48c89e91c52121c2b889f707120a8a243c70b13f9120e18383110bd61ab44178a1b0906121c38589eb123626546ff8b4711b5121e357803d001d) (ReplayFast.packedGroup 6 0x35341da41f9939a2d144c441f5955e0f1c16b41e583ca344c71b41e5920e265c4638d4d194a229a09bc0b908460eec13180cd0d5600ec007853d007603c40f4816f006a03b4099800f018e080c3f881370fb2105c3de4137818e00ec01a8133024602e421183bb094a003c1148805171a1ef46ab8403127e2de417d87d70efe092a078c0b9026e204407841378172108c1dd8263018e129406686ab0076003c10c8136831b02e421183bb04c6033400786ab007905a670d891c81e302e421183bb04c6033406384a5001e1aac01d80f1045604de282842a81e31fc405c84230776098c2f580cd018e003c356882d0f9a298c078812316f2100c3de40f18fe2003c1a3839707620e943ea893f17b22b2438980168173033406384a50d5600ec101800f048608fc1278aaf01e204cc09d833d079a04dc5c980b902d2089c1158223122e244c46f8b7f0c6e2be20b4c805070a3a5209bc03b048603c4007813b047e04cc0918235019a05a401a87f1037e1ef205cc03b049e090c55780f1067a04ec09b809d047e04cc19d80c7094a03343558b93031a0794382870d0171079606686ab094a00ec127823f048602740078b93155e0f3411a81e501721b5c52d822b012a12ea0f2c31b0076093c1218aaf079a08fc00786fd03ca15ac0c581f5072a088c40f41f591ce0dac76b874083cb10e43648435081a1bec1118a791dde0e520c6c0cd0d56031c252803b049e03c409d833d047e04cc1218137013a2e4c55783cd06760e2c05c85050e0902e606686ab007615c42c280b90f7a00c436540f184862abc11f8235019a031c25286ab0076003c067816d01ba00d40fa839707620cdc190818d01fa23241ed8437086a10b41ee849301e22e4c57d418d944e027c1d283b1072e00ec11a80cd0406003c0c6822503f2079438582670e19079600780cd046a0e5c0fc849313f20e5c1d883a503f21c4c01d80cd0406003c46d895515ea14dc0f287770efa298c51a8023090507e61d283b1019a00ec101800f03f21c2c500418d863600ec11a80cd0406003c0c6870b03f2003c066870b012a11f41294321866e0e941d88397007600d411f8235019a003c1dc8321067e01cc77b86d108fa1c2c00b4321874a0ec41cb80cd0642003a1dcc3a507620e5c066803b001e08a4190c91d12021ae43c58295922e1c2c48d418d93d625542f7818c83f327ec4ab81f916fd099e133849312a1099e17d86b9063e1e2c3bb877d110a25cc46b88f7058e298c51a8083160e0af43788a8904e20fb20fac0cf068600ec1218aaf049e0f34190823f018e1294189826717190796101870b140205664ea855b114e32a43e087cb1436298c3bf882f063e1ab434985d118d9031e0638aab155e07d40ac83b9106602fc19f831302662434067816d1876037407e88cd052a07941a34295939221cc00780cd0076080c1cb8a27074a027c4a382fb15ea1ae43bb8a130f160b1c531882f13860d5c0bb81730e262f6437782bd0d5a173473a833483cb08d461d80cd001e1cbc4dd829503ca270c251c70b138d0ee6063815915562abc06686ab007600d401880cf02d204dc09d83bb013a1b2c282858482b307d45558aaf019a00ec00789f309462b4c1dc8227045600d40188223019e12f409181370776027413186cb046a0cf423781590e06119c2178431089a15ac2068d330df505660ac890f13ae27344778db913aa1c2c4e84159837e26344cb85ef02b107d601d81f5153229da211c3af1a4d0ee601d83b9049e2a621dcc0cd001e128c3de85f709b213fc5558aaf0076080c13182350a06023c1d78137079a033c19080dd100a108c35683b910720bdc57845038946003c4f987f1086a10dc3de80cd0ad606fc09180cf08461c0c1d88c3b081a3baa26cc4a3001e27cc5558aaf019a03b46908123077629dc13187bd0fe208d40df4253819a00ec1018917031a25420fcca1515e9057e4568d0e818f00ec12980cd0d56003c0af80c709b207e41158035007a033c381813b1392140c4dd41f98076033412986ab001e20cc0fc8219165a00f44dd87031392140e689871289b30334007831302662ce41a38c3b13760e5c1d289c9128e344c35c87130f16270a063c4a309b2031c0ec80cd001e1aac01d8219007a137633c870309b9031e26c84a3001e008c658815f019a1aac01d80c70fe2086401e870b13a9031e251800f0076094c06685030a7e1c4c00b80c7112114fe01d80cd0d56003c29ec2190855140e0668d13001d13660af803b006a033c25e80cd0d56003c01d822b007a1c0c33c84d909bb306450044d9801e0334355803b045600f40a48d130e1624f225ec1e909fe05ba0afc03b130e128c25e87bd0456057a25ec03b0432057a251c1330202033a0c6c77915e9057e00780cd0d5600f40aac70b132903b655b818c819b03b40668d4681db03344c940cf956e2abc0b340cd8076080c0078023019a27cc09d8dd7156e12dc55687a3155e05b40b384fb09f2037401a8977111227147008aef081620346e3891911b230ec48280cf1b260e5c1d782fb0a6e27fc04f88510aaa0c7c35c850d0eee1df41638a63146a0d5c37a84b502e6199433383e30b85033601d800f019a04cc09b83bb02aa057c26c8ad701da203453b82ff890e00f2076c4d9019a04cc01d8ad713d2274c09b83bb0406))) (q (q (ReplayFast.packedGroup 6 0x20fc24d8a97148107ee5f9871883f3125c28441ad8d9a0c5478140ed8e4e0c941868e86819b0e6474d40838106238406680ed11f6033404188e1069a0e1444b8a911d0e0e141958323021e06b20fbc1191cd20cac3a68ad283b3166c18a86a8835b0c2c73f414d8c5a16f42dd86e10cfd049e2fe86ad167a20ba078c681035a19fa076c34b11bd020e041870d11f5020e0ec80ed11fa0ec4778808311be0c1c61d81f7195623ea076c0f1024623a40ec80ed0106237c0938e87105a04fc3e68e0c81e303c4183814c81e31b9407684a5019a1aac1a18345075e07e4477802b048e142c01180f083f303344748d13048d07de01a80c90f7d07d602983f683b307640a641e581020c3c53282cb1b55076623088fa81db020c46f88ed01da0e1447d4127819a1ab42fe85f7024e23ca0d6c0ab0ced06361888ce282cb1fd474e834082b7162c32f897f0b5a104433f41598baa1764160823a829f125c24d8307152e0c9c0898941154d03b654f80ed15ed053646f8083819a0d3c041414189363a1a09dc5750c0503b6533811b0f7d033e2a08b18819b3bd447d40838056225a033c4d31b3e219a032c06700ca0c0404140b594ce2a7c6fd8ec7065502ce12a80b7019e02cc05a89fd13a608d4235838513d23b1457b89c501ba1d244c940b5816a27fc05b831b019a22d409d87a30d7227f472b838501da07447628bb7138a0e5c29b813f093e27fc68385550a1613a209dc0b7060e0e941b68bb71bd502de05a8487019a02dc4fe413780b622d205bc0b7116903c627584ed0a4215b206ac2250e52036a067c0cf019a03541a080f11169036e1c4814e816f02dc4fb40d5819e033406d80b3116a102c6b982ff0c1203544fb40f193fa1c3438583b113fe016c4fb40cf819e03c44e240cf819e37ec59c89d3045227a410180b3060e0d1409181651325033e18380db019a097409b8327019e0c1c5128029023e03241a383c3064504de64283c3153904ce2d086290d51036e06d899281db37ec23040db8166033417983bb075e036c48c80ed068e05044e9813313ed03b617982e911f20eec12b81370d4a1a9c205833b13fa27dc01186fd13fe03b44e984eb09de159423c850b1b722c744f440ed81da27da09bc9f7075e2eb44e9813393fa1bf44ff80ed9b3e1c3206dc3bb1dfa093c06d40cf9d8e2d4a059c0b3132502de05b870c816703340678247116a02cc64280d581aa27fc05ac6fd13f902ce06680b513d202cc06788b501da03c6762838513f903b61d889ff01ab27f402d870c816b091c4148443025a289c56b80b48167033445a89c5019e02cc47c82610f46091c06a80ed01de395c4fe40ed92320c1c07687fb146a2d044e989fd16720e146f540ed9302080c06dc46113f903564e282fb041a09dc3968586816702cc51388b513fa091c642870d0dfa02de02d89fe816719e4076844305d2091c048886908160d141a083b101aa2ce440682eb042a15dc51080b3015e02dc33a83ab09c6139427080f101b636fc36986dd083a14aa06dc64f0ae2115c06d40f187860aca06ac261048e21a4205834107620e5c1a2808f012219e407684430bd60ba445a89d312820b545f180d519be2464078825d02662c5437b41338f460bec4ff86b90cf2162434e804b051604cc4fe83890e1a2b44371855b11b214b46ea4133840627a431682a50b5e1fcc521848b138a21ec1ff88071642193a078c09105d2096c05780f10dee012c145896881e30ab433a40ed85d2091c248880316720d041d883ad0d1607c41ba804b0ce9033e12380cd13ee111c067883d05da246413084911006097c49987a313262ce40968345072e0ec44e98be30d1627a406a89ff06ea1ae432c87130ab6142437a8e39108a271413b8a1b1681033e4fb8447048e033c18388b11b1a0b9c12f8dfb01920c1c3fa83c315ed033e47c89f7088e091c066888912ee2464067826105e61e8c4c9880304c6097c6b9893305f6013c03083970762027c4ff80ed0406125c59c871315ae20344f481fb0492178c33684010cb203c418f80dd1c7103c635c87770efa0b1c53187a7160e1bd41348271147a294c1f2841481db2504345814d0465033e48c89f7088e091c45a888904ee098417987a31006098c12f8d7312660bec1a2804f040601841cb83b102460c7c04f89ff0eee1df435c82c714c61d441ab835502a606b413482710896205c33486ee818f113c0a640b982ee05cc2e1406f86a61a4c1ac403b98ba12aa015c0b9007600ac12d8870805700ec05c8259096e056c02f8a27079a04ec099812304a2108c04e802b001e03343f884370f7a17dc20186ad105a01bc32c82d7053a1d3c14440b98076003c05c8423018e04ec5968b390046033c0768347155a1a9c277803509f20ec421a856c818f02e421183bb04c617ac06680c7007603c40768123026604dc0fa8159006a1fc4356882d0f9a35340ec415983ea0334063813701e203b409980b908460eec13185eb007605bc0f08159045208ac40287f10fbe1ab454388a682b303c40b781e103ea0334063813701da04cc091800f0076080c0c687030546089c0f2890f13ae233c07b870b02b107d601d821903ee0334063813701e203b409180b908460eec13185eb001e1aac101803d0e061a24356882d105e1f3450d8aa503ea05bc06e81f916f2) (ReplayFast.packedGroup 6 0x16d2082c03b0d5603c678880e1870a3a945338eaf1cf61c9a040c70b1166014c4578081010600ec44d86c5113a1afc45c839912da10f4386884f113e009c063c6370bf21ab4416883514c61ed46038bef0ede392c16e864481031c2401d86a1071e3c4201dc019004f1c2445a40198e1a213c44f80c711521c2c4598047113a009c0408b7d0d5a20b44178a63154a1bf445c86b9180e2fbc08288af00320e5c513876f013e14a41fc40198d5a20b45318105115e20bc5528a1b048e213c59b87f5190a0c4c44c88a3101e0f9c093801900762a52040c0810e1622cc38680c711522dfc41a87b510721dfc4168a6314ba17cc0138047113a213c44f86b9180e2fbc32f816515922fdc13b88ab072e3b9c59b880f01c20b0c35e82cb0d0618e416e8a3c81c3011c44e884f010639f41c4889901c2225407b8af4804f011c44e870d0e1622cc06388a9109e227c1018461113206342f98b7f105a20e4417883514ba298c3ad8a1b0f6a02046038bef0cbe0594564827711560e5c7738b37101e070404180f107120ba431680e1079a338415988950396009c29b80f7180107062f982c30d7a0a5c165418d8406118444c8047113a1c340c686fd117106365be86b9048e080c356882d106e298c3d38105115e083404182e904ba013c6fa415d83aa020a063c15d025a074c386815d11462e8441a87b5105a28a42ff8053008e227437e88b90d72197c063878b19ea125c1cb862d031a3b9c40783fb0456171c2c486a5186105962f9855b0d7238c20aec8a303a61bf445c870d008e227445785fd0d5a20b45318bef106a1ed441b87eb0f4e28a4252884f113e301c17a808302ba18b431a862f0372027c0b282351612091a0dcc47906ce28f42e1875f19ae34940eb416585d20e245138165068e0f3435081b9038207aa0aec47919ea03c434282470cb219dc04f80a5144e10640b2840102b90bd63868479109e227c146863700ce33d433f8685112a197416e85731a4a1d142258cc308d9011e1b98046818f22ac451868b018d0bb6242808285d7305404142b98d0a0ae433f42e78dda1ab20edc3a903b50b5e00a800b00260f6a16ac57707bd077e4ca870f13f211e4269868b05ea156c37282d512721aac252848b10ee27ac2fd83e714da14b429b88db05ae286c5528b4101ba0b9c17581e11a06077a175c4a50a0e08ca173c383070e15720efc1e103be059c027805d0836207c3cf8a631aca1e8c501837119150b5e29b88db0f9e1e84586832f0836048c0f08dff1b950b5630382cd8e021c446aa835d140108961128082849b29dc12642cb8d7a19fa161c5910c310416082824710ba18820cbc55b14c61f3463682770de61a4c348819709a90b061808399160d0ab65b383f307f104b609682470cd50a9630d80c485470dbc04141b78ada10bc28c8086831f0f642e24117822e23640c5c70911b505c61c4808281d7162c1f383eb01d5045e08b88da82d30d3c1a58895005622fa08bc8d3022e052e45f834d0696225422088bc822f17e408b88bd1d4a11841c28e8d0dfa1c3453388dd119a052c2cb41178056045a0a5c5f9072e289c04f842881c3020c07882e9171d02563cd872081031bf403982a2808f1c3437e802b061e0e9413086c50e12038404080b30682011c0db8c890b32062c3a9870b02e2117c0a5834f1155011e01583a5061e1b141a082350e1202cc04086fd04c20384385870d0b960254356882d105e28a4552818b08ca063c0b4804713e907961a7891682d305a44f6418f8e160e9418786c5068208d437e870904c202cc04a80e10e1a02042e586ad105a28a40c58465105e286c0f28351174a0a941e4804715e6063c1de418b874a0c3c3628b2903ca2eb4773841d03150a9673e82a38e1202cc0158752836f0754174822501b6116418783a5165207941be851d079a06dc009818a81c30de4070429d8c6618ec258428b9272226c398891e84cf099c2c042898a2614442bd42778ab232da133c50f0afd096e29784ac84b312b4247848d0e31095e1618e76849718ec3198a1b0bfa0f9c62288a4846719cc4fe41f78efe2a945dc40678716092c11980670a9a095c0fb890684af0d3c1a588a304a700ac492425185ba2c3a11dc5f90475093e45c80d91155092e3848067132508ce03389868157197c202879d0f3608cc57f8681015611d422583a10cad08ce3188639039e32dc1cd41f98c7219fa033c06703f107960f283a5061e19520fcc38b1aa627140fc88a9069e3b2448641f98056330416641e386962432033c70d04661c2437e854d010607e412580b30e160d3c45988b908f217fc356882d107220bc41b806714c61dfc55287a7092e215444e82fb0d722fbc0f184cf1e0e037411f8b37063e26a41cb8203041a097c5e28443115d078e37e88b90e1622cc42a889d180e134c1c583e10826078c48286a114c229441fd862d047622ba0f1c09f03c60bc43a28beb0799019e05985091156019c6898eb1158a091c64a8dc084970c6c6d28f0e83f30e2c2a68aeb0e2a0784086802b034a248c5d1816700ba01f422a81f9099e1a7c528423387161c3437e854d0e161c240fb891d122e246402d889900562bac054c8ff0152243a0fbc1f704650926122825c83f31534229845b10ea134438a81f8848702cc49b423b841a16d2119c119099e)) (q (ReplayFast.packedGroup 6 0x351c5478cae86670cfc078833b1a5e06e419c82ab006e06e400481490d4a17142e381d306650cee19d8d52867f0c3419ec193067103c60a482ab0676047c07883090c4d03ae1f780ea84b32fd42da8a950b6618d4255858f04b10cee3848193067603045338ec106550cee185833981820c8a19bc1131d5d0cce45b8bfb195d0cbe06082e0865306f4569416d88a6115c264408382da020a06ac0d50105036e06d8082864339b4041427b84f6020a189cbff01050046008808286232c44041430f9042020a184c97d01050bfe312808284030804041428d851a3b8217dcba701050bd6772808284eb09d404142ef9b7e020a174cee301050b86507808285bf177404142cb9d76020a159c64b01050ac61708082855f0df404142ad9cfa020a155ccdf0105034614680d085530e3c04142a7918a020a150c2ef01050a7e5b78082852f2c04041428795aa020a142ca8b010501c6038808280db01b4041427d853e020a13cc2a1010501fe146807e849f09f40414231854e020a117c641010501de03b8082845b09e404142238726020a110c2e9010501f6146807c843f0a34142421b851a0a1a10ac2b1010507fe157808280f301e404141e58c9a020a0ebc2ab01050756159808283a7192404141cf8446020a0e0c215010506f610d8082837308b404141938442020a0bcc387010505961bd808281e30e3404140c18702020a00bcd5513ee005c45980c102f2245a060c017018222ca00bc9f9002e011c0b28934802f064c49a8017037203c448b41b99aaa27dc01589c083272cac48b801701e303c44fc418d95761d720c2c22914bd05966aa834d13ed005e6aa89f7002e279400b8d5513ee03044f84017830a35544fb89c3126a05945bd89e7031a08d419c858b1aaa27dc00b88d7005622cc1a7891701de27ec4fc846104061c3429b81d10d5a049c416882f106e28a450d87eb0bae1764738857d0cca073a0c6cd5513ee005c4e18935005622cc1a78917031a321c4fc418d92a230f44fd86b9005622cc00b88d7167227444fc8cab01921c341a3853703a2156c6af41859aaa27dc00b8935005622cc0c2834f122e22c44fc8c87019232aa0c2cd5513ee00ac459830703c9059649a89f9005622cc6aa89f708d6079200bc165002e245a0b2c1651166355456d416582ca042c0c2891682cb35544fb802b126a0d2c0b28916830b35544fb81798056276a0b6c3871a1105961c88a911d0a0caa060c9f9070a3a9454881bd018104160f8860f0bbd03c6752838514ce3af4060ce850e4d005e1c18975153e359c00b40ab9a862c22052c09703ba2aa2051c4f5092e333452389ad07b1028601e825e81030aa40414021891a156435b841f05ce1ab4331882d105e20dc531882b14361fac4c782ad17e6096c43183f30afa0cd43ca87550042064c0608a2318b605e201cc6b5189500360b680c902dd0016040870d0076226c00680a3000a191c22886fd0e1222d412780390d4a328201cc5c7030a087c118880e800b0014051803b11360e14040870d156a18f42cc86fd0e1222d412781850072125c354830b101e08c405d4039800a0034051870d070a154401c830b104a2a0201ccca101450036002838501021b8c05588af0c7a3c12002c3850102001437e80ab0e161c24457800d1d2e2272006c70d0076226c45a824f116622e401d889b0732127445a86e30c5a10bc386884f113e228c2ff8479114201241fb84a10616203c01c88a90a161ab4337882d106e20d42008a630f4e1fac3da8c4d180e2fbc20984190cba0f8c05281b8800b00ec44d80810a36001444e870b0dfa1c2436e80a1116622e445a88af0d720e643c5804907ee1284185880f0462253a002c51f0a3610e401d838501020c2428e8e3d001a0da41d381ff11720a14184870b0e1222cc45a822f000a22ba055c03b0dfa22e43858709014222cc45a80051139028e457803b01461c2c37e8709116622e400288b4814722bc44e80a18dfa1c2445c80c71169019e2c5865f105a20d45148a630f6a25fc11c8277080a02ac3ce879b0eea1c8433f868108fe0b7a002c5f90e1a226c44f88a308f22e844168837106a28a453187eb0f6a001432f858b19ea09dc34182390c5a18bc31b8635010612c43b982df014e393c2c0400591461c3444d8ba1106a1ed441b87eb0f4e11e42fc8005109e227c07883a1073e028420f84270ab234940dc857b112a387c296852f00ce1a1431683bc814311e4051865d0dd60414050833281e31c3444d8ba1106a1ed441b87eb0f4e20bc552882d14c611e42fc8005113e1dbc078868f0d6a028c3738105082616b404ac095081104161f283e707d212c428a87990e6e1f6c204832900ae1062051c67f0d061c843cd87390812104c20c83e90146015a078c89b0e1a2e844168a630ede20d43da88370f4e11e42fc8005113e1bc4377855f0cc603c4209841b08121d1404a80a481e31aac1f380f11151031e01d86ab01e2031c041803b11360e6435c870d0dca093c355884f113e22a438588b30bf21ab4416883714c61e9c53a8c0717de1bbc3b785550cba1af45cd8899020a22a4451850b07ce2f1c27341058bf21ab44178a1b0912228c68e80dd19bd031e01d889b0e1a213c44f81051152074c1cc86370bf2031c356853507d611d4416882f058e2a9439d82c10526) (ReplayFast.packedGroup 6 0xce607f891306fa0ce44f443af8e2227a2008c315002107960f283ae874b03fc19c8912842f085c4f4870f13ce00ac02d88ae842f03fc489834f074903fe4f580ff0e19011e0f081ab02ce011c0dc8b3281ff03fc20689ea83ff08bc04040ff887e10544f388370fd607fc07f88af03a2085a07fc0ff13d507fe29b89bf13d60e140ff441593ce34bc4f48ba113190e9601588ae80f30e9403c81aa86cb0e1c1b3417f86ca05fc04e41ff94ce2a7c0ff8a550fb1104608d872681ff0e1407f440d870a1034186830b1ac2356c3ec440d870a2a4c191810303fd085e38e898c8313062419341ff844e085c3ec403183fe075c018807a8817042c1954403861a25e21fdc34d16d901a6238806887ef2dec00b89e90bf6264a1f9c317062a20121f6c077021206aa1efc91b03b60f7601583db869e22da1e4c5ff13290f1e1a7891a877b0db41dcca9f1d850ed60038d7885af131c6c54015873202e2005c00b05ae005400983df07550a760898abb1c72339a0c6c11303190a4645b821f869a24e20edc9390696246a004c009063102b621c8097043e076a034c63b0a7201a41f2873e80a30e6435c87770efa1dec1638a1f05820d5c76982cd04d205d40b981770cc216d431d82910e0e0a7402880ac86730d3c1a58339115d0da610680f715be2cfa152ca7f070a382214ec3f90b860a7462b41a780e2069a0b2c10d099504ee2ba82a5027500460b2822d0022060c1b4428d8c360a3217dc2fb09b50ece3878307048e1f221d8ccb90725071627581c507250b7e0c082de875f01e40ea41eb821631247404191832207aa1d6c1910aa106860c88552823f064408f407f832201fa03dc19100f5011e0d08046834f069c02341a38346011a0d2c1a5008d088e111804680e301c4023407780ee011a035c06b008d04260848046822b045402341e183c2011a1d4c54d008d0dc61b8804687170e2c02343838706011a07ec0fd008d040e08180468217042c023407980f2011a1d2c54b008d0e862a780468307060c023417f82fe011a0c0c181008d0e56372857087271b942b640938dca024a1c8c6e50ce901ce37d8072871f1c14039438d876601ca1c4c56700e50e1e1d8807287031bf4039437d8e0201ca188c2210621035611080d4811f14dc04742818d760a02131c5ff15c9096e2ba82628477123412d40598c6e08ea00ec01d00b104f6304813c86f71b3c5164011862a00421bcc4f514550dbe08d896086d700ac58143618d820d82171c31b05c50576029815c862703041894367860e1fd20dec0f103790486380812086c318f431543218a920c821aec0f301ca1c62150c6fd1aa201ca0cecaaf09ea38a4554408f81de07440ce406d811e0a8403681cf03a905960b2804686b3113423340ff934a03fc195821715221f6207fc9a501fe2a7c3ec409f805624c448983590dca048404f4359805624c448980730e02027e1a589e88107027c5018083008e14dc04d43538d5a37440a240218a5e00820bdc2bd02f60d5a19cc02b126106f61a9830b037a0ce21a9ce01055506ae0d58046850318cc6cc415185020542194c13f0a1106e62a2804682830ca40a084cc81db1264361873c810306e41c280ed005200bc1428221166a020201ac3850d4a0b5454980350645094e1a58252860b041c08d87f086071a5c1828303004a288a1a3c24714e109b613682710e3107b650d8aa503d90cce29d844885d70f9c1f583ef0a8d0b8e38783331b490b362c686330b5d09d6077851681730d541ab82690171092e17183cc847b01740b7816709be1f42119c1cf04e9046608c804683db092c29941b781ba042c59f8046831303740858b950a6e011a090c70f002e1c240398711036e0b34090818905d60d1a0c4c2331ada083431b865f15da2652090c07312f6223438881b7059a08cc6b683510b1617b432f83530d6237244ca827f08f20f9c2198a2b0c5a18bc31a8121009e017420d881f0f3e1e840f68a6314362a9413b8c5d02f3062438c4121844200ac2528121039e097411a840f1a7a075c4008df114362d1a090c2210056207c0e08297081e08f40eb8aaf155205e4090435389f609fa1a8c1df068f275427d867284671c4417580f10c6e1aac4ea84fb132a11e411983458cbe10ca175c4d304fe077a0a3c05f001a051a166c70913d61c44039870f13f206dc25284b9132a367c6d089d484ff36cc4ca41c392460da41b081c318f106de6a9870908d2140438882cd13aa368413f8d2b027206da086c10d008d01ce03988ea816f05e4023408d80a60baa039c08d127601cc1a288cb016d0d163558073068a2472096c02b02590d164ff8a0b005624ea1a0c0f717e505361f088350f6a20dc3d38bc70299062e2788e8882d316bc2d6820f040e1c5a0a5c5f9154a286c5a48cf71731045e0878de4808f236c02388bd031605a446c4047808e062c46c846b0295011e023870b11ad011e02381171181011e0c588d9008e052a19fc70f0dfe13f427b887684c701242f48881054a17920bdc17b0eaa0fe20b1c1630b89093612682628677213c015885e8187030c3a14333869e1c3c059414f860e053c3f787b3154e361a073c48f01ce12ba197c32f127103c619980f101821c241848e5f116d0cce07882ab021e1c2445b40f19aaa0ccc388833b05560cfc07880090e12)))) (q (q (ReplayFast.packedGroup 6 0x34028820d0c6e25ec4e381df07ce161c57687fb0fee198c32e87a7146a1fac40e84130476094408440b59a8e0032028c09f0bf6351a006c00d13fa02d43868993018611e40018243001a27f433c83f7111225dc04f863714fe083417c8db903da22d40bb80510f461b1407285b50b5e2fd41f283e90b121a3c34a858f01e60b4c2ad82d50a621b641ae81f702510b56001855b018609a472687e30f9a0cc426b40f3911225dc06e8e29063e0c543bb877d0ef6327c53187eb0f6a15cc4e940e584860be400189930cf20fdc44489770fe61ff43fd87f714c61dfc3f5881d063e03742b982d280a3027c4c980c308f2000c6dc824305f20834006867907ee22244bb86b900a22bd41cc80dd01e603941698add04d2213429885390f0a09b2169c4a513a604bc124426995ba29ec7264177801a27f41d4838b016622d40f08165021a06940d589231c822e8c0b384cf00ba1a7c602807c801b27f4006870c82e71ae43c4835504e209a41ab817302ee211c40e84730d0a0b7419980b8801b27144c980c3013e003418d82bd151e0a92006c9c51326030c23c800304860b4c04f83e70cf20fdc4bb863714fe07b4106858705f222d457687fb0fee0da40f086590cc619743d38a350fd62074209841b04760944200804f001a1414269810988121d143cc855f183e12c2006c00d02de042407e82d504820eaa169c00313fa027c06186371326271441887f7103a33d438640b5870a02d2167c2cf07210b461698390833332bc0cc42bd8706394a152c2a513f907b606181bb80b6000a0c6c135101905d61f381ba8187030c00b416b89fe0632061c713002e05ac0a4829503da05d408f86ab069a030c38587ad138e24e46c88651103e041c19483b481870d340e88003013e162c2f786ad105a20e441b88351452298c3ad87eb1d522194385897b138e24e4140895517de030c4ca428186da0ef4614416b852a07b40018175023e244407088b702d600ac0d0c11312722aec06c824913a903861c28ea501c22694533833709b60b441ec832b01b2133427a8e1082d7000c45b802b022624e455d80d913aa0ddc27a84cd1bce11440b581a1026a146469880231b4d07b60ba81ed023d09b613682c083db027c385888d12f6265429b8e5903da20ba08cc10b023222a209fc13f0f7906666ad8403064905d60cc811f02ea0a541c1834d15ee26720ccc70b052a32bc1c18a9e82eb05d438588b682eb0a54385838302163aac19540c39a2601a414080030d72298c163809f073614541818a43057a125406185c302ea0662140c66505010f0601588fe85c719943a3429585c60a521dcc5350c7610721c6c70b07b50e261a780fe85c70e2400b870b05c622da1c4c11f00560d2c4ce43658962182a0c8c70b13ed047e00e80b18e16005a04bc5430a4a0692017c1d503ae02c4017819100f6047c04b84310f850b460378b6d104d0b3608c82f4851f07ac45481190555079e0808111100906d618980c10612397a001c003036a03c41c089fd0182079c45b834d05c224e20f3c38f000606d4078838113fa030415583b9138e037404f81eb1cba2652040c0f103260aa4542808118c100764fe870f13f1000e1c08147003a06d400183650521000e0f3801d036a027c0a38381071e137400b8b7b0005092627a8e391bce02940b783bb04922aba001c63706ca0a3c3cb8113132a11e4356882f106a2a943da82b90cfe1a1432c82d900060c9c56386a1080601741248aaf108608f41c68072800725ec44682031d2a16d416685af017e0fa4001428f92f6223429b86ad105e07b44ca41e7803a06d41b2814707020c6c0f3829b0c39099e08c8e3283cf06d41c1840b07023aaa0dac1b50702246a0dac381028e0f6c1c0814702bf00ac0ed406f805624aa012c34f00763c4a001c58f000500760a3809f0702057c0f3838f09ba005c16886370bde162c44688b712f6074400e8b7f094e11e4012882d106e20d41018207058e1fac3da8069150a335c13382510cfe1a1415c89550cb60a3c43085c3036a01ba168c147013e057c1c084dd002e0e0c31b84a7040635d214ec3db123507ee29b80ef01ce07ea0f3c147013e17bc355838102be008c1c784dd002e18dc1e08ba108f2129c416882f106a080c5148aa50f6a20c434282d9014208d45518265138e079c4ea42658706102a0f3c38f09ea0ddc5258389053a11440d0415f813e051c1c080eb02be246a0b4c12113f9054e6f38e3904c9051e1c0837d13f90496090824281d7137400b40df8056079c0a3401d8b1617e431b81d116fe129c4168839105e20dc41a8207041e28a43998a1b154a1fac3da85ad140a0944075816907e2007406f879302a61e443b3834d024903ae0758bda849b0b44126441f964220fc21d42e5832628fa00fca1b07ce08ec55282e50a6a007a07ec10901fa2032202c50918fd01562fc83e708f208ec131841300aa10240acc7450f361c8415c412582b20494202441d87d60b9220bc0771019105635184970ded103649b870f12690e961a488b682db05b463f433980c6240210bc0c1016907de3eb81f70f9d084e4178a1b154a14ca07fc70d116d007e1f385fd173a16d42d68c57003e163c30f85270ec6084a04fc0ff013e0e9410b8338875f016c6aa43a5874a0eba04fc93101fe244c1a4809f115d) (q (ReplayFast.packedGroup 6 0x1b60aa801680a3000400b8051071a00ac4ce405186960002023c09f0bfa2a940058be9003d00060238d5500021c2400580f1037622da023c9fd001605c400088b50486011c1a48a7f010210c421c86c1045e0eb4371404781660af4789400180b2014400180010e120d42000c09f001a0f9c028800b037a29fc0018977048627f4385801707ee11e40008537168e1f1c3e287610f6a1f9c209809b1c9a34942c0857b081206cc0ac400188f2000c38583f7001605c404f83e7044207841e68397008e1e8c00086b913a6141456e806d1096013c677404783c20bfc50183a701fa01c4188835903550006005822102e207841e6839708f2000c38583f7111225dc04f83e7037a29fc3d18047009e106c3cf87a1058e298c50d8aa517de29d43b78039180e317403a80010412096203acc5d00061ae4005809f04e639c454a82110e31011e0f0817100d203f40b38047026a105a036c1e102de03f4034c241052d014602880599aa62712028c00d0046027c2f8858b0006002c0de8a7f07ce01446aa84790cbe10cc66786350c5e01141e98709024a09fc27d8a2b00b214dc5a387c10f8a28a43f38239013628f42bd40598006197c04f8479086618b40058221037a29fc05b81e1079a0e5c02c87a3140601c4036829f103d016604f858b07ce17c4001865f08f2333c1e98045086618bc31a86b90156313411b884514362a9462c823b02f1014604f800d07ce17c42c5800b044206f453f824313fa1c2c00b803d08f2014407b8537168e2b3c3e3804f143e2912028c171005608840f083cd049a013c02f841b14061e7c3d18a63054100d657a8841189900366a389928017014402c80c30006003433c8b7b013e18dc09f800b111a25ec356882d105e038c5318aa5006a01a44e3828112aa1ae414d893906ce091c0a783970d3a1bbc37886590aaa1bdc0c58e9507862afa034c0c90706052a01ac003001a030c33c8b7b00a2002c356882d14c625ec4468059016a271c140895517de00d41c18266806b030c0018679001a2dec04f86ad106a1ed431b84790cfe19741288075106e1fac69280690b85002e386800d013e030c31b8051000639644178059070a052c752867916f611e441a87b50cfe196455280e302d60384533815b006a050c0768cab048e053c3ee86c1001505ae006809f018618dc0288e59105e01641c2814b01c624440ad814308c232ac441865082b70d34006413f80a20164061800d0cf22dec04f8637027e07a40ad888d12f605d40b589c682eb05d4064820304c9056e386813f80b201440618003001a19e45bd809f0c6e396441780e3154a2fa409f888d016a00ac0d08796827f027c0618637001a000c0288e59105e01641c2814b070a05240708e5a80eb030c001800d0cf22dec03a809e81c720d43da882f154a20b451480c30006003433c8b7b013e18dc0ad40c984261ab2028c9950e1a26540718059070a030c006809f0c6e3a94094805102860c1c2308cab040604fc253865101920d1a09fc461044e080c75284a7027e19420a1cea5070a24ac5338b610822202a028c86b070a3a94094800500a231942308cab044e040c3de4051801a030c33c8b7b013e18dc00186ad105e2a945f48021106a1ed412888370fd60ee450d882d14c62f6c07785370d221a542478949131e16bc1f7876b040e1c640288746825300ac73140e381c6265203ac66300e9038e00680e300b204161a6800481c701641c28a911d4a26943de4059820a016448d870d1206216c0618003001a19e45bd86ab013e18dc72c8479105a20dc41a8a630f4e1fac3da8cf504a20ae4342867f05b2196432e80b5121a038c47f802b048e098420a890117de04a421e806907ca0ea4209840509a61d12094ca3d0b8639242bf8d25072e072c1c583cc81c7000c00686ab065a03644878f1310b6240c05a890d092e027c06186370006003472c88350f6a33d423c867916f619fc12888370fd620b453182c7049204340f38d2500d211dc3b58b05120102d606180030cf200345bd8479013e18dc72c88350f6a19fc32e8251106e1e9c4178aa5143605d401083b907ce2e74103820f07361c6420d873901c6015a02cc00d00b20e240158059016a1c3449c4059813e030c001800d041a19e45bd86371cb211e4395882d105e20dc41a8a63154a1fac3da8be900b22fd412882b907ca02d41a78479067628f466b8c0f0daa34942e14105801a04144838995124a00ac084c34f00310416517800c81e70dcc5da819f035902d61a5800c80a309ac1378722801b00343888051001a000c04f80c30c6e02d409080f30bf60424082867308421c242798c63076624e2082c00300a2003405a80f30186027c31b8cf5020a206424b84f30e122ebc1408e44821303cc23c8121065a050c34581050e120a0445b89d50f46156c35c878318de08d432c8600820b03cc6cf827f070a3a9453383051ca903ce4ca83851d4a299c5ee87bc816b00346a98d470006030c028800d013e11e405a86730e12077c4ea84fb116e2a3c072c383153e066205ac09f018618dc1a2800280a30034388800d00a229fc00180c30cf2027c07280b5132a24e423c8db90842091c631836b020a1802072c00d024229fc1968d89016b1c24006405180a21c440064051801a29fc05a8709013e030c00184791b72) (ReplayFast.packedGroup 6 0xee01d80410c3a0d3400d4041869e006a01dc00b00360104055800301da00ec02d899c8077002c00d80410156009e1a48a7e8037006c01d88b70056006e00580050036009c02a801b004e001402380428037006c45b40558d560a3c789401b80aa000c005800501da0484008828f003603641a5810d03c2376c487401b81da006c0014055808200be355802e807700ac01d404b8e1e091c210836b18c607c41ba804b0721011e1d4800b016e078408681ab07da390459084cf0d3e0bea021c92b0086078a022c0ed08f2027c20c826308120f942404043800a22a400580b702320c4c14387ae804f009c02083a9001602dc0f0810d024206ac1f6807912161b8c177827d046209e41658b208083001402c401b80362672017c0ed0006011c00dc6790729004e49b8121113500460b488b6800b03b42528047022a129404f800b0bf21ab44178a1b000a0524008801b0025007e156805a803725ec1ea82ad1205004e0028003022a027c07685f90d5a20d43da88370f4e20bc50d882d14521f340098041008a02146a6897f00aa21aa009c011065a00140018115013e03b42fc86ad106a1ed441b87eb105e286c4168a630042006c29b81d101de2f6c544809b163e281434c83ef131e004c3b586ef07460afc15b82bb17e21a040fd85ab03e5006e008800b024a006c2308cab02063a1a009c003022a027c07685f90d5a20b45318bef180e008441a87b5001619dc5f885c28023001408a801300220d3442f4013800a05240018115013e17e4356882f143620b4252800b12f60f5c1ea801f1205004600281490006045404f80ed0bf21ab441b87eb105e286c4168a63094a002c010801102e2004c021853703a203bc04d8b1f140a263c3b586ef072e015c47f82210556064c1fe82a9079a2db40ff802e80af03b40018115013e17e4356882d14c600843b586ef106a1ed40058b0b073e19dc5f840438026001408a834d0c39007e0c983fc80370014001805b01d9004e002834f0229004608a821f000b002c00f8005003600ac002c01f002222dc00288988023007c0018115013e17e4356882d0f02002c02b80110082010c19d885b1a7e064c09540118006045404f80ed0bf21ab441b87eb002214dc04d882f1436311441a87b5105a298c00580210026301c5f7867707f22fc432286350961004e005801f00ae05c4001811501da0a2c06c8013120e0c4c3d48e8a802703b408a8003013e17e4356882f1436004429b8c450042007c073882d1452002c23c8e5d0026049c07a858b0cbe07bc7374057801606d448d401f8006045404f80ed0bf21ab441b87eb002214dc04d882f143631140738aa5105a298c514834101ee39c42578b1f0d2a263c00f832d06761dac22286ef180e095c1308062803f045404f85f9002203b400186ad105a298c29b88370fd620bc50d80f7163e263c7388b470682026c62280e7154a04fc3b584450dde0e7c492401b9d4622da008c011022a006c00cc019116d006e01580118006045407680750c3a049404f85f90d5a20b453180110d72301c5f78c0b189a29d41cc878b0cba15640638003022a03b406c800b03d6216c48386bd0027045404f80ed0bf21ab441b87a7105e002c1f3801f012a104a008c07500160494111801106fe2262008c075024a002c009885b001601d40928013044207844808223054e280c02f8071017a11bc0018115013e03b42fc86ad105a298c1cb8039106e1fac04187a7105e2a9450d8011183639c45f984b10e6e241c1f3841b152a006c02b40138626042c3d48a92802301d40f08003022a002c0928223013e17e4356882d0cf203740748011000e02fc03b81a50a5a0e840dc801301f2080c205890107e60b7a07cc115013e17e4356882f154a286c2548e3b01f101de0c080d705522402008c1e10016088c07688f1120208841538011140601dc0e786cb03ca119a07cc003022a027c07685f90d5a20bc5528bf50042286c07d82590e960fac28a40118d8a0044402810b1c7d03a64818e3f07ad01d60018115013e03b42fc86ad105a04fc0058125044620bc5528a1b14c60b1c09a86b9180e2fbc605802101d208240a1889b03c20a9c1cb80390de231ec03a40e98006045404f85f90d5a20b409f81350d72302c074882f154a286c1a58a9511360f9c12940e981da045404f85f90006008435c86ad105e2a9450d882d01d203e418e8bf509520bac12c4135822a04fc0058125044604d40a082030286247c11082af03ca2f840dc81831136078415381a71405050e1a581148283027c07681150bf21ab44178a1b17e639c460d8aa510721dfc5fa8a9507360fbc17e831e826b045409f831d026904fe1a5833a826b045404f80ed0bf21ab44178aa507a203e40748a1b04b20d2c63d41258cf204543558003072a03b208ac0ed094a0002076c71104aa045407680ff069a1c34005832e822b03b407f834f016903b6061800b0e1a06d2071c0c102262a440a0832a81c30bd418483368193002c264816d1c820852061c70d02bd02d6386891a815703c410b4081992a0d6c6664047802e011c2514061970e01460e284e6808f000402880170016027c546806d1cb220bc50d80810e16223445b891b008e367406082ab032618b4657811503aa075c0fe807100c20a12040c00b013e1c2c48d81b70555))) (q (q (ReplayFast.packedGroup 6 0x17fc5d082e7078a20b441b88350cc60e7453187eb0f6a15fc12885730da900ee093816300261c2c0298049193e01a418c80450115002e01e870b002e049c0248125022a05b401d8ad300d20d2c42f8921125a24942ff8ba1105a20dc005883480d3058c08084f500fd00f6093816300261c2c05484f5010e01540348541019e028c01e808b91aa09041c882c904bd021e0b184f5024e004c0248125022a00ec56981e700ff2c9c05283b080af00441b9870d01561c2c0ba81630092049c02b868b01be010402a86dd08ce025c03f80991406022c04380d91a95022e024812700ae05d4008805301a2224c04582cf06c5025e029810d03c2107c04b80a081bf0124093805706e6014c0b181150dc600ec2a084c107b2028406f831702a102ae0b1804909ea125c0a080ab02dd05d60a78010811b0ea4111808c82df058c02484f511ea01420b5c12702c60124062821d11aa1a2c122819c828312641bd8141015610d2007c00f02c500460b1800f0021058e0b1870902d5058e45b816b06fa05ac0b183af0e2105b602983a907161b8a0b5c01902d505360938049029905ae0b5801b1e2505ae0088f130206049c0248057070a3a9453383d8803f007c00b401180220c6c0b4c1db13f90536092814d009d025e24c83710306025c1db41418d9e05020b1c42118c6006c0ad4001898a000209dc13b000105861b08000829b0534000415f867e0002065c0cb000105760b1800082b7096c000415985d200020abc1850001055611280008007000c640415383a600020a7c2b30001052e0ae8000811b023400040d581aa00020a1cad7000105060ec800081b7036c000413f83ea0002029c053000104f609e80008117022c00040898112000209ac78f000104b66b58000824f110c0004125929e0002024c0490001046e30180008233340400041158b3e0002088c6170001042e5dd80008207222c00040fb8402000207cc9b9000103b61b7800081d3368400040e394620002070cef3000103262358000818f2dc400040bd9d6a000205dccfb000102de4ad800081571eac00040a19a2e000204fccbf0001025654d8000810f2f3c000408581760002041cbbf000101e6162800080ef2594000407595020002038cca1000101be5f6800080d32f9c000406780061652031c5e10001016638f800080af2c7400040558c7a0002027c5c50001012e2de8000808b0864000404384560002020c647000100f62df80008077170400040398b8e0002017c5c90001009e2cd8000803f1824000401b8452000200cc12d00010046008891b116e004e00081130092110c58e822901121da40c7401192360524000804908862c7411485c5080632741fa832702c6090425f82d7157900160008b910805000e2d28001803203b400080030009002e531802e80070064059800b0e1235540768003004609fc279849700c2014421780868017000c00c804b0165001600c80ed0002000c00c80ed003e0014009805b0819001600c801f14fe0014384801906920042002c01b0032000c00280ed0016088401c817103221c2c01388b5132600f46cf812f13a613d40a98e29020207044d8827b081e26840644039803227f200dc01b003200c649b8709127100be3f587b50ae5006e00c801f14fe006c1a487090021006e0018019003e29fc04f801b005e018c1cc86b905f203b44fe8191004e22d401889d30ab63594426884b0f0a1fac1ab800d04d2065466b40318016000c00c8171044203b424b84f5049238a403481c104f605840ab89a1054e13a404381c7085e0e4a017c019003e29fc01781210e120e92017c01900160a8c00d80ed13fa088417f870b0d8a0c8401388b51c520b4c23384d3005e2c841778807049e070c5d18030805f002c1518e4107fe08cc18840278032009c00fc019001602aa00cc019003e00bc015889e805f0064005800512be007c017834f120500be06082f514ce046c18483ce803f001400c895f01da000c005892101b2258c00f889f09ea038c1a58902803f007c00cc005003200e4037803900320d2c002800b121a0304189802f05da1eba01cc0390056006201cc039003203b4001809f0d56002c1a5822112721c2c5bd80170d5a20b45148041161225fc11a8401014200ec1584041800603b4005870b16f61ab441a87b5106e1fac3d3882d14c605c442f8221003624942b9892d092e13d4124811102020ac4405806904f6013c6088d0b04c500ee1bc8e6480730064005803b11fe38bc110891b02e21c2c00b803900822e8448340418006005c32f801901da036448784f5092e216c355801b0016027c416883500ce298c3da8c4d19ea00f40a983390c5a01040f340398016006401d800301da036448d870b002e243c24b801b013e241c1248e5908f2079c416883708ee01a453187a70fd60ce40278d25073200e40224041845a07040eb403b81820b9200cc04100760d3c00c4041800a0104005890d01820b8401d4041807603b4005800300860104187804780b602c2020c0410075010e44c80c101c10106005891b01822c9455f403b8d5600140058f1301821ec45338e8706120c8c195833702360fea00fc34d1241006e01d80410162000c00d80ed0016007a020c01b008200ec05980ed0002000c00580ab075d010600d800b007600144e382cd078d) (ReplayFast.packedGroup 6 0x11e42fa865f11120024296800f109621243f587b50b02218c34183bf0abe0b7436a400f800e19e400483a108ce36f429681e10716264c6cf89d30bea25dc44480530016009c3d18823001e1fac049886302c2155414180fd006a0bc45c0806b031a2e8a01ac1e1140605fc04e835f10f1002600381e10716264c6cf89d30cbe014c371862d010633d424e881914c6002c3d1818300120edc1dd8555136a0f32016c02b094a00b4003814b02e2054c110815501b6075c22c840f01aa097402e807a8067009409b8020805b052c6de822102aa056401980da804b001c00c80210cbe17cc5bf882d106e20d45148a630f4e1fac3da8e8f005a009401a8253007b001c32f827708f233d401f8683077e18e431882dd0cae170c51e81b119ad00d60a5852d04a6001c5bf88350f6a20dc3f587a70be6197c23c8863007e1a0c2c0855f014e19dc00382b5056e124a012c01900420094016c0070cbe2dfc4168a630be628a474788350f6a216c483805b113200b401383c0805b001c32f8b7f106a1ed42f9890708f21a0c41b87eb02e2052c29688630b02157c0e580a7000e216c1538677072e0ad42494021816200661ef89fc802b00540158015065a090c00c80150212011c44c4019802a00ac14e80b2802b05a47898021000e02c432f8035111225dc4c989c5126e17d46cf8479005a0be44e9812f00aa00643d183990d72002c450884d109218e431887850f6a005416e8682803300f40808e290286006407989a080330dcc27a80530dc601bc00c8ccd05e2017c0258a76807b001c27a802300c2132a01acac3000e02c432f85f3005a00f41a589251242217c3568479105a20dc41a8a630fd61ed413b8034807b001c058867900aa0d2c732402d800e014c0a9808d02e20c84110815501b602140eb807b081e0352010c00714fe240c42d890d11fe241c05485f700aa02c432f8479004200b43f188191a4a00d667a8683077e18e431882dd147a170c0e68cd6805b001c53f85f710b6240c531845d004f001c32f827708f233d434183bf0c7218c416e83650cad0086003849709ea008c030814a803313d40518ccd004e04c405080090139004661281f880173544003c0070e12001c210800b00921ac400c800708420084358815f0e1e002c00b8011138e14dc45b899501de074438e87e5143612d41f0801b01f100860038711000e35b401086ab003a22dc321837c803330cc06288810862186c063401180320044003842100160e0c00d811880230044010c0070842002c02486b1186622040ad8431196604ea008c0071b1235b2003c019000e1c344fe80070e1a001c1c781db004224e44bd888d0016271c00d8049024e013c1f080110c5a032c021802d12aa030400b8301073226541e486ad105a2974163806502e500b600d8049024e013c00582f3016e00b4070402180360124093804f00270e0c021400f874e092a003c0210702008401e801300ea1e8c35c89370732002c4e2899314fe0be4010870b13ee22240248127001e14dc07b806704d2157c4e980410106015c00380b704060c7c01a877d0cc6197451a87eb013612ca020c127024a046c10183e114920c7a007c0131e26049c03a87a30d7224dc1cc8069132629fc17c800b00421c2c4fb89c512ee0e2c0f080630082020c28681b9008a015c4e9848b0ab63594669884d108a1e1434d82c11da609c40074057893a04fa022c1270026002c0248007016e01140a180fd00ad01d60098069004201dc03a406380a6018c371407786e6014c0058049024e01e4371808301a2050c05b8077025a02b41dd40798dba018a03ac01314fe008438581a913ed01a60a7802080cf218c53d8a7480c7002c024811b08a2031a010c9fd0027008401e80128087016403a8a9f061a01e41ec4021804200ee1c081da8043004c01e80130e16014c0058da51e26053c00b80431256217c49088ff004224b41298671174214b42978537105a20dc41a838b0fd61ed4371862d00750086490885f001624ac3858017024e053c12985ff174211e4010882d107220d40a682c714c61dfc031820301760b6416e80bf093e04fc17b8317123e0c7c35c8bef01ee0e2c0f08bf902f5010e3858017024e053c00580d90696243c483890d1206216c2ff8ba108f200844168837106a053453187a700c6011402182db05ba201424f813f07e624041cc8bef19da392a01ec385024e01c4752807500360c3403c83d9020500ee3e6855b19a2353460f803b0bfe11e466b8251057206bc36a403b832e101c32e84808027076c14881270016012409a808900360914120804f155e0f6408b810f025a017428283bb0272059a008c01b0249003e033839a80131b3c24e8b5503ba04e42b481870391001e00380088017058c234800f0022004c005870c8027004c0b1400b807a002c49b803b0022002c041816d14fe1c2c4fb82f9132625dc4448175024e049408d8143014201a430889d301be156c3d186b907323594134884d109614e43c287eb08f602e201dc03b0d1610e400580110e160444168816a8077004421c80ab0075002e007800a80af035c06981a302ce02bc03e405587520592005c01100160e0201ec3810021002e008870d00ae0044385817502c6052400b803d001618b402a803b0696217c490892d123e24942ad86b908f2)) (q (ReplayFast.packedGroup 5 0x27f435c86ad0f160b9c416882f106a29741ce89bd14361ed4161856104ea0042002c00700060004388870d13fa26542fb800d13f2001426189d4801b1c4c001c0010056000c0a38007000600340008009060e0e1c1a18123190a08d41c080eb116e26542f98479037e27540028353138d00361c0800a8007000c01580008007001c00186ab00120004183833d00461c246a38d55116e25ec00e8479001e005450d8d5300162fec29b80ef028a12d43f483e10f6a006c212802e8007000400180b2800b00240008307120a024407180cb0036032419e84971b22041c40f823f0266086c085400380120004183800300e20e52001c007000219e4385806d0006344c4ea400380121c2c0008307013e0bcc07080e300b208fc01483c3176e207a000c0010006051a000c00d000224e400483851d4a04a2000c003071e001c00680010012006c13280cb0be61aac0018381132a22344bd8e61036a25541e583010026275400287970a0a1ab408b882f0806286c0c440058012000c1c08e6107860f2c0da80890036000433c81130ed20c9c40f86a1000a03b411e828d00e5004e0038479003617cc26980950f2e14dc356882d105e20dc41a8a5d14361fac3da82c301ce026c2bd8581077e06cc259844b066a03d43f08a230ac6164c246828914850036001801f070224e2005c0e50011000e001800b0292002418d82a50e2203a4384801c8017000c00c8021000e002400d814900160334095400b800e0024065814908c604744aa4003804a00c4012804d000e0094004800d01961e8c00d801900162134424875b0f6a33d431680031d4a01c439386a5061a1c2401c80371019000e0038019004a00240068cf50c5a197c2fa84790d06006c4fe88b7000600740788d11005e0a646a9808f0025009600f8021800e002449c8921124a00642f9801b00e21c9c35686a516da20b441b8835006e298c3d387eb0f6a03ec01e870c803f0024082829a803300044ce811f002e1c2c14d4001800e0024044801b002e007c09e8001009e02dc1ec811302ae0c2c0ae4009801200641be401d800e09fc00e401980120484004871100121c2445b805b05290056646849709e6344402880610a46020405e40098012095400480c300120e2400a401180221c9200ac0b5001300544fe80090702246c1ee8009007500561c08009802a00640128a7f004200cc015800712ee264c016800f14361e1c509875908f2197c444893705f2002407b8537063e039c25a84af163e2fcc105820507c61a5453e826d14461c642af87570c620b8c0be82930335003e00385f50f421f9440d88450079002600381491326) (ReplayFast.packedGroup 1 0x802b00060e3c00180ff000a0034003800300120004183833d0192032c00580e3002e25ec4ca89c70e22255406e865f0bea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446896 : (runProg 6 (evenMask 217) (s2446896,get4 s2446896 0) p2446896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h30 h44 h58 h59 h62 h64 h84 h92 h96 h100 h122 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446896 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R Z4167 u62 62),Z859,Z859⟩,Z1765,Z2675⟩,⟨⟨(R u7 Z305 7),Z3929,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1064,Z2034,(R Z2881 u64 64)⟩,⟨⟨Z470,Z4018,Z470,Z470⟩,(R u57 Z1248 57),Z2265,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨Z631,Z4102,Z631,Z631⟩,(R u96 Z1537 96),(R (R Z2461 u44 44) u64 64),Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z901 84),(R u37 Z1876 37),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z339 7),Z3947,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1118,(R u121 Z2109 121),(R u121 Z2941 121)⟩,⟨⟨Z491,Z4036,Z491,Z491⟩,Z1331,(R u101 Z2313 101),Z3324⟩,⟨⟨Z699,Z4119,Z699,Z699⟩,Z1572,(R u121 Z2532 121),Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z947 84),(R u37 Z1907 37),Z2788⟩,⟨⟨(R u1 Z392 1),Z3964,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1148 7),Z2154,(R u121 Z3136 121)⟩,⟨⟨Z538,(R Z4053 u100 100),Z538,Z538⟩,(R (R Z1389 u92 92) u123 123),Z2361,Z3386⟩,⟨⟨(R u71 Z746 71),Z4135,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u96 Z1635 96),(R Z2588 u122 122),Z3707⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3906,(R Z189 u100 100),(R Z189 u100 100)⟩,(R (R u84 Z1020 84) u92 92),(R u37 (R u7 Z1971 7) 37),Z2813⟩,⟨⟨Z443,Z4000,Z443,Z443⟩,(R u84 Z1209 84),Z2205,(R u128 Z3200 128)⟩,⟨⟨Z583,Z4086,Z583,Z583⟩,Z1494,Z2404,Z3477⟩,⟨⟨(R u96 Z796 96),(R Z4151 u62 62),(R u96 Z796 96),(R u96 Z796 96)⟩,Z1712,(R Z2641 u123 123),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,(R u65 Z22 65),(R u65 Z22 65)⟩,Z873,Z1791,(R u84 Z2686 84)⟩,⟨⟨(R u7 Z316 7),Z3933,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1074 u69 69),Z2064,(R u128 Z2890 128)⟩,⟨⟨Z477,Z4023,Z477,Z477⟩,(R u121 Z1268 121),(R Z2274 u100 100),(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨Z644,(R Z4106 u100 100),Z644,Z644⟩,(R u96 Z1541 96),Z2488,Z3593⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z905 84),(R u37 (R Z1888 u5 5) 37),(R u101 Z2746 101)⟩,⟨⟨(R u7 Z343 7),Z3951,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1123,Z2126,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z509,Z4040,Z509,Z509⟩,(R Z1339 u122 122),(R u101 Z2322 101),Z3331⟩,⟨⟨Z703,Z4123,Z703,Z703⟩,(R u96 Z1582 96),Z2545,Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3884,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z958,Z1931,Z2797⟩,⟨⟨(R u65 Z415 65),Z3969,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1165 71),(R Z2164 u122 122),(R u121 Z3143 121)⟩,⟨⟨Z546,Z4057,Z546,Z546⟩,(R u28 Z1397 28),Z2372,Z3405⟩,⟨⟨Z754,Z4139,Z754,Z754⟩,(R u128 (R u96 Z1647 96) 128),(R Z2593 u122 122),Z3713⟩⟩,⟨⟨⟨Z267,Z3914,Z267,Z267⟩,Z1025,(R u101 (R u71 Z1997 71) 101),Z2829⟩,⟨⟨Z450,(R Z4005 u100 100),Z450,Z450⟩,(R u96 (R u84 Z1219 84) 96),(R Z2219 u123 123),Z3226⟩,⟨⟨(R Z595 u92 92),Z4090,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1498,Z2421,Z3500⟩,⟨⟨(R u96 Z803 96),Z4155,(R u96 Z803 96),(R u96 Z803 96)⟩,Z1728,(R Z2646 u123 123),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3820,(R u65 Z31 65),(R u65 Z31 65)⟩,Z884,Z1819,Z2700⟩,⟨⟨(R u71 Z321 71),Z3937,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1080,(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨⟨Z481,Z4027,Z481,Z481⟩,(R u121 Z1276 121),(R u37 Z2284 37),(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨Z652,(R Z4110 u100 100),Z652,Z652⟩,Z1545,(R u57 Z2499 57),Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,Z910,(R u101 Z1892 101),Z2757⟩,⟨⟨(R u71 Z362 71),Z3955,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1127,(R (R Z2141 u44 44) u58 58),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z520,Z4044,Z520,Z520⟩,(R u28 Z1347 28),Z2333,Z3338⟩,⟨⟨(R u7 Z713 7),Z4127,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u96 Z1586 96),Z2564,Z3666⟩⟩,⟨⟨⟨Z154,Z3896,Z154,Z154⟩,(R u84 Z999 84),(R u101 Z1936 101),Z2801⟩,⟨⟨(R u65 Z424 65),Z3973,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1172 71),(R Z2169 u122 122),Z3155⟩,⟨⟨(R u28 Z563 28),Z4061,(R u28 Z563 28),(R u28 Z563 28)⟩,Z1447,Z2377,Z3437⟩,⟨⟨Z771,Z4143,Z771,Z771⟩,(R u37 (R u1 Z1666 1) 37),Z2600,Z3719⟩⟩,⟨⟨⟨Z287,Z3920,Z287,Z287⟩,Z1032,Z2022,Z2853⟩,⟨⟨Z456,Z4010,Z456,Z456⟩,(R u96 (R u84 Z1225 84) 96),Z2250,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z599,Z4094,Z599,Z599⟩,(R u96 Z1529 96),Z2435,Z3545⟩,⟨⟨(R u1 Z821 1),Z4159,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1734,Z2650,Z3769⟩⟩⟩,⟨⟨⟨⟨Z35,Z3826,Z35,Z35⟩,(R u84 Z894 84),(R Z1843 u44 44),Z2722⟩,⟨⟨(R u71 Z331 71),Z3942,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1092,(R u121 Z2096 121),(R u57 Z2928 57)⟩,⟨⟨Z485,Z4031,Z485,Z485⟩,Z1282,(R u101 Z2304 101),Z3318⟩,⟨⟨(R Z673 u30 30),Z4114,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1566,(R u121 Z2519 121),Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,Z935,(R u101 Z1901 101),Z2769⟩,⟨⟨(R u71 Z368 71),Z3959,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1139 7),Z2145,(R u57 Z3118 57)⟩,⟨⟨Z526,(R Z4048 u62 62),Z526,Z526⟩,Z1379,Z2344,Z3353⟩,⟨⟨(R u71 Z736 71),Z4131,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1597,Z2570,Z3675⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3902,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z1008 84),(R u101 Z1940 101),Z2806⟩,⟨⟨(R u65 Z431 65),Z3977,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1182,(R (R Z2194 u44 44) u59 59),Z3192⟩,⟨⟨Z576,(R Z4080 u100 100),Z576,Z576⟩,(R Z1471 u30 30),Z2385,Z3452⟩,⟨⟨Z785,Z4147,Z785,Z785⟩,(R u101 (R u65 Z1692 65) 101),(R Z2618 u59 59),Z3733⟩⟩,⟨⟨⟨Z293,Z3925,Z293,Z293⟩,Z1054,Z2028,Z2859⟩,⟨⟨Z460,Z4014,Z460,Z460⟩,(R u57 Z1239 57),Z2256,(R u128 Z3247 128)⟩,⟨⟨(R Z620 u5 5),Z4098,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1533,Z2450,Z3564⟩,⟨⟨(R u65 Z845 65),(R Z4163 u62 62),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1757,Z2658,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3787,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z864,Z1773,(R u84 Z2677 84)⟩,⟨⟨(R u7 Z306 7),Z3930,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1067,Z2052,(R Z2884 u64 64)⟩,⟨⟨Z472,Z4020,Z472,Z472⟩,(R u57 Z1253 57),Z2268,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨Z635,(R Z4103 u100 100),Z635,Z635⟩,(R u96 Z1538 96),Z2472,Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z902 84),(R u37 Z1879 37),(R u101 Z2740 101)⟩,⟨⟨(R u7 Z340 7),(R Z3948 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1119,Z2112,(R u121 Z2942 121)⟩,⟨⟨Z493,Z4037,Z493,Z493⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2316 101),Z3325⟩,⟨⟨Z700,Z4120,Z700,Z700⟩,(R Z1574 u32 32),Z2537,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z948 84),(R u37 Z1910 37),Z2790⟩,⟨⟨(R u1 Z396 1),Z3966,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1149 7),Z2156,(R u121 Z3137 121)⟩,⟨⟨Z540,Z4054,Z540,Z540⟩,(R (R Z1390 u92 92) u123 123),Z2362,Z3388⟩,⟨⟨(R u71 Z748 71),Z4136,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u128 (R u96 Z1636 96) 128),(R Z2589 u122 122),Z3708⟩⟩,⟨⟨⟨Z247,Z3907,Z247,Z247⟩,(R (R u84 Z1021 84) u92 92),(R u37 (R u7 Z1973 7) 37),Z2815⟩,⟨⟨Z444,Z4001,Z444,Z444⟩,(R u96 (R u84 Z1213 84) 96),Z2211,(R Z3209 u122 122)⟩,⟨⟨Z585,Z4087,Z585,Z585⟩,Z1495,Z2408,Z3488⟩,⟨⟨(R u96 Z798 96),Z4152,(R u96 Z798 96),(R u96 Z798 96)⟩,Z1723,(R Z2642 u123 123),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3801,(R u65 Z23 65),(R u65 Z23 65)⟩,Z881,(R Z1813 u100 100),(R u84 Z2688 84)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3934,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1075 u69 69),(R u57 Z2067 57),(R u128 Z2894 128)⟩,⟨⟨Z478,Z4024,Z478,Z478⟩,(R u121 Z1270 121),(R Z2275 u100 100),(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨(R Z647 u69 69),(R Z4107 u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u96 Z1542 96),(R u57 Z2490 57),Z3596⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z906 84),(R u101 Z1889 101),Z2748⟩,⟨⟨(R u7 Z344 7),Z3952,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1124,Z2135,Z3052⟩,⟨⟨Z512,Z4041,Z512,Z512⟩,(R (R Z1340 u92 92) u122 122),Z2325,Z3333⟩,⟨⟨Z704,Z4124,Z704,Z704⟩,(R u96 Z1583 96),Z2560,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3885,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z961,(R u101 Z1932 101),Z2798⟩,⟨⟨(R u65 Z418 65),Z3970,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1167 71),(R Z2166 u122 122),(R u121 Z3144 121)⟩,⟨⟨(R u28 Z552 28),Z4058,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u28 Z1398 28),Z2373,Z3417⟩,⟨⟨Z758,Z4140,Z758,Z758⟩,(R u128 (R u96 Z1648 96) 128),Z2594,Z3715⟩⟩,⟨⟨⟨Z284,(R Z3915 u100 100),Z284,Z284⟩,Z1027,(R u101 (R u71 Z1999 71) 101),Z2832⟩,⟨⟨Z451,Z4006,Z451,Z451⟩,(R u84 Z1220 84),(R Z2220 u123 123),Z3231⟩,⟨⟨(R Z596 u92 92),Z4091,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1499,Z2430,Z3524⟩,⟨⟨Z806,(R Z4156 u62 62),Z806,Z806⟩,Z1729,Z2647,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z885 u20 20),(R Z1839 u44 44),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z327 71),Z3938,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1082,(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨⟨Z482,Z4028,Z482,Z482⟩,(R u121 Z1277 121),(R u37 Z2290 37),(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨Z653,(R Z4111 u100 100),Z653,Z653⟩,Z1546,(R u57 Z2503 57),Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,Z915,(R u101 Z1896 101),Z2760⟩,⟨⟨(R u71 Z365 71),Z3956,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1128,(R Z2142 u58 58),Z3105⟩,⟨⟨Z522,Z4045,Z522,Z522⟩,Z1358,Z2336,Z3339⟩,⟨⟨(R u7 Z714 7),(R Z4128 u62 62),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u96 Z1589 96),(R Z2565 u58 58),Z3670⟩⟩,⟨⟨⟨Z156,Z3897,Z156,Z156⟩,(R u84 Z1000 84),(R u101 Z1937 101),Z2802⟩,⟨⟨(R u65 Z427 65),Z3974,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1174 71),Z2170,(R u128 Z3186 128)⟩,⟨⟨(R Z568 u44 44),Z4062,(R Z568 u44 44),(R Z568 u44 44)⟩,(R Z1468 u30 30),Z2379,Z3439⟩,⟨⟨Z773,Z4144,Z773,Z773⟩,(R u37 (R u1 Z1672 1) 37),Z2606,Z3721⟩⟩,⟨⟨⟨Z288,Z3921,Z288,Z288⟩,(R Z1046 u5 5),Z2023,Z2855⟩,⟨⟨Z457,Z4011,Z457,Z457⟩,(R u96 (R u84 Z1226 84) 96),Z2252,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z602,Z4095,Z602,Z602⟩,(R u96 Z1530 96),Z2437,Z3546⟩,⟨⟨Z833,(R Z4160 u62 62),Z833,Z833⟩,Z1735,Z2652,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,Z895,(R Z1844 u44 44),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z332 71),Z3943,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1102 u30 30),(R u121 Z2100 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z486,(R Z4032 u62 62),Z486,Z486⟩,Z1288,(R u101 Z2307 101),Z3319⟩,⟨⟨(R Z677 u30 30),Z4116,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1568,(R u121 Z2523 121),Z3645⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,(R Z938 u20 20),(R u101 (R Z1904 u69 69) 101),Z2772⟩,⟨⟨(R u71 Z369 71),Z3961,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1143 7),Z2147,(R u57 Z3123 57)⟩,⟨⟨Z529,Z4049,Z529,Z529⟩,Z1381,Z2347,Z3382⟩,⟨⟨(R u71 Z739 71),Z4132,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1598,Z2573,Z3689⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3903,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1012 84),(R u101 Z1941 101),Z2807⟩,⟨⟨Z436,(R Z3978 u62 62),Z436,Z436⟩,Z1186,(R (R Z2195 u44 44) u59 59),Z3193⟩,⟨⟨Z577,Z4083,Z577,Z577⟩,(R Z1472 u30 30),Z2388,Z3458⟩,⟨⟨(R u96 Z787 96),Z4148,(R u96 Z787 96),(R u96 Z787 96)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2619 u59 59),Z3746⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3926,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1056,Z2029,Z2871⟩,⟨⟨Z461,(R Z4015 u62 62),Z461,Z461⟩,(R u57 Z1242 57),Z2259,(R Z3263 u123 123)⟩,⟨⟨(R Z621 u5 5),(R Z4099 u62 62),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1534,(R (R Z2456 u44 44) u64 64),Z3568⟩,⟨⟨(R u65 Z847 65),Z4164,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1758,Z2659,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R u65 Z19 65),(R u65 Z19 65)⟩,Z869,Z1787,(R u84 Z2680 84)⟩,⟨⟨(R u7 Z311 7),Z3931,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1072 u69 69),(R Z2058 u100 100),(R Z2885 u64 64)⟩,⟨⟨Z473,Z4021,Z473,Z473⟩,(R u57 Z1254 57),(R Z2270 u100 100),(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨Z637,(R Z4104 u100 100),Z637,Z637⟩,(R u96 Z1539 96),(R u128 Z2478 128),Z3589⟩⟩,⟨⟨⟨Z61,Z3832,Z61,Z61⟩,(R u84 Z903 84),(R u37 Z1880 37),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z341 7),Z3949,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1120,Z2117,(R u121 Z2943 121)⟩,⟨⟨Z497,(R Z4038 u100 100),Z497,Z497⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2317 101),Z3327⟩,⟨⟨Z701,Z4121,Z701,Z701⟩,(R u96 Z1580 96),Z2541,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z950 84),(R u37 Z1911 37),Z2793⟩,⟨⟨(R u1 Z398 1),Z3967,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1161 71),Z2158,(R u121 Z3138 121)⟩,⟨⟨Z541,Z4055,Z541,Z541⟩,(R (R Z1391 u92 92) u123 123),Z2365,Z3390⟩,⟨⟨(R u71 Z749 71),Z4137,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u128 (R u96 Z1641 96) 128),(R Z2591 u122 122),Z3710⟩⟩,⟨⟨⟨Z261,Z3908,Z261,Z261⟩,(R (R u84 Z1022 84) u92 92),(R u37 (R u7 Z1974 7) 37),Z2817⟩,⟨⟨Z446,Z4003,Z446,Z446⟩,(R u84 Z1215 84),Z2214,Z3211⟩,⟨⟨Z587,Z4088,Z587,Z587⟩,Z1496,Z2415,Z3495⟩,⟨⟨(R u96 Z800 96),Z4153,(R u96 Z800 96),(R u96 Z800 96)⟩,Z1724,(R Z2644 u123 123),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3803,(R u65 Z25 65),(R u65 Z25 65)⟩,Z882,(R Z1814 u100 100),(R u84 Z2691 84)⟩,⟨⟨(R u71 Z319 71),(R Z3935 u62 62),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1076,(R u57 Z2070 57),(R u128 Z2902 128)⟩,⟨⟨Z479,Z4025,Z479,Z479⟩,(R u121 Z1271 121),Z2276,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R Z649 u69 69),(R Z4108 u100 100),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1543,(R u57 Z2493 57),Z3610⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,Z907,(R u101 Z1890 101),Z2753⟩,⟨⟨Z360,Z3953,Z360,Z360⟩,Z1125,(R (R Z2138 u44 44) u58 58),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z515,Z4042,Z515,Z515⟩,Z1341,Z2329,Z3335⟩,⟨⟨(R u7 Z707 7),Z4125,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u96 Z1584 96),(R Z2562 u58 58),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3886,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z969,(R u101 Z1933 101),Z2799⟩,⟨⟨(R u65 Z421 65),Z3971,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1169 71),(R Z2167 u122 122),(R u121 Z3149 121)⟩,⟨⟨(R u28 Z558 28),Z4059,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u28 Z1404 28),Z2374,Z3430⟩,⟨⟨Z762,Z4141,Z762,Z762⟩,(R u96 (R Z1653 u92 92) 96),Z2595,Z3716⟩⟩,⟨⟨⟨Z285,(R Z3916 u100 100),Z285,Z285⟩,Z1028,(R u101 (R u71 Z2000 71) 101),Z2845⟩,⟨⟨Z452,Z4008,Z452,Z452⟩,(R u84 Z1221 84),(R Z2221 u123 123),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z597 u92 92),Z4092,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u96 Z1527 96),Z2432,Z3527⟩,⟨⟨Z811,Z4157,Z811,Z811⟩,Z1730,Z2648,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z891 84),(R Z1840 u44 44),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z328 71),Z3939,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1083,Z2086,(R u57 Z2926 57)⟩,⟨⟨Z483,Z4029,Z483,Z483⟩,(R u121 Z1279 121),(R u37 Z2291 37),(R u128 Z3311 128)⟩,⟨⟨Z656,(R (R Z4112 u62 62) u100 100),Z656,Z656⟩,Z1551,Z2511,Z3633⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,Z917,(R u101 Z1898 101),Z2765⟩,⟨⟨(R u71 Z366 71),Z3957,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1135 7),(R (R Z2143 u44 44) u58 58),(R u57 Z3116 57)⟩,⟨⟨Z523,Z4046,Z523,Z523⟩,(R Z1367 u59 59),Z2340,Z3341⟩,⟨⟨(R u7 Z725 7),(R Z4129 u62 62),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1590,(R Z2567 u58 58),Z3672⟩⟩,⟨⟨⟨Z159,Z3898,Z159,Z159⟩,(R u84 Z1002 84),(R u101 Z1938 101),Z2803⟩,⟨⟨(R u65 Z428 65),Z3975,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1175 71),(R (R Z2191 u44 44) u59 59),(R u128 Z3187 128)⟩,⟨⟨Z573,(R Z4063 u62 62),Z573,Z573⟩,(R Z1469 u30 30),Z2382,Z3443⟩,⟨⟨Z776,(R Z4145 u62 62),Z776,Z776⟩,(R u37 (R u1 Z1677 1) 37),(R Z2615 u59 59),Z3722⟩⟩,⟨⟨⟨Z289,Z3922,Z289,Z289⟩,Z1051,Z2025,Z2856⟩,⟨⟨Z458,Z4012,Z458,Z458⟩,(R u96 Z1228 96),Z2253,(R Z3237 u59 59)⟩,⟨⟨Z605,Z4096,Z605,Z605⟩,Z1531,Z2439,Z3551⟩,⟨⟨(R u65 Z840 65),Z4161,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1755,Z2653,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3828,(R u1 Z39 1),(R u1 Z39 1)⟩,Z897,(R u37 Z1873 37),(R u101 Z2732 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3944,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1107,(R u121 Z2102 121),(R u121 Z2939 121)⟩,⟨⟨Z487,Z4033,Z487,Z487⟩,(R u28 Z1302 28),(R u101 Z2310 101),Z3321⟩,⟨⟨(R Z678 u30 30),Z4117,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1569,(R u121 Z2525 121),Z3651⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,(R u84 Z944 84),Z1905,Z2784⟩,⟨⟨Z386,Z3962,Z386,Z386⟩,(R u7 Z1145 7),Z2150,(R u57 Z3124 57)⟩,⟨⟨Z531,Z4051,Z531,Z531⟩,Z1384,(R Z2354 u62 62),Z3384⟩,⟨⟨(R u71 Z742 71),Z4133,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1605,Z2579,Z3701⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3904,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R u84 Z1017 84) u92 92),Z1957,Z2808⟩,⟨⟨Z440,Z3979,Z440,Z440⟩,Z1198,Z2198,(R u128 Z3198 128)⟩,⟨⟨Z579,Z4084,Z579,Z579⟩,Z1473,Z2389,Z3469⟩,⟨⟨(R u96 Z790 96),Z4149,(R u96 Z790 96),(R u96 Z790 96)⟩,(R u101 (R u65 Z1703 65) 101),Z2630,Z3754⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3927,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1058,Z2030,Z2878⟩,⟨⟨Z467,Z4016,Z467,Z467⟩,(R u57 Z1244 57),Z2261,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R Z625 u5 5),(R Z4100 u62 62),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1535,(R (R Z2458 u44 44) u64 64),Z3569⟩,⟨⟨(R u65 Z849 65),(R Z4165 u62 62),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1760 u100 100),Z2661,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3791,(R u65 Z21 65),(R u65 Z21 65)⟩,Z871,Z1788,(R u84 Z2682 84)⟩,⟨⟨(R u7 Z315 7),Z3932,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1073 u69 69),(R Z2060 u100 100),(R u128 Z2887 128)⟩,⟨⟨Z476,(R Z4022 u100 100),Z476,Z476⟩,(R u121 Z1265 121),(R Z2271 u100 100),(R u128 Z3301 128)⟩,⟨⟨Z641,(R Z4105 u100 100),Z641,Z641⟩,(R u96 Z1540 96),Z2483,Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z904 84),(R u37 Z1885 37),(R u101 Z2745 101)⟩,⟨⟨(R u7 Z342 7),Z3950,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1121,Z2122,(R u121 Z2944 121)⟩,⟨⟨Z503,Z4039,Z503,Z503⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2320 101),Z3328⟩,⟨⟨Z702,Z4122,Z702,Z702⟩,(R u96 Z1581 96),Z2544,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3883,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z952 84),(R u37 Z1913 37),Z2796⟩,⟨⟨Z410,(R Z3968 u100 100),Z410,Z410⟩,(R u71 Z1163 71),Z2161,(R u121 Z3142 121)⟩,⟨⟨Z545,Z4056,Z545,Z545⟩,(R (R Z1392 u92 92) u123 123),Z2367,Z3397⟩,⟨⟨(R u71 Z751 71),(R Z4138 u62 62),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u128 (R u96 Z1642 96) 128),(R Z2592 u122 122),Z3712⟩⟩,⟨⟨⟨Z264,Z3913,Z264,Z264⟩,Z1023,(R u101 (R u71 Z1988 71) 101),Z2824⟩,⟨⟨Z447,Z4004,Z447,Z447⟩,(R u96 Z1217 96),(R Z2217 u123 123),Z3225⟩,⟨⟨(R Z593 u92 92),Z4089,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1497,Z2420,Z3498⟩,⟨⟨(R u96 Z801 96),Z4154,(R u96 Z801 96),(R u96 Z801 96)⟩,Z1726,(R Z2645 u123 123),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3805,(R u65 Z26 65),(R u65 Z26 65)⟩,Z883,Z1817,(R Z2694 u100 100)⟩,⟨⟨(R u71 Z320 71),(R Z3936 u62 62),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1077,(R u57 Z2074 57),(R u57 Z2923 57)⟩,⟨⟨Z480,Z4026,Z480,Z480⟩,(R u121 Z1274 121),(R u37 Z2278 37),(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R Z651 u69 69),(R Z4109 u100 100),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1544,(R u57 Z2497 57),Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,Z908,(R u101 Z1891 101),Z2754⟩,⟨⟨(R u71 Z361 71),Z3954,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1126,(R (R Z2140 u44 44) u58 58),(R u128 Z3095 128)⟩,⟨⟨Z519,Z4043,Z519,Z519⟩,(R u28 Z1344 28),Z2330,Z3337⟩,⟨⟨(R u7 Z710 7),Z4126,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u96 Z1585 96),(R Z2563 u58 58),Z3665⟩⟩,⟨⟨⟨Z141,Z3895,Z141,Z141⟩,(R u84 Z997 84),(R u101 Z1934 101),Z2800⟩,⟨⟨(R u65 Z422 65),Z3972,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1171 71),(R Z2168 u122 122),(R u121 Z3150 121)⟩,⟨⟨(R u28 Z560 28),Z4060,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u28 Z1410 28),Z2375,Z3436⟩,⟨⟨Z765,Z4142,Z765,Z765⟩,Z1659,Z2597,Z3718⟩⟩,⟨⟨⟨Z286,Z3919,Z286,Z286⟩,Z1030,Z2011,Z2850⟩,⟨⟨Z453,Z4009,Z453,Z453⟩,(R u96 Z1222 96),(R Z2222 u123 123),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z598 u92 92),Z4093,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u96 Z1528 96),Z2434,Z3528⟩,⟨⟨(R u1 Z814 1),Z4158,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1732,Z2649,Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3825,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z892 84),(R Z1842 u44 44),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z330 71),Z3941,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1089,(R u121 Z2093 121),(R u57 Z2927 57)⟩,⟨⟨Z484,Z4030,Z484,Z484⟩,(R u121 Z1280 121),Z2299,Z3317⟩,⟨⟨Z663,(R Z4113 u100 100),Z663,Z663⟩,Z1553,(R u121 Z2516 121),Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,Z932,(R u101 Z1899 101),Z2766⟩,⟨⟨(R u71 Z367 71),(R Z3958 u62 62),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1137 7),Z2144,(R u57 Z3117 57)⟩,⟨⟨Z525,Z4047,Z525,Z525⟩,Z1378,Z2342,Z3352⟩,⟨⟨(R u71 Z733 71),Z4130,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1592,Z2568,Z3674⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3901,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1003 84),(R u101 Z1939 101),Z2805⟩,⟨⟨(R u65 Z430 65),Z3976,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1177,(R (R Z2193 u44 44) u59 59),(R u128 Z3188 128)⟩,⟨⟨Z574,Z4064,Z574,Z574⟩,(R Z1470 u30 30),Z2383,Z3445⟩,⟨⟨(R Z779 u32 32),Z4146,(R Z779 u32 32),(R Z779 u32 32)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2616 u59 59),Z3724⟩⟩,⟨⟨⟨Z290,Z3924,Z290,Z290⟩,Z1053,Z2026,Z2857⟩,⟨⟨Z459,Z4013,Z459,Z459⟩,Z1235,Z2255,(R u128 Z3246 128)⟩,⟨⟨Z609,Z4097,Z609,Z609⟩,Z1532,Z2444,Z3563⟩,⟨⟨(R u65 Z843 65),Z4162,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1756,Z2655,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,Z899,(R u37 Z1875 37),(R u101 Z2734 101)⟩,⟨⟨Z334,Z3946,Z334,Z334⟩,Z1112,(R u121 Z2106 121),(R u121 Z2940 121)⟩,⟨⟨Z488,Z4034,Z488,Z488⟩,(R (R Z1313 u30 30) u58 58),(R u101 Z2311 101),Z3322⟩,⟨⟨Z685,Z4118,Z685,Z685⟩,Z1571,(R u121 Z2529 121),Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z945 84),(R u37 Z1906 37),Z2786⟩,⟨⟨Z387,Z3963,Z387,Z387⟩,(R u7 Z1146 7),Z2152,(R u121 Z3132 121)⟩,⟨⟨Z535,Z4052,Z535,Z535⟩,(R Z1388 u92 92),Z2358,Z3385⟩,⟨⟨(R u71 Z745 71),Z4134,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u96 Z1634 96),Z2586,Z3703⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3905,(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R u84 Z1018 84) u92 92),(R u37 (R u7 Z1962 7) 37),Z2811⟩,⟨⟨Z441,Z3999,Z441,Z441⟩,(R (R Z1203 u20 20) u32 32),Z2203,(R u128 Z3199 128)⟩,⟨⟨Z581,Z4085,Z581,Z581⟩,Z1490,Z2392,Z3472⟩,⟨⟨Z795,Z4150,Z795,Z795⟩,(R u101 (R u65 Z1704 65) 101),Z2632,Z3756⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3928,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1060,Z2031,(R Z2880 u64 64)⟩,⟨⟨Z469,Z4017,Z469,Z469⟩,(R u57 Z1245 57),Z2262,(R u128 Z3296 128)⟩,⟨⟨Z628,Z4101,Z628,Z628⟩,Z1536,(R (R Z2460 u44 44) u64 64),Z3570⟩,⟨⟨(R u65 Z856 65),Z4166,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1761 u100 100),Z2664,Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446896 ok2446896)
