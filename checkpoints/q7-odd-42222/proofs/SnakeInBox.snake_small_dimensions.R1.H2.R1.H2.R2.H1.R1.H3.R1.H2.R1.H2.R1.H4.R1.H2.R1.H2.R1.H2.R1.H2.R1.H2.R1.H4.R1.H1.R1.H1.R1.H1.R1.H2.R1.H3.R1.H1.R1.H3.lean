import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2442044 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 128104984289417) (lf 68725718556749) (lf 117659287601196)) (node (lf 5435957257) (lf 797232803100295312) (lf 7315742763) (lf 117661971955796)) (node (lf 48930482233365) (lf 106115691372703) (lf 3285391) (lf 48930482233365)) (node (lf 106113677910173) (lf 1486246156383649858) (lf 13422878792) (lf 106113677910173))) (node (node (lf 13221666949) (lf 1417261) (lf 140202833862871) (lf 16644489270)) (node (lf 3025491222364862709779) (lf 855785096552431766) (lf 15906668716) (lf 16913268860)) (node (lf 1270046982769180699) (lf 4362469408) (lf 3195163) (lf 1270046982769180699)) (node (lf 2617548835) (lf 5704933395) (lf 85772107743256) (lf 2617548835))) (node (node (lf 79791760605864921497911300) (lf 4228243495) (lf 1876069) (lf 109964048269376)) (node (lf 5704425477) (lf 549473243359494186) (lf 1007667) (lf 5704425477)) (node (lf 6936696433977169445004) (lf 55531042054213) (lf 3227975) (lf 6936696433977169445004)) (node (lf 6778298373) (lf 119311441649815) (lf 92369446043676) (lf 6778298373))) (node (node (lf 95118293049477) (lf 4362477615) (lf 127558852591782) (lf 13422420040)) (node (lf 47832447000599) (lf 139101174472861) (lf 2072701) (lf 47832447000599)) (node (lf 10671579287) (lf 126457260597382) (lf 3285391) (lf 10671579287)) (node (lf 127004935774371) (lf 136903762043081) (lf 105564391079976) (lf 127004935774371)))) (node (node (node (lf 1204359) (lf 8560118009301034123400) (lf 1567303803253391388) (lf 138550008840236)) (node (lf 10805715085) (lf 3959840803) (lf 68726792478821) (lf 16644735060)) (node (lf 88520954929289) (lf 105015911309487) (lf 3211529) (lf 88520954929289)) (node (lf 123708011454623) (lf 7315628109) (lf 14362402902) (lf 123708011454623))) (node (node (lf 188423) (lf 97318390292645) (lf 17114587295) (lf 12482797626)) (node (lf 1220629) (lf 136902151184567) (lf 140203773452463) (lf 138553766936676)) (node (lf 102814874558611) (lf 106115691389089) (lf 3277089) (lf 102814874558611)) (node (lf 11476983971) (lf 51133264076869) (lf 102264782405656) (lf 11476983971))) (node (node (lf 110511187370117) (lf 11879702695) (lf 55531914428452) (lf 15033958464)) (node (lf 86321931657349) (lf 104466222637210) (lf 2040037) (lf 86321931657349)) (node (lf 8117414155484147122316) (lf 55531042021381) (lf 3244363) (lf 8117414155484147122316)) (node (lf 125905692598437) (lf 999917878962077846) (lf 109961632350236) (lf 125905692598437))) (node (node (lf 1187975) (lf 4362477613) (lf 128108608659625) (lf 125357748158536)) (node (lf 100615985504407) (lf 35738356244535) (lf 8389607516) (lf 100615985504407)) (node (lf 8191210140627843104918) (lf 48933166948361) (lf 3187075) (lf 8191210140627843104918)) (node (lf 127005875298467) (lf 123709622493337) (lf 116559507521576) (lf 127005875298467)))) (node (node (node (lf 872488965) (lf 58827831877675) (lf 15101304989) (lf 12214362166)) (node (lf 11879456905) (lf 34088551858198) (lf 7315693645) (lf 125358687682646)) (node (lf 7969822190145161576596) (lf 140200551833775) (lf 3178765) (lf 7969822190145161576596)) (node (lf 106113677893777) (lf 778319) (lf 15301927012) (lf 106113677893777))) (node (node (lf 1237127) (lf 8707709976289488486540) (lf 1013431976714764496) (lf 117660227125306)) (node (lf 1946329107) (lf 106115288604825) (lf 7382859856) (lf 16913465468)) (node (lf 12550627475) (lf 869299194036617376) (lf 3195179) (lf 12550627475)) (node (lf 55528088969251) (lf 414377900465750036) (lf 10201194520) (lf 55528088969251))) (node (node (lf 110512261243017) (lf 16040452267) (lf 60480052543558) (lf 17047224384)) (node (lf 954848893111279762) (lf 106115557187757) (lf 1876181) (lf 954848893111279762)) (node (lf 4228128799) (lf 125357748953220) (lf 3178833) (lf 4228128799)) (node (lf 1026915284114751620) (lf 48934106603545) (lf 125354795368476) (lf 1026915284114751620))) (node (node (lf 1433735) (lf 4362477585) (lf 136904835899593) (lf 17047289928)) (node (lf 118209782210711) (lf 35738356211743) (lf 140203773386943) (lf 118209782210711)) (node (lf 35736342749209) (lf 396360752573235208) (lf 11274616839) (lf 35736342749209)) (node (lf 1384489) (lf 136904298930329) (lf 126455112319016) (lf 1384489)))) (node (node (node (lf 13221568645) (lf 102815948431523) (lf 192420910841886) (lf 117659958689846)) (node (lf 14027202705) (lf 855785096552431766) (lf 7315497005) (lf 17047404630)) (node (lf 1269787) (lf 35738356162593) (lf 3211535) (lf 1269787)) (node (lf 123705863905425) (lf 12396576851988690042896) (lf 16912449543) (lf 123705863905425))) (node (node (lf 22541666164741) (lf 4228259887) (lf 1013430876934635680) (lf 16644522042)) (node (lf 46730922074117) (lf 1116998273120780456) (lf 7382630448) (lf 46730922074117)) (node (lf 414348759850500116) (lf 680003) (lf 3350935) (lf 414348759850500116)) (node (lf 55528357437477) (lf 423386749323591750) (lf 125354526933016) (lf 55528357437477))) (node (node (lf 9887797112474236461060) (lf 1450033) (lf 131407277777063) (lf 15301640259)) (node (lf 1237015) (lf 139100906021037) (lf 136904768684216) (lf 1237015)) (node (lf 6375596055) (lf 98530627489893313900199942) (lf 3211615) (lf 6375596055)) (node (lf 56628003282983) (lf 123709622509781) (lf 17046929436) (lf 56628003282983))) (node (node (lf 1140957193) (lf 106114751766697) (lf 1117020816129425608) (lf 15301640271)) (node (lf 1253401) (lf 106115691405487) (lf 3187075) (lf 1253401)) (node (lf 35736342700049) (lf 7969930299079227113608) (lf 12482723847) (lf 35736342700049)) (node (lf 26391030824968) (lf 1810587) (lf 100067101294636) (lf 26391030824968))))) (node (node (node (node (lf 1106053) (lf 6789194545579406164104) (lf 51132995575837) (lf 15033794604)) (node (lf 3288604689) (lf 450611) (lf 1941613) (lf 15034122324)) (node (lf 396334361072549908) (lf 140200686117047) (lf 3326211) (lf 396334361072549908)) (node (lf 123705863954589) (lf 5436448837) (lf 14227767303) (lf 123705863954589))) (node (node (lf 13221798021) (lf 486415151055323172) (lf 123710025162911) (lf 138550679928886)) (node (lf 10134659219) (lf 104465886920854) (lf 1957999) (lf 2080992)) (node (lf 87421711769747) (lf 106115691421881) (lf 3277083) (lf 87421711769747)) (node (lf 2885984291) (lf 5839151123) (lf 92369177608216) (lf 2885984291))) (node (node (lf 84122371432581) (lf 7449468967) (lf 59930162274341) (lf 12885549120)) (node (lf 86321931657363) (lf 549473243359494170) (lf 811091) (lf 86321931657363)) (node (lf 8117288054694580748428) (lf 46734143692805) (lf 3342663) (lf 8117288054694580748428)) (node (lf 95119098552483) (lf 122060287959238) (lf 100066027552796) (lf 95119098552483))) (node (node (lf 94568470126724) (lf 35737416605737) (lf 130857387475110) (lf 116561655005256)) (node (lf 47832446984211) (lf 139100905906333) (lf 68727732019293) (lf 47832446984211)) (node (lf 12819095703) (lf 126458200121478) (lf 3309935) (lf 12819095703)) (node (lf 100617059377319) (lf 119311441666201) (lf 11274838056) (lf 100617059377319)))) (node (node (node (lf 1335431) (lf 8560118009301034107016) (lf 1567320846287601692) (lf 17047060524)) (node (lf 11879456909) (lf 1499191) (lf 59930565189677) (lf 138552693194836)) (node (lf 119309428007061) (lf 140200551866551) (lf 3227913) (lf 119309428007061)) (node (lf 88521223381137) (lf 6241755149) (lf 1835015) (lf 88521223381137))) (node (node (lf 319495) (lf 130304007577771) (lf 140202699579551) (lf 109963645616186)) (node (lf 15944596496403) (lf 101717107875993) (lf 16040902830) (lf 17047519332)) (node (lf 10537361555) (lf 869299194305118384) (lf 3211559) (lf 10537361555)) (node (lf 93469629776035) (lf 414379549934633028) (lf 105563317338136) (lf 93469629776035))) (node (node (lf 92919001391241) (lf 12819243183) (lf 486444291670442020) (lf 125357211287616)) (node (lf 117108525703317) (lf 855787295844155546) (lf 2040021) (lf 117108525703317)) (node (lf 8117414157133615890572) (lf 97926090784102505085681668) (lf 3260747) (lf 8117414157133615890572)) (node (lf 125905424130181) (lf 122060220711062) (lf 116558702215196) (lf 125905424130181))) (node (node (lf 1302673) (lf 35737416572945) (lf 136904835915977) (lf 126457259802696)) (node (lf 118208171548823) (lf 35738356244527) (lf 68727664902236) (lf 118208171548823)) (node (lf 1318945) (lf 48933703852041) (lf 3219847) (lf 1318945)) (node (lf 127005875364007) (lf 119311307448473) (lf 117659019165736) (lf 127005875364007)))) (node (node (node (lf 2483101701) (lf 10994736874783114616866) (lf 16980353181) (lf 109963377180726)) (node (lf 14026940553) (lf 30239925518358) (lf 7315693613) (lf 126458199326806)) (node (lf 7969822186296669536392) (lf 140200551833759) (lf 3195149) (lf 7969822186296669536392)) (node (lf 123705863938193) (lf 909391) (lf 15436144742) (lf 123705863938193))) (node (node (lf 1368199) (lf 8707709976289488437388) (lf 1013431976714764448) (lf 15033909306)) (node (lf 5704425491) (lf 136902151184553) (lf 7382859824) (lf 2081016)) (node (lf 837756402579759250) (lf 869298094524989600) (lf 3309867) (lf 837756402579759250)) (node (lf 6778298403) (lf 414379549934518292) (lf 116558433779736) (lf 6778298403))) (node (node (lf 24740957921293) (lf 12819226791) (lf 60480052543526) (lf 14227767363)) (node (lf 954846693886673028) (lf 106115557187741) (lf 16712016089) (lf 954846693886673028)) (node (lf 2080595991) (lf 125358554259588) (lf 3244369) (lf 2080595991)) (node (lf 1026915284316102788) (lf 48934106505241) (lf 126454307012636) (lf 1026915284316102788))) (node (node (lf 1433759) (lf 97318524526761) (lf 136904835899561) (lf 14227767375)) (node (lf 6715326495144419672198) (lf 34638576148527) (lf 17114710238) (lf 6715326495144419672198)) (node (lf 18143888220177) (lf 128107132035271) (lf 11543085063) (lf 18143888220177)) (node (lf 26391030841380) (lf 136903761928345) (lf 16644374568) (lf 26391030841380)))) (node (node (node (lf 10000375941) (lf 95669055742114) (lf 15101321431) (lf 15033876534)) (node (lf 7674638256168252833928) (lf 104465954168998) (lf 68726792429645) (lf 15302656100)) (node (lf 32437673631771) (lf 35738289045536) (lf 3244303) (lf 32437673631771)) (node (lf 123708011454617) (lf 123709085524113) (lf 16912539772) (lf 123708011454617))) (node (node (lf 22541666230281) (lf 7449485359) (lf 6913040483) (lf 138550948364346)) (node (lf 5704458261) (lf 1116998273120780440) (lf 7248412720) (lf 5704458261)) (node (lf 414348759850450956) (lf 811075) (lf 3178821) (lf 414348759850450956)) (node (lf 6778331173) (lf 423386749323591702) (lf 16644243480) (lf 6778331173))) (node (node (lf 9887797121270329483268) (lf 35737416622125) (lf 128108608413863) (lf 2031683)) (node (lf 30238247673875) (lf 139100906021021) (lf 8389615723) (lf 30238247673875)) (node (lf 6375858207) (lf 98531217785703672605851654) (lf 3277151) (lf 6375858207)) (node (lf 56628540153895) (lf 123709622509769) (lf 94569274638376) (lf 56628540153895))) (node (node (lf 2214731789) (lf 97318390276241) (lf 1117020816129425576) (lf 2031695)) (node (lf 18143619768341) (lf 106115691405471) (lf 3195139) (lf 18143619768341)) (node (lf 10625473221738958618640) (lf 8560262138234951729288) (lf 12483354682) (lf 10625473221738958618640)) (node (lf 92919941079177) (lf 1826971) (lf 105564659515436) (lf 92919941079177))))) (node (node (node (node (lf 1204357) (lf 8560118009301034123428) (lf 68725718556701) (lf 125355869110316)) (node (lf 5436088337) (lf 483379) (lf 7315742821) (lf 125358553464916)) (node (lf 396330512580509704) (lf 140200686117039) (lf 3350935) (lf 396330512580509704)) (node (lf 106113677910169) (lf 6241787981) (lf 14228185172) (lf 106113677910169))) (node (node (lf 7231862348606289805445) (lf 486415151055323148) (lf 140202833862815) (lf 17047142454)) (node (lf 10403094675) (lf 106115288719529) (lf 7449927727) (lf 126459138850916)) (node (lf 102815008792731) (lf 106115691421873) (lf 3326235) (lf 102815008792731)) (node (lf 2886000675) (lf 1744981) (lf 94568200896536) (lf 2886000675))) (node (node (lf 92918464454789) (lf 7449600047) (lf 59380406698052) (lf 116561118134336)) (node (lf 117108257235091) (lf 549471593488007194) (lf 67076786634802) (lf 117108257235091)) (node (lf 8117414157133615939732) (lf 55530236715013) (lf 3162443) (lf 8117414157133615939732)) (node (lf 125905424130211) (lf 122060287959190) (lf 102265050841116) (lf 125905424130211))) (node (node (lf 385041) (lf 26941055115281) (lf 136904835916005) (lf 117661166649416)) (node (lf 47832447049751) (lf 1135011022429847708) (lf 68727664902236) (lf 47832447049751)) (node (lf 14966579351) (lf 1646665) (lf 3342703) (lf 14966579351)) (node (lf 127005338443943) (lf 136903762043033) (lf 109962437656616) (lf 127005338443943)))) (node (node (node (lf 1335443) (lf 1400875) (lf 15101305045) (lf 102266795671606)) (node (lf 14026940557) (lf 34638307581975) (lf 68726792478765) (lf 17047388244)) (node (lf 6789122479188201341064) (lf 140200551866543) (lf 3293449) (lf 6789122479188201341064)) (node (lf 106113677893785) (lf 663631) (lf 1835143) (lf 106113677893785))) (node (node (lf 581639) (lf 130303739125925) (lf 123710025179345) (lf 12482895930)) (node (lf 1677893651) (lf 136901614297257) (lf 17047609518) (lf 138553901154406)) (node (lf 12550643867) (lf 869299194305118368) (lf 3309863) (lf 12550643867)) (node (lf 1351717) (lf 414379549934632980) (lf 10201096216) (lf 1351717))) (node (node (lf 110511187435657) (lf 16040468655) (lf 59380406452260) (lf 16644571200)) (node (lf 117108257235077) (lf 103366643761306) (lf 2072805) (lf 117108257235077)) (node (lf 1302559) (lf 97926681079912863791333380) (lf 3293515) (lf 1302559)) (node (lf 125905692565637) (lf 1777753) (lf 117658213859356) (lf 125905692565637))) (node (node (lf 1433745) (lf 4362477609) (lf 136904835915945) (lf 16644636744)) (node (lf 118209782161559) (lf 35738356244511) (lf 8389492828) (lf 118209782161559)) (node (lf 18144022470681) (lf 396360752573235268) (lf 10200743943) (lf 18144022470681)) (node (lf 6715398561535624495238) (lf 136904298930377) (lf 15033761832) (lf 6715398561535624495238)))) (node (node (node (lf 4630585349) (lf 10994736881380318601250) (lf 123709890928797) (lf 12214460470)) (node (lf 11879587985) (lf 105015777091735) (lf 8389501005) (lf 16644751446)) (node (lf 7969822190145161576584) (lf 7084410014100092207262) (lf 3244301) (lf 7969822190145161576584)) (node (lf 123708011454621) (lf 1712209) (lf 2031623) (lf 123708011454621))) (node (node (lf 1630343) (lf 1433647) (lf 1013431976714698912) (lf 125356808634426)) (node (lf 1946361877) (lf 136902151184537) (lf 60480387940400) (lf 17047715964)) (node (lf 1286173) (lf 565315) (lf 3277119) (lf 1286173)) (node (lf 3020234789) (lf 990910679573102740) (lf 117657945423896) (lf 3020234789))) (node (node (lf 24740957888517) (lf 16040452263) (lf 56631426072614) (lf 14362001475)) (node (lf 954848892909928580) (lf 139101174472891) (lf 16712016057) (lf 954848892909928580)) (node (lf 4228112411) (lf 1630279) (lf 3211609) (lf 4228112411)) (node (lf 1368103) (lf 48933972287513) (lf 16644276252) (lf 1368103))) (node (node (lf 95668115996806) (lf 106114751783085) (lf 128108474212521) (lf 14362001487)) (node (lf 7895918115861830975622) (lf 34638576148511) (lf 17114710206) (lf 7895918115861830975622)) (node (lf 35736342732825) (lf 114912455598217) (lf 12214255623) (lf 35736342732825)) (node (lf 22542538801160) (lf 9150562459341049888920) (lf 138549740404776) (lf 22542538801160)))) (node (node (node (lf 13221601413) (lf 102266259734699) (lf 17114603743) (lf 125356540198966)) (node (lf 1204243) (lf 104465954168982) (lf 68726792429613) (lf 15436873830)) (node (lf 32437539397651) (lf 4362584112) (lf 3260687) (lf 32437539397651)) (node (lf 123708011454609) (lf 14027391120) (lf 2080775) (lf 123708011454609))) (node (node (lf 40134926082057) (lf 3154468903) (lf 7181475939) (lf 17047175226)) (node (lf 1946329093) (lf 1116994424628641944) (lf 1007715) (lf 1946329093)) (node (lf 88521223397517) (lf 1613893) (lf 3227973) (lf 88521223397517)) (node (lf 55528088969221) (lf 396364601467912214) (lf 138548666662936) (lf 55528088969221))) (node (node (lf 95117487743109) (lf 35737416622121) (lf 130857454854342) (lf 16912449603)) (node (lf 47830433718291) (lf 106115557073053) (lf 8389615675) (lf 47830433718291)) (node (lf 12819112095) (lf 127008023060679) (lf 3318163) (lf 12819112095)) (node (lf 88859811120685952352403462) (lf 136904298930391) (lf 100066832859176) (lf 88859811120685952352403462))) (node (node (lf 2214731785) (lf 106114751766673) (lf 1049465172316979368) (lf 16912449615)) (node (lf 18143619768329) (lf 140200686117051) (lf 3227907) (lf 18143619768329)) (node (lf 10625612834976808796176) (lf 8560262142083443769480) (lf 12885426183) (lf 10625612834976808796176)) (node (lf 128104447402149) (lf 14899970202) (lf 109962706092076) (lf 128104447402149))))) (node (node (node (node (lf 1335429) (lf 8560118005452542083208) (lf 68725718491165) (lf 16644407340)) (node (lf 9731940489) (lf 3959873587) (lf 8389501035) (lf 126458065109076)) (node (lf 396334361072533512) (lf 140200686117023) (lf 3178761) (lf 396334361072533512)) (node (lf 123705863954585) (lf 6241755205) (lf 14362001415) (lf 123705863954585))) (node (node (lf 73735) (lf 486415151055273996) (lf 17114587351) (lf 105565599039546)) (node (lf 10403111059) (lf 106115288719513) (lf 13503516619794991923246) (lf 16644866148)) (node (lf 10671595675) (lf 106115691421857) (lf 3178785) (lf 10671595675)) (node (lf 11208532131) (lf 51132995625029) (lf 100065759117336) (lf 11208532131))) (node (node (lf 92919001325701) (lf 11879702699) (lf 59380406698020) (lf 117660629778496)) (node (lf 117108525670547) (lf 104466222637226) (lf 2072825) (lf 117108525670547)) (node (lf 8117414157133615939724) (lf 55531042086981) (lf 3195211) (lf 8117414157133615939724)) (node (lf 95119098552453) (lf 118761685827734) (lf 105563585773596) (lf 95119098552453))) (node (node (lf 9961593105864873607174) (lf 3288703017) (lf 128108608659657) (lf 15034024008)) (node (lf 100615582834835) (lf 1564735) (lf 8389607532) (lf 100615582834835)) (node (lf 14966841503) (lf 40136939708425) (lf 3252619) (lf 14966841503)) (node (lf 127005875314855) (lf 136904298930389) (lf 11274936360) (lf 127005875314855)))) (node (node (node (lf 89070240841860) (lf 32438747504683) (lf 16980386013) (lf 105565330604086)) (node (lf 10805715081) (lf 34088551858214) (lf 8389501029) (lf 15034138710)) (node (lf 7969714099905612644488) (lf 140200551866527) (lf 3326217) (lf 7969714099905612644488)) (node (lf 123705863938201) (lf 647239) (lf 15301640199) (lf 123705863938201))) (node (node (lf 1122439) (lf 6936768500368374268044) (lf 123709890961617) (lf 116560715481146)) (node (lf 46730922074131) (lf 136901614297241) (lf 7449976881) (lf 17047535718)) (node (lf 12550660251) (lf 869299194305052832) (lf 3326247) (lf 12550660251)) (node (lf 2751766563) (lf 396363501956268052) (lf 109961363914776) (lf 2751766563))) (node (node (lf 110512261177481) (lf 11745452199) (lf 1892455) (lf 138551351017536)) (node (lf 117108525670533) (lf 104466155389082) (lf 2072789) (lf 117108525670533)) (node (lf 2214846487) (lf 125907571875973) (lf 3342667) (lf 2214846487)) (node (lf 1026915284316102818) (lf 48934106603593) (lf 15033663516) (lf 1026915284316102818))) (node (node (lf 1302663) (lf 3288670225) (lf 128108608430249) (lf 138551887888456)) (node (lf 118209782145171) (lf 35738356211759) (lf 139104060407996) (lf 118209782145171)) (node (lf 35736342749213) (lf 396356904081195016) (lf 10201653272) (lf 35736342749213)) (node (lf 8486285992611741450374) (lf 123709622395033) (lf 125355600674856) (lf 8486285992611741450374)))) (node (node (node (lf 2483134469) (lf 102816082665643) (lf 1826911) (lf 116560447045686)) (node (lf 14027071633) (lf 105015642742935) (lf 8389500973) (lf 138552827412566)) (node (lf 7969822190145161560200) (lf 1581121) (lf 3162383) (lf 7969822190145161560200)) (node (lf 106113677861009) (lf 5436416017) (lf 2031751) (lf 106113677861009))) (node (node (lf 1122313) (lf 3288719399) (lf 1013431976446263456) (lf 126456320278586)) (node (lf 46731190542357) (lf 136901614182553) (lf 60480387940400) (lf 46731190542357)) (node (lf 51129505521677) (lf 581699) (lf 3326271) (lf 51129505521677)) (node (lf 24741763391493) (lf 1761367) (lf 15033630744) (lf 24741763391493))) (node (node (lf 42334217805837) (lf 16040583343) (lf 131407277777095) (lf 1835075)) (node (lf 954848893111279748) (lf 103916399599773) (lf 16711884985) (lf 954848893111279748)) (node (lf 4228112407) (lf 56630687899719) (lf 3277149) (lf 4228112407)) (node (lf 30239724216359) (lf 1549287205720621080) (lf 138548935098396) (lf 30239724216359))) (node (node (lf 1187857) (lf 106114751783081) (lf 136904835670185) (lf 1835087)) (node (lf 7896026205551422750854) (lf 11732412989545260630046) (lf 17114579134) (lf 7896026205551422750854)) (node (lf 35736342732817) (lf 8560262142083443769540) (lf 12214919222) (lf 35736342732817)) (node (lf 26391030841352) (lf 1827037) (lf 17047027752) (lf 26391030841352)))) (node (node (node (lf 11074183301) (lf 102266259726498) (lf 15101321375) (lf 126456051843126)) (node (lf 1812127763) (lf 101167352037526) (lf 16913375460) (lf 2031840)) (node (lf 1270031589472165906) (lf 4362584096) (lf 3326223) (lf 1270031589472165906)) (node (lf 8264866511433774596240) (lf 5839167571) (lf 2080903) (lf 8264866511433774596240))) (node (node (lf 79791760533807327459983364) (lf 4228243499) (lf 6778806307) (lf 12885450816)) (node (lf 5704491029) (lf 1531963) (lf 1007699) (lf 5704491029)) (node (lf 121508719730837) (lf 55530505183301) (lf 3211591) (lf 121508719730837)) (node (lf 6778363941) (lf 423386199232135190) (lf 17046896664) (lf 6778363941))) (node (node (lf 95118293082253) (lf 3288719401) (lf 130857454854310) (lf 2080835)) (node (lf 30238650343447) (lf 139101174472877) (lf 8255266875) (lf 30238650343447)) (node (lf 14966595743) (lf 117661167575174) (lf 3211631) (lf 14966595743)) (node (lf 100616656707747) (lf 123709622509721) (lf 102265856147496) (lf 100616656707747))) (node (node (lf 3288473609) (lf 106114751733905) (lf 1117020815994978472) (lf 2080847)) (node (lf 18143619751945) (lf 106115691372719) (lf 3252619) (lf 18143619751945)) (node (lf 88521357631641) (lf 8560262142083443753096) (lf 13422362631) (lf 88521357631641)) (node (lf 97318121824393) (lf 1810525) (lf 116559775957036) (lf 97318121824393))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d235bc2690639 0x139a0c9c1930306 0x159c2a446b989ba 0x1aee000838109fa) (w 0x1af6035806d0629 0x13f600084ff09f9 0x19c27d856b0a31 0x67403a44ff8002)) (q (w 0x65c03a46bf8312 0x141428f46c1830a 0x17c119450580ce 0x145c2b485068a3f) (w 0x151a283c0670082 0x19c1c085190ad6 0x1b162c280748d87 0x1b1e15b82b10c99))) (q (q (w 0x44a298c56b0a61 0x14821f5c3eb018a 0xd7423045218ad6 0x1b2e20284ea8d93) (w 0xeba366c40509d9 0xd4c1bd46cf873e 0x1b4e13b80748da3 0x92c36ac15d00e9)) (q (w 0x78c17f82a08daf 0xbee17d80748db3 0x136236dc30309e9 0x12fc27446dd87e6) (w 0x137427446df8762 0xf1a371c4050dc3 0xba418d46e586ba 0x1ba60af84f68dcf)))) (q (q (q (w 0xb22375c1e7040d 0x11dc26c46ed85ce 0x78c03a46ef87e6 0x8240d3820a8de3) (w 0xc141838074834f 0x1bbe15b86ee8de7 0x19aa37ac30b0539 0xbe4163466b8876)) (q (w 0xbe417d46f7842e 0xb3610c82cc85f7 0x80a37cc4210865 0x49403a46fb8386) (w 0x108427b46fd8592 0xc3418780748dff 0x57427b86a28e03 0xe020c3c18702be))) (q (q (w 0x10ac03a45478a8e 0x1c0e10c82c68857 0x1d2382c1bb0d4d 0xeea0bfc18b02fe) (w 0x11bc1af4707873e 0x10ec223470986c6 0x13e42a283808e17 0x254126807489f3)) (q (w 0x1c361ae83c28a8b 0x1182387c30309ed 0x3a403a471183ce 0x3ae07583c48e27) (w 0x57e0af809500e9 0xbdc28e85610a69 0xac4198453580ce 0x74a38ac19704fe))))) (q (q (q (q (w 0x7ca0e7c1cf000e 0x12f427341d383b6 0xa4a38cc4470e2f 0x81238dc0290056) (w 0x125c35c420588d2 0x1c7e0ed828e8e3b 0x111a390c0ed053d 0x1c962758723897a)) (q (w 0x14061c085010a95 0x6dc0fc454b8aae 0x1c9e0ef829a836f 0xeba084c1090405) (w 0xaac14e47298176 0xb9c14d472b81da 0x1cbe1a086ce8e5b 0x1124398c4c3075d))) (q (q (w 0x1cd61a0844c8e67 0x111239bc0ed078d 0x15241c047398876 0x7541aa84608a93) (w 0x1cf60f3829a8e77 0x19a123c2470439 0x123c27345198a32 0x9f413a80748e7f)) (q (w 0x1d0e1ab84548e83 0x1ce23a2c0e10521 0x36c27f47398682 0x12fc1d644ff81be) (w 0x1d261f684d88e8f 0xfcc23b805106f5 0xf3c1a083ae8e97 0x94c36a474d873e)))) (q (q (q (w 0xa4a129c29f053a 0x6ec0fc46d58506 0x153e2a783808e9f 0x1b623a8c3dd0789) (w 0x159c28546d9854a 0x1d4e1aa83bc8a17 0x52a29ec5670a79 0x5123aac05f0316)) (q (w 0x86411747578252 0xfdc27b42198386 0x794254845e87ef 0x1d661cf83bc83cb) (w 0x4523adc04b0135 0xc4c03a475d81da 0x9fc369475f8622 0x6fc0da85ee8da7))) (q (q (w 0xc0417f80748ec3 0x1d960b180748ec7 0x1bc23b3c01f01a9 0x1da614e829b01d2) (w 0xcca3b5c39f0759 0xbf4197476d8562 0xfe4164476f85a2 0x1c7e141871e8ee3)) (q (w 0x14723b9c1bb0c09 0xaf4196451d8ac2 0xd741e4456184f2 0x145c2b485268eeb) (w 0x6ec2dc452780ce 0x14408b47778b46 0xc0c2cf87628ef3 0xc401982988ef7)))))) (q (q (q (q (q (w 0xf223bec0750533 0x954255477f81da 0xc401982a28f03 0x3c6078829c8f07) (w 0xb223c2c25700e9 0x4b416547878252 0x1e2e09682c88f13 0x25436b478d85ae)) (q (w 0x1e3e02282028daf 0x19a27dc4fb0001 0x3841dd451d8a3a 0xc0c1984791873e) (w 0x1e561cd80748f27 0x7ba0f6c03303d9 0xc407941ef8066 0x3de01880f681e7))) (q (q (w 0xe6207ac03101e9 0xb41ac4399871a 0xd6e016835a86b3 0x10201fc027007d) (w 0xcd41a54041804e 0x10661c884188697 0xd321c9c393094d 0xac0ee434d866a)) (q (w 0x129e1e8879083bb 0x13fa283c0270a0d 0xaac3b444ff8052 0x628180008ed3) (w 0x19a281c51b00cd 0x15341c040678a2e 0x19e2b480668703 0x13ea289c56b0a25)))) (q (q (q (w 0x15ac2a344fb8ad6 0x146e2b385408a2f 0xe02286c55d0a19 0x14e428743818aba) (w 0x149629c85248a1f 0x14da297c5390a5d 0x14e400045378a72 0xd6619b83588003)) (q (w 0xd6219bc33706b5 0xe3c19b4359871e 0xd6e01a800e866f 0x3a29cc581001d) (w 0x164400745418b3e 0x15362c4800e8a8f 0x3a2aec585001d 0x15bc00745678b2e))) (q (q (w 0x15ae2cd800e8ad3 0x1dc22b7c58d001d 0x4c4007458185ae 0x1616141828e8263) (w 0xb2a2c4c2830521 0x49617d8075024a 0x13122cfc48f0bdd 0x10f42624771887e)) (q (w 0x9d413e81248f23 0xc2c167412585a2 0x98424386c2859f 0x58405380f68f2f) (w 0xa1c0eb828e8f33 0x1e7603582808f37 0x1e7e33684c70cdd 0x1e6a1a1c3430765))))) (q (q (q (q (w 0x105c27b479b85e6 0x1e863a284a705ce 0x1cd23d1c2630639 0x9b418e47a58926) (w 0x1be61ee86f88f4f 0x1ea61328053044d 0x1eae30086ff0c05 0x3841d681370205)) (q (w 0x7d209bc3d1073e 0xf40fc47ad8072 0x1ec624184ee8f5f 0x1cca3d9c4cd0d4d) (w 0x7540fa47b58682 0xdec01b84610f6f 0x1ee61f0846b06ba 0xec281851b066d))) (q (q (w 0xbd417981db007a 0x1d1414983bd020a 0x11223ddc0e1050e 0x5d42e747bd867a) (w 0x1e0622c87808f7f 0x13da3e0c1b9088d 0xf7431947c3883a 0x18ac1f686328f8b)) (q (w 0xa401381048f8f 0x1dce0da87728f93 0xa8a3dac3d50f69 0xa7a3e5c1d501b2) (w 0x10ec31b43c18782 0xc043a047cd88d6 0x1f3e1548333065a 0x1f460f981d508bd)))) (q (q (q (w 0x1f4e242843d088d 0xa6a069c0a501a5 0x132435447d583aa 0x1f660dd87b48faf) (w 0x69416247db8176 0x17d426385f2858b 0x11341a385168fbb 0xcec26247df8fa6)) (q (w 0x149c0be47e18672 0x5c40ac810282fb 0x974175831c8fc7 0xce419a83ae84bb) (w 0x14042ab840a8fcb 0xeb41c383ae8817 0xa243b8834c8aaf 0x153c27c80010a76))) (q (q (w 0x7cc00981f68513 0xd362ab840a8027 0x6c4223440b875a 0x14ee37f86748363) (w 0xeba132c26503f1 0x153c00083a1015e 0x624884850886 0x145a057c3030539)) (q (w 0x110e3e987df0922 0x7da17ac2f50521 0x6840fb477183ba 0x155c2a741a183f2) (w 0x7e23efc4bf09be 0x6da3f3c039037a 0x1f9436141b78072 0x10fc0d847e98f92))))))) (q (q (q (q (q (q (w 0x1c6e38d85748363 0x10220a9c1530585 0x5e419044098a96 0x1b0a135c26b0a97) (w 0x1b0a3f5c58b0cae 0x136c2008171048a 0x139c2768321063a 0x10fc27e426b84d6)) (q (w 0x1f540f947ed8a92 0xa1c06f82f48fab 0x1fbe21e87c085eb 0x12ca3f8c3a1075d) (w 0x147a135c26d04d6 0x19dc3f5451f84fa 0x1fce1e8876a8fd7 0x153a367c3d10d9d))) (q (q (w 0xb0c240811f0a4a 0x27e161809f0582 0x118422e825503d9 0x117624e87c083db) (w 0x9aa240c4a308a1 0x10841e1426b891e 0x6e413381d28a4b 0x1fbe24587ee8feb)) (q (w 0xa6c14e81eb0e25 0x1e52389c2a70ec6 0x1e562198439084a 0x11223fbc3030d69) (w 0x1fee21d87f98376 0x1afc12a86db0d69 0x7540f982590662 0x6ec3fb859b0536)))) (q (q (q (w 0xc6c0ea872c8d7f 0x193c0ba826d03e6 0x146235fc1bb0d7e 0x4ec0aa805b0a26) (w 0x55c3f4405b8272 0x124c02d83a90206 0x111c18d803b03b2 0x9b43a781f30fa6)) (q (w 0xaa432781bb02ea 0x2dc33e85990d7e 0x1fec1a383490876 0x4e60dd81f280b7) (w 0x6ec09c84af088d 0x16c31181db08a6 0x1fe202dc6a10876 0x1f6433741398e62))) (q (q (w 0x2dc02d86ad08d6 0xf74292405b8fae 0x1d3434b86b50277 0x11cc33783610d52) (w 0x16c2fa847708da 0x16e2cd80b70d42 0x4e200ac015075d 0x1f3431541398176)) (q (w 0x12aa0aac735088e 0x107427b84f304ae 0x12be13387ae83b3 0x35a289c27f0665) (w 0x12aa068c0d1000a 0x124c25940d78622 0x166e0dd870a8a4b 0xee2356c23f0a69))))) (q (q (q (q (w 0x28c07b46bf873e 0x144402c472d822e 0xa8a033c0670e63 0x5ac08a42a383d2) (w 0x136c27347cd81b2 0x9843cb86c30fb3 0x1f6624387d88fef 0x11323fcc4a50971)) (q (w 0x1ce431b47fb8376 0x11dc236862b0ffb 0x177c0dd81548fff 0x131c31d848f0ffe) (w 0x132431a84d902ab 0x200e247859a9003 0x1fea3ffc7ff09b1 0x201e24788058682))) (q (q (w 0x18d2404c4c90c69 0x189c2d484c904d6 0xab415482af0bbe 0x15e4314862d1002) (w 0x4e22bcc4c70c76 0x1f1431841398682 0xf8431546298d9e 0x13a2316c3410c62)) (q (w 0x1392274c0bb0e8e 0x11b43884801897a 0x4e42ef87fd0e23 0xd7c31983f10b52) (w 0x123c2bc83cd0af6 0x1f141b284c70c76 0x20242bc87c70af2 0x15e6265862e8273)))) (q (q (q (w 0x201c31741398272 0x18ec26486350996 0x123c22647c5898e 0x18cc1f887fe8f8f) (w 0x18bc263863b091e 0x132431a82b70996 0x1ff62d487c50bbe 0x16a43fe86ef0c55)) (q (w 0x1ff60dd81d28b53 0x18d43ffc1bb0e31 0x177c263863b0992 0x123c31d45a98b52) (w 0x16a640485a9098e 0x131c31d88031011 0x4e4141860c8c77 0x5960b280f2900f))) (q (q (w 0x1b940f683c3001a 0x18ac23583e106ba 0x132431786350fb6 0x7c407c86310996) (w 0x18ec31b85a90272 0xa4c39d87589013 0x18dc265862f07a2 0x202407088070c76)) (q (w 0x18be09c860d0b52 0x18bc23587c50c55 0x1062315c63b0c6e 0xacc26c45598ab2) (w 0x9c424a87968c5f 0x38405d81048c6f 0x55431a463b87a2 0x57c27b415588e6)))))) (q (q (q (q (q (w 0x9dc15986f3065a 0x58c3c2473b84fe 0x13dc27983c50d7a 0x1e8431883dd0842) (w 0x4e4306857b0506 0x18cc2bc83170b52 0x136c24684e68af7 0x18ac0aa85de891b)) (q (w 0x1e84316863482ab 0x55426c86290992 0x177c15985a90176 0xa0c2bd86270c56) (w 0x18f42bc81390c1a 0x1d20aac6390273 0x13f22bcc1910302 0x8dc229457b8366))) (q (q (w 0x3a408a42378476 0x9c4190423b8556 0x1baa314c1770b53 0xc1427a462b8556) (w 0x39c1f5462d8952 0x18e607482a087d7 0x9fc13b876300ea 0x10f43f646bd8562)) (q (w 0x1d8e0ea82028dd7 0x1e161d784c30889 0x11823cbc74709c9 0xd6e0e581c506b6) (w 0x1e8605f80b50b65 0xd4a3e2c4050fe5 0x58407a47ed8032 0x47c26f82c281eb)))) (q (q (q (w 0x58628e85230d86 0x1a0c28ec3d10d1d 0x123c38548078b6e 0x191413485fe9013) (w 0x203620283ac9017 0xfb4317480f816e 0x72c105462f88ee 0x29e05380f49023)) (q (w 0x82a07ac1e7053d 0x11613d8045038e 0xa6a409c43b08a9 0xa7a40ac1e30622) (w 0x1802018c0310066 0x13da2e6c5cd05ba 0x12ac27a481785ce 0x124c0df870a9033))) (q (q (w 0x35e06b84f29037 0xccc19583050af1 0xd41e0835e903b 0xa6a1e0c71103ce) (w 0x1aea388c29f02c6 0x1d0a40fc33f068a 0xc2414d47438876 0xd41af430983c6)) (q (w 0x208624b86a886bf 0x1b22411c46908c1 0x1e3a364c1e708de 0x33c2b3478f838e) (w 0x208e0f38822819f 0x20e0428083096d 0x112225bc3d30205 0x452412c3450382))))) (q (q (q (q (w 0x1ac025882781ee 0x20ae17485889053 0x10ec416c3410891 0x6a60d481ee905f) (w 0x51403081290a81 0xd820f7c2d70296 0xd41b14361806a 0x1c2601a870886c7)) (q (w 0x1e3a28fc2dd0a3d 0x97c3fc478f84f6 0xd6e234835a8ff3 0x52129c03104a5) (w 0xcd440f40158182 0x4de05b8136903f 0x1fda205c3910815 0xcd414447f784e2))) (q (q (w 0x102e3f2840a8513 0x432418c06d0955 0xff2419c2b10096 0x4b40a44835825a) (w 0x10ec0ed84548293 0x149e293817a906f 0x136241cc2a70539 0x2443b243c18782)) (q (w 0xbc199832d0496 0x1d9610b822e8497 0x127441dc4dd09d5 0xbe617c82ca907b) (w 0xb3616b812d0599 0x1d1241fc03d0e9d 0x9b42f648418506 0xde423583629087)))) (q (q (q (w 0x117c1b1484586fe 0x123c358437386e6 0x2ec2dd48478d4e 0x212e15787209093) (w 0x1f1a426c7db0c25 0x16e2427c1bd0692 0x40a428c6850176 0x6d4111485382ae)) (q (w 0x6ec0fa485584c6 0xfc285850290af 0xa7e073829e90b3 0x13b242dc49709cd) (w 0x13b242ec495080e 0x18dc18e485f892a 0x218e1ab83b890c3 0xf02432c3410e51))) (q (q (w 0xd541b743c1855a 0x1a043ed869090cf 0x104441a48698cca 0x11b423585e490d7) (w 0x11b423285ee90db 0x24c04c820890df 0x21ce1ea866690e3 0x81200cc01906a1)) (q (w 0x104c2e7420586b6 0xfe40a54875881e 0x5941e143f98282 0x1d843b985da82cb) (w 0x21de17387c28ee7 0x35e21080d70dfd 0xb02432c3d510c9 0xb2243cc161047a)))))))) (q (q (q (q (q (q (q (w 0x1ce434e487b814e 0x11dc2fb487d8d36 0x1f6c345487f8ce2 0x64c3ca48818d52) (w 0x220e26886888f2b 0x1a9a1b8c39506e1 0xf6c386488589a2 0xdb61c3836c8e1b)) (q (w 0x33a443c2a50535 0x1c2422f40c7818e 0x116c39b40cf88c6 0x11dc1b0445b9096) (w 0xaac07a473788da 0x212e026807481eb 0x1da2021c043022d 0x3c2018c0310ebe))) (q (q (w 0x82a444c0750ebe 0x159a445c04f04f6 0x1bee3c7827b0df6 0x159a018c2ab0061) (w 0x434446c0c90186 0x1194230418b8316 0x223e26585e888cb 0x224617782610639)) (q (w 0x159a41ac4271069 0x13ca0e5c1cb038a 0x132434d4427884e 0x159c0f4829a9127) (w 0x126402b822683d3 0x1a241f4869e80af 0x22560f386bc8933 0x14d244bc7c30d3d)))) (q (q (q (w 0x10ac27b4899848a 0xc0c38a80308857 0x27e0a9809e9137 0x15720a9c2630641) (w 0x227606580c30192 0xa401687590b0d 0x48609080a0913f 0x149a425c02f1095)) (q (w 0x93c0d448a180fa 0xa820d4c2c70536 0x15ba127c2990de2 0x80a14cc0c90186) (w 0x9ec03a46f183c6 0x70e0e1820304e6 0x6aa22ec43b08b9 0x3342b348a3841a))) (q (q (w 0x11a41ad862a914b 0xd2401f435b83ce 0xd042fe462b8a16 0x1841fc48a78c0a) (w 0x22a61a4844887f3 0xd42042c0850a4d 0x6f4454401d803a 0x1b44011837a9153)) (q (w 0xe861d083ac9157 0x219a456c2730ec9 0x219e1038461006e 0xe823f8c0b30fe1) (w 0xd241d743a18166 0x14fc19b40c18182 0x127427643af8eb2 0xe1c1c4844c915f))))) (q (q (q (q (w 0x194c39485ac8713 0xf0219cc339066a 0x112c32c43c188da 0x1d1a394c33b066a) (w 0xa1c0aa434d869a 0x1f0621d87c08e8f 0xf3c458c3570eb1 0xe7c1e788629167)) (q (w 0x1496134852490c7 0x1aa245ac04b022d 0x10440a248b78e9a 0xcec22241298252) (w 0x6843b848b9866a 0x1dc6054874c8343 0x1396200849b09c9 0x52c45dc0610acd))) (q (q (w 0x228601388a0917b 0xc821a6c4bf0699 0x12c101417782ee 0x20ce0cb8832917f) (w 0x70a1b9c37306bd 0xb5c09441c38016 0x7be16681ee8253 0x1baa1f2c3e508b5)) (q (w 0xe34042433b8676 0xe3644688bc810b 0xd8222dc0850975 0xf6c3ba46eb87b6) (w 0x14be2978564917b 0x3a021c0cd0085 0x31445245658046 0xcfe19f836e914b)))) (q (q (q (w 0xb5c0a581291175 0x2192063c0c7059a 0x1ef41bd4129873e 0x1ef60ef856686df) (w 0x217a45dc2850989 0x123c222485f8802 0x230e37f86549183 0x16742c586ff0b0d)) (q (w 0x231e42f87f6918b 0x230e32b88c30cbd 0x13da464c2450965 0x5c02c48cb87f6) (w 0x13e428882250446 0x161c3614017847e 0x1fdc2a545118caa 0x1f6442f88cd8d86))) (q (q (w 0xe3c35f8674919f 0x21a643485ea871f 0xf44468c0e10205 0x19d428848d38176) (w 0x144431b854a8a23 0x129c46288c30cea 0x105c3ec885f09ce 0x2332288c6ff09ee)) (q (w 0x23163ec84e90802 0xb9c17782f10a21 0x16a60bc85a88a23 0x187246ac1570775) (w 0x1444310873f0992 0x136c2d487e88a23 0x1bfc1c747e98176 0x23323f4c7e90722)))))) (q (q (q (q (q (w 0x230c29d88cd89b6 0x1c6c42f87e907a2 0x130417382ef05e2 0x1fa43fb88c88983) (w 0x1fcc42f88d509c6 0x13dc30c841707a2 0x18442ba80bb0dfe 0x12fc17384c10c2a)) (q (w 0x152c3f544bf8a22 0x162c3ec885f0fee 0xbc417786770cae 0x1d2225fc4bf0c36) (w 0x54442944c188ee 0x1446156881489c7 0x199429dc48f0e71 0xab426484c10d22))) (q (q (w 0xab426083c08a97 0x1fa60ad88d48e37 0x5e24b87d9002d 0x1fae1e883b7113d) (w 0x233a1c7c391071d 0x173a1c8c5950cf6 0x13a41ff8405106a 0x20d643b81550d1e)) (q (w 0x1ab60b881790d59 0x214e24b815310aa 0x1eac44fc1bf0e31 0x3bc247856f008a) (w 0x3c414e877d0d36 0xc2426484770e4e 0x55434785ed055a 0x1eae136832081df)))) (q (q (q (w 0x180c3d5878d0f7d 0xf5433380ef10a6 0xa2c1738155106a 0x12fc34f858b0cee) (w 0xbb446740ef90ee 0x162c07787bf85d6 0x3be43b86770cae 0xb3c16482d70435)) (q (w 0xab439386f5014e 0x1e3430140a781f2 0x173c05385ed10a6 0x233c2748235080a) (w 0xedc14582e70c66 0x1fa42c586570cee 0x1a7c077839f07a2 0x231210dc877097e))) (q (q (w 0x162c3f4821b05d6 0xe7c1e886770cae 0x233a077c87701de 0x167431282ef05e2) (w 0x86e077865f0cfe 0x10ec22984e31131 0xa6c35586af03aa 0xb9c15684c90e7a)) (q (w 0xa2c05d867f0b3a 0xb3e3c6860a846b 0x176411a85f710a6 0xa2c2d484e9080a) (w 0x1acc33f859d0436 0x8d607782e70c7a 0x13c1be835508a9 0x1df40ea843b0736))))) (q (q (q (q (w 0x3c414d86ab0d5e 0xc2426486c908ee 0x13e31e83dd055a 0x182c0ba878d0bb1) (w 0x13c2fb88530f56 0xf54338821b0516 0x19fc2ce8699046a 0xb9c31e86b30d46)) (q (w 0x8e400b404f81de 0x100420285d9059e 0x1fa42d484e9119e 0x1674027839f07a2) (w 0xb9c31e865f0cfe 0x19fc32f87bf01de 0x7ca00bc0ef0b3a 0x131c34a404f8372))) (q (q (w 0x3c612884aa81df 0x130426488b70cdd 0xe6c21c421b855a 0x1f0c350423587da) (w 0x225a128c2e7002e 0x131c12842cf85ce 0x131c3594251859e 0x94400b86b505d7)) (q (w 0x946210886a802f 0xc2607082870521 0x187a22ac30b0535 0x210431044bf9082) (w 0x1df644888ce8b53 0xa406f86750caa 0x1efe00b85891082 0x1f8c20087f70639)))) (q (q (q (w 0x2ec1ea886309d2 0x1854309861f0c32 0x4ec3df86110aea 0x1df230ac361002e) (w 0x162c30fc58901be 0x5c30d86570cee 0x1f8e20b88628f7f 0x1fac0b8867b118d)) (q (w 0x5c413083908fd3 0x196c00b831f063a 0xc7c3f4831c8723 0x10d23f4c65b002e) (w 0xef420b80fd06e2 0xd5c1cf816b10c6 0xef621484f686e3 0xc52214c4dd1175))) (q (q (w 0x5c18f415d82ba 0x16a62d48694906b 0x183614182850c19 0xd32429c8410d1d) (w 0x1bac1e2434d89be 0x12a427a46eb8796 0x822431c0750ebe 0x1f1236bc6d7011e)) (q (w 0x12fc34947c5816e 0x214e429861a897f 0x1cfa435c48f09d9 0x123c1a08445097a) (w 0x162430e8613112f 0x1c3422b84d9052a 0x36412b80751062 0x1d440b1803509e6))))))) (q (q (q (q (q (q (w 0x132437f813b07ba 0x58e00b84210722 0x6b430184771115 0x21f4404881b0cce) (w 0xf0214ac48f0d3a 0x205444482950d92 0x16343d385ed055a 0x1a7c264869b0f7e)) (q (w 0x188a0b1c01702c6 0x219a1c8c621098e 0xd042f98733035a 0x13cc35384570fb6) (w 0x19b41e681d5099a 0xf142c286b10576 0x1d4437588bd0796 0x3e41c8858901b2))) (q (q (w 0x1ac215dc4210176 0x131c3d943cb8fae 0x17d21e5c3cb0d93 0x1ac4337871b1102) (w 0x6cc0e080008dd7 0xf541a087330f0a 0x165433d865b0cda 0x35c38686eb098e)) (q (w 0xe9418b84210576 0xf2c22080bb002e 0x131c34f400182c6 0x58c00080d78d42) (w 0x1a44420861c8003 0xeec3e5845282c7 0x43f486948577 0x19d432a861e88a7)))) (q (q (q (w 0x187e00b86190b0e 0xcf41bb83950961 0x10ec1f68477088a 0x17741b184bf0c2a) (w 0x13240b1848f0f4e 0x5c000861f1082 0x13d418681548c2b 0x185421d84a30852)) (q (w 0x11dc3ca81e5097e 0xffc3a6861307da 0x13a42bb85dd0b86 0xe7c1e88841101e) (w 0x5c0b187a70c3e 0x114c26480bb0002 0x152c38d869282c7 0x1954348826b0bd6))) (q (q (w 0x12fe26485870cea 0x20d411a83710cd1 0x1f0c188875f0326 0x10142e883ff0b22) (w 0x64e26483d109d2 0x1c6c11ac7a70bdd 0x132400b81930d4a 0x20620c9c001097e)) (q (w 0x10a21b8c2ad102a 0xc2c09c81290cd6 0xe7c15684c106e2 0x1794330826a86e3) (w 0xaee21d82ba8a97 0xce415d826b0be1 0x13dc27a84170946 0xf441cf83a501f2))))) (q (q (q (q (w 0x164c3ca85d28577 0x10ec1ff840507da 0x10a41d687e10a96 0x4e426e82850252) (w 0xe3c15d83110616 0x1fac1e8839f06e2 0x64c05d8001097e 0xddc3f6837c8577)) (q (w 0x135426b854b0736 0x218c06c8355053a 0x109419c83bb0d7e 0x3e43c184f7082e) (w 0xf441cf84c9074a 0xcdc3ac429d8e36 0xcec2a480dd0a36 0x1f84060843d0802))) (q (q (w 0x13741428429075a 0x4a414e830b0272 0x64c15d844f071e 0x12fc1cf83d10fd6) (w 0x2ec000845302c6 0x10a4053815482c7 0x1a7414a843b0ebe 0xab4347839f0b1a)) (q (w 0x19dc34d826b0bda 0x29e34f86570b16 0x1cf418586b90271 0x173c1568815014e) (w 0x123c13584050bda 0x162c264869b09d2 0x214c34f86570cee 0x400b81630a3a)))) (q (q (q (w 0x21042638696814f 0x1020b1c3910b52 0x5d4083831b04da 0x5c3ef834d0a1e) (w 0x64e20587068083 0x10f435d80dd023a 0x10426282c3087e 0xa1409480c10aae)) (q (w 0xc2c3af815500ee 0x58c1e580bb0f86 0x19ec2cb8595002e 0xf441cf80a70cb6) (w 0x29c06b80010d2a 0x3f40ba81928083 0x6ec0fc87d30636 0x2ec10d85f504da))) (q (q (w 0xe7c00b81630796 0x104263869707a2 0x29c06b80a70002 0x10622784aa8003) (w 0x197c33f859d0ef9 0x5c2c480df0002 0x5e00b87a6814f 0x225c338887f0e91)) (q (w 0x5c31285f7055a 0x1ad435586a3014e 0x435984c70992 0x5e185878c8003) (w 0x15ea053c12d0281 0x9a419040fd8382 0x202c19041418c0e 0x12ca0b1c001062e)))))) (q (q (q (q (q (w 0x64e13485251042 0x185a0b1c4cb02c5 0x58c0a0421b8996 0x17fc38e868a8283) (w 0x1ada0b1c4cb0002 0x1a12135c607059e 0x1be41ff84c9115e 0x5ac00088410d02)) (q (w 0x85214ac8770996 0xe2c11282270346 0x125c27684e7119a 0xc6428c8531091a) (w 0x195c0bc817105de 0xa5435b858b0cee 0x132c2ff41a3857e 0x86c00081a3042b))) (q (q (w 0x132c34541a38002 0x68e00081a30437 0x9ac0d1816302a9 0x133c34441418282) (w 0x131c13541638002 0x444141418282 0x89613486068347 0x88c19086ad0639)) (q (w 0x19ec2ca828b044a 0xafc30381bf093a 0x1ae40aa42258d62 0x1ac424e822504d7) (w 0x5040d186a70c0e 0x6fc404416382c6 0x1a0c342871b0d0e 0x5040b184c90002)))) (q (q (q (w 0x58c26580010d16 0x504000888e8283 0x8540b1414182c6 0x58c26381410002) (w 0x58e26585ca8283 0x31a0d1c4c70be9 0x139a063c415059a 0x18dc273422590c2)) (q (w 0xa5617684dd0642 0x89214ec2cf063d 0x1a7c063815509ba 0x5ac0ba81710baa) (w 0x50435882cf053a 0x1a2432d867b0b2a 0x434484cf0002 0x8962478684818f))) (q (q (w 0x205c2c480d90ea1 0x430b86830842 0x1f0c341429d818e 0xa74340884105ce) (w 0xd8214ec0010c2e 0xab438d813b0982 0x31c00085e90d06 0x1bd406c84b68277)) (q (w 0x55414a831e8577 0x194c2c186730576 0xab434184c10cc6 0x4ec34080c70bd2) (w 0xb5c43d42958002 0xb1215dc30b0dea 0x146429084fb023e 0x1d0c22888250486))))) (q (q (q (q (w 0x137414284290746 0x5e42e582bb02aa 0x10ec14a817502e2 0x1a1c331868506ae) (w 0x1a0c38d84c10992 0x194c2c1867301f2 0x31c2f482ad0282 0xa74000813b0d02)) (q (w 0x1a0a08fc0010d16 0x3e43d085cb04a2 0x3ec14841758002 0x5d40aa82e9063e) (w 0x430b811f0506 0x1841fb814881f7 0xb3417387870aba 0x4340884105ae))) (q (q (w 0x55417488408293 0x1a043d085cb0292 0x50407c861701f6 0x3ee08f80a90002) (w 0x1d0c33184c10d05 0x1cf414d868703aa 0x31c00085e9055a 0x4ec34084c90d0a)) (q (w 0x1d0a0a4c0c70002 0x21e4409417583aa 0x198c3428357067e 0x1c6c26084c90d0e) (w 0x5c407f81010d06 0x194c2c18673063e 0x4ec340828509ba 0xab42e5801702aa)))) (q (q (q (w 0xc44362807705ce 0x1e8405681490626 0x3e40a080c70bd2 0x1a2c08f80fb0002) (w 0x5e06384cb0002 0xc72056c0c7098e 0x1622063c2ef04b6 0x8740d540fb82b2)) (q (w 0x6c07b883281ff 0x77c0e1401b800a 0x13e133804e81ef 0xbe2080c0ad0b75) (w 0x47e16b8579042e 0x4ee13882610a4d 0x13d20a0c1d51145 0x154a0a4c2c701e2))) (q (q (w 0x97c36141598a7a 0x2e41a1417184de 0x5e626e84c48173 0x7ca0e1c4a30969) (w 0x3b437a421d836a 0x132c3594243855e 0x1b0c3fb817684a3 0xbea0bbc7d910ba)) (q (w 0x96e199832b032e 0x98618180e71071 0x9c60da8267044d 0x81a14ac0dd075d) (w 0xc2103c05108de 0xa7615581df117e 0xaee35781d90d39 0xccc19683010da5))))))))) (q (q (q (q (q (q (q (q (w 0x1ac0488826858b 0x6de13381b6859f 0x47c10b813d0461 0x11c408411f8af2) (w 0x8c6379842a827b 0x1bf2176c2b104b5 0xbe616e82fb0dee 0xccc196827d05f5)) (q (w 0xce61f1875c8633 0x3b419c86d90d81 0x1274392433980a2 0xd0e2978392867f) (w 0x96c196827f05f5 0x1e921a6c2b105aa 0x15841974371837e 0xe4617e84f486ef))) (q (q (w 0x165c01a803308c9 0xd8622783608067 0x11ea1d7c44f08f1 0x113c1b143e3889e) (w 0xfde23082ba86c7 0xaea205c45f0575 0x119c15d442588c6 0x10ae23582ba8853)) (q (w 0xaea21fc46f0575 0x11a415d445388da 0x115e22b82ba88bf 0xaea230c44f08f9) (w 0x12a415d41e783ce 0x116622c82ba88c7 0xaea1aec35d0575 0x7ac15d41e183c2)))) (q (q (q (w 0x119637282ba83d7 0xaea0f2c1e50575 0x1f4415d44678f72 0x11ae38982ba88d3) (w 0xaea0f6c1ed0575 0x18b415d42a38546 0xf061e082ba88db 0xaea102c2050575)) (q (w 0x21bc15d446f8eea 0x11ee43682ba88f3 0xaea067c0cf0575 0xf9415d40f581ea) (w 0x7a60f482ba87cb 0xaea23ec73d0575 0xd6c15d448d912a 0x6a622781a886b7))) (q (q (w 0xaea254c8230575 0x113c0a44207840e 0x3c622780f08293 0xaea0ecc44f03b1) (w 0x15aa019c5910066 0x10c41ff840f10d6 0x1a41ce8541083a 0x2c004800306ca)) (q (w 0x240ec85408577 0xcc227c00b0006 0x132c36840338576 0x14e4264844f0856) (w 0x165c01a802f0066 0xbe001800b0012 0xe7c43284c90a8d 0xfb429c83dd0a9a))))) (q (q (q (q (w 0x1c403783e70d8a 0xbc1f8856900d2 0x165c00580090006 0x24001800b0ade) (w 0xf1a004c00f0007 0x232c165400b82ca 0xbe0018074801f 0x57a019c00305f5)) (q (w 0xc2a240358006 0x1be001876880d3 0x1c02038c0030de5 0xc3af40758006) (w 0x496001812482bf 0x4c20b2c0030e81 0xc23541318006 0xb2e00187ce8577))) (q (q (w 0x1cea17dc0030af1 0xc35e43c78006 0x11ae001881c889f 0x1b02255c0030da5) (w 0xc24644b78006 0x12fe00186d6891b 0x159212dc00304b5 0xc0bf44c18006)) (q (w 0x47e001811e82ff 0xbb2118c0030461 0xc17c42ed8006 0xc66001831885f3) (w 0xd3219cc0030671 0xc162434d8006 0x9fe13f875a8007 0xc6412d818502c9)))) (q (q (q (w 0x215c01d8504830b 0x37c1ac8543046e 0x1b5441b81f301c2 0x216211bc1db0876) (w 0x74c42b823900fe 0xa0c149871f02ae 0x374082407f83b6 0xbc4177817681bb)) (q (w 0x99c0fc41578f4e 0x76e074802e83a7 0x7e615581e7040d 0x872103c2ab08f9) (w 0xd2403f421d84ce 0x96e3bd83308473 0x1b6a149c2d505d9 0x4c416442c58082))) (q (q (w 0x21c049875a8263 0xbfc3bd81a7096e 0xac40ef8727089e 0xb260dc87a4810f) (w 0x1a8c176c1f10159 0xd601a84f685ff 0x1c621acc0bf1019 0x180c0df80d7092e)) (q (w 0x227a23ec69f1126 0x65c45a44d7893a 0x5e6143817889d3 0xe0c1a581590731) (w 0xe0e39f80d682b3 0x13ee347839f06b1 0xc21c1c3830d35 0x13241c145058096)))))) (q (q (q (q (q (w 0x35c319838389ba 0x123c35c450f8d3e 0x1a7c1c180d68a3b 0x148607386f48707) (w 0x1841fc88ad02fd 0x1d5403a87870ade 0x173c16682d70532 0x35c27686cd07fe)) (q (w 0x224a0bfc68308fa 0xfe634f80d7091e 0x143c38c81ad02fd 0xbfc2db86a301ae) (w 0x132c34f889307f2 0xc2c0a4417f8d3e 0xacc23586a28293 0x11f416e82790d3e))) (q (q (w 0x13ea17fc17f0c92 0x136434183cd07c2 0x173c06b84770996 0x5fc32482b305fe) (w 0xd041d943f98d3e 0x1a0c235c405017e 0xbfc2e780d70996 0x199c34f84c90d36)) (q (w 0x14ec34142ff87f2 0xf3426c84cb08a6 0x1a6c1fc866705fe 0x192434f82b30992) (w 0x1b620bfc0d702fe 0x42625b81e30212 0xba12dc04b04b5 0xcaa17fc27b04e6)))) (q (q (q (w 0x3400543f98ef6 0x20b2005c35d03da 0x11220f6c43b0376 0x6ec21d81ed0472) (w 0x18cc116878883db 0x492116c47d0706 0x47c05342298452 0x7c114806105a2)) (q (w 0x1e1c2b7822d08fa 0x11f416882fd0e06 0x29e1c186330d46 0x60417d81650ec9) (w 0x494117411f85a2 0x8ac3b7412585a2 0x1840538125023e 0xbf438187870ade))) (q (q (w 0x18cc23e86a305a2 0x147c17c411f8706 0x18cc23e80a7023e 0x201c1ac40a78706) (w 0x35c05385cf056a 0x1a7c341868f073e 0xb4435183190462 0xd41c1863308fa)) (q (w 0x85c35182fd04fa 0xd61c1863308fa 0x199c439803d020d 0x94119849f069e) (w 0xb440bf85ed09c2 0xd423e83830c66 0x173c34180bf01ae 0x123c3924107814e))))) (q (q (q (q (w 0x41c0d681cd0d36 0x1ba40cf808f0112 0x5ac25b85b701a2 0x101435182fd0ede) (w 0x18cc23e82170d06 0x29c2e780350706 0x11f4168800f01ae 0xe0c31986a305fa)) (q (w 0xb4417e87030262 0xe0c31986a308fa 0xe643fc8336801f 0x1941df83bb079e) (w 0xe7c0a882f70832 0x5fc3d385ec806b 0xc82044c00f0c92 0x156c2a88089006a))) (q (q (w 0x140427c851b0a6e 0x217c3ec85490a9e 0x90c37a868f01b2 0x19dc32b861b055e) (w 0x1a8c1c186330bda 0x42db817f1086 0x192406b869f0d06 0x16040a54035801e)) (q (w 0x5ac3c3856f00c2 0xa643d3832105ce 0x55c2e782cd05ae 0x442185b7006a) (w 0xe0c319800f0c92 0x19dc32b858b0d06 0x5fc2f6847d01ae 0x3c265869e801f)))) (q (q (q (w 0xd624787fe801f 0x1aaa044c2d10309 0x76433f408f806a 0x18bc00740a7801e) (w 0x35e15a86dc81a3 0x1364083c3f1001d 0xe3a092c453023f 0x132c339800f07ba)) (q (w 0x29c22984d9079a 0x190c00b867e814f 0x29c15b82b30b62 0x19f200bc1f109c2) (w 0x179a00bc017098e 0x19e200bc017006a 0x131c33e80170992 0x29e1f6800e802f))) (q (q (w 0x2e21583e10015 0x3a00bc0170cf5 0x6540074131881e 0x5ae1f3800e82af) (w 0x3a0bfc3dd001d 0x63c007418587d2 0x65620a800e831f 0x3a0cfc421001d)) (q (w 0x107c00741d9883a 0x8ae211800e8453 0x3a116c39b001d 0x10b40074231885e) (w 0x8e61f7800e8467 0x3a121c3db001d 0xf64007429987be 0x66e0cd800e85ef))))))) (q (q (q (q (q (q (w 0x3a17cc40d001d 0x106c00742fb8822 0x6260c4800e86b3 0x3a0c1c183001d) (w 0x664007419d833a 0xe0e21c800e8333 0x3a1c7c431001d 0x10d400743998866)) (q (w 0x3e21b800e8737 0xce2001c2a50005 0x65c13f4339854e 0x9fe15884e8832f) (w 0x4221ecc2a90f25 0x6d419f41098562 0xf6e12b8040867f 0xe3e1cc8097071d))) (q (q (w 0xf76116819d001d 0x17ea1efc189005d 0x5921f3c5a50002 0xc0619683330602) (w 0x1eba1bcc22d06f1 0x1e721f4c267036a 0x2124344407380e6 0xfbe00b850687db)) (q (w 0x13fa1f8c0170a69 0x5c281440d802e 0x104600b8548881f 0x146220ac0170f75) (w 0x5c28b4419802e 0x107600b85008837 0xe0220fc01709f1 0x5c2214381802e)))) (q (q (q (w 0x102600b84088843 0x1b0a144c0170511 0x5c0be4423802e 0x27e00b809e82fb) (w 0x582033c01700cd 0x5c40f4161802e 0x10be00b8526885b 0x228219dc0170675)) (q (w 0x5c35d4431802e 0x5de00b81768867 0x4ea0b8c01702e1 0x5c11b413b802e) (w 0x1fe00b807e846f 0xeb200bc01703d9 0x5f20f6c39f079e 0x18ec179817d80fa))) (q (q (w 0xa1417a874511a6 0x10d627e840e875b 0x10de1a5853d0821 0xc64195819d0065) (w 0x1c5c225403385a2 0x6240ce802e8633 0xcac0ce80708873 0x47608e843280e3)) (q (w 0x11dc221c0a709b1 0x3d4073835a88fb 0xd6e0bf83c281eb 0x30c2a0419f833e) (w 0x66c08b449f8192 0x6f60de87ac89d3 0x49227cc3930969 0x13ee32882b50876))))) (q (q (q (q (w 0x41206bc42b01ad 0x22081c10302fa 0x9dc25b410583c2 0xe8c07183ba82fb) (w 0xe8e11c877883c3 0x1b521ddc24308c9 0xe0a27ec1d501b2 0x8b400744ff845a)) (q (w 0x95c0ae400f8332 0x13cc27b815f00ea 0x4c425084ee82bb 0x61c01745018442) (w 0x88425045038332 0x141e1ac83c48943 0xaac101810904b5 0xaac0cd833084b7))) (q (q (w 0x33a246c77b091a 0x1e94303450f83ce 0x145e33686a70d12 0x123403684ad0a1d) (w 0xaac39082070606 0x424198420783ce 0x1236025877b0556 0x7fe24681ff089d)) (q (w 0x1a22227c3bd0955 0x8ec255448d914a 0x42211dc2ab0662 0x1c54017410982fa) (w 0x18e2256c0e9052e 0xaac12d84ab064a 0x12b2001c1090006 0x452001c00303c6)))) (q (q (q (w 0x1aca12dc0510472 0x226c0018115020e 0xe0ff82ab0212 0x31606280cd0a99) (w 0xa82084c2990229 0xaac0fd804b0ef6 0x2bc35941ff8006 0x7fc08a82ab020e)) (q (w 0x2be15586d9096e 0x7162b381c5075d 0x1a64346874d0d55 0x81c0e284cb0992) (w 0x2a405780e706ca 0xa5c1048003003e 0x3a4255823b0606 0x7161558117015e))) (q (q (w 0x826025877b00dd 0x716104819b0389 0x22c424c4209820e 0x7141e682090d2a) (w 0x2be10380af01b2 0x1b640ff84b70211 0x2be15580af01da 0xc0c0cd82390475)) (q (w 0x2bc33680510d66 0x71618186b28213 0x13241f983631155 0x14419c84770996) (w 0x81a0ffc003040e 0x7fc05785fd1036 0xe00181c70212 0x7fc05782610ce1)))))) (q (q (q (q (q (w 0xc0c43f42078212 0x81c29c8727010e 0x2bc15581f10006 0x19a2001c10903fe) (w 0x7fc05780030992 0x61408b40038212 0x206c30040878336 0x1bc2084c691015f)) (q (w 0x91c0d541ff84e6 0x44e0c281128357 0xdea103c4c90d29 0x47c34a42098472) (w 0x66408a423b8556 0x153407384d3048f 0x98602586950556 0x1a04263853b0d2d))) (q (q (w 0x71c02e8025018a 0x1a4415580f704c2 0x1c243a5866508a6 0x2bc025806b0d2a) (w 0x1a5422982070d22 0x31634c80310476 0x1c443c780f70a99 0xaac14f85050062)) (q (w 0x128c292423b8d32 0x3bc34b4261819e 0x1a44318851d01df 0x230434b4273840e) (w 0xcf4139814905b2 0x1a640f3843b018a 0x52610386910c02 0x1e3c17f815f0c71)))) (q (q (q (w 0x130400481490406 0x31434c82ab0a0a 0xfac1a941498c02 0xc4025800506a2) (w 0x81c34c82ab0292 0x124c2224149818a 0x79c21d8149067a 0x31606282070d22)) (q (w 0x52410382210211 0x191c0a480c504c2 0x31610386910006 0x1a4400182610c8d) (w 0x77c11d8601040e 0x8ec0574109818a 0x1a4408480c503be 0x31639580af840e))) (q (q (w 0x1dfa084c04b048d 0xbc12d816706c2 0x78c0f3810904a6 0x3b415582990e42) (w 0x108a057c0c5015e 0x106c2ac40c58236 0xeba08dc55701db 0x11402e809b045a)) (q (w 0xa5c02084f4808b 0x1b429c86710f1e 0x39c155806b01ee 0x8b423b837c8083) (w 0x1d0c0d687628293 0x132c06a4207905e 0x89425184b08477 0x131c1ca868b09ea))))) (q (q (q (q (w 0x17434682970136 0x227411d80cd0f1e 0x1ac07b827b040e 0xd8c0a4804101ce) (w 0xaac0848117076e 0x22cc34240cd815e 0x52402080cd0996 0xd8c155810901b2)) (q (w 0x112020c0af076e 0x104004804584f6 0x424073806b01ee 0x1e3c00440418556) (w 0x1ac07b804103ce 0x106155810901ce 0x229434488b30cd9 0x3d4105847508e6))) (q (q (w 0x45c06c80410392 0x3dc13d80af0212 0x1d62020c2ab00d6 0x3360578357079a) (w 0x110407ac4050795 0x62c05485d50ed6 0x3dc06680d9021a 0x1a241e682ab00d6)) (q (w 0x41c33680af030a 0x5d414f40cd8472 0x33402286a70ace 0xaac03580f7015e) (w 0x11608382390cda 0x1140f3829f0df5 0x10602081070556 0x7fc0e380310a81)))) (q (q (q (w 0x39c074802f01ee 0xef412740458556 0x45408386b302be 0x1061558041008a) (w 0x93c0af829f0a81 0x71c0f180f7008a 0x61c155802f03fe 0xc402580410332)) (q (w 0x66401840418d66 0x1042f940458d66 0x8601081168083 0x8e4018819906f2) (w 0xedc15581f906c6 0x33602386b3015e 0xf3c40d80f50ed5 0x2a4446848d0baa))) (q (q (w 0x2a605780070c0e 0x61406c87590d11 0x2a408b810d079a 0x2bc1ab80470556) (w 0x17cc02080cd0cda 0x61402140a98332 0x2541b882ab0d12 0x79c25482030d4e)) (q (w 0x11c30382ab0152 0x104066835f0cda 0x10e2f980af076e 0xc2023c4930e71) (w 0x10e2f986b30086 0x159c24680e70225 0xc402582ab03be 0x159a04ac6890d66)))))))) (q (q (q (q (q (q (q (w 0xa7c22a80a981fe 0x1acc1558815012a 0x14843de8454812b 0x181a066c6b30556) (w 0x6ac14e40f59036 0x3fe06686b303be 0x1754086c6e30795 0x3fc2b380e70316)) (q (w 0xc402582ab01ea 0x3340aa80950d66 0x79c14f80a8812b 0x10c40a80cd012a) (w 0x1042f986b30556 0x6b426785168087 0x124c0aa86b90d62 0xe8a04ac6070d4e))) (q (q (w 0xe6a054c4cf0ece 0x12fc43880a90826 0x1c9c2788095087e 0xc40e580cf0556) (w 0x1acc0ef80af076e 0x25435c86b0812b 0x72c353849302aa 0x72c353881b0c0e)) (q (w 0x61428b40958c0e 0x7c02281170746 0xaac0e580950ace 0x12c0208043035a) (w 0x7e2f986b30062 0x34002844103a1 0x6140868688800b 0x62c2ea80050212)))) (q (q (q (w 0x12c00f800d01ce 0x10c35982ab0062 0x1602085f302aa 0xd8c3a182090cd9) (w 0x7ec0fe80230d4e 0x3340e581d503ce 0x10c002852108aa 0x1acc05783b70556)) (q (w 0x2b435940058be6 0x79c0e2829a801b 0x193200fc5f3054a 0x142dd801f001a) (w 0x1400685ba803f 0xb1435940058c9a 0x7c2f9800504ee 0xcac0ab82e4801b))) (q (q (w 0x674198401f8662 0x140e288868047 0xf7c19840318be6 0x1acc18180238046) (w 0x1401881e3054a 0x2302002c5f3001a 0x17fc453800d8876 0x132430286ef0996)) (q (w 0xadc09284c70c12 0x132430340318c0e 0xc401a85da8083 0x169402086050c12) (w 0x852018c607098e 0x181c01880f907ce 0x132c3ed85fe8083 0x181430380310087))))) (q (q (q (q (w 0x7543a983f6808b 0xe7c1e880e10daa 0x132c00585ff0c02 0x17e401880f90c0e) (w 0x18143b98236812b 0x17e42ed80310ae6 0xacc15485fd012a 0x181c26486070082)) (q (w 0x1162648044812b 0x25426480430c09 0x181c15985db0062 0x10630384d50082) (w 0x17f401888650c09 0x5ac2ff839f014e 0x1324303817f0c02 0x11430340438c0e))) (q (q (w 0x18040cf860a808b 0x132c2ff80bb0e9a 0x11cc30287370062 0x10c26c80450bb6) (w 0x1812018c6070082 0x11c421585db1006 0x136401885fd08ee 0xc630380410086)) (q (w 0x181c01884c70c11 0x1060ec84f68063 0x1c3a021c24107e1 0x136c208404583b2) (w 0x2a61788290812b 0xd32066c23909d1 0xbdc28340cf82fa 0x3fe1cb84ba81eb)))) (q (q (q (w 0x1882086c1bf0899 0x75436a4113800a 0xccc18384aa824b 0xf1c0388149865a) (w 0x10e2038c2b30bb2 0x57e2ec83d90a22 0x111427583a702c5 0x13742478285098a)) (q (w 0xb9c42041638876 0x5fc01185a10b9a 0x114c26c81e5023e 0xacc0af85c302c6) (w 0x88413c85d900e2 0xafc270807105ca 0x57e16f803080e3 0x1c40b1c4c70bad))) (q (q (w 0xcaa038c5d50ba2 0x52425b830504ee 0x25c01041498562 0x861be86d106f6) (w 0xf3c1cf83410755 0x5d61ff8398812f 0x8a0bec2d10061 0x2b42d14023889e)) (q (w 0x119427e83f68317 0x6ae1f0835d0856 0x7162da80010d01 0x12020e4c0010b71) (w 0xe3c0ae41cb86aa 0x131c2dd415d8732 0x77e11683f483a3 0x16f20f2c3590731)))))) (q (q (q (q (q (w 0x12dc19841e783a2 0x454051811683f3 0x7ee17486508147 0x3ea0fec22f0061) (w 0x33c14940fb82b6 0x7fe10b8030819f 0xfba104c4050765 0x5cc0b682f3002a)) (q (w 0x2dc46888410c76 0xa641cc4015873e 0x2260448030816f 0x9920b6c46d0045) (w 0xb5c01841738076 0x85616e80308417 0xc210bc27d0061 0x71c01841cd839a))) (q (q (w 0x8be16c8030838f 0x73a11dc22105c9 0x88414041cf8442 0x93e13c8030848f) (w 0xc2129c2e30061 0x884031406180c2 0x98613a803080c7 0xc202ec05d0061)) (q (w 0x864018405f80be 0x5960b280308433 0xc2132c2cb0061 0xb3401841ef83de) (w 0x9d61c6803084e7 0xc207bc0f70061 0xc04018427786ee 0x9ee17f803084f3)))) (q (q (q (w 0xc2039c22100e5 0x88400f40318066 0x1a140e4864a803f 0x72615a81f88067) (w 0x20dc01681bb046d 0x16bc0008662805b 0x16f4000868a83f3 0x2a607280a88443)) (q (w 0x75c3a7807d0831 0x112a03ec5850636 0x126c1a384011002 0x16f4094869681cb) (w 0x2194261844a846f 0x9f624e8341037e 0x372104c0bb0411 0x105c25340ab8156))) (q (q (w 0x22343ab827481bb 0x11c018427584e6 0x132c1c8824d0b96 0x176417e802302da) (w 0x11f42e480710b8a 0xc2011c4c90ba2 0x342294047849e 0x131c26c83410bae)) (q (w 0x132c08385c90b96 0x168426485d108fa 0x8c2e385d905da 0x171c17685d8801b) (w 0x3415b82b30b42 0x8e26485d0801b 0x342e080350bad 0x1c612b8502801b))))) (q (q (q (q (w 0x36270800d0045 0x58a011c42b0885 0x137c3c8400d801a 0x3600685d482c7) (w 0x5b6204838506d9 0x3212fc25f03b9 0x6d402b428182ae 0x1324359405784ce)) (q (w 0xa4e2028724850b 0xbac35a8285011d 0xa7626486aa811f 0xe6a14fc4c70d69) (w 0x131c00242a187f6 0x19c429d83c0857f 0x132c23e86ab0d1a 0x17dc31282ad0992))) (q (q (w 0x1362162c6b5011e 0x12c0ed42cb88a6 0x76e28181170222 0x1aca0cac1950019) (w 0xafc31242c5858a 0x11a047c2c5011e 0x6fc31e85f70566 0x1014149883b0376)) (q (w 0x1acc26386b5091e 0x1acc14e80010ca2 0x1a6406e8398808f 0x19c41ff800b014e) (w 0x200c0dd87b50e4a 0x17dc14286ab091e 0x1acc05d80f90516 0x34000865102ae)))) (q (q (q (w 0x1e12023c08f008e 0x19c424783d50682 0xacc264847d0d56 0x1acc32880bb008e) (w 0x11e359829f0002 0x1acc01a86ef0bed 0xa7c33880470b7e 0x376359829d0d66)) (q (w 0x9cc24f82fb03dd 0x7ec24b81578c7a 0x4ec042831d0976 0x340c783170b3a) (w 0x4ee04788910b7e 0xc7c13481fb02ad 0x63c18b808f0642 0xbc40a7858882af))) (q (q (w 0x16fc04781570276 0xbc418f413b801a 0x53e448817702de 0x23c32f859d0276) (w 0x854006408f808e 0x1acc27d88c08277 0x1fec2fb41578682 0x1aac1a0848f02ae)) (q (w 0x16fc359808f0992 0x1acc14f80dd008e 0x11c128868c808f 0x23e065800c808f) (w 0xcca065c4c70435 0x20a206ec24f02be 0x320abc04b0146 0xad4044416f831e))))))) (q (q (q (q (q (q (w 0x5de1c085328113 0x17ba0f7c0a3059d 0x7f20fdc5f51012 0x11a0e3c27b038e) (w 0x76402340418082 0x85627b804683fb 0xca10dc0bb0fe5 0xe4c40d85bb0992)) (q (w 0x158c0bd80650106 0x1b3420e83810a52 0x125c1d287d910be 0x16b418e832102a2) (w 0x312041c5bd04d2 0x31616082c3041e 0x5ee21e848b088d 0x3aa128c19b0ed9))) (q (q (w 0x2da075c2990456 0x7640ae40b786b2 0x5dc109415d85f2 0x63c13a41778582) (w 0x53c006418f8416 0x196c27683ff031e 0x138422088470b2a 0x193402380350202)) (q (w 0x108c03d82268203 0xbbc19084db070e 0x22bc42d831905e2 0x4040df86b704d2) (w 0x193442386b902aa 0x13842ca865b0882 0x16cc14985b88203 0x884327418f8992)))) (q (q (q (w 0x7ae0f5840a83b3 0x332109c2fb0019 0x8b41bf40cd854e 0x52e0a5800c8443) (w 0x32139c30b008d 0xe4402342758f16 0x5260a48046850b 0xbb40c580350195)) (q (w 0x1a1402380f90d12 0x80c0d687188317 0x9aa0d6c27b056e 0x6b203ac04700ea) (w 0x4240518829052e 0x59c03a81990096 0xadc27a84f3084e 0x1a2c11280350bd2))) (q (q (w 0x16cc3428107098e 0x1d634480470316 0x10ec340835708a1 0x47c39b8453033e) (w 0x1a1401a85e9056e 0x1a24023818b0b66 0x1a2406580750946 0xd437785e880eb)) (q (w 0x1a1403a86630196 0x1d6344818b0b66 0x1a2a065c2b7023d 0x131c342807509ae) (w 0x1d634484c90d12 0x15d20b3c20b0019 0xa6014802b0daa 0x10ca015c045008d))))) (q (q (q (q (w 0x1d2022c0bd0162 0x572058c001099e 0x1d418b804702d6 0x57635880bd8002) (w 0x1d401a80bd1109 0x57402380ad0002 0xcd40a740ad8162 0x2c620280bf0dbe)) (q (w 0x1ae41488495013d 0x27e14182e909ba 0x191203dc07b085d 0x2341ce407580ea) (w 0x2e61ea80b8817b 0xb2007c239001d 0xcd421b402d8fb6 0x57615581da829f))) (q (q (w 0x5a00dc0030035 0x13401040178002 0x62e00083ac8043 0x46a081c7c90205) (w 0x6ec03f411b8fca 0x561e8801480ff 0x11a0ccc303008d 0x118c023419f85fa)) (q (w 0x76e1898046835b 0x11a101c311008d 0xc1c023420b860a 0xa5e1878046844b) (w 0x11a14ec30d008d 0x13cc023429f89ea 0x4ae095800c808f 0x32091c1230019)))) (q (q (q (w 0x4b40064127824e 0x30e061800c825b 0x3215fc2e10019 0xb6c00642c585a6) (w 0x6360c6800c859b 0x320c8c1910019 0x324006413f827e 0x186030800c8193)) (q (w 0x3202fc05f0019 0x60c00641818302 0x94e129800c8307 0x320a2c1450019) (w 0x51c00641438286 0x4ce09a8132801b 0x352031c13500c5 0x4d411d40d5826a))) (q (q (w 0xe3c0c1802e826b 0x76c10a41478732 0x8ee1ac835a8307 0xb3e02383db0429) (w 0xb4617384170429 0x4b410981fd07f9 0x8ec0e5804685a7 0x191c1ac84bd0356)) (q (w 0x1bbc2d5821b0d96 0x131c327848f080a 0xb3a0e5c4c90c96 0x62c32381ab06b2) (w 0x189c2be86ef0b56 0x11f20e5c1cb05a6 0x72e0e5860f055a 0xd6426c87370785)))))) (q (q (q (q (q (w 0x193a16bc17f05a7 0x1ce416542d9898e 0x131c327848f020e 0x192c32381290b56) (w 0xb2e0e586410992 0xb2c229817f09b1 0xb6c1b0823a85b7 0x8ea165c1cb0596)) (q (w 0x138c08142db8e6e 0x1e1216ec40d0b12 0xf54263864f091e 0xb2c36385ab0176) (w 0x192c0e586410682 0x1fec2f041cb8992 0xdc3db42cb8396 0x10ac1ae837b07ee))) (q (q (w 0x190405381bb0b36 0xcf40e585e10fb6 0xa5419d42df8596 0x6ec2cd84470842) (w 0x191c14ac3d10fb6 0xb2c1a4834705be 0x72c2f0863f0afa 0xb2c24782d88597)) (q (w 0xb6639a86408597 0xb7e327848f0376 0x191c19d83a903c1 0x111c3e3884f082e) (w 0xffc20083990356 0xabc30782df0e4a 0xa4c0b781070afa 0x131c327848f0376)))) (q (q (q (w 0xb2c2d581cb0bc2 0x136421582d88357 0x123c0dd81070356 0x72c2f084c70c9e) (w 0x45a0d5c2cb0b56 0x6aa165c0490192 0x1784263864f1006 0x9cc0d441ab8396)) (q (w 0x6ac264864a8353 0x6a60b381a88357 0xb1a012c0610049 0x6541da406181e2) (w 0x9cc14f41cb811e 0xb3a16fc4a305b3 0x6ec39242e183fa 0xb96265807485c7))) (q (q (w 0x4b41fe41ab8356 0xbae02f800c85d3 0x852176c1ab0c99 0xf141af42f38332) (w 0x894105802e85f3 0xbf60df872485f7 0x52a17fc359008d 0xb1a00ec1cb003a)) (q (w 0x66419841ff83fe 0xcc40d682468603 0xb9c0204247853e 0x3ce0a680f28607) (w 0xa7a0a6c3590429 0xa740ff43058332 0xc1e101829a83ff 0x10e2185c19d0a25))))) (q (q (q (q (w 0x986195832d04c2 0xccc186c21705f5 0x6440b283f8861f 0x85213cc2790302) (w 0xcbc0b283118452 0xc660cf82148627 0x8e418dc1fd0731 0xce617d8214863f)) (q (w 0x2de098819b016d 0x71a1a3c3730849 0x10e2003c007043e 0x128427741c7835a) (w 0xc4a10fc875059a 0x192c14082cd833e 0x324004431382ce 0x12c10c81170146))) (q (q (w 0x1e9c2f782b704f6 0xa5c14e802f00be 0x41c0b7816705ce 0x11e210cc0ad0b72) (w 0x17bc15b84d900c2 0x21425c4061820e 0x1eac3d382f105de 0xa7c251806104da)) (q (w 0x16e40b3858f0432 0x1162030c313015a 0x1364163829b01e2 0x187415782d904e6) (w 0x2b42dc810700c2 0x18635381670626 0x1c7c23782f90791 0x1a4406c817f06b2)))) (q (q (q (w 0x16e42f7818b0b12 0x59419982b50566 0x99430e858f044a 0x1a14173813b0502) (w 0x1a44115821481e3 0xad40b285b90316 0x163c0788261065e 0x4ec14082650c3a)) (q (w 0x3c631a84cb0d0a 0x32406180f70011 0xabc083815d0096 0x80c11a8009805e) (w 0xb9c04f861d03b6 0x16e436486a90cb2 0x1e0414f40f7815a 0x187415784d90536))) (q (q (w 0x1aa432c80f7013e 0x2b42dc81070d92 0x18431a80f10c96 0x23c00e40618d4e) (w 0xc6a00ec195030a 0x22d403740f1830a 0xc34196406f8556 0x4ec0c682b50666)) (q (w 0x4ec154827881ef 0x17bc3b081d28433 0x80417d801e83a7 0x92c16281d304fe) (w 0x47c08b8111006e 0x63403086c9020e 0x7e353864b056a 0x99c10e81410445)))))))))) (q (q (q (w 0x125c2f78761039e 0x1a42088c6c90d52 0x19a411d83990fc6 0x1bbc2298737027e) (w 0x41c08f81110292 0x151c0c68061056a 0x1a9c32580c90186 0x116a00fc685003e)) (q (w 0x1adc19080c705e2 0x1842c7849704d2 0x187407c86c90d52 0x132c353401f803e) (w 0xb1a00fc01f018f 0x1a42088c19f058a 0x20ec0c583ff03ca 0x83405381110c6a))) (q (q (w 0x99c3d782230cd2 0xa042c785ef0ec2 0x16e434280ad0c96 0x1b243548061092e) (w 0x67c162832c8223 0x5fc0f241418502 0x50431a818b0d22 0x19a41ea879707fe)) (q (w 0x125c08882b308fa 0x2b432582810b1e 0x1aa4030868510a2 0x31c35385b90d92) (w 0x64a00fc61d003e 0x1aa438e863505be 0x192c030801f0d92 0x18f)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5704785945),(1,106115154387097),(2,16644497448),(3,465521676242143196477459046444),(4,616549454340594879044142858268),(5,75263565276285953167786086),(6,8117414157133414498332),(7,122059280818321),(9,26391030841349),(10,215427259165919867933854769177),(11,31133566480221296723828742),(12,125357748953225),(13,529896673720650313291829190789),(14,68916630931832553533022236),(15,125356540198940),(16,4706083593994918255770733684924561),(17,136902688047206),(18,59243416359780526860894236),(20,1490951),(21,1581239),(22,3800484189479467556889),(23,11678236816),(24,869297544769175596),(25,1026937276159164516),(26,8389435433),(31,9740205143287027277828),(32,190),(33,19042721724458782177755142),(34,32039338422143146032013318),(35,1949918),(39,55528357437478),(43,42334217904157),(45,76171514163677233965932569),(46,79724056453164),(47,79724055724060),(48,125351036813340),(49,77524428496925),(51,188180789725234124029280960516),(52,131403519107230),(55,65289004846189636343767188),(56,131404458631321),(57,97318054649901),(58,14228652116),(61,13903864545800483934150662),(62,7950954648166722665730086736740358),(63,255046176126312473151160762372),(65,76169410870039819441250328),(66,24482445096286304323436550),(67,7859182271293690118280),(68,1121502422637944876),(71,117108257234972),(74,1783494180170465346),(75,454914145738465353),(79,4611983291740882133020),(81,7969822190145161552008),(83,16711885001),(84,391848905400533023),(85,3247018786085058797576),(86,532505),(87,100616656592982),(88,4612068860133533523974),(91,139102650900633),(92,414377899861417989),(94,14027391117),(96,454911946580967429),(97,84122639949852),(98,166075408869988677008682551318701645365254),(99,125357211287580),(100,84122639835164),(101,136904768299161),(102,7416460412974905065608),(103,1139516821147558041),(104,136902688121001),(105,954848343355465860),(106,954845044417789981),(107,1121506821087109222),(110,9334921797191528087596),(114,563005484463398948),(117,14429708441),(118,477433792404406302),(119,14362312790),(120,120960574554265),(121,819738705199775775),(122,14430150806),(123,1121502420355350556),(125,6375792671),(126,14647169694374115295238),(127,59378527240209),(128,1116998269093584951),(129,217896791424576340613981716500),(130,761200156045508710),(131,16711884953),(132,7969822195092963901585),(134,59380406452269),(137,16643440680),(141,32040039497525179900477460),(142,2150123604822501335320604474130436),(143,136904768422041),(144,5719842547927483055861085767893011),(145,87421577486364),(146,11207630870),(147,10671579164),(148,454911396825079833),(149,10403078172),(150,12550627356),(152,2072797),(153,837756402512576541),(154,1135011022428807197),(155,3210116305032304599053),(156,16711630906),(157,106115556016156),(158,70126146975193350909665413),(159,121508719665180),(160,106115422945308),(161,8117288053044910587932),(162,8117414157133414563868),(163,999920078052245532),(165,8117414157133011845148),(166,1761470),(167,3911088087781398323204),(169,35737148137504),(170,1523770),(171,534854781291855228594036088977),(172,3099417835540070924292),(174,7969817694243189366932),(175,139101174472748),(176,103456806932586005913126558985701680087046),(177,481940690969255986),(178,106114751643692),(179,103916398542876),(181,16711885013),(182,262471399100811957885379035164),(183,10805780508),(184,32039338422151393174601734),(185,202684525636165649),(186,122060287508573),(187,20272877059324789673911444252838428706),(188,563003834994483255),(189,58830650449956),(190,106115557187628),(191,16711885015),(192,106113677910044),(193,14899667103),(194,14564368537),(195,10805829785),(196,12953329823),(197,26297272788853331637510150),(198,106113677860892),(199,616558218240932159983192350744),(200,106113677795356),(201,1135032457805439021),(202,14832803868),(203,7674714822310257369228),(204,12953575607),(205,12953329817),(206,12953329809),(207,12953575611),(208,88859811120687052333850632),(209,136900472963112),(211,8560118009301034098824),(212,56524071293054136730615836),(213,16711680064),(214,16040452198),(216,59380406231075),(219,24741763293189),(222,454886104903131141),(225,131398887931952),(226,963886878691082305),(227,131404592848998),(228,9187347847900856434841),(229,972894630654976028),(230,125905155432492),(232,16979787800),(236,1135023667216056444),(237,12819292319),(238,10847144912193109418018),(239,74961407666921881294012561),(240,423386749323370515),(243,10201563160),(244,74960411407617965010485350),(245,1071984266945355878),(246,414379000178745364),(247,4381530368342878068671140659863688),(252,954873082366459969),(253,9298185926230543761444),(254,223),(255,103366643802156),(257,12819292335),(258,69217792367483099657945190),(259,3732399173047869668895483153260617),(260,4612082381928404328473),(261,12953575599),(265,1810460),(266,1818814),(267,106114751537196),(268,1121502422368616476),(269,50583374045209),(270,3020234790),(271,1139536062600028188),(272,8560262138234817093768),(274,12953575583),(276,1826975),(278,14027399313),(279,139100906020908),(280,14832836817),(281,14967054545),(283,76170222526800505554509897),(284,14564270233),(285,16711868614),(289,14564384969),(291,477902285929746992829968465965),(295,106114751733804),(296,869298093988061337),(297,139100904849436),(301,7416419872882147139734),(302,35738087710761),(303,88859811120687601754103842),(304,869299194305118252),(309,12483272812),(312,59376648134668),(313,12819325111),(314,104466222637084),(315,614076597166954547013517246508),(316,7121289990349183615004),(317,97318121750572),(318,4612140928723895820313),(320,12953329692),(322,15973490875),(324,20272877074183092828864966540952387588),(329,4612172462718185668637),(330,17946626681893592416439552009499099140),(331,12819325087),(332,14564384921),(335,1949886),(336,120960239009947),(337,855784545454309478),(349,869295343665283174),(351,139101174472732),(356,454910296507916329),(357,65289410679057909309022236),(358,869298094726185004),(359,1818727),(360,778303),(361,1121515068900966569),(363,136903627571369),(365,136904835784873),(366,119790360585345966636989047466875271905284),(368,103),(369,563009333827960873),(370,16711680084),(372,122060556165148),(373,66497856775236931906011164),(374,1572928),(377,14899749047),(378,32439284260889),(379,14564384981),(381,12953575568),(382,563009333827960877),(383,1949911),(384,869295895434625184),(385,63),(386,15973490871),(387,101167352111270),(388,391847256401567769),(389,869298094524932241),(391,7121303503347157041196),(392,1556639),(396,14899749051),(397,14765719712),(399,120959769247897),(411,179227241021511),(412,14899749008),(413,3726688201035088969732),(415,563005484932898857),(417,1328622920084013102),(419,1071974373085462630),(421,11953868503918762827780),(428,1827031),(431,14362935495),(433,14362927207),(439,574469467639158542659656368164),(440,55531042054189),(444,7969898772232433442952),(449,120960776274080),(452,55531578957860),(455,122060556402833),(460,122060556402848),(461,122060556337312),(464,50583441154067),(477,118210990096486),(480,1121506270660337766),(494,999917878022512785),(497,1117020815994716263),(498,9187528005630316191846),(500,40135194648601),(502,136353670168597),(504,19042721724462630468452358),(507,127556637737062),(517,130857454321766),(518,163424709612943488351884935172),(519,1783450743219552262),(522,1785067471473338919096307540983814),(524,1765436344710070278),(525,216061149020226),(526,220459195531330),(527,213862125764674),(528,1769970184598601764),(532,128108474212454),(533,136904835670118),(534,32040260790891270690193414),(535,13903864545800483934175238),(536,1697249090063535636489),(537,32039338422143145293692932),(538,163421989087109479419942584324),(553,136904835407974),(555,131407277514854),(556,131407277252710),(557,267409557292726604991842942982),(558,563006585048506409),(559,128108473950310),(560,1049464070926041191),(563,75263565276293645319086116),(564,8781695070277611102244),(565,4612140930373968797725),(573,1121524407165583400),(574,136902688047273),(595,423386199433338905),(597,106114751733918),(599,328787514561429529),(619,8389435437),(626,563017030409297997),(636,110620697468896131712155694),(639,990910678767501457),(640,139103523274797),(641,11678261401),(645,3252489),(646,3318025),(654,8389435451),(670,3252549),(691,136350314676356),(706,4161200166),(708,4161200150),(717,59380540940329),(719,1026913082406707240),(724,1117010367546376217),(774,12483739699),(788,4362313745),(789,982954919705807997295122317321),(859,4362584109),(860,8389492795),(863,423386749323616326),(868,2072676),(869,563017030879059997),(870,68726725189661),(871,391859901389021204),(879,563000536661000212),(880,8389361723),(881,68725181472797),(883,292766415063482400),(886,103366643630143),(887,136902687924377),(898,136354743001125),(901,59380540940324),(904,101167352037535),(908,68726725320740),(910,8389091373),(913,67627213692964),(914,563009333827960868),(916,125351573872676),(918,4381530368342877992108847482986632),(919,3726638667490998689812),(920,14315015690164528848900),(924,486445391383535689),(930,391847256133091353),(931,12482699315),(934,454911396825079828),(935,55528558764040),(944,125355600224293),(949,414379550068875284),(952,671091875654574153),(955,1026913084218056728),(962,3984951631867844001812),(972,117659959255191),(973,32439284391977),(975,13422788680),(976,116558433329173),(977,35738289020969),(979,4362584105),(980,3984699404446899347473),(983,328789163828871193),(984,139102986403949),(992,486445391383207977),(994,562997787881611289),(995,68726255288356),(998,7969822186295729070103),(1001,7181475876),(1002,7010591510949601288228),(1004,1024107),(1005,454910296507883545),(1006,11275305000),(1011,454889953395154949),(1013,47834460266503),(1015,58830650449961),(1016,48384216432659),(1018,463926290647719977),(1021,59380406452265),(1022,463926290647744553),(1025,68726389776425),(1026,486444290798067753),(1028,68726389776420),(1037,6913040429),(1045,35738087776278),(1047,463926292661215268),(1049,7121204404911619604625),(1052,869299193969320086),(1053,68726725247035),(1054,563005484933013549),(1055,454903697760395289),(1056,47832917008409),(1058,75263602228335191608819848),(1059,138555109965933),(1061,905319193217540233),(1062,60453006050484584244912153),(1063,563005484463104005),(1066,486424496904159273),(1071,8389304397),(1076,68916667879370494086660121),(1077,8389435484),(1082,16980353052),(1088,76170739305850545184776217),(1108,454917444138770437),(1116,7248584771)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x17bc15482670fa9 0x31c0cc80610ec2 0x116a063c6a7003e 0x1adc19084a502b6) (w 0xf3c1ab81930d7e 0x1bbc13486690782 0x1aa4030858f092e 0x31c05780ad0d92)) (q (w 0x192c01986a7003e 0xc4425540618d0a 0x66415281118662 0x80c03741498502) (w 0x5bc047818502ba 0x192c03080ad0b72 0x7e00f80c70292 0x11841c1813f0199))) (q (q (w 0xbc22c80990122 0x1cc196829b049a 0x6341808199060a 0x1e9a030c10709b2) (w 0x1be2f7864b0606 0x22434286e30c69 0x7c36486a90996 0xa140e382cc80e7)) (q (w 0x132c34240c782fa 0x4fe1ac8318819b 0x1f1437186910c6a 0x334364801f0d52) (w 0x1be03780730b72 0x1bc24b86cd0199 0x1be00f86c90d52 0x118417f84570475)))) (q (q (q (w 0xce2039c2b5023e 0x1bc353414987ba 0x56e1ac82f280df 0x1aa42c780b10199) (w 0x1a42066c01f0d92 0x2fc33482d703da 0xacc342847d080a 0x1aa4066864b0996)) (q (w 0x1a9c037801f0d92 0x7b405740cd8c3a 0x1b2435484050066 0xce00f8685017e) (w 0x16e434883d50ed5 0x2fc019800302b6 0x11f43428669080a 0x1b2435482ad0996))) (q (q (w 0x1a9c066806f003e 0xce11482f2803f 0x139a037c3010956 0x1fc420080fd012a) (w 0xd0424783cf012e 0x25e1098398812b 0x1c6404a85eb06b2 0x123c2f185710bca)) (q (w 0x3360b7801f006a 0x48207ec48f0e31 0x10cc29180b301c6 0x2a442f87d9083a) (w 0xe7c07e81b30382 0xa5c01740b38506 0x85400780fd84ae 0x2cc2f5835905fe))))) (q (q (q (q (w 0x178c2b886b90bbe 0x7c0668035091e 0xd42ee40cd820e 0x1c62066c01f019a) (w 0x15c42f285eb012a 0x7c01a848f0bc6 0xabc26c846107ca 0x4e428e801e812b)) (q (w 0x136404a842b0352 0x132c03a80cd055e 0x7a04ac1ab020e 0x17ca04ac09509ae) (w 0x25600f8095006a 0xe6408783590f31 0x43e01a801e819b 0xd640a587710d2d))) (q (q (w 0x41c1c18399017a 0x120c10984ef0d62 0x4860b7879f100a 0x41c09cc2130635) (w 0x5bc09082530d62 0x128c1a34121803e 0xe641ca8359096a 0x5762cd82130706)) (q (w 0x5bc09082390271 0x132c26786b08243 0x25409080750273 0x1e7a090c0950fba) (w 0x5bc18d418d86e2 0x5720c9c2390426 0x64c0c6415d8926 0x124c226418d803e)))) (q (q (q (w 0x6140e5833d0372 0x7c090818d00ea 0x25604a87dd012a 0x16f2090c03503b1) (w 0xbb400f80ad006a 0x63405681d0831b 0x4820c6c09505da 0x4861d2800103a2)) (q (w 0x6342f080ad0b45 0x1c410a4095812a 0x1c61ac82ff0732 0xfc032808109f1) (w 0x1084032c5090abe 0x63609880708103 0x4c41cc41938532 0x19b405f872e8353))) (q (q (w 0xb9c03e41ab8d2a 0xbc11482150842 0x2a4215840b035a 0x6ec31180170506) (w 0x8b4263826d0052 0xec419e8335108a 0x1d3c01b839f017e 0x6ec13681f303aa)) (q (w 0xcdc14683be8383 0x2a429f807d01da 0x188c21080170506 0x9b4014839f0cba) (w 0x100c26381bb0fa6 0x7cc05f874d0382 0x162200bc1bb04da 0x45406c87990dda)))))) (q (q (q (q (q (w 0x1f611781ff0a06 0x55441587cd0dcd 0x1ac431082b900fa 0x9b43a78037002e) (w 0x2fc077874d0f3e 0x80c1bc802e80fb 0x112414d8711067a 0x10ec1b1803703aa)) (q (w 0x9b4215874f03e6 0x3b60dd82af09b2 0x3c0d681db005d 0x4560fe8047042a) (w 0x10ec1b183e306dd 0x9b43a78037022a 0x1d3403e879f01da 0x7c0dd80bf01de))) (q (q (w 0x103a01bc2ed012a 0x75c3fd87a90c56 0x1f624982830152 0x2fc3a680010c26) (w 0x98c3a7802703e6 0x1f431040ed8376 0x1d3400080ed002e 0x1d3c01381f3017e)) (q (w 0xfa00bc1bb04c6 0x7741a4852d0a1a 0x1ea40d887fb047a 0xa2c40d849310aa) (w 0x98c3a781f3002e 0x3bc3a68001006e 0x25400f81bb017e 0x8e40d5401785da)))) (q (q (q (w 0x7c00b83cd020e 0x1d400f8035012a 0xec41ff8070802f 0xa641a084490986) (w 0x19ba013c1bb017e 0x9e14c8027031a 0x85412b80eb005d 0x9c1ac800f05fe)) (q (w 0x5c0878095003e 0x4c427f401780ea 0x8e40d68503005e 0x1d400b8120804f) (w 0x4e200bc2ed003e 0x1b3200bc017021e 0x5c04a81a30b3e 0x5e00b85f305ca))) (q (q (w 0x85201ac1e3060d 0xde1ac82ff01fa 0x422038c1010c41 0x7fc006802f0f32) (w 0x2f4135816f02ce 0xffc1cc83830452 0xadc08386ef10d6 0x1f60b7848f00e2)) (q (w 0x6cc24284910865 0x20bc39c87f10182 0x1e7c2298341079e 0xadc08386ef09b2) (w 0x197434b86b1073e 0x1ac203ec07d0b32 0x1014435407180e2 0x1a5c3a6866e812b))))) (q (q (q (q (w 0x1bbc03e80bf012a 0x8a40c1407d80e2 0x123c3668008812b 0x141558035012a) (w 0x81c3cf400983e2 0x9ec017804b0012 0x1bbc1e08035012a 0x2bc15581f1000a)) (q (w 0xd603a807d0013 0x123c35c80b10165 0x169c2b685ad03ce 0x1f60e280750002) (w 0x11f40fc87390781 0x7c400282ad091e 0xd403e800103ce 0xb6c065403580ea))) (q (q (w 0xd41db80af00e2 0x1f600f801705da 0x55401b8213071d 0xd642d386b90162) (w 0x123c2dd817f0ada 0xde03a800103ce 0x5fc01b82ad05a5 0xd403a80010b76)) (q (w 0x1f4176801f002e 0x32c40d8452806b 0x1cb412d403780e2 0x5a028c0510472) (w 0x1e7a01bc01f006e 0xf040df882f1012 0x7c01b80050dde 0x1d401a801703e2)))) (q (q (q (w 0x1d400080350106 0x6b418a403585da 0x49c0238215059e 0x21d40fe83fd025a) (w 0x9c0c381a8806f 0xb8411c81fd008e 0x2fc34a874d0cda 0x7440048037098e)) (q (w 0x40e881930002 0xd41768075003e 0x83c03d4009802e 0xde10f81550dce) (w 0x85414f8229004d 0x6940718434804f 0xb9c1478291047a 0xdc02a8053004e))) (q (q (w 0x88c11383710cda 0x6fc40d82830152 0x7c249800103a2 0x1a542ca865b04d2) (w 0x7c400480050c42 0x5c1768075098e 0x40e88193006a 0x2601a82ed00ea)) (q (w 0x7c265800500e1 0x133c004801703e2 0x105c0f040098012 0xd641dc8694802f) (w 0x14fc1cc8337082e 0xe9c33684210472 0x1fec1ff83a90682 0x7c42387250b36))))))) (q (q (q (q (q (q (w 0x1a2438286b10cb6 0x2414080f70be6 0xe6400b85b4804f 0x58c14480a708ce) (w 0xd041a483a70b5e 0x13941ff83a9067a 0x137439287fb0b36 0x16cc24782cd02aa)) (q (w 0x1ddc2de85bb0ada 0x7c14180270b46 0x9e004813b0502 0x3dc31082a704f1) (w 0x8642d340358276 0x2401380350b76 0xf441e98662804f 0xde3f5818a806b))) (q (q (w 0xdc331883f0bd1 0x2104173832f04b2 0x10ca029c01f10d2 0x1f4c1d4810301b6) (w 0x1e6c17a884f0362 0x161c20081bb0ff6 0xdc41d85eb0caa 0xe6201bc48f0176)) (q (w 0xb9c19781650452 0x29c171884107fe 0xdc34485e90d02 0xb340aa831700a6) (w 0x123c00482810276 0xd043364037803e 0xf340bf80538f0a 0x2ec41d83ff0732)))) (q (q (q (w 0x5fc0ba82e280ab 0x7c02a86890bd2 0x154121814880ab 0x7c247803706b2) (w 0xa0409d82cd02aa 0x1e6c08140378012 0x1a5c07083d105ea 0x220405d866f0016)) (q (w 0x17d4358868b005a 0x7c1668155006e 0x2409d8281062e 0xde145802701f2) (w 0xd641408243012d 0x1c642685dc80ab 0x8642f987db0cd9 0x864344407180e2))) (q (q (w 0xa5430c40758c2e 0x166c1a4800b00f7 0x55441d84010ff6 0x15d430882cd091e) (w 0x4ec14082190bba 0x592038c07101f2 0x66419780338066 0xa04038862100fb)) (q (w 0x9c01b80750276 0x188a013c01f0012 0xdc01386b10432 0xdd406640278012) (w 0x740e58383028a 0x241408185011e 0xc3c13b401d832a 0x4ec265801d057a))))) (q (q (q (q (w 0x9c03e80090502 0x7600482810276 0xccc17d809103dd 0xad40838073065a) (w 0x20142d740278012 0xcea01bc5a30b66 0xe642bf8665002e 0xd241d383a902f2)) (q (w 0x1fec1ff84010682 0x11ea00bc49d05c6 0x5b200bc01706e2 0x1d3c1b483670fde) (w 0x198c17182670ff6 0x118400b86530bd2 0x1cc0a0811f02aa 0xa0401b82b5020e))) (q (q (w 0x5e00f849d0012 0x6fc004870b01ad 0x19201bc01f093a 0x1d3c1a484210fde) (w 0x16cc13387f50ff6 0xd9401b85a30b5a 0x7c0df849d002e 0x35c1b8866e802f)) (q (w 0x17d434581e70fea 0x74004801f002e 0x5cc3988270802f 0x9f41a485e5083e) (w 0xbf41c4817b021a 0x198a01bc1bf093a 0x1ca401b85e9095e 0xde00f849d037e)))) (q (q (q (w 0x5cc0eb83a905b9 0x6dc17e810d0362 0x2ec24e81bf009e 0x5ec07d811a809f) (w 0x129c168874480cb 0x13c0fd800b0bd6 0x3e41458009062e 0x12740df82830e52)) (q (w 0x70a027c01f003a 0x4340b9846902b2 0x166c13381b70856 0xdc1b2804f0bd2) (w 0x7c00e81bf093a 0x7540ae404f802e 0x99c33781f3014e 0x5c02785f51102))) (q (q (w 0x740df80090502 0x20143364017803e 0x2043a7404f803e 0x6fc133884f02f6) (w 0xd9432d849d0b36 0x129c05d806480e3 0x1a541cf807107a2 0x1a2424e804f00aa)) (q (w 0x6fc00b85f30d62 0x5e00e8009003e 0x14542858371007d 0x89c03c801100b2) (w 0x6fc3a7872309ca 0x182008c267093a 0x79c311803f854e 0xfc30b40618012)))))) (q (q (q (q (q (w 0x1772032c0090b66 0x4400485a3007e 0x7400f806100ca 0x213c03d4011802e) (w 0x136415485750016 0x39401b80a70856 0x6fc24e872908ba 0x10aa01bc0f9003e)) (q (w 0xfe05384d91036 0xdc311866f0552 0x74004801f0fb6 0x198a01bc011002e) (w 0xaa43a7803d007e 0x7c01b861704ce 0x4400b801d0012 0x136440d847a806f))) (q (q (w 0x9f415485e5014e 0xdc2fa85e90bba 0x74004801f0022 0xb243364011802e) (w 0xd8c0104037803e 0x9240f4802f07c6 0x20e414d80e901ce 0xdc02a82390596)) (q (w 0x17cc14082a70602 0x8600481990d12 0x39436783490529 0x1f6c33680550d2a) (w 0x127401085bb07da 0x165435886890c42 0x6fc00885f30cb6 0x5c00e8009003e)))) (q (q (q (w 0x6540b5831a8023 0x5e00480110502 0x860ca80f10b75 0x6dc1c48067044d) (w 0xbd4275826702e6 0x5040aa84dd0f36 0xa2c01080f9057a 0x17cc0df80090502)) (q (w 0x8600f849d0b2a 0xe0c04383750031 0x61404782a70396 0x1fea00cc1950502) (w 0x16428a853d0696 0xf401c82270716 0x99c17e874f0076 0x642dd849d037e))) (q (q (w 0x17cc35880210c42 0x74004801f002e 0x282008c011074a 0x10b4340811d01c6) (w 0x198c0398045068a 0x63c06b84c302aa 0x6c41c48293018e 0x1c943fd88b90fa6)) (q (w 0x242478809088e 0x7c01481bb0506 0xec3a740178516 0x1e6c17a841902e2) (w 0xe2406381550836 0x202439288b90fa6 0xa2c01481bb091e 0x5e004801f002e))))) (q (q (q (q (w 0x22400cc83b02a9 0x4fc0aa401d880a 0x168c10d883b0bd6 0x17a42cf8405003a) (w 0xc0200bc009002e 0x66c00ec2a70066 0xa4a010c5b30c2e 0x84014c1bb091e)) (q (w 0xf4055842c8043 0x8c2c18663006a 0x185c0ad82a90d02 0x200c3e387d30362) (w 0x840dd848f0052 0x9840be80188043 0x167c20281990552 0x5c01085e90bba))) (q (q (w 0x1a5a00bc009003e 0x7c33780730e9a 0x22a403f40198012 0x641b280d70876) (w 0x2fc2cc80090b7a 0x8600f85f50022 0x1a5c1cf83d10829 0x31c33781550016)) (q (w 0x8407c802d0fb6 0x17d4004801f0516 0x8600880bf0b32 0x5942de82550391) (w 0x25402d829b060a 0x1d3433780a709b2 0x6640ad82a90d2e 0x1a2c05f80210c46)))) (q (q (q (w 0x44004801f002e 0x91c04c8330802f 0x4d41ff819f0706 0x41c06b8027067e) (w 0x166c0c7819b056a 0x7c24e81bf0012 0xa4c2f440218516 0x12740df80210047)) (q (w 0xa400f4021803e 0x1f1c0bd814e804f 0x9c1f481b700ae 0x84011801f037e) (w 0x8600f849d037e 0x24149802b0c2d 0x8400f849d037e 0x35a010c011002e))) (q (q (w 0x2400f80190ffa 0xac31140198bea 0x99c05f80090032 0x4dc34b40198bea) (w 0x1f04154800b0c46 0x19bc05384d9044e 0x640f3805b1102 0x17d4345849304ce)) (q (w 0x7c00b81bf0042 0x17ca005c0110012 0x2c3588689004e 0x6dc0a7400b8022) (w 0x132c005401787d2 0xfdc07181248033 0x19b423f835f085a 0x8634a8595003e)))))))) (q (q (q (q (q (q (q (w 0xd9419b83d70771 0x14fc2aa86950042 0xe6420d841706b2 0x6c426183ff080e) (w 0x1f1c22387d305c6 0x242dd819b0cb6 0x8e2f9801f0b36 0xe9442385f30e0a)) (q (w 0x1ac400585bb030a 0x1882013c0110032 0x16ec0cd8027003a 0x3ca00ec0190012) (w 0x10b407a8171013a 0x196c33680210f5e 0x6ec14580f90b2a 0x552010c01f0be6))) (q (q (w 0x9640b8803105ea 0x841b2814f0fce 0x1f4c17181b1080e 0x196c1d280090f8e) (w 0xa2c15e81bb0b2a 0x17cc00f859b01f2 0x1ac40058011108e 0x5a2010c019003a)) (q (w 0x3d434a40278452 0x7d2014c0d901c2 0xb601e87af04be 0x53c0de825f0fcd) (w 0x1f4c20d852b005a 0x1c9420387fb0362 0x17cc00f865b0e0a 0x211c2f9801f0b36)))) (q (q (q (w 0xe94008801d0042 0x7600c86b10016 0x12742f981b90045 0x16ec0c283a5003e) (w 0x8401586208043 0x1ac400580110012 0x5a010c01d0032 0x43417187ef080e)) (q (w 0x1d1200bc5f3093a 0x8e173819f0e8e 0x8400f83a5002d 0x4400586b1003a) (w 0xfec0a3400b8032 0x17c0a582eb0216 0x5e0cd831e8023 0xb0402b82110189))) (q (q (w 0x6624981b90e46 0x3442d983cf0b5d 0xf340ab85bb0996 0x11ac336401d833a) (w 0x55c0c281070d12 0xac40ab402180a2 0x16d4159801c805b 0x6741e6802d0b76)) (q (w 0x1a041ea8664803b 0xc634a84cb01a2 0x19941a082090275 0xacc06886810616) (w 0x185a019c6950996 0x4ec30686cb0e8a 0x132c159848f0616 0x55426e82fb05ce))))) (q (q (q (q (w 0xdc43094035833e 0x8c30b40378612 0xb9c26580d1006e 0x16ba011c19f02aa) (w 0x114c06585b306e2 0xde068813b1036 0x16d42d9874d0b5d 0x7401b80210f42)) (q (w 0x89416b80d10996 0xacc17d830b033a 0x1a0413e8664806f 0x344265813b0046) (w 0xacc17d830b05ae 0xc40194023806e 0xbec15982d7006a 0xc2c0118135006e))) (q (q (w 0x8e0cf82b305f6 0xc60ce81070059 0x8e17980230429 0xe3c42383ff09d5) (w 0x67c0aa84dd0532 0x2c0fe802305f6 0x4ea019c01f0012 0x7c336800906e2)) (q (w 0xb40c286890042 0x9440078033003a 0x8c00285bb0562 0x12ac0f8801f03fa) (w 0xbec0ce800b044a 0x8f40b0401d8012 0x37c14782c109ca 0xf541a085890fe2)))) (q (q (q (w 0x13742ca865b0d12 0x6541c74021850e 0x154336802105ee 0x12240bb402180ee) (w 0x139441e81a5047a 0x101414782c10d96 0x842c480290d12 0x44c14384dd0cb6)) (q (w 0x860aa802303e2 0x7401088410d29 0x44c173819f05f6 0x7c00481fd0046) (w 0x76020800b03e2 0xcb4195818900d1 0xbec01882368043 0x19bc265868b0332))) (q (q (w 0x1ac415982d701a2 0xcc40cd82368047 0x34433782b3049e 0x19bc265868b06e2) (w 0x1ac415982d701a2 0x24005801f0046 0x6c031400b803a 0x1ec200ec1970037)) (q (w 0x7f4007804f0262 0xbec26385f30d12 0x240058323099e 0x3c26382bc801f) (w 0x2401580410016 0xe3c0ef839a801f 0xbec19481fd0262 0x10426782b10566)))))) (q (q (q (q (q (w 0xbac069814a8047 0x2d402986888053 0x90c04680070052 0xe3c1cd8483079a) (w 0x82c194813109de 0x5340cf822505f6 0x57c267802306b2 0xac40e882b3003e)) (q (w 0x14040058009001e 0x4a400a40078016 0xacc34a86210d12 0x55415881d1054a) (w 0x7c00781f1057e 0x1c191814d05aa 0x2c26780090016 0x3e263800a800f))) (q (q (w 0x3643a82a10019 0x196c2ca860d0031 0x5600f81550be6 0x3c03b819905ce) (w 0x264045800d042e 0xbec0ce80070666 0x36004800b033e 0x3400cc021053d)) (q (w 0x52006c0070012 0xb5415f815f001e 0x664173800b001a 0x10400482fb00ee) (w 0xc2c17d8018801b 0xb4118801c801f 0x26a00ac0030336 0xb402582330036)))) (q (q (q (w 0x20ca00cc0030336 0xff40998799014a 0x66c06e80150032 0x74400180cf057e) (w 0x3c19282fb044a 0x240058007001a 0x2c00481d1016e 0x744003819b0222)) (q (w 0xe004800d0016 0x4c433682430731 0x16a4344835906e2 0x3c173815f098e) (w 0x1bc001801f0222 0x240058007001a 0x102001c00b099e 0x340078003064e))) (q (q (w 0x26a001c009000e 0x9d2003c02f1096 0x30c2b3400984e6 0x64417d400b8192) (w 0xcb2006c32b0666 0x85c0b282fb0302 0xaea006c13b001a 0x9bc07f400f809a)) (q (w 0x662688002802b 0xa00dc4c90005 0xd3c001401d899a 0x861028002803f) (w 0xa011c4290005 0x4f4001402988be 0xe0e68002805b 0x1932018c12b0285))))) (q (q (q (q (w 0xce01585bb015a 0xa401681050041 0x5e10980168043 0x10341fe83ff0171) (w 0x19b411e81a50232 0xeec2c282c10586 0xc242c4869501b2 0xbec0aa807709ba)) (q (w 0x7f410a82e7033e 0xa0c00c86890cb6 0x5c016c5bb0c42 0x840058030802f) (w 0x26401482b1034e 0xe6c10a82fb0126 0x2e0cd81fd0426 0x66c006813b0021))) (q (q (w 0x125c13384b4801b 0x2f400585f3001a 0x128c0d682fb072a 0x84c02382150736) (w 0x5c016819b03fa 0x67c37081548017 0x1a2420281fd042a 0x2e358800b0032)) (q (w 0x196c04f82e902a9 0x7f410986b10c42 0x1654058800b0c9a 0x2c32686b10c42) (w 0x2e00e80190d12 0x6b40f5400d8056 0x32400180248023 0x22001c01f0092)))) (q (q (q (w 0xcc005400982ce 0x35402f8006802f 0x1b40358217045a 0xaec0cd81170146) (w 0x8e400c82a7001e 0x3a4013400f8016 0x8b402e8006803f 0x3c036806b042e)) (q (w 0x1e00582bb0336 0x7c15181230acd 0x10bc03b802f01d2 0x1654004815504ba) (w 0x140c07c800b000a 0xc8401180110006 0xe005800504da 0x8e44258221005d))) (q (q (w 0x7e097801e801f 0x55436f833d001e 0xc05f84050dc2 0x1e9c19082e702a2) (w 0x1934008850304da 0x2c0028689000e 0x5c01186b10032 0xfc411f82228007)) (q (w 0x98c0da802f00ee 0x54c1398151003e 0x1c7424b8155063a 0x193400882630a06) (w 0x8c00b8003001a 0x2c00285950516 0x121c1a140038d62 0x21422d81a10972))))))) (q (q (q (w 0x240aa825d0862 0x1a2400085950516 0x1413683210032 0xe8421940018016) (w 0x121c24a836b035e 0x12e400981f703e6 0xfc412282410966 0x420286290dc2)) (q (w 0x9b419087a702a2 0x1654145800d0c9a 0x1400c86890cb6 0xc33686b10016) (w 0x540a880428003 0x1c740a987a3043a 0x4006864d092e 0xa2c35880030cda))) (q (w 0x7400580050b2a 0x2e10036 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h48 h52 h56 h58 h59 h63 h64 h109 h120 h122 h123 h125 h128 h154
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u154 := posOk (f:=f) (i:=154) ((endpointIff z 25 (by decide)).mpr h154)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u60 := (R (R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1015,Z2346,Z4009⟩,⟨(R u7 Z341 7),(R Z1231 u120 120),(R u37 Z2710 37),Z4132⟩,⟨Z559,Z1585,Z3324,Z559⟩,⟨Z787,(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3916,Z787⟩⟩,⟨⟨(R u65 Z70 65),Z1076,Z2414,(R Z4047 u60 60)⟩,⟨(R Z410 u137 137),(R Z1392 u123 123),(R (R (R Z2802 u102 102) u117 117) u120 120),(R Z4151 u48 48)⟩,⟨(R (R Z623 u5 5) u45 45),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3443,(R (R Z623 u5 5) u45 45)⟩,⟨(R u1 Z814 1),(R u57 Z2074 57),Z3939,(R u1 Z814 1)⟩⟩,⟨⟨Z164,(R u7 Z1146 7),Z2541,Z4067⟩,⟨(R u26 Z460 26),(R (R Z1469 u30 30) u157 157),(R u57 Z2925 57),(R u26 Z460 26)⟩,⟨Z699,Z1726,Z3645,Z699⟩,⟨(R u26 Z884 26),Z2205,Z3960,(R u26 Z884 26)⟩⟩,⟨⟨Z290,(R u56 Z1191 56),(R (R Z2644 u113 113) u123 123),Z4103⟩,⟨Z503,Z1542,Z3158,Z503⟩,⟨(R u71 Z742 71),(R (R Z1814 u97 97) u103 103),Z3823,(R u71 Z742 71)⟩,⟨Z947,Z2257,Z3984,Z947⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1021,(R (R Z2351 u45 45) u48 48),Z4015⟩,⟨(R u71 Z362 71),(R u57 Z1253 57),Z2758,(R Z4137 u60 60)⟩,⟨Z577,Z1590,Z3352,Z577⟩,⟨Z794,(R u37 Z1913 37),Z3924,Z794⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1103,(R u109 Z2424 109),Z4051⟩,⟨Z440,Z1427,Z2850,Z4156⟩,⟨Z631,Z1638,Z3472,Z631⟩,⟨(R u65 Z849 65),Z2128,Z3944,(R u65 Z849 65)⟩⟩,⟨⟨Z182,(R u71 Z1161 71),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z4072 u48 48)⟩,⟨Z477,(R (R Z1496 u89 89) u125 125),(R u122 (R u121 Z2974 121) 122),Z477⟩,⟨Z703,Z1732,Z3665,Z703⟩,⟨Z903,(R Z2221 u123 123),Z3968,Z903⟩⟩,⟨⟨(R u71 Z319 71),(R u56 Z1197 56),Z2677,Z4108⟩,⟨Z525,Z1554,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z525⟩,⟨Z754,Z1833,Z3866,Z754⟩,⟨Z958,Z2262,Z3990,Z958⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1032,(R u109 Z2359 109),Z4036⟩,⟨(R u71 Z366 71),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u56 Z2765 56),Z4141⟩,⟨Z595,Z1597,Z3372,Z595⟩,⟨Z798,(R u37 (R u7 Z1973 7) 37),Z3928,Z798⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1126,(R Z2482 u128 128),Z4057⟩,⟨(R u26 Z446 26),Z1437,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R Z4165 u60 60)⟩,⟨(R u109 Z644 109),(R Z1657 u128 128),Z3519,(R u109 Z644 109)⟩,⟨Z868,(R (R Z2142 u58 58) u170 170),Z3949,Z868⟩⟩,⟨⟨Z187,(R u71 Z1171 71),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z4078 u63 63)⟩,⟨(R Z489 u90 90),Z1528,(R u122 (R u121 Z2980 121) 122),(R Z489 u90 90)⟩,⟨(R u7 Z713 7),(R (R Z1761 u97 97) u102 102),Z3689,(R u7 Z713 7)⟩,⟨(R Z915 u90 90),Z2227,Z3974,(R Z915 u90 90)⟩⟩,⟨⟨(R u71 Z328 71),(R u56 Z1202 56),Z2687,(R Z4113 u63 63)⟩,⟨Z538,Z1559,Z3257,Z538⟩,⟨Z764,(R (R Z1843 u52 52) u164 164),Z3899,Z764⟩,⟨Z970,Z2268,Z3994,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1054,(R (R (R Z2406 u45 45) u48 48) u63 63),Z4042⟩,⟨(R u71 Z370 71),(R Z1388 u89 89),(R u56 Z2769 56),(R Z4146 u63 63)⟩,⟨Z599,Z1614,Z3384,Z599⟩,⟨Z802,(R Z2033 u48 48),Z3935,Z802⟩⟩,⟨⟨Z155,(R u7 Z1137 7),(R Z2487 u128 128),(R Z4062 u60 60)⟩,⟨Z455,(R Z1442 u90 90),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z455⟩,⟨(R (R Z675 u30 30) u142 142),(R u37 (R u1 Z1677 1) 37),Z3613,(R (R Z675 u30 30) u142 142)⟩,⟨Z877,(R (R Z2191 u59 59) u171 171),Z3954,Z877⟩⟩,⟨⟨(R Z269 u5 5),Z1182,Z2627,Z4091⟩,⟨Z493,Z1535,(R (R Z3103 u123 123) u128 128),Z493⟩,⟨(R u7 Z723 7),Z1787,Z3752,(R u7 Z723 7)⟩,⟨Z924,Z2250,(R Z3979 u63 63),Z924⟩⟩,⟨⟨(R u7 Z335 7),Z1219,(R Z2694 u120 120),Z4120⟩,⟨Z546,Z1581,Z3318,Z546⟩,⟨Z775,Z1866,Z3907,Z775⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u109 (R u101 Z2311 101) 109),Z4000,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1017,Z2347,(R Z4010 u48 48)⟩,⟨(R u7 Z342 7),(R u57 (R u26 Z1239 26) 57),Z2753,(R Z4133 u48 48)⟩,⟨(R (R Z569 u28 28) u140 140),Z1586,Z3327,(R (R Z569 u28 28) u140 140)⟩,⟨Z788,(R u37 Z1906 37),Z3921,Z788⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1098 u30 30) u150 150),Z2415,Z4048⟩,⟨(R u65 Z415 65),(R (R Z1393 u89 89) u123 123),Z2806,(R (R Z4152 u48 48) u63 63)⟩,⟨Z626,Z1633,Z3446,Z626⟩,⟨(R u1 Z817 1),(R u57 Z2080 57),Z3940,(R u1 Z817 1)⟩⟩,⟨⟨Z178,(R u7 Z1148 7),Z2560,Z4068⟩,⟨Z467,(R (R Z1470 u30 30) u157 157),(R u57 Z2926 57),Z467⟩,⟨Z700,Z1727,Z3651,Z700⟩,⟨Z891,(R (R Z2217 u105 105) u123 123),Z3963,Z891⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z1193,(R (R Z2646 u113 113) u123 123),Z4105⟩,⟨Z509,Z1546,Z3166,Z509⟩,⟨(R u71 Z748 71),(R (R Z1817 u97 97) u103 103),Z3824,(R u71 Z748 71)⟩,⟨Z948,Z2258,Z3985,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1022,(R (R Z2353 u45 45) u48 48),(R Z4016 u63 63)⟩,⟨(R u71 Z363 71),Z1341,Z2760,Z4138⟩,⟨Z588,Z1592,Z3353,Z588⟩,⟨Z795,(R u37 Z1914 37),(R Z3925 u48 48),Z795⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1106,Z2427,Z4053⟩,⟨Z441,Z1428,(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z4157 u63 63)⟩,⟨(R u109 Z632 109),(R Z1654 u128 128),Z3500,(R u109 Z632 109)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z2138 u58 58) u170 170),Z3945,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z184,(R u71 Z1163 71),(R (R Z2566 u58 58) u178 178),Z4073⟩,⟨Z479,(R Z1497 u125 125),(R u122 (R u121 Z2975 121) 122),Z479⟩,⟨Z704,Z1734,Z3666,Z704⟩,⟨Z906,(R (R Z2222 u105 105) u123 123),Z3971,Z906⟩⟩,⟨⟨(R u71 Z320 71),Z1199,Z2681,Z4109⟩,⟨Z526,Z1555,(R (R (R Z3183 u30 30) u58 58) u190 190),Z526⟩,⟨Z758,Z1836,Z3868,Z758⟩,⟨Z961,Z2264,Z3991,Z961⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1046 u5 5),(R u109 Z2365 109),Z4038⟩,⟨(R u71 Z367 71),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u56 Z2766 56),Z4142⟩,⟨Z596,Z1598,Z3373,Z596⟩,⟨Z799,(R u37 (R u7 Z1974 7) 37),Z3930,Z799⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1128,(R Z2484 u128 128),(R Z4058 u48 48)⟩,⟨(R u26 Z450 26),Z1438,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R (R Z4166 u60 60) u63 63)⟩,⟨(R Z646 u69 69),(R Z1658 u128 128),Z3524,(R Z646 u69 69)⟩,⟨(R u26 Z873 26),(R (R Z2143 u58 58) u170 170),Z3951,(R u26 Z873 26)⟩⟩,⟨⟨Z261,(R u71 Z1172 71),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4085⟩,⟨(R Z490 u90 90),Z1529,(R u122 Z3092 122),(R Z490 u90 90)⟩,⟨(R u7 Z716 7),(R (R Z1763 u97 97) u102 102),Z3691,(R u7 Z716 7)⟩,⟨(R Z916 u90 90),Z2232,Z3975,(R Z916 u90 90)⟩⟩,⟨⟨(R u71 Z330 71),Z1209,Z2688,Z4114⟩,⟨Z540,Z1564,(R (R (R Z3258 u123 123) u125 125) u128 128),Z540⟩,⟨Z769,Z1850,Z3901,Z769⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2269,(R Z3996 u60 60),(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z1072 u69 69) u117 117),(R u109 Z2409 109),(R Z4043 u48 48)⟩,⟨Z386,(R (R Z1389 u89 89) u123 123),Z2770,(R Z4147 u48 48)⟩,⟨Z602,(R (R (R Z1627 u28 28) u30 30) u160 160),Z3385,Z602⟩,⟨Z803,Z2055,Z3936,Z803⟩⟩,⟨⟨Z158,(R u7 Z1139 7),(R u57 Z2490 57),Z4063⟩,⟨(R u26 Z456 26),(R Z1443 u90 90),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R u26 Z456 26)⟩,⟨(R (R Z678 u30 30) u142 142),(R u37 (R u1 Z1678 1) 37),Z3632,(R (R Z678 u30 30) u142 142)⟩,⟨(R u26 Z879 26),(R (R Z2193 u59 59) u171 171),(R Z3957 u60 60),(R u26 Z879 26)⟩⟩,⟨⟨(R Z270 u5 5),Z1184,Z2630,(R Z4097 u60 60)⟩,⟨Z496,Z1536,(R u57 Z3110 57),Z496⟩,⟨(R u7 Z725 7),Z1788,Z3754,(R u7 Z725 7)⟩,⟨Z926,Z2254,Z3980,Z926⟩⟩,⟨⟨(R u7 Z336 7),Z1220,(R Z2695 u120 120),(R Z4126 u60 60)⟩,⟨Z547,Z1582,Z3319,Z547⟩,⟨(R Z780 u48 48),Z1868,Z3908,(R Z780 u48 48)⟩,⟨Z999,(R u109 (R u101 Z2317 101) 109),Z4002,Z999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1018,Z2348,Z4011⟩,⟨(R u7 Z343 7),(R u57 (R u26 Z1242 26) 57),(R u56 Z2754 56),Z4134⟩,⟨(R (R Z570 u28 28) u140 140),Z1588,Z3328,(R (R Z570 u28 28) u140 140)⟩,⟨Z790,(R u37 Z1907 37),Z3922,Z790⟩⟩,⟨⟨Z87,(R (R Z1100 u30 30) u150 150),Z2418,(R Z4049 u63 63)⟩,⟨(R u65 Z418 65),Z1425,(R u56 Z2813 56),Z4153⟩,⟨Z628,Z1634,Z3449,Z628⟩,⟨(R u1 Z823 1),Z2117,Z3941,(R u1 Z823 1)⟩⟩,⟨⟨Z179,(R u7 Z1149 7),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4070⟩,⟨Z470,(R (R Z1472 u30 30) u157 157),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z470⟩,⟨Z701,Z1728,Z3661,Z701⟩,⟨Z894,(R (R Z2219 u105 105) u123 123),Z3964,Z894⟩⟩,⟨⟨(R u7 Z305 7),Z1194,Z2675,Z4106⟩,⟨Z512,(R Z1551 u90 90),(R (R (R Z3179 u58 58) u64 64) u190 190),Z512⟩,⟨(R u71 Z749 71),Z1818,Z3825,(R u71 Z749 71)⟩,⟨Z950,Z2259,Z3987,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1023,(R u109 Z2356 109),Z4034⟩,⟨(R u71 Z364 71),Z1358,Z2762,(R Z4139 u63 63)⟩,⟨Z593,Z1594,Z3357,Z593⟩,⟨Z796,(R u37 (R u7 Z1962 7) 37),(R Z3926 u48 48),Z796⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1109,Z2466,Z4054⟩,⟨(R u26 Z443 26),Z1429,(R (R (R Z2856 u103 103) u117 117) u120 120),Z4160⟩,⟨(R u109 Z635 109),(R Z1655 u128 128),Z3505,(R u109 Z635 109)⟩,⟨Z864,(R (R Z2140 u58 58) u170 170),Z3946,Z864⟩⟩,⟨⟨Z185,(R u71 Z1165 71),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4076 u60 60)⟩,⟨Z481,(R (R Z1498 u89 89) u125 125),(R u122 (R u121 Z2977 121) 122),Z481⟩,⟨Z705,Z1735,Z3668,Z705⟩,⟨Z909,Z2223,Z3972,Z909⟩⟩,⟨⟨(R u71 Z321 71),(R u56 Z1200 56),Z2682,(R Z4111 u60 60)⟩,⟨Z529,Z1556,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z529⟩,⟨Z759,(R (R Z1839 u52 52) u164 164),Z3895,Z759⟩,⟨Z964,Z2266,(R Z3992 u48 48),Z964⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1049 u5 5),Z2368,Z4039⟩,⟨(R u71 Z368 71),Z1373,(R u56 Z2767 56),(R Z4144 u60 60)⟩,⟨Z597,Z1600,Z3375,Z597⟩,⟨Z800,Z2011,(R Z3933 u60 60),Z800⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1129,(R Z2485 u128 128),Z4059⟩,⟨(R u26 Z452 26),Z1439,(R (R u56 (R Z2882 u52 52) 56) u184 184),(R Z4167 u63 63)⟩,⟨Z652,(R u37 (R u1 Z1666 1) 37),Z3610,Z652⟩,⟨(R u26 Z875 26),(R Z2165 u105 105),Z3952,(R u26 Z875 26)⟩⟩,⟨⟨Z264,(R u71 Z1174 71),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4087⟩,⟨(R Z491 u90 90),Z1530,(R u122 Z3093 122),(R Z491 u90 90)⟩,⟨(R u7 Z719 7),Z1765,Z3726,(R u7 Z719 7)⟩,⟨Z917,Z2238,(R Z3977 u60 60),Z917⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z1210,Z2689,Z4116⟩,⟨Z541,Z1565,(R (R (R Z3259 u123 123) u125 125) u128 128),Z541⟩,⟨Z770,Z1857,Z3905,Z770⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2273,Z3997,(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1073 u69 69) u117 117),(R u109 Z2411 109),Z4044⟩,⟨Z387,(R (R Z1390 u89 89) u123 123),Z2771,(R Z4148 u48 48)⟩,⟨Z605,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3386,Z605⟩,⟨Z804,(R (R (R Z2060 u102 102) u103 103) u120 120),(R Z3937 u63 63),Z804⟩⟩,⟨⟨Z161,(R u7 Z1141 7),(R u57 Z2493 57),(R Z4064 u63 63)⟩,⟨(R u26 Z457 26),(R Z1444 u90 90),(R u57 Z2923 57),(R u26 Z457 26)⟩,⟨Z680,Z1712,Z3635,Z680⟩,⟨Z880,(R (R Z2194 u59 59) u171 171),Z3958,Z880⟩⟩,⟨⟨Z285,Z1187,(R (R Z2641 u113 113) u123 123),Z4099⟩,⟨Z497,Z1540,(R u57 Z3112 57),Z497⟩,⟨(R u71 Z739 71),Z1799,Z3756,(R u71 Z739 71)⟩,⟨Z943,Z2255,Z3982,Z943⟩⟩,⟨⟨(R u7 Z339 7),Z1222,(R Z2696 u120 120),Z4128⟩,⟨Z551,Z1583,Z3321,Z551⟩,⟨(R Z782 u48 48),Z1869,Z3909,(R Z782 u48 48)⟩,⟨Z1000,(R (R u109 (R Z2325 u105 105) 109) u125 125),Z4005,Z1000⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1020,Z2349,(R Z4014 u60 60)⟩,⟨(R u71 Z361 71),(R u57 Z1248 57),(R u56 Z2755 56),Z4135⟩,⟨(R (R Z572 u28 28) u140 140),Z1589,Z3351,(R (R Z572 u28 28) u140 140)⟩,⟨Z791,(R u37 Z1910 37),Z3923,Z791⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1102 u30 30) u150 150),(R u109 Z2420 109),Z4050⟩,⟨(R u65 Z424 65),Z1426,(R Z2832 u63 63),(R Z4155 u60 60)⟩,⟨(R u109 Z629 109),Z1635,Z3469,(R u109 Z629 109)⟩,⟨(R u65 Z840 65),Z2122,Z3943,(R u65 Z840 65)⟩⟩,⟨⟨Z181,(R u71 Z1158 71),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4071⟩,⟨Z473,(R (R Z1495 u89 89) u125 125),(R u122 (R u121 Z2973 121) 122),Z473⟩,⟨Z702,Z1729,Z3663,Z702⟩,⟨Z902,(R (R Z2220 u105 105) u123 123),Z3965,Z902⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u56 Z1195 56),Z2676,(R Z4107 u48 48)⟩,⟨Z522,Z1553,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z522⟩,⟨(R u71 Z751 71),Z1822,Z3854,(R u71 Z751 71)⟩,⟨Z952,Z2261,Z3988,Z952⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z1025,(R u109 Z2358 109),Z4035⟩,⟨(R u71 Z365 71),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u56 Z2764 56),(R Z4140 u48 48)⟩,⟨Z594,Z1595,Z3359,Z594⟩,⟨Z797,(R u37 (R u7 Z1971 7) 37),Z3927,Z797⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1123,Z2472,Z4056⟩,⟨Z444,Z1430,(R u56 Z2863 56),(R Z4161 u63 63)⟩,⟨(R u109 Z641 109),(R Z1656 u128 128),Z3506,(R u109 Z641 109)⟩,⟨(R u26 Z866 26),(R (R Z2141 u58 58) u170 170),Z3948,(R u26 Z866 26)⟩⟩,⟨⟨Z186,(R u71 Z1167 71),Z2594,Z4077⟩,⟨Z484,(R (R Z1499 u89 89) u125 125),(R u122 (R u121 Z2978 121) 122),Z484⟩,⟨(R u7 Z710 7),Z1754,Z3670,(R u7 Z710 7)⟩,⟨(R Z912 u90 90),Z2225,(R Z3973 u48 48),(R Z912 u90 90)⟩⟩,⟨⟨(R u71 Z327 71),(R u56 Z1201 56),Z2683,Z4112⟩,⟨Z535,Z1558,(R (R Z3208 u125 125) u128 128),Z535⟩,⟨Z761,(R (R Z1842 u52 52) u164 164),Z3896,Z761⟩,⟨Z966,Z2267,Z3993,Z966⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1051,Z2382,Z4041⟩,⟨(R u71 Z369 71),Z1384,(R u56 Z2768 56),Z4145⟩,⟨Z598,Z1606,Z3382,Z598⟩,⟨Z801,(R u56 Z2030 56),(R Z3934 u60 60),Z801⟩⟩,⟨⟨Z141,(R u7 Z1135 7),(R Z2486 u128 128),Z4060⟩,⟨Z453,Z1440,(R (R (R u56 Z2883 56) u64 64) u184 184),Z453⟩,⟨Z667,(R u37 (R u1 Z1672 1) 37),Z3612,Z667⟩,⟨Z876,Z2170,(R Z3953 u48 48),Z876⟩⟩,⟨⟨Z267,(R u71 Z1175 71),Z2626,(R Z4089 u48 48)⟩,⟨(R Z492 u90 90),Z1534,(R u122 Z3094 122),(R Z492 u90 90)⟩,⟨(R u7 Z722 7),Z1773,Z3746,(R u7 Z722 7)⟩,⟨Z922,(R (R Z2249 u48 48) u60 60),Z3978,Z922⟩⟩,⟨⟨Z334,Z1213,Z2693,(R Z4118 u48 48)⟩,⟨Z545,(R Z1579 u63 63),(R (R (R Z3260 u123 123) u125 125) u128 128),Z545⟩,⟨Z772,Z1865,Z3906,Z772⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u109 (R u101 Z2304 101) 109),(R Z3998 u63 63),(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1075 u69 69) u117 117),(R u109 Z2412 109),Z4045⟩,⟨(R u1 Z398 1),(R (R Z1391 u89 89) u123 123),(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R Z4150 u48 48) u60 60)⟩,⟨(R (R Z621 u5 5) u45 45),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3390,(R (R Z621 u5 5) u45 45)⟩,⟨Z806,(R u57 Z2067 57),(R Z3938 u63 63),Z806⟩⟩,⟨⟨Z163,(R u7 Z1143 7),(R u57 Z2497 57),Z4065⟩,⟨(R u26 Z459 26),Z1447,(R u57 Z2924 57),(R u26 Z459 26)⟩,⟨Z697,Z1724,Z3644,Z697⟩,⟨(R u26 Z882 26),(R (R Z2196 u59 59) u171 171),(R Z3959 u63 63),(R u26 Z882 26)⟩⟩,⟨⟨Z287,(R u56 Z1189 56),(R (R Z2642 u113 113) u123 123),(R Z4101 u63 63)⟩,⟨Z499,Z1541,(R u57 Z3123 57),Z499⟩,⟨(R u71 Z740 71),(R (R Z1813 u97 97) u103 103),Z3820,(R u71 Z740 71)⟩,⟨Z945,Z2256,Z3983,Z945⟩⟩,⟨⟨(R u7 Z340 7),Z1225,(R Z2699 u120 120),(R Z4130 u63 63)⟩,⟨Z557,Z1584,Z3322,Z557⟩,⟨Z785,Z1870,Z3915,Z785⟩,⟨Z1002,Z2329,Z4008,Z1002⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
