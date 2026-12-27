import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 116560715481146) (lf 286725) (lf 286725)) (lf 10994736874783114616866) (lf 1695823) (lf 132507192107217)) (node (node (lf 5436219409) (lf 131955757547606) (lf 5436219409) (lf 5436219409)) (lf 91882494582086001678942224) (lf 14832853147) (lf 1157563658807279808)) (node (lf 51129237069837) (lf 12752216234) (lf 123710025113761) (lf 3244399)) (node (lf 1335331) (lf 1613893) (lf 62129722662989) (lf 100066027552796))) (node (node (node (lf 581639) (lf 131954281152576) (lf 581639) (lf 581639)) (lf 26941055082509) (lf 132505178579089) (lf 8389615723)) (node (node (lf 10182981044251920580612) (lf 139654083887216) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 132504104607889) (lf 105181121517887267174711324) (lf 3260687)) (node (lf 2214846487) (lf 34638576148511) (lf 1876069) (lf 12214919222)) (node (lf 55528357437477) (lf 56630687899719) (lf 139104127639725) (lf 100066832859176))) (node (node (node (lf 900803498022609030) (lf 123158724870216) (lf 900803498022609030) (lf 900803498022609030)) (lf 3288719399) (lf 120960574849172) (lf 140754468831452)) (node (lf 118209782210711) (lf 1499191) (lf 139103053652125) (lf 3309863)) (node (lf 12819095703) (lf 105015911309471) (lf 131407143297191) (lf 15033171975)) (node (lf 1368103) (lf 1044945627757707400) (lf 9298240007367613317292) (lf 102266124582956))) (node (node (node (lf 1433745) (lf 16107044943) (lf 1433745) (lf 1433745)) (lf 1450033) (lf 5839167513) (lf 1153061708313116862)) (node (lf 828746454143238280) (lf 12416639145) (lf 123710025162911) (lf 3260747)) (node (lf 123705863954589) (lf 4362469408) (lf 7315742763) (lf 102264782405656)) (node (lf 1384489) (lf 6241787981) (lf 140203907735727) (lf 12214362166)))) (node (node (node (node (lf 1335431) (lf 126456320278586) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 909391) (lf 132507057856721)) (node (node (lf 10805715081) (lf 126458870415456) (lf 10805715081) (lf 10805715081)) (lf 106114751783081) (lf 68725987057755) (lf 3227907)) (node (lf 414348759850500108) (lf 104466155389082) (lf 1013431976714698912) (lf 3252619)) (node (lf 225203073663139875) (lf 55531042086981) (lf 62129722466349) (lf 109961632350236))) (node (node (node (lf 1630343) (lf 1695811) (lf 1630343) (lf 1630343)) (lf 486413501586505740) (lf 132506252353681) (lf 8523833435)) (node (lf 14295474325) (lf 3959873587) (lf 139103053766869) (lf 3211543)) (node (lf 4228112411) (lf 69823216672815) (lf 59380406452260) (lf 12886007872)) (node (lf 10773348923200854310916) (lf 1035941177416278150) (lf 139104396091597) (lf 109962437656616))) (node (node (node (lf 9887797121270329483268) (lf 138551887888456) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468971) (lf 120960574849172) (lf 69827243663423)) (node (lf 1253401) (lf 30239925518358) (lf 9298154428528259072156) (lf 3260721)) (node (lf 35736342749213) (lf 140200551833775) (lf 132506789404873) (lf 15435874311)) (node (lf 56628540153895) (lf 876611) (lf 69826572574823) (lf 11543371820))) (node (node (node (lf 1433759) (lf 17046683727) (lf 1433759) (lf 1433759)) (lf 62125695688745) (lf 794709) (lf 141304359002305)) (node (lf 32437673631771) (lf 101717107875993) (lf 9371954918371161129118) (lf 3244369)) (node (lf 88521223381137) (lf 141300197744817) (lf 15906726059) (lf 10201194520)) (node (lf 22542538801160) (lf 7315628109) (lf 8855513644349823500462) (lf 116560447045686)))) (node (node (node (node (lf 4630585349) (lf 12885450816) (lf 4630585349) (lf 4630585349)) (lf 129205167055019) (lf 1958095) (lf 8892402629997261095088)) (node (node (lf 14027071633) (lf 126459138850916) (lf 14027071633) (lf 14027071633)) (lf 97318390276241) (lf 68725987057749) (lf 3350935)) (node (lf 121506572230805) (lf 35738356244511) (lf 1153045214430625952) (lf 10201653272)) (node (lf 11476983971) (lf 125907840344261) (lf 68726792233005) (lf 117658213859356))) (node (node (node (lf 40134926082057) (lf 15301640259) (lf 40134926082057) (lf 40134926082057)) (lf 792728653582860428) (lf 5704933395) (lf 68727664902236)) (node (lf 30238650343447) (lf 3959840787) (lf 139103322218709) (lf 3178785)) (node (lf 6375858207) (lf 106115691405471) (lf 130307497435301) (lf 13422878792)) (node (lf 11611185315) (lf 114912455614661) (lf 139104127590573) (lf 117659019165736))) (node (node (node (lf 94568470151309) (lf 14362001487) (lf 94568470151309) (lf 94568470151309)) (lf 11879702695) (lf 52232641372183) (lf 69827176415294)) (node (lf 88520954929301) (lf 105015642742935) (lf 69825498701855) (lf 3195205)) (node (lf 53328528777241) (lf 9371806279240076607646) (lf 132506789388457) (lf 16912449543)) (node (lf 88859811120685952352403462) (lf 1794253) (lf 110620845065368920025317422) (lf 123156845821996))) (node (node (node (lf 1187857) (lf 125358553464916) (lf 1187857) (lf 1187857)) (lf 62125695672361) (lf 794697) (lf 141304224686305)) (node (lf 10404369013426501148690) (lf 106115288604825) (lf 6510321697) (lf 3277149)) (node (lf 123705863938193) (lf 1153027620231119024) (lf 1941613) (lf 123155503644696)) (node (lf 6789194545579406164104) (lf 14027432077) (lf 62129856716849) (lf 126456051843126)))) (node (node (node (node (lf 1105927) (lf 117660629778496) (lf 1105927) (lf 1105927)) (lf 1053944579064422562) (lf 101553310987325458780586000) (lf 1007699)) (node (node (lf 1812111379) (lf 131956831289446) (lf 1812111379) (lf 1812111379)) (lf 132503030833297) (lf 68725718556749) (lf 3326221)) (node (lf 990879889489084556) (lf 69823350956087) (lf 1925351) (lf 11275395112)) (node (lf 24741763391523) (lf 125358017413317) (lf 139104396091627) (lf 131951865233436))) (node (node (node (lf 110511187435657) (lf 17046683715) (lf 110511187435657) (lf 110511187435657)) (lf 1062944631225090188) (lf 6241820741) (lf 141304224653533)) (node (lf 84023517438318590189256710) (lf 1507476) (lf 139103322218653) (lf 3309861)) (node (lf 14966595743) (lf 140200686117047) (lf 7382818854) (lf 14227767303)) (node (lf 125905692598437) (lf 128106595131529) (lf 9298240007368016167084) (lf 131952670539816))) (node (node (node (lf 253969) (lf 15301640271) (lf 253969) (lf 253969)) (lf 12819226795) (lf 14430027926) (lf 140754603065566)) (node (lf 101715094446217) (lf 101167352037526) (lf 105785658223678075989245982) (lf 3342663)) (node (lf 53330676293657) (lf 4362584112) (lf 1080992019110461608) (lf 85772107743256)) (node (lf 127005875298467) (lf 1925339) (lf 140203907735787) (lf 138550008840236))) (node (node (node (lf 3288473609) (lf 139652204838996) (lf 3288473609) (lf 3288473609)) (lf 62126769446953) (lf 6376104027) (lf 1157564759124345056)) (node (lf 119857371906203) (lf 549473243359494170) (lf 123710025212113) (lf 3318163)) (node (lf 123708011454617) (lf 1153027619828400288) (lf 68726792478821) (lf 138548666662936)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 508967238280806448) (lf 105565599039546))))) (node (node (node (node (node (lf 548869) (lf 117660227125306) (lf 548869) (lf 548869)) (lf 10994736881380318609451) (lf 663631) (lf 132507192107185)) (node (node (lf 10805715085) (lf 138552827412566) (lf 10805715085) (lf 10805715085)) (lf 97318524526761) (lf 14967070875) (lf 3162371)) (node (lf 144131132739452940) (lf 12752216218) (lf 141302345474257) (lf 3285391)) (node (lf 2617548835) (lf 55530505183301) (lf 62129722662957) (lf 102265050841116))) (node (node (node (lf 1122439) (lf 138551351017536) (lf 1122439) (lf 1122439)) (lf 59926672416805) (lf 132506252353737) (lf 8389615707)) (node (node (lf 10537345173) (lf 139654889193596) (lf 10537345173) (lf 10537345173)) (lf 7084346957107568115856) (lf 123709890978005) (lf 3293455)) (node (lf 4228128799) (lf 69823216705591) (lf 59930162274341) (lf 12482723847)) (node (lf 55528088969221) (lf 98530627489893313900199942) (lf 139104396091621) (lf 102265856147496))) (node (node (node (lf 900812294115631238) (lf 125357748158536) (lf 900812294115631238) (lf 900812294115631238)) (lf 4228259887) (lf 14765695124) (lf 16980476124)) (node (lf 819742003801809030) (lf 30239992635415) (lf 9298167940976811344076) (lf 3309867)) (node (lf 14966579351) (lf 140200551866551) (lf 1071984270166769830) (lf 15033491552)) (node (lf 30239321546787) (lf 1044949476249747592) (lf 1957999) (lf 105564659515436))) (node (node (node (lf 1695889) (lf 16107823216) (lf 1695889) (lf 1695889)) (lf 26941189365801) (lf 794711) (lf 140203706269886)) (node (lf 828750302635278472) (lf 12416639129) (lf 140202833862815) (lf 3293515)) (node (lf 106113677910169) (lf 106115691389105) (lf 7449960491) (lf 105563317338136)) (node (lf 26940786663461) (lf 7315529805) (lf 140203773485287) (lf 109963377180726)))) (node (node (node (node (lf 1327238) (lf 131953878499386) (lf 1327238) (lf 1327238)) (lf 129204227498147) (lf 1712335) (lf 141303419314353)) (node (node (lf 11879456905) (lf 131956428636256) (lf 11879456905) (lf 11879456905)) (lf 132503030849705) (lf 68725718605909) (lf 3252619)) (node (lf 414348759850450956) (lf 1564735) (lf 1153045214564941984) (lf 3187075)) (node (lf 11208532131) (lf 55531042021381) (lf 68726792429645) (lf 10469629980))) (node (node (node (lf 1122313) (lf 14227767363) (lf 1122313) (lf 1122313)) (lf 130303739125925) (lf 8855378520966094717072) (lf 8523833403)) (node (lf 116558702772373) (lf 3691405347) (lf 121510733455517) (lf 3277079)) (node (lf 6375596059) (lf 69823216672799) (lf 6778552356) (lf 548871)) (node (lf 95119098552483) (lf 1035945575865442438) (lf 139104396091565) (lf 11274936360))) (node (node (node (lf 95118293082253) (lf 139651399532616) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 1761367) (lf 69826438225983)) (node (lf 2214797335) (lf 34088551759894) (lf 1826911) (lf 3326257)) (node (lf 35736342749209) (lf 140200551833759) (lf 132506789404841) (lf 15436144742)) (node (lf 56628540137507) (lf 876635) (lf 62129856897071) (lf 13892943916))) (node (node (node (lf 1695903) (lf 17047347326) (lf 1695903) (lf 1695903)) (lf 62126769446959) (lf 6510256153) (lf 141304358904033)) (node (lf 32437539397651) (lf 12953526441) (lf 9371950412022486253726) (lf 3342673)) (node (lf 106113677893785) (lf 106115288670369) (lf 1958123) (lf 13892780056)) (node (lf 26391030841352) (lf 14027432133) (lf 9372022478413690945710) (lf 117659958689846)))) (node (node (node (node (lf 1409392645) (lf 109964048269376) (lf 1409392645) (lf 1409392645)) (lf 129205167022243) (lf 1712209) (lf 9445818464107209818288)) (node (node (lf 14027202705) (lf 131956697071716) (lf 14027202705) (lf 14027202705)) (lf 132503030833321) (lf 68725987057741) (lf 3178761)) (node (lf 121506572181645) (lf 69823350956091) (lf 1892581) (lf 10469212167)) (node (lf 1368227) (lf 125908377215173) (lf 110016382146554406048989228) (lf 123155772080156))) (node (node (node (lf 79791760533807327459983364) (lf 15435874371) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1062946280693907620) (lf 102157552558725185994768402) (lf 8389607532)) (node (lf 47832447000599) (lf 12416491669) (lf 123709890928797) (lf 3277089)) (node (lf 10805829787) (lf 140200686117051) (lf 1062977070777794724) (lf 1695751)) (node (lf 125905692565667) (lf 128106595147973) (lf 130307497500845) (lf 123156577386536))) (node (node (node (lf 112160656195725) (lf 14362992726) (lf 112160656195725) (lf 112160656195725)) (lf 12819243183) (lf 14899929286) (lf 69826371108926)) (node (lf 101715094462613) (lf 855785096552431766) (lf 69825364451415) (lf 3227973)) (node (lf 35736342732817) (lf 1581121) (lf 128108474212521) (lf 16912539772)) (node (lf 100616656707747) (lf 1925325) (lf 110621361578709332567638062) (lf 125355869110316))) (node (node (node (lf 2214731789) (lf 126458065109076) (lf 2214731789) (lf 2214731789)) (lf 35737416605713) (lf 794649) (lf 141304224686273)) (node (lf 102815008792731) (lf 864792845495894168) (lf 53332555735073) (lf 3211615)) (node (lf 123708011454621) (lf 1153027620231119008) (lf 62129722712165) (lf 125354526933016)) (node (lf 8560118009301034123428) (lf 14832738501) (lf 62129722499121) (lf 131953610063926)))) (node (node (node (node (lf 73735) (lf 123158187999296) (lf 73735) (lf 73735)) (lf 1417261) (lf 123709085556937) (lf 1007667)) (node (node (lf 1812127763) (lf 138553901154406) (lf 1812127763) (lf 1812127763)) (lf 106114751733905) (lf 68725718556701) (lf 3162383)) (node (lf 990879889489035404) (lf 69823350956079) (lf 1892515) (lf 11543085063)) (node (lf 55528088969251) (lf 125358554284229) (lf 132507057873069) (lf 138548935098396))) (node (node (node (lf 110512261177481) (lf 13893173320) (lf 110512261177481) (lf 110512261177481)) (lf 1062946280693858444) (lf 414377900465750036) (lf 140754468831452)) (node (lf 100615985504407) (lf 12349374612) (lf 139103053717709) (lf 3326245)) (node (lf 10671579287) (lf 140200686117039) (lf 6912786470) (lf 14228185172)) (node (lf 15369314469) (lf 1044949476249747652) (lf 8855504637150434525356) (lf 138549740404776))) (node (node (node (lf 9961593105864873607174) (lf 15302516836) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 122060220711062) (lf 140754603065534)) (node (lf 6789122479188201341064) (lf 855785096552431766) (lf 123710025195735) (lf 3162443)) (node (lf 53330676293649) (lf 4362584096) (lf 1049465172316979368) (lf 92369177608216)) (node (lf 127005875364007) (lf 128657491869900) (lf 132507192090799) (lf 139649520484396))) (node (node (node (lf 5435957257) (lf 123159664394326) (lf 5435957257) (lf 5435957257)) (lf 62125695639569) (lf 6241869851) (lf 1157564759124345024)) (node (lf 119859250970779) (lf 549471593488007194) (lf 141302345490653) (lf 3342687)) (node (lf 123708011454609) (lf 565315) (lf 59930565189677) (lf 139648178307096)) (node (lf 8560118009301034107016) (lf 14832738445) (lf 62129789599792) (lf 12482797626))))) (node (node (node (node (node (lf 286739) (lf 123157785346106) (lf 286739) (lf 286739)) (lf 96218878664867) (lf 647239) (lf 132507191877809)) (node (node (lf 11879456909) (lf 139652339056726) (lf 11879456909) (lf 11879456909)) (lf 106114751783085) (lf 122060556427418) (lf 3187075)) (node (lf 3394345040695296950284) (lf 104466155389082) (lf 141302345474209) (lf 3309935)) (node (lf 2886000675) (lf 55531042054213) (lf 68727060930637) (lf 105563585773596))) (node (node (node (lf 1237127) (lf 139650862661696) (lf 1237127) (lf 1237127)) (lf 216197523944275980) (lf 123709085524113) (lf 8389615675)) (node (lf 117108525703317) (lf 8855234388183685070992) (lf 139103322218715) (lf 3326223)) (node (lf 6375612447) (lf 69823216705583) (lf 7248584772) (lf 12483354682)) (node (lf 55528357404677) (lf 127008023060679) (lf 132507057823949) (lf 105564391079976))) (node (node (node (lf 900812294652502150) (lf 126457259802696) (lf 900812294652502150) (lf 900812294652502150)) (lf 7449485359) (lf 14295793812) (lf 140754468831452)) (node (lf 963857191877664902) (lf 34088551858214) (lf 8265136760400524181660) (lf 3326251)) (node (lf 14966841503) (lf 140200551866543) (lf 132506789404901) (lf 15301640199)) (node (lf 30239724216359) (lf 1044949476249731208) (lf 62129856929895) (lf 11543273516))) (node (node (node (lf 1302663) (lf 16912449615) (lf 1302663) (lf 1302663)) (lf 35737416622125) (lf 712777) (lf 141304359002353)) (node (lf 828750302635262088) (lf 106115288719529) (lf 140202699612375) (lf 3342667)) (node (lf 123705863954585) (lf 106115691389089) (lf 16040960235) (lf 10201096216)) (node (lf 216195324652584968) (lf 5436448781) (lf 140203773485231) (lf 12214460470)))) (node (node (node (node (lf 1409359877) (lf 138550948364346) (lf 1409359877) (lf 1409359877)) (lf 129205167038635) (lf 1695943) (lf 9445818464107210014928)) (node (node (lf 14026940553) (lf 138553498501216) (lf 14026940553) (lf 14026940553)) (lf 132504104607919) (lf 51133398294557) (lf 3285391)) (node (lf 88521223397525) (lf 35738356244535) (lf 9445746397716005126304) (lf 3219847)) (node (lf 11476967587) (lf 97926090784102505085681668) (lf 68726792429613) (lf 13892812828))) (node (node (node (lf 22541666164741) (lf 14362001475) (lf 22541666164741) (lf 22541666164741)) (lf 130304007577765) (lf 5839167571) (lf 8255266875)) (node (lf 1237015) (lf 3691405331) (lf 139103053766813) (lf 3326231)) (node (lf 4228112407) (lf 106115691405495) (lf 59380406452260) (lf 1105987)) (node (lf 11342749859) (lf 1646665) (lf 132507057627309) (lf 13892911144))) (node (node (node (lf 112711552868493) (lf 14227767375) (lf 112711552868493) (lf 112711552868493)) (lf 7449468967) (lf 52232641470487) (lf 69827176546398)) (node (lf 1677910025) (lf 105015777091751) (lf 69825498701915) (lf 3350935)) (node (lf 53330676293663) (lf 7084410014100092207262) (lf 128108608430249) (lf 16107044871)) (node (lf 56628540203047) (lf 12175328519692063703106) (lf 69826572574767) (lf 116559775957036))) (node (node (node (lf 1695919) (lf 117661971955796) (lf 1695919) (lf 1695919)) (lf 35737416605737) (lf 696393) (lf 141304358904001)) (node (lf 50031738724379) (lf 12953526425) (lf 1843297) (lf 3195219)) (node (lf 123705863938201) (lf 141300197695665) (lf 16040943787) (lf 116558433779736)) (node (lf 26391030824968) (lf 14832771277) (lf 1974385) (lf 123157516910646)))) (node (node (node (node (lf 2483200005) (lf 13893107776) (lf 2483200005) (lf 2483200005)) (lf 1053937981860438178) (lf 62128917192781) (lf 9445818464106941382832)) (node (node (lf 7674638256168252833928) (lf 138553766936676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 53332555702301) (lf 3211529)) (node (lf 720662262378037388) (lf 35738356211759) (lf 1925349) (lf 10470088732)) (node (lf 1400995) (lf 125908377247941) (lf 110016824881924623630434348) (lf 125354795368476))) (node (node (node (lf 79791760605864921497911300) (lf 16107044931) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707655931444491223180) (lf 1744981) (lf 8389607516)) (node (lf 30238650327059) (lf 12349374612) (lf 139103322218701) (lf 3178789)) (node (lf 10805829783) (lf 106115691372719) (lf 1892455) (lf 1105999)) (node (lf 15369281699) (lf 110514274869385) (lf 139104127393965) (lf 125355600674856))) (node (node (node (lf 112161729937549) (lf 15033172047) (lf 112161729937549) (lf 112161729937549)) (lf 16040468655) (lf 122060220711062) (lf 141304358756543)) (node (lf 88520954929289) (lf 104465954168998) (lf 69825364418591) (lf 3211591)) (node (lf 53330676293661) (lf 35738356162593) (lf 132506789159081) (lf 17046683655)) (node (lf 100617059377319) (lf 1794255) (lf 110621361574202983892762670) (lf 126455380754476))) (node (node (node (lf 3288473613) (lf 131955623329876) (lf 3288473613) (lf 3288473613)) (lf 62126769446957) (lf 598041) (lf 141304224555201)) (node (lf 120409073885339) (lf 1531963) (lf 6510223393) (lf 3244383)) (node (lf 106113677861009) (lf 1153027620231053472) (lf 68727060930667) (lf 126454038577176)) (node (lf 8560081976655523119240) (lf 15906480325) (lf 62129789829200) (lf 138550679928886)))) (node (node (node (node (lf 188423) (lf 125357211287616) (lf 188423) (lf 188423)) (lf 26941055131685) (lf 132505178579145) (lf 8187953202)) (node (node (lf 1220629) (lf 139653412798566) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 68725718491165) (lf 3211535)) (node (lf 1302559) (lf 69823350956063) (lf 1925283) (lf 11543830572)) (node (lf 55528357404707) (lf 125358554316997) (lf 139104127639781) (lf 139648446742556))) (node (node (node (lf 110512261243017) (lf 116561655005256) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 121510330671253) (lf 17181941996)) (node (lf 118208171548823) (lf 1343636) (lf 121510330736797) (lf 3211559)) (node (lf 12819095707) (lf 140200686117023) (lf 15638257863) (lf 14362001415)) (node (lf 15369347237) (lf 936859236700815496) (lf 9298240007368015970476) (lf 139649252048936))) (node (node (node (lf 1187975) (lf 15435874383) (lf 1187975) (lf 1187975)) (lf 12819226791) (lf 5839167561) (lf 140754602934462)) (node (lf 720660063086346376) (lf 104465886920854) (lf 140202833862875) (lf 3195211)) (node (lf 87046200935750735069642768) (lf 35738289045536) (lf 1925227) (lf 94568200896536)) (node (lf 6715398561535624495238) (lf 1679437) (lf 140203907735783) (lf 102266795671606))) (node (node (node (lf 3288604689) (lf 125358687682646) (lf 3288604689) (lf 3288604689)) (lf 62126769446929) (lf 4501428942933745877018) (lf 1157564759124213952)) (node (lf 1286173) (lf 105015911211163) (lf 123710025212065) (lf 3309933)) (node (lf 7084274890716363292816) (lf 581699) (lf 68726792478765) (lf 92369446043676)) (node (lf 1400875) (lf 15906480269) (lf 62129655382064) (lf 109963645616186))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125356808634426) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 778319) (lf 141303419347177)) (node (node (lf 14026940557) (lf 125359358771296) (lf 14026940557) (lf 14026940557)) (lf 132503030849709) (lf 1810525) (lf 3195139)) (node (lf 414348759850500116) (lf 12550750362) (lf 1153045214564942032) (lf 3342703)) (node (lf 3422904355) (lf 55530236715013) (lf 68727060930605) (lf 10469531676))) (node (node (node (lf 1368199) (lf 13422362691) (lf 1368199) (lf 1368199)) (lf 486415151055323172) (lf 132505178546321) (lf 8523833451)) (node (lf 14295441557) (lf 8855301943827497287824) (lf 123709890977949) (lf 3178773)) (node (lf 2080595991) (lf 69823216705567) (lf 7248584740) (lf 12885426183)) (node (lf 10773096719422698307588) (lf 963883583378350214) (lf 132507057823917) (lf 11274838056))) (node (node (node (lf 24740957888517) (lf 131954818023496) (lf 24740957888517) (lf 24740957888517)) (lf 4228243499) (lf 120960574849172) (lf 2089087)) (node (lf 963870386419851398) (lf 34088551858198) (lf 9298167940976811278492) (lf 3178801)) (node (lf 1318945) (lf 140200551866527) (lf 128108608659625) (lf 15301927012)) (node (lf 56628003282983) (lf 630851) (lf 69826572574827) (lf 109962706092076))) (node (node (node (lf 1433735) (lf 16913129596) (lf 1433735) (lf 1433735)) (lf 35737416622121) (lf 712729) (lf 141304359002337)) (node (lf 1269787) (lf 106115288719513) (lf 140202699579551) (lf 3178833)) (node (lf 123708011454623) (lf 141300197744825) (lf 1941739) (lf 109961363914776)) (node (lf 26391030841380) (lf 6241755205) (lf 140203773452463) (lf 13893025846)))) (node (node (node (node (lf 2483101701) (lf 139650460008506) (lf 2483101701) (lf 2483101701)) (lf 102816082649251) (lf 1827023) (lf 9445818464107210014896)) (node (node (lf 11879587985) (lf 139653010145376) (lf 11879587985) (lf 11879587985)) (lf 106114751766697) (lf 68725718605853) (lf 3293443)) (node (lf 86322065875085) (lf 35738356244527) (lf 1153045214564843680) (lf 10200743943)) (node (lf 1351843) (lf 117111747322053) (lf 59930162339885) (lf 116558702215196))) (node (node (node (lf 22541666230281) (lf 15033172035) (lf 22541666230281) (lf 22541666230281)) (lf 130303739076749) (lf 6107603027) (lf 2072701)) (node (lf 30238247673875) (lf 3959840803) (lf 123709890928845) (lf 3326235)) (node (lf 6375596055) (lf 106115691405487) (lf 15906709733) (lf 13422362631)) (node (lf 125905424130211) (lf 44535120437257) (lf 139104127590605) (lf 116559507521576))) (node (node (node (lf 112711552966797) (lf 14228774996) (lf 112711552966797) (lf 112711552966797)) (lf 7449600047) (lf 47834326425623) (lf 69827176546366)) (node (lf 144128933447761928) (lf 105015777091735) (lf 69825498701911) (lf 3178821)) (node (lf 35736342732825) (lf 9371810785588483047582) (lf 132506789388489) (lf 16107233392)) (node (lf 88859811084653856798556166) (lf 1695949) (lf 69826438291503) (lf 117659287601196))) (node (node (node (lf 927837191354318982) (lf 123159530176596) (lf 927837191354318982) (lf 927837191354318982)) (lf 26941055115281) (lf 696345) (lf 141304358772929)) (node (lf 10404368998033204142098) (lf 12416524441) (lf 6510338081) (lf 3244381)) (node (lf 106113677893777) (lf 869299194036617376) (lf 1925291) (lf 117657945423896)) (node (lf 101716168335497) (lf 15906513101) (lf 62129856946225) (lf 125356540198966)))) (node (node (node (node (lf 4630814725) (lf 116561118134336) (lf 4630814725) (lf 4630814725)) (lf 1053944578930204834) (lf 62128917192721) (lf 9445818463007429755056)) (node (node (lf 1543675923) (lf 139653278580836) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 68725987057693) (lf 3227913)) (node (lf 990879889489084564) (lf 35738356211743) (lf 1876131) (lf 11274616839)) (node (lf 1351717) (lf 116561924391109) (lf 132507057873125) (lf 126454307012636))) (node (node (node (lf 92919001391241) (lf 16912449603) (lf 92919001391241) (lf 92919001391241)) (lf 1062946280693907596) (lf 51132995625029) (lf 8389492828)) (node (lf 47832446984211) (lf 1507492) (lf 123709890863261) (lf 3195173)) (node (lf 12819112095) (lf 106115691372703) (lf 7382818886) (lf 1695879)) (node (lf 11611218085) (lf 114912455598217) (lf 9298240007368016167116) (lf 126455112319016))) (node (node (node (lf 112161730035853) (lf 15034081376) (lf 112161730035853) (lf 112161730035853)) (lf 11745452199) (lf 14899929238) (lf 140203773386943)) (node (lf 101715631349911) (lf 104465954168982) (lf 105784551419033653416149022) (lf 3227975)) (node (lf 35736342700049) (lf 35738289045536) (lf 1080992019110461640) (lf 17046757502)) (node (lf 127005875314855) (lf 1925327) (lf 132507192090855) (lf 131952938975276))) (node (node (node (lf 2214731785) (lf 138552693194836) (lf 2214731785) (lf 2214731785)) (lf 35737416572945) (lf 1794139) (lf 141303419248833)) (node (lf 102265185861787) (lf 549473243359494186) (lf 436900847076114464) (lf 3277151)) (node (lf 123705863905425) (lf 9445602264933327044768) (lf 62129722712109) (lf 131951596797976)) (node (lf 8560118005452542083208) (lf 13758931085) (lf 62129789829168) (lf 139650191573046)))) (node (node (node (node (lf 319495) (lf 126456722931776) (lf 319495) (lf 319495)) (lf 59926672416811) (lf 132506252353741) (lf 8523849851)) (node (node (lf 46731190509587) (lf 138554572243056) (lf 46731190509587) (lf 46731190509587)) (lf 132503030800529) (lf 105180088500219139439820828) (lf 3244303)) (node (lf 2214846491) (lf 34638576148527) (lf 128658297356450) (lf 12214255623)) (node (lf 24741763391493) (lf 1630279) (lf 130307900350637) (lf 94569274638376))) (node (node (node (lf 756688309946753158) (lf 117661166649416) (lf 756688309946753158) (lf 756688309946753158)) (lf 3288719403) (lf 14765695172) (lf 17181941980)) (node (lf 118209782161559) (lf 12349374612) (lf 139103053717661) (lf 3227943)) (node (lf 14966579355) (lf 105015911309487) (lf 16040911047) (lf 14362402902)) (node (lf 1026915284316102818) (lf 8560226109437932765320) (lf 9298226494919463764140) (lf 100067101294636))) (node (node (node (lf 1302673) (lf 15436734566) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 712789) (lf 1153061708313116862)) (node (lf 828750302635278484) (lf 12953526455) (lf 140202833862871) (lf 3244363)) (node (lf 106113677910173) (lf 35738289045536) (lf 7449976939) (lf 100065759117336)) (node (lf 8486322024707295297670) (lf 5436448837) (lf 132507192058031) (lf 105565330604086))) (node (node (node (lf 5436088337) (lf 126458199326806) (lf 5436088337) (lf 5436088337)) (lf 91880723694654925561987088) (lf 14967087323) (lf 1157564758318907584)) (node (lf 51129505521691) (lf 104466155389082) (lf 141302345490641) (lf 3211631)) (node (lf 8265006124671624773776) (lf 680003) (lf 68727060930661) (lf 94568469331996)) (node (lf 32438613270563) (lf 8707854109071898083468) (lf 132507192107241) (lf 13893058618))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x187c31a4aa3828201ba550c47f08a52a7e01e80e2953b0fcc1f683ba92bf0dcc1bc814112bd2a6e109830695330cdc19a806e952f117c4404a9588be1faa549c45f10f92a4626f8452951f11b43d44a8d8536257a545c349069601ba544c4250a1d27de26f89f6950f02fc0714a85806e0252541c46d10252a0621184df0a1d29fe1a58a7094fb1044205861494f716342c3889294f30b5c012800a924f0b5c16a8025124d29de13081e694eb117c43d4a7385aa07540378a7181760b5a537c5870c6d29b6289887e8e4b1c940374a6b815a132c22b4a698ada0852533c1ab041208c2532c61f0ca105a6025816902351a0e3858683000d1b4e38486d294c70c2c1624a6184820b1234bc7090d2d258e172896294bf189452ec4970c69296e17582b48dcb1b941e64a59895212124b3c2d905ae09744b34a57876a111252ac1d505a902c605880af0d15294e1c28524818b074c0624a5181660b1a17fc0f305fd293e14a828500dd1b1e13f86c700b529362e18612949715fc319469d8d3a016a524c3a10a6d291e05482b8948b013c11c4a4380b61b9c385869a9483075c16a4a3f85d60ada51ec1bd05791b7e36f83cc9477053c1ad4a39817e116251bc02b03d928d62c18526946709e41b04a31817e0b5a517c0bf05d20b5a06ac0d503e128b62aa86168de3074c16a46e1833e07b2346c6f1079a1a343704a2b815a2602514c04f04750c7e0e2831f0589289e106823891f3059447c4a25817e0b62511c1c9058928862c388c4943f007400f82c8943b07240f34a1b839207a250cc48101f1285e0ba829b05e20dda50ac2ed056d284e1ca843e942316643064a0f817601ba506c14706b5282e18c835894131c5446a4a07851601ba502c7151407146c0054a018a261e5a4ffc2a1051a01ba4fec33b0cb527ee213806e93f316a41ed49f7817e115a4fac3a508a51b6e047825500dd1a1634286db079927ce239875893e302fc4c0454d84fa105c2fe43a7875615341d349ef8606120c33149ed8c3e18ca4f5c13d01ed27a62e488b493cf157c29249e58c560bda4f1c61b0ca1278643a867110dd277e2f0828b0c29277619182c691bb237415e49db8ce225524ecc2090601275e30d863493ab271c03780f306820c0a4e3c207138d274e2e485f493a315c432149cf8cd218f24e6c3a508b5272e05582b893931b741e649978152265a4e3c33f060127160dd82ba93870d141a3806e9383199c4dfc4df0cb926f619188249377082418349b9814a265a32fc65f10d526de22c873e936b0d3c18149b3841e0c024b6c32f12d926c6267865091e723cc180499182660c0c1838137132126be141806e935b0bbc4d5c0a3057126a61a28300934f163431b490f8e22243a4d2c30b06b9268e18582d69343106c288499f86760cf4037499d83f2062c0fd499b865a0b5a4ccc2090465265e25f8442932b14741ed499386160c0a4c8c25900dd263e0d781f6931b11a43d7498b83620af24c4c1b1056d19162d5864492a7254c3b94987836e0a4c0fd48cf8c76145446749858b4618ea4c1c5dd0cb526061d2845892ff187c4bec58d0c6525ee24d89798c4a18d24bbc52b103925d622f881892e70ce432d497183a6002a4b7c23104660ff4029496d866201ba4b5c0270015258e0ea896292d3094c4b3c13700dd25960e982d892c70cd41694961881610341e1495f851201ba4aec1ad056d256e199830292b311a4438495787860f041f5839c92ab16ac31e49538a261dd24a8c74f0015253e39488b8929b121c22145538e3223520fac5b10c7906e60dc855303e91c7638e800a92970e4c053844492931dcc4a3c71111a925162d886429287108c1e149418e76213c037493f8846144249ec729001524ee333881a92730e64224c0a7089124de0bc80e2926b0bb417787a49267029c07049318aa60bbc0dd81f6925f0a7430a492d827e03e2495c3f3073124a60c782b6924f062c005492586461942491c5171085248602d83cd0d3a1c3436e491f87b2131a062c2d505b20504062491d8702111248dc4b30885246625f863e922f06f415b4915814e0ae2489c0a7122312c4221490f91720ada486c13b0185242e2e485f69213053c1b04907897e190a482c5710c79240e2d382990476021c30b490188ce20fa47fc3390cb923f622f883e91f7126c31a48f982ee01ba463c339118d015e1fd805691ef0a740b1837691eb02a415e48f38412002a478c4870c6123be025823a857f029c17782be8d4b1b64348c05b0d221a92476c19103bd23ae0b3817b00dd231e178833d053a01bc01b88c691d3163429348e7885a1872472c15906b5238e11d8237031a0862470c4a3095e0f6a46fc4290a1923760d8800a91b70bac1b848d98342149a46bc73111ab145c00540e9831e147a023c10b020e011c07580e90d17001c02d86870e1a1a72344c0070d161a22469c45b11a302b416348cf894a12d41ed48cd80be01841a648cb800e0f3434487090dbd2326258863a918f07e40fd818b03bd231631286329187016c14086c78d361c2c36348c1836e0ada45fc2fd046d22f60b8816100dd22ee2f0865a917306b400548b7831a002a45ac1c90a7122ce25684c107b522c60e685cb0a7122be23184730edd22b6436846310dd22ae1c9843e91531fac23187ec914f0c34452c27506b1) (ReplayFast.packedGroup 6 0x28a60d88a2907b50ac61588bd297f72fec189862b179619443ba84cb08da2c4c4fa876697f71dec3338ac897f3079c00781ea97ef06045964bf586262df25f9c03103d10dfe1bf82a90fc12fc60cb82bc97df0b7c15c4bed8cd219d4447493b927620925f5cbe9114219c44474be98cce19944454be7880610242fd4be5805a005c0f64be38cea19cc44549cb85be272a5f0c14b06220d6a5efc267061e0d625eec27702ae0d7a5ddc62b025e2eea5edc123024a19425ecc409080e19321bfc37f0c392f5e31584d117752e7e2fe85f7082a2e7a5eac62b064a17343274bd1977a2f442954bd3886218725e8c3890d450f063d683da807f0f041dd808d007d2f3e2c086de979b0c4c3284bcb86262e9a5e4c33713fd2f1e28b8b2e978b1f645e1c1b1165d2f060e082d4977f17243264bbd8ae6149a5ddc3270ca10a9e034805f054d2ee62ce8642976f0c4c51d4bb58bee0c2c2e1865a97670de41b98337149d0b760e080ad05b92ec640a83da975f0c6c18e868e936318ac18989b0975b05640a7879297571f9c1ed4ba9836a24f25d3c62b17392e9623587ec97470e042954ba186260d625cfc5c70d452e762e4864e9737072429d4385870a14aa5ccc13d028a12125cbc4cd09a224825cac03103d907fe0ff8188972700b40f44b918f9627e43eb4b8f8d5e1bea5c6c89b0a362cba5c5c7750a362cb25c4c98912a12e1e4c48b30970b26245944b83873e11525c0c197056d2dfe13c835e96fb09b41ac4b7986460aa44ee82c5038a2de25bdc30b0cb92de60e180b096ef09c42fe4b75838606640f44b73834228d25b8c5710a4d2dbe02f82a496db06840f64107892e05540834b6b84d615d44904b698c3e29941ad83590c6a049423c84d700fa1a4437d4b678a2219542844b658356074c16c82d501760cfc0378037052207c2538c32d05ce0dbc5388a4e96c70a5c33b837496c3215c239876a96a72d4c42b4b5f907611c442b4b5d965a119c4e44b5b8fda2d66239875e96af2cc42398b2c96ab22bc43d84670ee12d4e231885296a31f8c23a875e969f1dec5a6c475109524065a689010ecd2d3623284750edd2d2e5a4877108ea21025a4c473168f11c43b34b458072109c04a4b4387f20fd42234b4181e60d041824b3f86860c0217fc285052a0bfa59ec7b50afe1ee217fc96d05fe01ba59dc6370c66123c24e86210dbd2ce62408306966f08245944b35840e0824366806e966708dc2cd83da918f0cec463499180ca2642598c74300152cbe3a9800a965b1c440054b2b8e42002a594c73b0015272639f800a8e2b1c5400548ed8e8e002a386c75700151c2e38c800a8e131cc400543a7881a0e9a37cc73707b51bb639a800a8dc700a400546d7804e23b21d5c40d07550ea620683a88d9b1cdc00543a3880a0df41d146cb8d9a1b2a362c6cd0d891aee36686ba8d5f1b3435746ad8d9a1ab234cc6cd0d310f3637c83cc80b71be402d40078df2001a35fc7090d7d1b4638486d688671c3421946a38e1a2722343c70d0d0d1a7e38686d08d371c2c34d44338dda10ca1e6c6e30799016e351805a8d371a6c02d468f8d3e016a003c68f000d257e012895e954f29f455340b1803a02c2475c67711d51b2620486c8932301ac4c848f785e223da513c5a1144d277615489dc926300f449841d1803e07420e7c01f039d10ce1bf84328ba710242e945d1881217422eac4090ba9136620384d889af101c26b438d86f60e3201ac01b006900ce00d8032874700841d144198806106205cc01d017129d61a186628db7104436d40438046010a01fc023007d010601180408857102c21540c7804a031a061c025018523b612b88ec8bd310442f441dd804e07720efc02703bd22b653a88ac89d3103c27444eb881e13aa2f5c4110bd50116011804494d3096c5344b2782222862486c02512192c963378b2389be142a350c6a100b51a1e34380069643145c2db4b1f841608ca4b4c08f12d12c7626e865c9637137c58cc4230a0d1c0e14c828700dd16ce2d9859f07b51b7626586508d930f342e886dd0e1a1bfa359c6c90e061aca58bcaa50fb52c5626584529627117c237876e9623030416b4b0f85ce0b5a586c47f0cb90fee1fc83fb046d2c2e237877a94e70ba45394b0988de1d8a583c5e10c252c162378776960702fc22a4a37946e0392169c025004e0b4a392c7ff0e492c06237876095ff00f40724afd8bb2196a57dc61f0c612be61738a7095ef0fb41fc861295eb169c2994af388da1f1a578c5650cb52bbe07c830295db0ccc3304aeb88da1ff2574c46d0fc52b9e199830095cb1354269892095c70e7c22c4ae18b86198a56fc66d0bba183a358c6b100b52b76236846910811ac634d870b0d612b6e237875c95b311bc3af4ad780c2017c1a84ad588de1daa569c5e30cb52b46207840b0a1d2b3e0128023126d2b362e485388d6f1c3435b46a18e061a82565c4510a752b262348ac788de1dc253ac46914e92b1624083029587012c08a4ac18b5a184a55fc571157b121c31b4abb88be1f3a55cc5490bba185255bc0fd09912ad62ec859b0c2523ae27e817b11d6267c2f0866095670bc41bc4ab1933e01bc1428374955f083418048e791ce2062556c48715492aae208840d0a852aa63a5800a950b11b4425405780ae2a12553c6150c2e0fe42b283da954b)) (q (ReplayFast.packedGroup 6 0x330266ec4b311552b8e164853b015a2b8a66dc57f0c6d336613c8a0a8a8717744c185430a3609740ee491b8152246a66bcccf19913356052844099a7145c0ef4cd18912333e3118634999b161431b4ccb8c6a18cc1f484890dbd33261ac8361190e0c540ad8920998f09dc0ad8360998b04d416b4caf82de057c54c8cae99870c6c18e892099830e042234cbd8aea32f265fc26b16d6248465ec6210c65171e2e685c7124132ee05381bd057532e62e48a48996f2f040f54cb58152110a659c0a7057532c61c08524995f293c1b84397872e16bc1f98642995b16d43214cab88b2114c0a180c29953172429b4ca7814e110a652c62719492f3e18d826b06bd15ce2b98bce972f17245ce86530c4e2e5a652c62912413206295802b1901328e2548442994318a432642558c2e183412a85ea993f160c2fb4c9d895218fa64dc5bb19330fe431f4c9785360de264ac5a107b5324e0da82b6818b0b840624c9187e614ca647c5650c7932362b5865a925724ac2214c8b896218fa298c4470a62190a644c7dd0c4a1fd2643c317190705341ad425784ae320a642c9d9165d320e0c88214940f0a7c5034c8187020ef2352c3a30da21b7a0e3c5390a6e071c35283a298ff04d40614c7d88460f1263dc0a5088531e61cc843e98ef128c26e850a941f186c32741db85ce2a6416a82d703b6283a2bdc57b11b131d617182d898e706841388a1c98e30aac15686868d2b0e3434f869495830a642108ac098df029c15e4c6d87261112635c30b178131a60d88b2898cf0a5c1ba4c65852e0de2631c58d11b12bd60de8af48d5f06c4598456185f2026c077c2f705f2158407786af0dc9318613c8908988f06c449e4c1785520c8c5114bcd80aa046a5d0c855188d2e7e447893f10952c9642083a510f52c0628989a18a2e2aa2248c491160123be14a88ee8d8b3114362468186e60de414a899e892316c4312868113421c443b6876b092211b45648b13182e144428587670ef6132c270842500de24943af82df15320b54128837689231db431287630c6a12443b88c170a161dec2658bcc823f0c4408f835a93431a042d8846f17422e7c312847508e6119c41e886f10da26842858b250996136c43c8c1f0c9a172428c8872974311bc3408817173e09e4239846710de21b428584df174221e262fc42f0c393176157861c823f047c17c4c5b8baa17ea62cc2450d910c7e154831e98af176432c4c5597e214aa5c1c0ad17051a063408b0196022002362c68d1242052c18e835a8d1b099c18d83588d0316c4340876d0d8a1a32627c989165930ce21c852497ff0e2c0d1852a8d8b1b143bb867715911b163b487650c4a30dc31986350b0e15fc2ba849109161dcc3b886e50cde1b14619877b0ebe2cb45ea8bff0552060410082f68d1b1d8c3b4870f0eca18945ef86330c6a12441f4848b0ee2313c3bb866b0ef60c4c346835b06b2157c5ed82771241313e31286330afe2522340c5b10d0211bc43a8c4f0cee3062629c2a91445313e426882b0e72189440b8bdf17c2311431986350d220fa462786e5091211e4437866b10f231461898a64989f205c31286330abe1a3443c866b18313136191864e8b27164c1e686fc989730f44434c498eaa20e44904c478e8220bc4904c4584ee310e0ab83609883145c3864c3f8a2e254261ec517166130ee44988870cd6225a346c3130c9d1a062d8868108de205c31286330b0e1f342bf88710c6a30ec24b886f0cde21e4233886d0a261a345d388729877189431985870afe21c42ba85850c6a21344158c330fd211cc437849f0cde11e443c832314c930e623a883c8e77171c327468d8e76213c18583230fd20b7c1b78b11149d127e346849e824f049c17c4c37893216143184c3580fe17f2619c2df18630adc0de8c2f836a1c7250fca1f0e3d30b60cb85268d0317b4317835304f21a0433d846f08ce21b426f850908260d642fd830b15c130a642c88310e8a24822d8c5b1185130ae13a879e98531ebc5e4c46f0eb51b862e2853683330b7c1bc8bc906e500b60cc8689005a1b820ccc1990386079a613c2a9058d30960ab868e984700b40d181ec8b6316c4610c77908de21da60ec14b06b5306e0f6818303d5304e0e881ea85bb0b740f54bfb85be0ce416a4a43948610625f2c51d165d2f5e43383da8b632fec3b685b10c7d2e7e43a847508e620f449f886e972b11cc4f04b7984f20d622d8c8010c86306c43c8b7910e216c43e68bf5102e19d460c4b798ae2306c43c884d0e722de43e68bf50342205c609852d0cea19cc437887517ae09c42fe8b9517ca105420b838d0da61a3a5bccc1b10f215c4426882b0e7216ac2da85a110ea2f5460e88170cea21bc5eb8c1f08ee2e7c13d8527109a20ac0cb81a316f230043f44c1f909e0f6a60ec62b06a60c4c13c867f0ca217f426584130a11306e3338c1988e621ba5fdcbfb0c7d305e5648b23162527e660789f8982b107c2864c138c560c94131864f049a079a608c5ab0b6a3032607c5a30b5e303643183da93f3224c42d89f8981709841ba4c0984e209e43e14bfb97f62c02603c32b06521a72602c19b0a4d300616f82b697f711bc5fd8c00980703f40554c018ec619d45644b9f8bfa2e7c20b869c97ff0c2c191875f05be0adc596818b05a92fee5fd87770ce22b225fec15506b5) (ReplayFast.packedGroup 6 0x4360048209009e0a9c08642ff8412013c00482a785fe3642086c9950012082402789d9054e25a408681ab135e08e40798da0821b2764027810d0f4a0a9c235c2611af50a9e1048d90821b0a9c08689d8854f08240278d90821b26540048209009e25a4153810d04720fe4051811a821b09840868197166636ba153c009021a26540888209009e364c4b481e107f216b41f78875054e1ddc522846b16ce222a086c1e1132a04440048209009e17b40d882310472098415383f907de0af41808307021a028c5228d7b0ec6205c5b3846b103535ee185835896c707246bd499596c626526d7c899143a1fca6d0c3f90231367e18589d894d729ac32841b396c606cc6cf8c951892227a6cfc209009e364a0d9c1b304120c040278347135e0c2c5738b631b3e32546c94d9f90462de43dd41b396c6082402781b31b3e09840c78b630412013c11c8571192a228c2fb85c90a36226a6cfc237192a16cc44a4c2d8afe2bea4d7c00914ce0a444d745b3846e08c42b88c2c836706cc2d98238966708241808307027a013c0048b630e062cca6cdc7b304f2222a6c9c18f047136460c78230809f2d8c0274c958b6a3252027c04f13292cce11b85ad166532660d888f482232d8c0888c991329291612982ff069d044628b82091256291421f8111060d2916104839907ea063c5224c99871e12f421f4bcd993218f25d2c3230589247e1e9891e96c703d44dd43f19b360fc24d9c3eb088122fe30a83ef0c1d0fc61f888bf16c61fb46c98dac917f26cc1f88297174a1c843f3896d0096046445f80f50b5a166c5d54ad98a4231e24d9c3f1052e1c843f38ad9179a36c41b78ad7027a26cc037810f1b2209641184bcd85d61e8417683f1174a364c2484ad987e22e9408b8d91056e0bac56c49b39b220ad21f8c3f1174a26cc08d8087179a19dc2884bcd93661fb45d2846908861fa256cc7a1174a02a4051849087e30fc44d9c0a901462b643f443f1974a045c39087e707e225b4079806f13662caa1f8cba502362f341f883f707a2045c07d813f1b4214346cf4da18cee367e6cf87ec979b2e945e64d9f88d2111c3f44ba59b5e19dc0b98ba5096e36cc3f3872113fe0a5c1508da106e60bb43af8d9f08de1fa26d9cdaf02e619dc6cf87e906f20bb456c4db18cda2ae46d1815f13fd369e6d382bc9b5f1fb46cf8dad88d21fa26d5c2ed057136a6328824f0c99369e0da8b2a9b3f2e942598d9f0571369602d87049b470de41b982a1133d368609e80550229367e1768b5a9b3b11c43f14d9b82d605cc5ad4ba58152028c3f4875f1656366c6ce84b71749367628e8baa9b37028c3af80a90fd2129c5d24d9981ea0c0a6cbc569060136562cc8baa9547008c1bc837304a6022c5514d9381520af46c8c1b11655363e05484469b1b225c18c87ee9b17162c6c4c4930c6d361e59b83009b0b187c67e89ed0c6a162c24489208b4b16942cb8bd68d631ac40ae4cbf93c6288a624c5ad0b362f5a58fc4a90c75133e1be84ce818b002406245c180122c7a2dcc5b907a617021cdc27d197d0e0e1bd8382872f0e5c1cd4b6585d623022e3c4090b8d1a2e00f868a95cb101c57244cf880e133a434c86918912c7e1748b6492cf352c4b342af8ce618fa0ffc2af03fd167e2cf8b1e917719b445d4b91981e2e424c8c05f1321360e0548b289823028c5964c0f8b4230425f6c59d181d24ee5f6893a9b0319cc3224d7f8f960f6a6bec7ff07b50e9e01483a6875700a41d543a980520ea258fc1b3163d1b861d186e09af709e40f34d7988fe13aa6bbc5a10c7935d60d8870c9ae7017c01b8d71818e038a6b7c86b07b535b64ae870c88570fac2154d6b865e0c1c0c682149ad301fc03e85f88d4b15c465844cf899e13343524d678b3a18f26b2c57f0c61358e012802908b1358637888ec9abf0cb416a4ccb99fa332a6aec6f116590e1e4bf877887070e0c1c388ca9ab70b640a082d49ab316342924d578686196a6aac95d1551354e4ae86cc95730de41b8833b157134de1e98d369aa3351c16c4d4f92ba2cba6a6cabd088524ae49584449a97009401382d89a93065c15d4d47804e25c26a2c58713d9350e18d85cf0c9d35060f981d3165934fe30f8b9c9a7b06b45964d3b929e0ada69cc95d166134de1ec84c49a6b0adc699c1ad139134c615b8d2f835a1c72696c1ad0e1934ae15b81ad165534a60d689509a4f06b45984d2587ea0e72691c81904ea1f3a690c81704ea1f3268fc81f04ea1f5268ec6cb0dc9346e19683709a3306b45974d178afe1dca45dc33b117534560e989c89a27074c5984d118aca17aa687c3cf08161034686c39d0775342e01d81fa9a13076416c4d0783e6022c0fb4a5d8c3e2972682c78d07b5340e206840f08b51be637c800a9a031044207865899ff166c58f4cfd8c4215e43194cfb8c8615c42924cf9996210fa67bc19103e10b6e05d82da99eb11cc3b04ccf891e333a4b9c5d912e533ce2bf852699e32e8c2204cef88ce200a676c0e5026a0382464c5ab119133ae2ee8ce6957305bc0af806e93f72ae467289fa99d3166431e407980f201ec2fe4ce789be19ac32c4cd799c6339c31a86370c42164466b4ce78912124c6644ce58bba19640a2865a99c718842be863299c315fc4f64cdf8f8216344034b6b84fa16145b5468b838a070c3454cc1890e))) (q (q (ReplayFast.packedGroup 6 0x1b40358647069e077442b886315da190c03589b106062c9c34282bc93631ffc15489b111a52bb6207841106160c6443586650cc1234e469885294930c345fe46c593b21b32305c86310ce36bc43588570c161ffc1898685056e0b8c6d9460b83ba218c39b806b00c618f430586851b690efe036806b07ae0c041818215164e063415e419190c60644431821d0f961b143d681a1077d1b1666b8862877f2d7c5b085490aaa0efc42f87ad0fce09b450e446b877e2d820c8c85b0a9e2d7a020c21d16a6215c02087e710521ccc200846b10d6187c18c8a0b0ca2193c4f68aa506b6157c12283e908f22f6c03e892080832d4c10e8d2510c6077403183cf0d8a1eb42a8855505c2216c41d8a4912fa1f2c0db82bb15da11b442780a70082014c36681f1032208d2576c1b700c6028c02086cd19ee08ca524c55110b60a4c4be87ca8d8b349442b886310521ccc20083d507ae0f3c319863507d211ac4358dc1109e126c2458d0514921f2c67186c514fa1daa524c86310ae349431a84871b7e11ac43583e903ba20a439984011b862924362876b01460b8c5764dc38d1a349431a83e9090e215c414873308020f541eb840b081e0f3c5b483131afa370c42d85790d8a1dac0b685089b871cdc0358063037a36d26e0c68d1a4a18cc31a83e9090e215c414873308020f541eb83cf1b8209dc6e1831d0d221bec65a8d05199e24842af8a4909ae1932524c55f0af2216c2a785451076292442f4dc38c6a0fa44148733080219443278b690abe2b926e0c40b081e0d840a385089b7f102c20782610c160d840a3850c88d70774431840b081e1044335861308d619825a9c4ed16a611a45b0884f1b7b029c6ddc2e3057136ce1ad81590ed52d4e5a98469109d2d4e10e8b5307aa0f5c1e78db31b760d6c0aa88f51a0936ee4358da1881e10446d04db982b61a426d9c21d07aa01ac1eb83cf1b6634140aa8a5f06b635f41858aee9b6708743f38db30f5a1cdc1ea806d00d6018c1eb83cf196a121c31b863513ae189431186211afa36e41858301031a2cd410a4db9990e20a4399840106b60d64511815b04ce217c49085130b16216a6dacb35046536ce43184ed19af15545af4b5389da0874431840d081e2d7c5a98b6108aa15242aa83bf015a217c3d687e706322e960e482ca94fb0b8c4d5421d83ba218c2058411102a08743d68555053a184c33b8b5e87df06dc52d421d902a0774431840b0822087466b88570cee184c1f7886714fa19021f7c2970f9619dc5d2885b0b1a0fba5d2c7e70a8a217c0e48ba499af20540ee886319ae219c339863c99af13b46d98b6110c6205410e87e719ae118c42982ed1a0602b4165830b06de034415c4db3843a1f9c0e48db499af0a5c3e58ba50392217c2a28c6310b52e9614b87cb04c2079c0f581970342216c2a78a15107600c43b548d3881a103c469421d902a0874599c6070ed52bb615a868583621b32303c40d081e2cca10ec863077e19dc10e452f881a103c58143bf881a103c34241ef81462fba0eec1dd0a5e07bc1df886303ba181c2b883d5181e0fbc6244ad58a0e29f610e84b115a90a8e548885283bb07bc15181e105fe15c443183d500da0efc6078c4914fa217c555851b1b72077253ec3d507ae0f3c319861b0c4a34946be87e70602298e0e48a628b4f15c44f643bf90b615c446c87ca854707bc0f0857110c60f5403680630b4e2fb43e58867077e20541518a7d1b6609b44148733080219ac42b86331a4a335c3f343bf93da21ac3368aed077d1ad62338b53043a1daa342cb0316a508760bc8ad083df218c10e83d5181e312417f81ef0f5a36ec3f385a710b62e9442f821b0ae220a420083d507ae0f3c29386330c36189431186211afa149431b801707ce1a1435a81a70396298c1804dbb8ae236e63198d2587aa0f5c20783cf0822189430f8d7d14ea21aa1f7c3ef0c6507be431821d0f5a07bc69243ef8c3e0fba692c2930822102c30a8555148b20ec206840f08ca29120f7c7ad10c608741ea8c0f18920bfc30385a7052615c40f783bf918a1ffa0f7c1b700c608c44b781b710b615c4206840b11ea213c6928307021e0ad40f783bf14a620ea6dbc2e1118136d642f851b0d99025e04b82c8843b08743d64db393da21aa6d8c03d12c136461398920843b1f2c10e8d909b430c2c3314d9187ae0f3c2df8d0f8a2e1b3210ec86305fe0f541eb89f91a1e36446d087e7102a1ffc18682a90ae236bc10e4da18ae236842934daf8cca34026d0c1971b270b8415b421d90d618ac17b8359043a149a6c8c1110d99343e03583071a1e19cc31f82eb164e0ae2687c3070602343c0d686cc9a1f01b403582bd056e2c9c170863f0cca0d3a5d2c54b15550bfe03683d705fe2d060ca821495ab2b5442742ff96820bfa576c40f08222bb25b3c2ad015e0b225a0c2090d992cce2338a4588a6214a4cac84f08da343c41d496988a62d4a1f7cd0110d50bfe03683d7032a0862153c2a917490446175895c821b146c027c0090412013c4ca810d16820a9c6cf8110854f1c0c2d682368223013c104810d167e26540d9862f02220bfc0d88231047209841fc83ef0cf60a9c4b4887508d2222c28889af828e0d7a4b4c96910f20d7c0a3811b0a22028c56449698c3e2e74439835f08d2051c2888888854f207c4128d3f1041) (ReplayFast.packedGroup 6 0x18fa6d9c10d16511a9e32185ab0cfd1a0e34186a69b63017c09b804301b536a66d486c90c9915866ba87da824f049c2b04daf88d221ca6d1c46d0fd1343e687865c9b4327645964a6d94da21f26b5c4711079354e25d8d258a320f6a687c4e700dd340e0ba816300dd340601c80e499ef139432c4cd78abe1752657c31504d60d6264ac0d308ad30d65b087d096bf0ba45af4bc18c1a024c3074bb395c217e25b0c5a107b52d7e6a586c50899263e0e9898e96a700e40374b418abe3162599c81f0a3624f20b4c1691a960f5a0d9c1b316592b562da84c10c852b46272865c957311bc4394ab18cce1962551c46f18712a66237886c951b0d0c4df419183222222545c6650c7d29ce25d83da94e310d4031806a949f0eec514c38f07b5281e0648b5493ff0e0467d49fb897612a46b749d58cde26fa4d9c9b30a21270e19c833d0185269625a89a493770e541ed49b58bb20f6a4d2c5af0c75267e23787ae92db11d43d4496999d60ea24b3c4b11155257e2ee85490c1923e6237886e85ff0bfc3fc48eb8f6e146c38548e18a36358c00548d388e62222467c46f10f1231e2f0806e917b0ea422948b390de12e43c7486b8c7e16842568c1e90cf25543e342ff85fe1f0a42fc5131b19216e25683da90af04345954853821a1c32020c04111650436020810c809f0104027484f80822a8a414c041151920560208c948fff010455c47e78082368a3e5c04111c106ce02081b28f5b0104657478d808227ea340c0410d01076e02081da8ed701045034737808228a20ccc04103311cce0208bb28e07010452745c1808217021edc04107b51be60208a708d9b010454c46c580822a2a35cc04115611ad602089c28cbf01044cf4547808223aa230c04112bd11360208a7288230104381440f8082259a206c04113fd102e02088ce8803010447c43d7808227521eac04112d90f3e02088c680df010403743bf808222f21abc041021a002a17fc041021a24f2151c1150236120407d4257958a1be20f2cbc103c9077628d89508323146c598410f890e22aa036c519113501ae43b879b097a12ac5eb4063897e12a425d8d04808301b403582a3102a018c1df87e700820d343ff8401061a0aa416380ad0c561944681844d10a501061df81dd10ce01b403586430c7e0104087834f0d89043e0ee88670cce0642020c2ff021e0bbc3b5857103ba219c1e78815008217b41eb87cb0b7609d412b886b0cce215c0ac835684af010440a87cb04ea01b403583d70c8e0d3c180825707aa242c42f43d58a8e0bfa087c0410bda0bfc1eb83cf1182043a1dfc1dd10ce01042f682ff07ae0f3c17088c10c86043e15b81bb0b75018e02082a3102a0bfc08787ff00c61f2c13a835d0fce0b846a9435d861a0d62031c2ff0546043c3ff8063109e205446082e105de1f9c3b58461061a0aa4469410f80c60774433881505fe01b4035840f08220d743e588c1036e043c17082bd0c722c9c1818659069d0d76020827506b9043e0ee8867079e18f417f83d500da01ac46081b7021e0b8415e84c5164e199c4da435d843635ec1df406383ba219c0208815097e12c43c6885702aa102c206804100da018c1eb83cf0ffe0d7413082750f96014c471440b83ba219c25f878d102a12c442b86390d6a1ffc5fe840f08220c2c189865e86bb102c1ae46b583ba219c25f878d102a12c442b81550082103620687cb077e09d44d2440d85fe01ac0db82bd0d9a2c9c4dd440b86160c4c200c96910d50a8e0ee840b10cd077635a886b03ba205420681910cde100415146b59a1e0104670885a8d0b00f449544018896077435a8814834f001c35c81a683bb07743f38d0f10b601042bf88290e661004319861b0c42188c29286850c6e0f9c18a83170736248461a8360821f0bfc0db873700d6018c15e8b35060e043c11c42ff85fe1eb2555c2f906b2047c31a847b07351a16020857f03ba1f9c414873308020b1c1ac835b0a4a18dc090827d04d60f9c49041dd83ba01046928a4a8a8f151c55542ff87ae0bfc0368b410d090bfe17f873700d6018c59a868585fe1a1418342ff8ffe0bfc31280410c6615fc0ee4a45871214924d8c585132b127431b468587aa01ac34280f8889b113430e4685932a0c2c342499596660f5c1ea83cf136235f44ca804116f22052342cb3301460f5c1ea83cf136235f415e8685060126c61ea806b05ea03ea4d7c5870c651a1603683d7031a1a1410a42ff90ce0bfc2058814932b0f5403583d705da26ac15b80f90d0a181e6b583028817102c207899510ae19d456a452f85da2452235c16b06dd0bfe23583d707aa0f3c185896910d60c4c6be82ff060111ae43389b10fce11ac02082790816103c303876b0a5e214c22f884f096226bc28449b190ce265442b89b110d6199c68049b199b201024cac4ed032125a620784110cc5258634b803286af36841ab4863831e06fa41dc0a305690776687885a80832ccc020873703ba23544ca41dd83ba1eb46d88a4483bb104420581dd10c61844130840d081e114c42984651076258401581eb03da07040cb8aab10be029c0e487e7043b0b8c15d4191881a103c4b44041843a010443381910816077420888630ce2184c1308361028e2b42305c4b90c810646431804110ce08740ee81910c1626c44358aed8cca18f24d8c7e706a6)) (q (ReplayFast.packedGroup 6 0x21fa709ce13056d39fe4ae87089cfb394447e803d08be14d45ce8e78962b054c58a4df988be220a385c0bf18ea37e4385440b8b4619c42054e7b90861e244bf8e710f8d39e61d58881128715544a14e7787522c0c41f4e758efa028c70982ba9ce71e543e98e71836e20ea737c37d0a6d25c66a5846d0ece15544b88d5b0ed634f40f94c118a2e3042736c48b0c692bbe1ec8aee9cd71c2c0c683009c8b39143b04e138376384a72cce591a5f06dc6974e599cb21e7a734cbad06b5394632383531ca1399e0ab869c9ccb06541194e63822612b40208815041608e2730c7f505c21eea72fc435015539765e282b69cb70ae46498c109cb306c438548c1918234c272bc7d31cab145c38e4e53821a2cb271ec4c11c79394626a8ac89c9f356c3b581f090af215c3c04e4d8b4615443084b6d84da2db2725c25b0bd539264ae8c109c8f168c3214e45860206345964e4386160c4c3b083030c7a18fc5e684811b2e0f6a720c24b0a7138fe2da8bb09c7b16bc3214d9199c6364271dc6d3071938e62d0820d046538de6e187929c6b276438a485b90b618f2719cac910dd06ce3ae862f0365381631484cd0ca114b61f3852c9aeb11cc564876c98db35d415b44d589aa38140538c6d112e38ae22283810a56065c6374c6d911e11c4636884a90a7214c3ed4e2999261c3262dc2ef1ad91bfe37f8c5a9c0b13544478dfb88d221e26e2c49b1549336670288aa89ab336426a8d5385de34e2695cadd10dd336626a80e119b1289e2d0820d144e08cc148805281c30bbc0704cd989aa334e2348976997f145460f4ba98a6a334a4bbc2ef1153257459444078812101c329487b85de2302277c2ef1a5506be0d78b2a89ab37ec27787ed103625dc5d4888d0f660c645be80c910aa20bc3a087b3123e222430f831919b2144c443864f09aa333c3198359154a33f41f48c5889ab0c6453284cb0fa2032442a882f0e82247c44485130f2622a443d84d5197e3712454c0a711512ea64bb84ef175222247148d530fa138a6277881b0f6637ec3f68e1786322df270ac59907b52ea6277881b0f6637ec3f68741105e2154064891e93c70c64714497789de032442a882f0e8237ec3f687b3103621bc48f888912ee22b24e6c98b166125de40d831914562b7248fc31915963852277c9e309de029c2228381057a065c4bb80a7175122a64e6892a8b8f0c04715830689df37ec48f85c71152118c27788829bfb118c3e7491f93c6171c48f894d0f75247e2e389e31bf603246fe8e171c6603f452e889b014e110c222891f07e62f5c23f8453074a3672719ce3309de1e6a719ce330192385c0538319125628ac448889b155225fc64c87d49c67144c0648e1709de226a6fec7f5129b029c4a645c793c637ec2e387a1063226e45fe877c869f01841a745c79bf6278c06485c70632385c5fe89b90f2e029c6fe45c7814e11141c085c718aa1fba2e3c0a70b8d38c623188829c2f0c645658e1689df187c18c84ee9b3b11c442445c7888a0e4c6ce44318b8e3294327442d885a10c405c4e2f970a1f32716cb890fad38ae09e80f89c532e7430d8a229c4f06c438a4e25817a115245ec535117938462cc8b909b5b043447649e39c22278c4c6424184820914507ca0f058926660d8899893c736b4064846913c622b258ac27306bd278e22589e3162929ae3158a6b13b9278e18c89e3099627346b549e393c60b1c05689811ad52c5670b8872939b0e944e680ad1629388e12682c494570e945158b15858e2c544f14dad9bf636b2710c9d91655369e0518da694e712a45394e1f9312002a6dcc27702a60d7a623cc470f850b2e0a68db8803b007400f82ca997f0c7c6eb452d87d214b203fc07f0d612b2e0e48cbf15962e9270ac3190392288c65f8ba5116a0aac156812f0b9e02e435486ab1c2a1a1a70ec7c3188e0af202ac11b0c860ff402a468b858a0b1c05b868a9c37215c3df4e178632385a70cc31906261f725d4cba90579385e0e48a23174a22d429d82ad13c6007420485cf06fa134405c86a90d5631c470ac6a104ee2fe2709c1b50e1525ae17480e192d60382708c469102d25ae01e88b9814e0aec0dd892a81c3029c07082bb004a22e24abc95705d225aa707c5b50b4218fc25483da9c1b292c4404e0b80460382700c5551c013826231887c9c0f02fc51c896592ca1b8a702c4a9097637b2701c0a71255380621383c29bff0c2c5be404f8faa013c554494d929a2a926fec4350a3237c42214dc98d1a371c1ad8dc906c137ee6dd80a71bf5367e6cf835a9bf70b8c45680bf08b202fc37182d91bf3062c15b4089817e038406f8089081d37de23188189beb0c2c1ad4df388c61e426f8c0630f1d13be32884ef06b537be28b89c89bdb14541ed4deb8dfe174a6f4c1ab03e20a0c148806e9bcf0d6c1ac807d04ca1ac26f2c5c11661378e69982ba92d724c44c7896a9bc301c42264ddf933a2ca26a8c0bf05d235426eec517110d376e0da8b3090b7166442d4dd980e20f5a6ebc35906b609dc3584dd580ee1ac26e9c4c11add37461d087889b9f05546e54b5380462d4a151c2a3027a04526e6cccf19c6372c372814902a61a426e5c26d06c1372613b8bae9b8f05240a9868e9b8b20146e1c10d166137063ab880f06ae1f6a6dfc8011b6b36cc3e64d538d4e12a46a946a78d4e) (ReplayFast.packedGroup 6 0x1bec475848d8b923a6c5ce44318bda11440008e510e1e1d943ad875d036e38e424689450c861dcc2b885b507b611dc522843087af2f2c3ea851b0e39003e2f6800f00020d6413c827507ad36865ea86511b230d6c1ac807d1d39003e2f6800116f2003a521ce530eb1255e1328d90880700f44ab401b8806006a218c4070861255e4b589568037006c5214d8d9a96393a03fc40300fd219e33888669aeb19c47544a2787a6289a69dc1411b6112460f084909a470b8c15b4cb985de39ca624c2ef1a75304e0048de8936712bc4d947e78cda1f9a5f3c03b1c012f462768d74934b199c4d24aef85da20ea45bc5ab189116962d185a48fcb0fdc1cc464b9c920ae22e0c37b0a5511f601b81f087af0b8c748400f8eb60d6413a8db70eb900062288e5109da0c2c189831906360c7400083d70fba1f9438f8781097238843df8275001d0f5e23e83d706261d84174830b116d0f5e23e800106160f5c3878a2f1c250f5e185831d06363944276864b05d228bc1698a4115de09844a98bd102da17041eb8037009602544e48425155232e43844bd186a6117c6914aef89da192c17482d317ce0d846f086b092a7117c3c8464b8c961b9e6d0875c8c971da413a836100fe17ec2fe85c90b06254a23ec001062611f43b08a7d0f0511f65778001063a0c6c18584511ca213ec23e464993a217f223ec4ed0ed21d643ad84b904f2003e321857106c201fc2fe4001863200043af84ef06320c4c3ee830b0f4238843df8dcb02a60c6418583130fba0c0c0738e5109da11b418c87e50e3e0c7418d869b0dce2ebc35f86970d3a1e8413c87e10c8e390c2e486490c961fc4609847d0a2600cc6c6800f17a1384e22f873c95df006c00f871704f207aa000c00106260c2c7098aee9c8717dc2fd83e30831384e17481e11c260adc4ae8e9111da065c51a4aef85c22bba000c00106260c2c5c6c76105c622de518845f100500061858451000213ee171830105a622dc15b448d896a3a92000c75b1c8609e43b4870f01fa0c6c18c8dc906c21a5c35f815309f6304c236800088fb10bc246847c95df391415b44fb8ed21c3c18e831b0d361b9c13c830b1ca213b429a85c90bee17ec2b883e30c86106425a84a509f60eb465c83db07521dbc22a80c115dd217e13e81d182a60d82000c033000207445fc445188de000e001885f113e3a5475b87f5171a1724654864f0ca6186c26582c708a23acc4414eb78006217c3bc8e0785de381c6fc4e9b8ca632a430d8629058e114426b4e958ef20c2c18c88618fea28bc6fc485f88de217c430874d16d2217c3bb8003152e0c2c18c8a2f0fe52da630f864f1ca213b422f8359048a2da2744c46d108d217e42f8e8893c70a0c037485f88de0c7418c80030c8e278c4f68e950afe217c3f849e3863a0c2c74a89ed0afe278a74acaa5091632f430f8c371ca213b42e48e6f17b22efc35186f308be135a749c15704fa0d7a744c61f1d12193a747c2ef1ce13a2674d86329b4f369c3c04c1b807a3a22226c2e905a611324f1c45f12a60ba451782d50d7b075c43f400388de000c3dd889f0ef21af45bc49a388da212235ec30b06321fd4171816985ae02fc6fc40039346000c44c846f0f72144c3bb88610e9a187c72884ed112623ec4bf87990fae05a435bce8f0ca105a605183130632202c3f982e3154a121c0b4400388de268c00187b70a26187c59e86328007187c4d18e5104f2278c5ec83590a4213b418e831b0632187c61b8d4511f609e41b08aa5197a122c6ea81eb03da306c0e886bd0d6e1a8c00181a89bab006c6ea49e384f2187c47d8d450c3e18cc5058aa506b215fc3f7848706261dcc3ca87d305c6201c0518168934711bc4d1864706a619ec7288e930f761d4441b8865113e1de44f182790b921fd417185fb0bee104c1f1891713561f643cd8dcb0292054c0a3868d194a2efc265850e9d27268c30f8e930f721d3443088350eee247c3f988fb14fa1e62749c61f1d263a543d0831917393a5630f89e31a8a1efc5e588fb10ae1f72749ce930eb60b8c6a289170f3d3a4e2e4861f1ca213b413c8e9517b22e746a188fb0bf60c7403f8360934711bc4d18eb70f763a4c44f4eb79d6e33843dc874d10c220d448f87f29d6f1ed43a2883110b2247c3f749a39346227c3bc82e3159a070422f8a251105389e05180de9c1b0adc713877e9347187c70689a30eee0b8c04480a311f61e624d1cce10f6a1dcc5bc82e3017e268a706c61f08be383443e4eb58ace147a759cca917060b1a733c14b1ccd2d862528b611d5d3ac610d8eaf8b7615a42e34ead8b5e35fa40ac8150f8d3aae1858e1906060c0431f863d179a12042b48baa9d5318f431f8bcd1d4f1664752c4a507b53a8e13681a114393a862528d049d3f12e431f404f809e1e5a74ec1250d6130960a58c249827306c6094a2b9456220a74dc5ef06b1061617b8185039d3a661bd85249d2f00c40f542dd85ba033a521c02f0062290a74ac01b003e07aa6eccdd919853a4e4f187f49d23396415b4e8f8d1a0d6c0928dd6815703240554d0b8aaa1dac68581d503e5342e2aa876b1a1601ba746c1d303e53a2e25a863a9d1305b405180e4817b02f422b4e87813e10ea200c3ab128507ee2aa803d03ee07ec128876b080202f40714c9f84ea327a742c40101c53a0e7038e8188be)))) (q (q (q (ReplayFast.packedGroup 6 0xf241e584d717fe219a515c0010fe6276c3df471f9456368438f406d80da2f5a6d0c4ed1ae9364648f837d173535d600e84070d1a0d6c1178dd68e3f101c38f8b690fe928ae2038dc5106e1d443fa891f113611b4424845f1455219e638868a8e17013c00087771aea1de4387876916d1122e236884280673644019800f009e3684433867100020b8c1ac835b04c2051c2368dc7127e108c2528aa70aaa1524385845f0915371e3d48d5111f936b62cc8ea090cf2df40008dad16fa11b44334dad884619c41ac835b04c2051c49f850f094a132c32985c31c22184a6d0c00f1b2200041718e2d16fa1ee46a88001152d36460198857809e000442b4b8d8aaa1852521ca5304460e12359c2451b210b4e327835906b6091403e8bdb02bb0a04359815c8067290c171816900660b4a521c7790ed21c3c5b4800f86160c4c18c800f0eda200427d87e8801f003c18c804f0002290c3f9867106323aaa521c3130616290c27d8b8c94870004007804f10af35d43bb400f801e013e323835309aa39443b6400f86320c2c007804f0ee621c43f7800308021ed40b4c2e3006605a2027c04f0c3e290c18c88570fd218cc2c68dac90af187c18c8da11c3225fc3df88fb10ad261e01e89869b430c2c1718d4b00663682521c76d0ef20c4c3b0897f0eba37145214db19b8a1de2007c00f1086368e2368870809f0c64185877910ee1fd4171803302d2013a007c319001e0e1e6d187e2801f0e1c007876d1b5b1f346c9cc691a45003e22f830b19860b8c6a58033001d330e2368766870f0c646c98387198625fc3fa4cc38616330c6a58da188be003a027c89b08621eea007c313061636843b7888305c6013c0074da18ec2352c4014d9392fe21da6a5c2e31461330e01982e3070d072e16282c7039a072c0584cb7836e0bca635c18f155130ae514843e97b30f6c5e5c51d00152f1e45585150f952f0e64c8b30807f0e4c01f4bbb9932002a5d0c5c9193d2db62c58ba0968700c45b64b41888e2d0c1cc4a798ad20c1a520c39f1955116e22d890d0909283e4f68aa507d211e45a04a09891215f2502c1bb1b2515f62c8857d0dc928062af85368867135c21986f293e3324c59849d1821a360c51e48e188a623841d440c5818a002a4b8c91b0f2d21ee48d879890b3162c66146fb84d63092360c10d1b051af613b81d088030ba401e8a2f14821002305c5ab0c151a5e24e86c883bb077444c44398f9a36cc3c744039ca61d8219fc4bb095233a41ed40ef87d203ba169c45f05a6146c3718a3913910b4e74187b682d32e2c0b4889b08be11b444189f11091079663581e682d32e2c6e28169135628020b4cb8b1b8a187c72884ed009e05a442c869682d3187c4bf8d4b1c3e2f643e0871b0871013e6e28e5109da013c42c879501460ad40cb8dad0fa609b45be8dcb0d1a0c2c18e8dd503c9013e6e2897f009e0ae40518a0480670b4c01981691c0e1eea0b4c2d300660004728833f02d21af42018e7503760aec0518a08880700cc0008e5100060cfc0b485350d8235441d584030d8211b473d46c18f561c5c3d1831316d11af616980330d790cfe29a862b0c3e0cfc40644038aaa100a0b4c6bd11f61eec406831302d11af629a8e5100020cfe22f846d091602fc6a88a311a961ea419f834116a63a12245c7b1107e00f473c41699aa211b473e4033806605a42458bd90d1a3944276891713561dfc1368b7d1b960c2c18e8dd5196d05a601986bd0c3e245c3ec8b7d061605a235ec03311f62f1a245c61f09151a5e3a2880708730c4c35b4033806610e44d58794887310e4245c9ab0f3510e621c8aa4803f008400f853a8873348c0cb84390a5500ce245861f0ea22194019448b97b223ec3a88033912a372434b80330fb22f0c691403397fe06841368dcb070a07b40a9803285a7000c3bc82d312e21d6a169c61f11f61d643b4870f1ca213b431a86b70932122c1698e5b0ee50b4e189876106160b4c3b287690e1e318c67e8dd90eb91aae0ce8526891b053c6308c2b06c10006237800088630b84520434f8ade065428f427d85c2257453c41b3836e0af202acb530779003e51882d50d7a1ec2000c5ed00023944276843100aa06cc00789ad0bda000472884ed086236c402a87a30c561c5c3d58da0801f01543b0800f0ebe17b422880011b623944276843103661c3c25c82a713ba2f545dd834f04fa1aac1af41b38f161c4c3c1862b1b4101562f68451091a39440d98647001e36c41a989ad00a91aae4e8887a80ab12e40b680a300aa39ac15e448d8bda00042188db10efa06cc4528a44869f1da4387805b0d221a8436086fb0d5612340e7800508be02e20d9c5ed08a210c43ac81b30bda114421887591ca212e4387834f000213b413a835f0c8615c42fb85cd10f708bc03f85fc869f17b4000800f08621e044528e1a845f04845ed861b058d0156051864302360af408b822f01e60d3c02a44319b62283c21885ed00020d641ad8caf04ea21ec6d88a0f0bda000400e84071b8e1afc5e5818490f71d843d1887b0f810616154862b030a0a9a6d8c5ed00022de2507c00f0bda00043af835904f209d43d0887b0f7d23ae2e681c5141d10c600785ed00020d641ad826104fa09ac13c8275029210c413a88eb148b0bbc46048eb880e09e4135827d1ca213b43d087170d22) (ReplayFast.packedGroup 6 0x11bc43b87cd18322a344008625077e2a344008c3312f10efe4d7887484b711bc43b87cd06a611cc43783bf1a4228844008361028e306c23784df137e096c1a3894115122a8a1dfc46f10de1fa40648875077e2004154830d14a221b426f8ceb18ae28ec1ad878f028e1cac4c38c1f0752129c22d4c33890e263c55143bf88de21d443783bf1837119c43643bf88de137c4df8ce706160d141a3894100ba0efc51d878e982b383c31e486b95aa21ac31e4c118166220a607c57f10e129662728a5897230d846678b6b132a0e6a4f1cd0713c607ca5b4c195060e2c8e48686fd08ad2c6e65884448b7b0fe42de4b1587c2127a471c8e3009601ba562c2e11a612ac615681a684b70d14180825b0cc52a066078b910b321f5a530c66512a9290e2728456945b109c5164a2b80de1b142f3865a90a3214426f8c5707b6129431f4a05936a18f24e0c9c109be2c8c09b8ab104be0d3222dc4e508b527e61ed85991115276e5f689f90b32224a4dac56707b5216e31e859d07b5130633284c110b62a2a4d6cc330c6d263e3358b1a930f19ac5404943890e275a151c34305a9021604282a291bf050422b472b896e30521dfc3bf11be129c39589b4925b16a4682491f900a0c343f648d7857a32dc15c48c7834a149a433c30d0fe913062d484c10c7521965e6863d0aca0f6a430c56d04b617a242bcbcd1b2a18f2428c5a91d1520de0d081e68fbb1e6c25b888c8f572b141ed4769990a1f6239ecbcd0c7a3a9c545470b8c46188438546b390a21aca395c3bf096e237a38fc66b0cba196c27188c68e1724841cd8c428ca7194c18447078cba1bf6241892c8dc7276459846b79c6a1dfa359c82d0e7a2482345c4990ba1194e0ca8a688c17093c2fb45d18b2218da2e0c3cb19fa248424c85978b1618da2a9c57f0a49144e24c8ccc8797188c736428191860a043958d1c879319c431e863f179a3a7c6d643c793b225421c8c2e11a150b4e0d682bc83f7346415e41af9cb20af20b4c00f000230fc00183cb001d000e120800f000606bc3dd8751106e2194289889b123e05a43fa41af9b8a013c12081af03f6003c00184ed07220f24007824102d21efc169878087231df43cf82d3814628f20fdc003035e2df43d5871716d106be6e283190482003c6d38241001e000c0b485528007000c12081af03f61f640ae89a283f70e4430f81af1b8a0784000804f09da0b4a0d7c1af0ea6235400741af801e11b446b804f0722000c0d78dc5078d06be02781fb048200f44a1802908be06bc00741fb8482003c02781fb0482117c2368d51107d07ee1748551007a250c4c786e2835f1fac0d782ef03f5100628e83da8723090418c83910801101e22f846d107d100618588608723000c6e2831906260c2c120800f009e117c236840107221e04517879088031f74517880287230e443f18a2f107d0e460b6861f0aa2108c01e8c7d12860e4401484010fd62cac2cb84070a11165e25383db0817084c18044078aa2132c26d84e10c9a0f6c3b585c30b2e1842120c85704810f2e205804e84831da4387877916d20c4c0078db10eb21d8418c875f1ca61d741208a050eb50906136831b063a36c43ac8769001e013c2768dcb1baa07b40cb8c110579003e003876d001e090205ac97f10e1003e1e58007016a1e3c007804f09da0d6413c826d10ea278430587cc8797001c02780b50e72213400784ed10ee187c35b40b5800e1db405a824192ee1eba0aec2ef0aaa261a05ac00710e220ac39c884d001e013c5be87cd016a21dc5bc89db10e902d66dc861f0c6633f41ad868d199e162c0a4892080670bbc60d4007800e02d43ca8001112600cc3f7800f009e13b40ae86710972191412087d282bb001c01987ef009e02d400783cb112902d6003804f016a1f4c00088931b8a276c44a40b5800e013c3b980b50f6a0004449874708be11b443e884305de07ec097c1ad11d902d60078b7c803b0bbc4ae89ad0e29001e09780b5001e00cc003804f09da1704000801d080e0d641ad807d02ba08bc30d8a610d61170609780b5001e013c1e3c4ed04830074203835b045e379a097c0b5001e00cc003800104821704097800f0066001c385804f078e11b4338835906b609840a38653084615542e8465385de39fa1e3c6710f561c5c3d3846d0f52108c1e3462988be1ec22e8c93f094a2a9a1e3c35906b62c5413281470292143c1e386dc8b83003c019800700021ee438580010b2b0bbc2c7cd29056d04be05a800f0066001c385804f000604bc27683cb0f760d6c3cd875110ca08bc1778de71ce21f621e5c4ed0791057603e864f17b609140ae43c98c3e00742038a650c9e1acc1ac412f800237143dd812f0483101c00e835906b6054c0a48241118504be6e2812f06b10f1e65283890b1e1492097c2ef04c2290c4248555007a267459740b5801e00cc003870b09de1e82003c04f09da1c7c0038d7500021fcc3c08671097219145be87be800f013c38f862f080e00042768b7d1b7228ac00e8d91000e193c329861b0c4e18a416382c517fe04bc0e286a100b61bdc37e84d70d160f1c2ca8e98800f13b400383c90ca1001e00e8db9080e000430d8627058e0b145ff81c50386174438387050d22052405a835f000e078c2e043c9803a36e420380010d1a0d6c0a486a100b61a7437b87050ba2)) (q (ReplayFast.packedGroup 6 0x3552548c8c90c8e2c8c4448c1307522114548846510fd232644e881f11922dfe43988dd88de05a2464caa911920b844ae48c9903e2374053877515621e5c5548b2311121edc28b814f113a054c44d8bb71b9620243ea89d911920c2c5bf889891bb23746dd8774975f244444d48dd9646222446e844296471c2c6de8dae962b029c385447d98d60ada23dc2e903a611f45af411f85de355207fc43508de117c236816910fe21144c3889c81df2174419809b8c4a0c3415482c705f2047c1ad86330c6a026c23d80ff01dd2ac605480a310e611bc3ba4a9b83622aa2504c989155126ce44d80c90e96119c23a8ab110fe211421f800b071e26cc5048a6b1011282632183070c7e2a6c10486710b7526ce1608b22927f1bf42118b190a1e059c50c48dd88de21cc3a584af09462f62279c587197a18cc31b85fd0c4613cc58a460b8c6a2824319424b86b2079c0f68123049637520a9c89102a6318c3ea4153912226cc0a7815502a605243ba8889175e21cc305827911b9182e4d9814f0eea22440a98149175e21cc0aa8889014e333c67e885d10661d241ac893f093a2374490857f0c1524fe67e885d10661d2431b858b12420c5449f4baf90ba20cc3a485c104ce0d6418a824b0fe2079c0cb8d22936722446678cfd043621744198749136621cc24d86370b161b9434c86bd06c20d6c5ff8243009224840948108936722445198ccf19fa2174419874911ba222424b86370b161af41b0835b048611cc4908775190e029c49fcdbb0fe1237644c8891136607841a9885d10661d2435e8cfd199e24fc40488dd014e1dd4554814f036208241ad82b710b20bcc59f889c91bb1d2c46e493f912233f442e88330e9218945ef86330b1624845f08311127e1dd24d9c74b17761e5a464c671119124fe0f08625014e20cc3198a010ae222741ad83590c6a19ac0a38261090e26cc49f8c7707b6156c2ec860e956311cc23a888912ce211237dcbaf06b61bec1ac49618a4e149400b8ab103951c064b0870097972f2c5144c8587ee0e7263fc3391a9531f61bc837102ea0f521dcc17506f104b61dc844481730b24162812d01710e6e65789b103a20c5c53441d1997a333c4d8892107360742068c0d118fd313607c8304988714ac3e94c3397221f0a614c819183b119c3b14c19887e0e3c2004c13896210fc45583811916199c44b84b119f509ee13d81ea94d70c8c5354bb38c5631325c8c5a11c7d2d6e0538d4c96af09ec1348920963b18842bc86308dd31b4c3744aab8602218432d4a8d884e1852544c3131401283e2b88cf89403187c532864f06b227b42f78a0e848309043b644038eba100c3ac43278c6618d41f48a010b2504ae19382f90256194253ac8f50eb129a6667835906b605241cd49c582aa0d82192c2e11389085e19282f70492193a10ac515042e085412c830294a30f441ec85ba940f0f441ec85be906f09c441b49bb83a6304a36ec6dd0a1d216630f86bd199e216431949af804a382a4b4c81d0f8606843d248cd861a314a43dc7cf08ce1d723e4c4670f611e2e23388188ca7194c65a472b99fa338c3e9470b88e61dd2349c6350c6e189466f465391ea063c0548dbb09662d5a11fc6251555087e31282f7023e0d64319823f043e230a2e9c1771a06135212dc2df05a9032e065825b077e1efc2e9866b0fe609d448d89090f01174e0648b5a877f0efc35983bf0196096c503866b0e550efe12d80cb077e174c23987d08ba71f243e2871b0cd61f5c23a87c7128232bc2e9877f19ba1f4c525857f0e1618dc1f385248ba7053c5c843bf84b6032c1df847308ea23344a0871f0e8221544178d6306c209cc34d88d50d26221c2c685271a9a06940ce809d006a02c4067445b881236942e943bf819219ac26f8457121a137c48d8653029e052c43d878b0f0e1c4c13a858706b218cc31b845b0e3e0efa329c4df06b60d84185830d04ea202c329866288b70c2c1aa8bb28197032c22d8a0692830c5c60e445b8196096c22d84730fa2222c13a88cd06c1116e12d80cb08e6116c2f48e6888b7358c185891f0cb6197446a85dd0bb203a428f88f508b523365d685e99a4e23d222dc1950dfa0c22065c0cb04b60d4c22d853f88ce220a22dc45b0a7d032e12d85e901961acc395c72b029e03243e588f5035a2d72395c36104ea119c44040cb81961ace23387ce81971acc466872b05520c3406582c6919b1cac426c30d06b51ace3598147029e03243e584b3127e240238fc31504ca0d62359c71f0d661cae23387ea8e3f032423389010e7e200c1a383450d6a1dac3c683ab17cd1ace395871f06b60c5418b86b28e3f01c4233873f0e3d1ace67186b30ae216342c887cb199e30a40dd85510a2a14cc58e89ba8d6718cc31b86230d661f2e23387908d67119c24e86b28e5723d40cb81bb035a23a447645e988b60d4c29fc4df08ae358c548853f137e1964466814104be01ba29fc4df137e19641a2856b0a7e17a222dc4df1522315c3e5898f12d1096e237887704b6116c60c45f98a2e360a22dc46f08b61fa43358c1b08de137c3e688750b0e0b84319862510020d0c53a86f114d20c0222dc46f0f9a0d4c239886f0cd621d4690846710da161c26f845b1af6198a22dc46f10561ce442685c3195e0d8431986370bf2052c1dfc3e10e15096e2378c1b04b6) (ReplayFast.packedGroup 6 0xf523a4c00911a90f3e00483ce80df002403740298cd200a23a3c49b0c6d1d0e607887487e31f7c3c083f10fe51cfe07389928017002400545358bc20cec33041698a6a05a2003c535000d1cf629a8e4a869f14d41a747358a6a2182001cd2500051cc629a8aaa8e5b28ac001472993ea000a392c5351d6910c621880028e4314d473b47199406000a388cd0900051c2e56980028e0f257c00142558a6a095236bc78d0005150e2a180028d2f260c00145eb99ca000a0edc1db0005179e59280028bc72b7c00145df9302000a2a0c541000507660ec8002874b0e9400145dd8bbe000a2ebc5e70005156e2f180028ab3175c001451b8a36000a0ebc1d700050f3e29a83ce8a97152c00145578a6a156a2a4c5490005151e29a86d683bf14d40ef45458bba000a29ec53d0005147e29a851e8a33146400143ab8a6a0eaa298c5350ab1115629a8556875314d41d443c98a8a000a033c3f507f210fa032c3330cb501762cc863a80530ccc383895a804f00c450d40258a4e005c29240238cd218fa00cc66d0cb900260148009004a17ac0148009004a14c41e487530012008c0128455014e03740b68715135e0bb449e81470a8e1c64013806700ca0174396873500320e6c3a78dcb06b61c74185830d06321c943868a3d060619ac37e8a19163224aa22ac3c90ea6009c0148009004a2ca422f846908de1cfc3a1871108aa132c26f875714ca0c6439482ed159d0f2601480230012009434b8b2908be11a4237873f0e861c4422a84df0eae0f2439482ed126d1a5e01480250d2e1cc423289b68d2f1a5c4b387470d2e12c432184b1141d1a5e0148009004a17ae5988463136d151e05382ef135d14c622c8b5c804f1c84014802508b200245ae8025004e31d21e4c00911ba2ca21dfc2f118fa0dcc14d83d48497092c1b0416984be17aa0a9c37906e60a541ea411f8c4a292a087c37306f20a841ea40e985e231f2019c65f1a1d001e21380610aaa18546888a2c8007000c44480e91b5d000e087881f01d221cc2378169113a001c001889b0066199c39e863f179a18f42a38b6081d3000c44d88c90fe2054c31f80e9111200cc333889d122626cc3ba40e98006226c087881f01d205540ac879713721dd2074c0031136054c321811f162a0af429880e882a7001c001889b095212ec25f83db0d2e171a08fc0070006226c087881f0b42365c2cc830b1132347c1af40338006226c087881f01fa2ac474f83c90cce226444e8001122221ca001c11f111200cc3cb891b000500ce08f8889021e207c01987b702a60efc3ba846f10e611d45e38844877f0efc0538002877f043c40f80330f6e054c46487f110ba20cc3a48a3d0faa0efc31b849d01fd0efe087881f00661edc0a98a3d0faa23243f8885d10661d242c880ff8e3e3732019c3bf0007047c4448033113218bc087881f10e611bc001889d0cd6001c3ba874b08be03fc43f81770d6a26fa1dfc1e1021e207c31788c9000e1fc40708775029e0d6c1858319113a23cc1df4033821e207c46487f110ba20cc3a4839b006621cc08f897111111bfe2798dca8067043c40f80330f6e09e437f4033821e207c46487f110ba20cc3a4839b08de1dd408f88890f2e00cc23688448dff043c40f811f11921fc442e88330e920e6c000846f16f232bc1b08cbd0a260f2c18b86a300fe1bfa23ec30b058d047e385847d08d221cc40487d511921fc4087881f000e2174419874905de1edc08f879711ea065c1368b7d190e1c7c663830b0d220c0430581fd0c4615f411348098e162a6c637447d88fa28243ea447d823e1e5c5238dae823f11cc24b87750c6e16342388469112221144a5887281df199431d4007821e207c46487f1101203bc44d847d1112234c439846f0eea23ac003889d0cce047c44c88511d011cf6333873c823f043c40f88c90fe20c341ac8279023e1eda475c80908fa2224469810f103e23243f880ef1136249444e89a511d612946f648eb88fa2224087881f11921fc440480ef11a6249443988eb1d0124960878b7f103d23ae44d810f1192227433389c091a7043c40f88c90fe203bc4698ab1014e1dd444d84b111921fc423a88451366304a469c10f103e23243f880ef175d11f6087881f11921fc440480ef11361d2c239847108d21dd44228873014e328c5e58444821f11f41768775021e234a42dc58716ed0ca619488ea8dbb18ac492469784262aa22a3c4b5094a216a087c47d05da1dd455c810f13ee226a087c47d11921fc4087889905da1dd4233887f08de21cc23a8845131e1d2c2a3889d13aa1b7448d879705d61edc419893f10120aa415381c513ca193c66786350ac61a5a36ec4230cee0d9436e493f88fa0bb43ba846f10e611d4422891b0cee24fa4eac74b08fa0bb43ba846710fe11d44228547113a11bc439891b0cee23243f8830b0646202449fc93f0605043e23e82ed0eea119c237847510fe21cc422898f021d23ce3a588f2931f187c5dd89d51139043e5258635021e22424c3c487194d151e4c38547131d181e15c82b706622c9c53c86069777189430f880906662272591c05f011635c2548c49b185927de33a8c8a93430de41b983371051232655488c912530b7c49448c9934221cc237877511922c8c44489f713423a0443949a1903e194c3cb89a11522226c0a987b705c2))) (q (q (ReplayFast.packedGroup 6 0x1e4c36b88628dd3376c11388f50f25089e0058517044e21fc4474227844e221a21ec4530cc20ea42a24227844e19b4005804101fa01cc3178b5516961ba421e843f0dfe131c20e83f90eae1974113866d0fa20104273840d0c2e155463187b28eaf19b419c833d081a030c309865708ad1bfe58689c3148510f6336843d117600cc60c805f09ca290c47f80c28dd3063c15e46d785d6291a2e8c3df071a1ba420c4227966201cc5a5804111161f442c38227032e376c2938886844f089c03987710f2623d447c44d584e211bc37f4227875a01043e8888b0b0e21544178517110e07be29285270c6e26c459d8017093638ea039cb311bba01043e8858d00e6029c43780a30f26126c0f7407380e60bbc15c42258eae0dc40ba865e83df18dc02040ff917617ac20686d680e701cc3c980ff1b56206a07fc1ef0fda1ecc3e8804110aa20bc3a080ff093a1742039c1ef0fda1ecc06487d110aa1d0407e8227103609b426a8b7d1b961c7c18583170d620c0403981fd17e2089226ac7d104da07bc3f6835d1009092e07e87b310aa0ad40cb824a844f13543e8804105da05ac5778757032e222c2c382710c661894402822703fa2b9a26ac041111e187c26a87930c6a0104243849b194e21ba43fc0410c3e1f444be888689ab135417689aa83df0b8c0f782d9017e245445641ef9a2607bc40d82e30fa21ecc5c081e483df1f4402082e303de0aec69387b31bb6318c44341ef83de02fc44641ef85c607bc3c9887f065a0cd4402878d01be0104053897b10dd223605388ac90ff0b8c16b46a787e60fb41e2404f8ace18f2020c041103622343538be31116255402787d09083226c2d4c1630819013e2d487b30082206c027886f15922104443888d0d4e2f8c48288d88d4f013c437804110361a9c4438ac910830bb44f846a78b521ecc020881b009e2dcc3e88b8710de0bb4564404f911a013c246c63f0c7a159c539404f891a1fb42d487b30082206c4468be31276013c598448d8082206c069c9291661013e4f4851a8083223402087d10b520d4c0698805009e12343f684d514c2366c1ae404f81a620142d4804f00821f443d98771139a223405487930d4e18fc25d84a9186a18f2353cbb718c22faa069c04f111a01043e883530b52034c598898913b22114179834309521a9a069c04f00821f4405389cc809f01043e889cd00821f44437846f0ee212343f685a9111a013c4478a611b36028c598898901a60d744028209060e1bf422b88ac891b0b8c5c34041989616a43d980410fda123442081a104da079c3b881c110fe31d2420c0410fda12346de877083cb09b40f28b7c8a87063c005448d80821fb424685a900f61eca246ca7d0ca638ca03dcbad1b9501061a9804100f6223c26a8771175a24da03dc0410f2622342a188050b521ecc0d0852104da086c3238841143a246c5f5848d00f5246e323888d0c7e18f45e68925123612a42f68eae924b34dc26285bb08fe17a62a28658808316a43d981a104da287444683530b520b042f484d51082191c06487b300f61464020407b834209b45f585fd193e07b40f3857b0a5201ec1d7824d0baa004438048418ae2160c5f4863c8bd30d4c3b885e785e611bc523886e8a8722342f4877108de21bc2a189971759150e2f487710b521ecc5aa844b114e222c154830d14460b044468b43126e21042f3888f17d615242a145e98b521ecc453888b05520c345118353111a13545f485450cb214644468be90c8e222c545891b00822f3423f84c48b53354c3b8846f10de16a43e88bc30ee2249440d8bad124a206c3a485a90fa236dc1ad830b123e1c641a783008b5316a4492881b0ee209d42f48bad06c117a63b8846f0bd221ba135c26b062a0d7a2d4c5a916a924de18c835a9237222c446888f17d62a2c31e8bcd095227e22d4cb310ee211bc43781ad11ea1dc469c82e10b522da440245a98f26249440d846f10de0bd45db888f111a2fa4445851d14e618ec2d4891b13f124960888b309237139452c89eb0cb9244e1d28caa922329cc615419383260b52479c3f5087d23ae4f4851891c706ac59848d5862205241ad48d384ea2ed445248c9861622921a6c65b0cb2183c5e081450d6a094c362834c913b00dc071489b91320dc419a878c91330b9c1b9837905421b32020c0410c7d22462e48b0086d327a458042db85e20da416d8774911317245d9487f817e22b23a5c74b060121ce1a78b3e90c302cc4ee485d87521162428c37304a204d4047806e9067054c3db81630e051fc63f88832908b082408685c69067159c4a88067164120a610d85b88fe320843f8852f103f11cc3bb4809987e224a3ffc9d900151fc64458be319151f9e25d84a91819002600489a0877f00241df41538012054a087c009021d03a600480e88067002401945d38012174a3eac0091c3d1ede0048c7c8f5b002447147978012278a396c0090e59031600480c4872300241c8435780120d5a38cc0090e311e360048d028eeb0024414476b80121ffa3abc0090fcd1d4e00487ac8daf002436b468180121a020edc00903b51d3e004876a833300240cc473380121cca381c0090e051d2e0048b348df3002437c46cd80121b32362c0090d891ae600486b88d6b002435a465f8012197a208c00908211b6e00486da881b002420643d58012) (ReplayFast.packedGroup 6 0x2d5a193c191064d087e0c8821e83a306440e8495f832229a242cc19110b108fe0c8823e8afb06442be48cb8322232a140c191050117060c885c0839706440e549578322399a4a5c191184924fe0c889569187064446142cb83220b2a494c1911bad1ac60c886b08d8f0644363492583223612490c19119950e0e0c88382923f06445cb491d83223322093c191024d246e0c88c0691ff064449045938322164a24fc191093d0f360c883cc8d47064435146e583221b92348c1910d211a860c886a08d3b064434e405b8322016a34dc1910d351b7e0c886de8d1f064434748f983222daa058c1910161011e0c8804691c7107c28848db82f2142a459c17b0d9922660348b6e8cef19dc44c42c3858614ea456c42507791d4e3a987328e6f06c467f87368b3f167c39b489b81462c24446c0a315b610d42378241165a1dec0d8888d0ef2398c31f8bd1086d22364468571014611bc596810d111f23143b0488d814611bc596810d0ec2223444d8779111e0a4c3bb85171a2e231244dc1b11cc6190a447c46f014610d43ad888d04c22cb408681b106c2051c2488113032a08e2446c0a308de2cb40d88e649117137c22946f58376197c19d833905d62ea468346e183221bd437986d10dc21a8a443c1c117f5071e0b3806e832306440e3487f884a05ec020486f85c206b40e986f11ab61b343ba803b03e1035e06b80d10575215626f850687770e941dd4841874a14645508a28905f108c26d83a50a32293a40dc423014e0bb40bc80df0a22050c251840d154d04ce251850b0016110c3d98485014e02a409980f702fa01bc1078ae6900b128c1ed47ed883e12bc28347d1915612bc2518dec800712bc25180028f67142c048850680bb01744884793896a1b8a3b8c4230c2d1d5e26f8b028e832c0400746ed814e1ba625884428dc712941ed46af896a1294001467f89be196233ec4b10c7d1776037840d0bba185233cc1790a2106161918184842f18ac10b412b8c5604aa065c1e1019508be091822e81ab0bc406a467785ce210233ac1371989002617280088a6b19b429a45d380c2174a338c4b1116513b627686788cdf13b433e417f89da05fa263c4ed098d131627684c4898713b4261450f89da19fa274c4ed09d1010628780408a131424020450d8a1a0102285c50b0081141e28380408a231444020417782ee01020bdc17b008105860b0804082cb0594020416782ce010226dc4db0081129e2538040894b129402045058a0a0102251c4a3008105e60bc80408a07140c020442988520102280c5010081109621280408847108c02044fd89fa010227cc4f900811386270804089ff13fc02044e389c6010226ec4dd0081137e26f8040883f107c02044af895e010225bc4b7008112d625a80408837106c020466b8cd60102259c4b3008105b60b6804082e305c402044b989720102333c677008112c625880408ab319c402044378cce0102204c66f008105ce0b98040880b19d4020434d87f23242158c5591421089e1ea8300838f146c3764191880a102429b40d39a4221d203dc51d001501ce4c5800a8083064461e8887044e034c40d807b0f66071c03980a9014e2cc43c98771029e0d841ad8267061601044ec880481a7089c0e380d3014e2d540e387ed014e01ec3d98a4117350106020807b0f6633f466786bd0c4a23545b686328497247462a4227939a01ca0e3c86f0082089c4028073038e126c71b41c780e6089c4028e37038e222c437824b103611bc3b8804100e6215441787410c6e15fc443839b0fda0b8c48b424b844e2014125888f00e60ccc371424b80e6089c4028e37008237144374227808221bc0398227103625ec3c98e3305da1abc41d422780f6071c020886f1b36089c3f6824b12f61e4a125c46f0ee20b8c03d80a30495089e0208855105e026a0e3ce33038e1e4c43780a300f61ecc020807310aa20bc3a08227100a189431a83cb09320ac451e888719fa2ffc465819b18ba10dc29541c7808221bc24d81c7154a223a0e3c86f0082126c237877115ba0eb407e85ed00f61ecc03988550e82191c456845f12f618dc31a89d7100a15c4310822510361af41a686e91a961fb45118317062a116c0e346e980f61ecc185834314461fb21a6c5490a8a1ca41a686fd0caa0c0a112c29705da19b4112428385220a0c03740d58f1a075406a896283df15fc0f742a3851e236a03dc07300f6206c59882eb131101ee151822700f61dc402086e911160a8c0398855105e1d043c9839b1bca1fb2374c07b0ee201cc0db8c6f02ba34aa2f3c03716bd0a8e03d877105de01ec3b880731d1e2014020879312f621bc03d87711a4e32ca03dc07311c611bc43788f500f5089e6e1807280f701ec4478bad044e24dc3f642279b6e01ca03dc0730192089c03d82e11662074c3788d5b0d8a26ec01d8b4a844f01cc5d68d9f166101ee3c9891f147501ce0398771044e206c237886f0fa20a8c3d9807b0ca601cc3b8822710361f4415187b30bce01ea151c6e9008218bc113881b00e61dc43e881e10e92221c2c6897f0c66223c31280cb100a0b8415146e980821f44374888f12fe312a37fc2e105751ba662580730ee2089c40d80410c5e1f442c6852703422cc43d981d301951b5e01681eb005e1a3a113c22710de01cc5634227844e1e4c47a86e9044e)) (q (ReplayFast.packedGroup 6 0x21e210cc1531002013431283f70ae21ce4415823f0f5e2f7c31a83e9033e1224187878f14be235435e8ccf11fe157467e8871037a153c10c890304aa307c36284dd0cb90c3e0a98801009a08fc3d783f70c4a18d41f4819f090e15c418788710af2167c59445e38bc201ba2cfc80117be1ce441581b10b3e1db42488be1188a051c47f836108ee098439b459f85c620ea0cfc8010c4a18d41f484870e7220ac43a8a33033e051c3c78a7d09211226312863517be1ce4415842314be331c244878f050e23fc67e8871061f17e451e42878622320a11fcdb70099089652f842283a3189431a83e9090e333c46a873910562f7c35e86a111fe1bdc67e855f064e0e8443684d70c9a215443c419f91aa0744187895e809b1fa411285e302a6200415483f70ae2013443a87430afe15d42c2819f0f5e305c0e489f710f2205c51182c9064202b411f8477199e1e3c15b88ef15de1db4059886d050e0dac2cf8b28850f1ae42738456847f086c39c882b12c61b940f38bf90d7606a40c08b28833f1fa411f8942809b054c400882b009a026c40b404d809a0a5c2f1815310020a8c0cf87af13ea305c43c404d852e08942f18153100218bc1fb8571050e319417582ed0f5e1db460b88790cbe23bc239804c844b178c0a9880105520fdc41581bd036e1d0c3d7809b182e205c43c822514c627d65e889f48bc7054c40085e306160c8c43c83f716021a5c3a145e382a62004415809b102e0fdc4ea8153100218941fb8571052e178c2a48aa30eda0bb450c8c648bc7183c2f185c30c9e21e24fbc30d16f127d614b837512e227da3a5c30b0cbe288c21485450c250a1e11d823301060a1a1fbc9f90e9621da11fc2a90e7220ac186823e850f04dc4fa421987a606f457a851707ee08ec11c8287043127e631e886b8e9621dc2da85a1183e21ac3c7863f094a054c40089f90fd22f44524881705da2e124fccd9317a1250e15b82eb102d20ce0cb8cf28ea70f441ec85b68e97054c1b4c8c510010bf62398a3b09ba2dea115c2df0ea507d61d28aa082a70bf40fa8817045620cc3b6815312860da44fc88790c3e18c42438a2c86d3250c6d9878f04560bf443c81f5102e054c14b88330eda187c1b483750c62125c3a5494383ea205c0a9829710661db417e8879045615c41b4837512861d2e0b3874a928707d440b883314550da630f847306d11d2e4b8874a86d30c2c19883d50c9e10a42e18a6882a70bf40fa881714820bac0a987e910f2250c3d7836910e9250e4a18874948321d448b894290670bb44194153865a054a4e6c4130a0d054e16f815306e219d4381405980b2119c26b494384560bf44e68878845707d440b8877148618f431f8481094a0c1c11582b705da2f420fac2fd10f2250c43b8a4303ea18fc0078a410949250e4a182fd10f21ce44158b0110e2003c6d9878f1476291c18583190f5e10c43f4494385fa21e439c882b128621d453c8a8b13a21e3c69f831b063a0742545c74313d929e643b8a4303ea18fc240834f060d250e4a1895510ed291e42c8a3a92870bf443c8a47151606dc15e86c10f1e29744a18a7895172a2c18c87e918d20af469186c10eda1e3c0a7894306c209844cc8b2895172a2c63482bd056e1b04171878f14761db2545c7af0fd22b2c5118ba510da0b0e5c182c294f30a4c4bb877114c330e43b64a59894a18fa4a1c5710b5627b443b42fd948e197417e8a59148e17a418583470d6a0ccc1a18411102e1fa46d9878f12861ebc0db835b028e053c0aa876d08520bbc01b850d056a07c45938547060d250e1ad814702aa10a451189430a192966530887685fb291c10d88750cba0c2c35a8333102e29e43c7810d00960d6c1ac814704c209e452c82fd1cb208c253cc875148e197419988170616086c53c8877148618fc252815506be09e43d78a4517a129e639c882b06660d0c40b839b0fd1291e5238b37060d29a6208861294b3360c5614a4f82ce05ec0374a479b661bf2521c8770c7a2f342d08c1e948303245e84a2d88ce2a8c239886d0846136c28349b990ea278431e863f179a16644dc4a2b88e61db250dc437137d098e21183c2833f0bb41b84027839200c40138e9716ea067c131826f016128660bc816b14be1e3a508c17306e9283e0bd8a0988520102501c667008127e62d6859b183d27de14b866702ce01bc2f0853509ba140455a86130b5a307a026c4290082144426f84dd10da13242338465009a1db45a2883c93eb096403747718aaa1dc24f8c4df0cb927ae14183470cc604fc18149e382a60dc40bd83d493ab2c043a1459387d2157c2c949cd8c3e292c43849c3801e270628b8b28937f19c431f485999fa21624dcc4a5183d26de05f82e702f2038c01c86cd146126ce05382ed01bd26be20f8c789357108c2a483a50bba0eec2888a9d07391776333817b02ce17724d2c4a3115526864558515131f12bc2518d6e93072d3c44288a1105f0e942298549105d2606259844292e305ec150837492cf04445954695871a1b4c36f40358d2a00d236bc0a713150496532835906b611e4092827711fd13ce26f866b18ad048e1b081230b0e17dc279824f03a106460c886d689ab064426a41ef832207ba305c1910c151bee0c886fa873706441cd49618322258204dc191013513ce0c884f28ae706442b949638322) (ReplayFast.packedGroup 6 0x11346f7871908aa00f41d38b5f1a6607c404983bc85b70c9417485e71ab60b6a226c9c9064a2d7c01b82e903ed0c960048819110a0ba40648325001e029c6f143258012206419280a711ba21b216dc9bb13910a7e23d829f16bd07de0e981ad03ed0026005818f0011015e02b851081ab05e4072400985b6002414480d485b7351c17482db03e200dc366844c92df125c31b495f8962190a4adc4b318f5250e0bb816500dd250631f890308be220426f8c8f0cb1245e212806e920712d42528c0c8d8b137c3a086c513e11d060bb842500811a3e13982650d1d06d625c863e827b0bb4051837306f2045c09e840c824f049c2338758824f049c3be82ef048d049e48187850632049c0648acb0e820af4039877f17ea1e0c005818d036a171c651800e8e830324053874092070bb415c80a7120524163be84d382221c52093c1270f3508be0648915122e003a093c61f01921e1c2318aa513da0fa4117878505da05e448287990cce250419182a913ba1b74269812692831e140878782920b0bb452586b18f2a173e6498714845f187c389878706322804505835b0c9e173c117807d0d61240e22f878e91df12c4469c4050c7d229e18c8a0090ab108c306446b85da11aa144c2890f1920ee15b87ad926a1d8c175875a889f113c30e464b933a23b200ec01d0c961d623b5c9770ed91cde0538b2d0ec604443ad42ab92ba23b2123c95d00150896333817906ed080e1728405001208940b3877506e1061e58e87370b160f3436f88cb0d8606240c381c30406091c16241898d12066c15581c303111cde58e8c050a4a2ffc1c488ca8e0f1e3407246f583462e4a378cc99001509ee63687da805f00bc13d46758cea265c43c46758cea11a42ac46758c7e33a42be459f8846167a2fcc4230a21167e0b685108afb12b46e945418a821842003cd2d000e1cdc62d877b08de21e437f800b01521e740a782e11bea1bc2003c7370afa001c1a986f50c5e19bc2fc86a110f115f61a986f50c5e001c33d85ed18b61dec2cf87f703c21d543ce8675147625041b0880f062a09842be87db118606dc03887070e19167e2fc887918b61dec3b5879d0152167c412815913011dae62d877b029e1cde2cf88248deb1d242fc88791146225c37a872d896227fc21f46f598b611cc3bd46b991562d32003c59f0bf221e43fb8c5b0ef620e43aa88251ada1ae437a880f0c7e228c5a784670886221415980a912261e74005839b0afa22843ed8293000e1c1e104896e8deb19d431f88a28d73209437a85f910f2316c3bd81b30fb61ae42fc887918b61dec239857d0def12cc3ce46f58fee316c3bd85f910f202a43ce800b0dea203c37b88a30afa11cc3ed84a310891bde4fd84a90426171a37ac8790ef619d435cc8a308e612c2350c0a9130119d641c809a8afb1fdc62d877b029e0d844a0871f04e61d54348883919c6333c2be899510d117e662d8b0a8bd7199c632459f85d635b2105c0a30415157654380bf0ba6103a264c6a31bd51226258863a883f361c3e6412382460d621fbc4cb13990fb60b8806e875f15f46c443278aa20a7437a8376809b2704026420b82da0392047c4dd0bd1013602687cd10e2023c10580b510f20c9c3b68bd108ce2a8c1d7886c84fb09f43f443af8846137c2838c57090e269c43b84a5096a307a1d0c16709c201020e3c42309be21fc29a81c70081082e047832717a217b41054007853e001a193c9770f5e01343e688710342318c43b89050a4d0c3e2aa89de85fb32040f642558aaa0a74553420b937221da0a9c50b027f0fb4020408f90e201343e688750b06054c400808f0fd2082c3d7813f10f2095440b831911490956175821913da013443b863d0c0e18fa10cc2eb06e20dcc4c88774827f21d410587af009a1f342c18219102e256c19982eb0cba0dc409f8774843321d402688d30f99023e0a98801009a086419682df1a360dcc33a808f0eea0a9412882d48433054c400887510e201343e68583102e034c10c87af0bee170c6ab8879001e11cc0e8421985c222a20cfcbd108c6067a0a9c15304321ebc115c2eb11510896366817b001108664388875041701345b987cc83cb0bac1b8837302ce1dd20e8c583034209c40f685290bfa01e400883af0ba1054e0a98875009a1f3440b80d303a228844df887683a321c402687cd12121db44bb87af0342229c3f482e303c9067e6a5886c82a72f4443a8871009a1f344bb809196e61eba042c2ed02d6028c3b58373010a197a026c3f70ae2013431e8876809b0fdc0a98801009a024411582df0f1e245c3998743052e0dc43668a5f02f5024640b819f1602205c10c819f009a18bc1fb857102a620043a181d10a8a17ac34b84110e5a29a41a48087158210a404887ad046e0f6410584c31b06046a10cc19f07ee15c40a988010f1e0864580874303a208943834219833e0fdc41e821913a908fe1f984c88433067c026815310020fdc2b881d10a8a196423884dd09c629a4214841f183e1b1438541d190562a2443c41bd836e0b840eb854b052607ca0cfc04d033e36dc3d7419f843201340cf878f14fa29820cfc3f702a620043128219107a18d41f48bdf009a067c2f6821b0e7220ac52f88d50d7a333c0e8841f0d4223fc37b855d19fa157c60f8871064e06f41d082b709ae0b8c326876d05fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x121c25984a7096e1f346bf845f0f9e13cc66d87d68c73144432a85088ba704d42aec4690a861f3218ac543026b1bf438d85d30f7e39543e980110fb21f143bf839b06a623dc3e3855d092e0554239875d06b60d8418b8315064a18e43cf8071007a23441778933026a05fa2aec6fd11ee1f1c2ae871b0ba61efc00887d90f8a1dfc1cd87d708461b843ed83190d3e2a92370c66b09be13cc3f686e10a0d1bf62ae871b0ba61efc00887d90f8a1dfc1cd87d707ae1f043e6846d15b611a446e87c70fb6112633584df089115763e7855d08be1f322aec77f11ee1f1c38d85d30f7e395400887d90f8a0e6c3eb83530aba121c24b849d091e108c34f8319062e0c543ed866b0bf2141c0a3813906c21cac47f807104ee05f4070879e8d3f1c6c2e987bf00221f643e2839b0fae125c211848706b6051c2fc85090cd6132c53287da8abb1f3c47b87c700221f6438d85d30f7e39543e987c50736118c2ae835906b628ec0a3807d02921d7431c826711a21e7a31cc3251185157638d85d30f7e39543e980110fb21f141cd87d706160c6418b83150fb60c94335879f0d2e032c1d582630eb911264f8826b8e821ad2008c01108d209aa1fac3151c450f760a6831706bd09ae00883dd04d600043ed85ed086e0fd4528844908f7159c6bf4449802209ac00087db086e2f321faca5908f50f76008826b00021f6c31e8469086d09ae3eb8011086a11bc72a800f0fb619941eb87c10c7e18f4540848108fe0c1c1a785e880231f340088035814e0af422281970aba0e041c98c4280231f344fd80110fae26542ac40119caa1f344fd86fd0c72264c2f685bb07ea27e43e689fb0dfa18e44c988f70bda16ec1fa83dd0ae2174c3df87d30f8a112413580110f3e29143ae869f1d26149c2928197002e00d415e809d0016033c0c080b08d3f174c3df87cd13f60c643ed869d88e610da008c5d30f7e1f4c13585ed0f9a1bf44c985bb07ba27ec47b85710e3609e41af8319062e1f6c21b854d0d3a1a7c292838d034600440f64449829e11243ae49938ace1bf6483877f0c8612c40aa86fd06be09e44c9879e8dfb190c25886fd132729144ca46fd87ae1f042e987bf120e264c1858643095212ec6bf89fb0bda0d4c258850f0f3e1bf415b82bd014e0bca37ec19716c61bf44ff49fb8c7a26144fd85ed07ae1f0448c8a2d08f62f347574a2d93f617b41e883d9095222ac2dd49fb8c7a3274540498591ee1f1a468c0a705de2bfa1ebc3d70fb2174c3df87c501350f5e2e987bf061a0f5c524877f11a212fc1ad815918f61d72468c9fb07af28b413083d7094a12d42588d7f0f9a2b6c46e87db086e261446887d715021764517c4230c25234651685d30f7e0c34154827906b61e7c0a382ef11a22a7a4c2caf30f990f5e51787db07ae1f5c2ac898514621f34519c46f001d28c61eb87d70ab2174c3df830d11ee1f1c1ad81470bf10f5e51783d70fb528be51787cd086e174c3df830d06b6051c28584df157528be21b867c945b174c1ae87be945717f466b85fa874f12e41d343258d7a18dc67e8ccf064928665d18444942f101432049ff8ab6198a4fdc4690f9927e66c7877e92b72a0432048f791ee11c424384b10fb21b1c58b48f788ea329c3ae46c788da1f3423287cf08ea1d7423883ad0ba61efc3e2871b09be114c1d486c70fae23dc20487c30736256c3bf48f789be19fc2eb855b1286142c25786e1894635fa363c4df0cd6315c2a287ed19ee35fa00ac6210c461b7a006c00d002a07a204bc2ad012d178e2fb86c70be9135e37084d6827b05b4333813c879f19b41e7829d142e23dc2f1860e93ef108c02049f5855a2f4a4eac57f1cad27365a98a869377199c1b989bb06e126fe0bc89b706e60de419c83370d9a024c3a08d790a21214642883709377059c20645d38ba61c7460049a58cce1dc2363c0810d8d2656239875c92e719b44b9496584c20d622e9c5d30f9a26544b284750f8d26566de875c92cb002c2e987cd1b7a25943ae8473096222ac21f838f0a3a18fc32185590b75264621185068e3b063c38e4965958a25922a1c54311e925962e987cd12ca194c3bf49658f3e1f643e185d30f9a36f43ae847308ce1f3c4b289a5115614542578d7e92cb0eb43e9814f08e61f1438d81ef06b61f5c1858a470fb619ac4f84859954a216434681248ba711a42e945e78cd61a5a2e9cadb05c61f0c22f846d0f9e1f1c2ceca31144a044e08982d08abb30bc495447b8b3a3ab20f1c1e30bed1136254843e881f199c5278376827704ec24242638aaa098a1d3c4370c7d015e02b8dbd10f10c962c588fe85d3318c4514057822611b442582e900ad0b46168825d00de2d4c19242e985c6352c512855d04ba2d4a09bc5d302fd044e05d82e305ae044c0648137014e0b6e00788dd138104de09b80bb05c6037a089c2e314fe02ec0898879014e0b5c09b80de82270b8c05d82d705c629fc0a280bb08ae015e22f8884806f05dc01b809501ca015c089851084c700f4131429f853e28e414f82e9017e25920ebc2db053e02fc1748a2503aa075c1d3840f00de2a7c0a283a916050e9e01b832582ee038a16dca2f053f0c94174800b03a6179c14f8d331b190a7e6f7887d053e002c0e982db0f9e0e0444085830a490a7e1d3888113920c94699829e874f345417483250bda) (ReplayFast.packedGroup 6 0xa2213fc75f13d2013c3af846306a61c3c3b285c9195222c41f683a306561b6436886cb0ae617d42fb841704fd194e0278b47009e13043af82891226305c329875a8e6f1db4234804e867f0cfc31f465382222cb210bc64f1c0a085c36444c1809e2f44260877319b21c6a260c4c10c8615c439b80110ca623643ad44c18e6e0044329875b034213043b18a730efe166451a87768eff18f43398b730eed1cde26087370ec51c6e38d87668e6f0b7c627471b88e2013a329c4c10ec6078439b8bee8983013c38d875b09821ddc13c89c50ca51cce3ff80108ca7013c3ac865308d21db2260c1b70ef6199426087590e661d764aa80108e67373c027471d84ea0d8238dc2e1121d1c1e3668370809f1c1c31f8707009e1e4a383c437080a1dec37ec1b70ec51ace26d850a8bbb1d84032877a891f108c2a485dc843f156431f855919d21e4a03ec2a9061a0d6c1ae807d043d12365608010880319ac26f86608727235c008431b8c3e350c18d8a008483123c4f6861f06320e6c4538a0b0c9e0d6c2c98d43029201f420088c2836f06dc1208393070210fc539851d16590e4e12081b70d6606dc120848d08e210fc3b3839319f61dca246c1b7091a1ddc2ac863e8dc314442fc89ae8d6701ec5394645931200421cac4b10ab2191400841b78ef2187c3198779036e0e5435983810eb61dcc120870f0eca10043ac80a908891ace3ad877304821c3c3b2852b0a4a065c53a84018af2162c42c43958ef22e2c1208aa5090e0e5421f41b7836e1de21cac393072a1d9c48083a908e2114c26d8dec836f252424687770eca27b42b8858d00220a4c0db875f01361acc3b041b7891a1ddc4f6858d00220a4c20081b712011006246877713da16340088293080206de2aa81b705c23502200c48d0eee27b42c68011052615c45c5852108021f940db834f046910065c5876708e20ea422984db048210fc59684af080112362468779128e33843b9448d8bda090432383530dc2143c24646e197161d243b982410dc209d4363c6c700211b864af857112151b1e258895f195a15c42d083db089b14941c0844c8d67266459645a78846169a09ec487093604f43ca40ff8cda03fa34fc47f00810d5e1ab80108c17108c33c45cb88de1dca1d7cce30c16188c1d7891c84d32a643b740b183921bd4017857f180a02c413485cb0bed077e4ce81de8d331a6425a87dc8d332f5c25c8d048cc7161c2fb464d89c6010231cc2f10bb705e420483768b7b108c33585068b730c6430f89ed14ca282c552835b17b6164423c893e8b4f250c020451384ea161c38f835906c2338c28983cb06160c5c33188ff0b8635a22cfc2a9064627922c4c3b10a0d15de20480348abb1ccc00844ef99fa23fa14bc29700210fde30f86310bea193424383f68093012434c86e484d709ac32e44cd815a1332267c8f1087d13361858ba48777108c2a483ba88f70bb40bc840506e5018e31f8d7700c510f623a878883af11942368471075a372c1b0835b04ea11d41d481d7087a1ec43d0888b06321ef221ec3a903ae10f423d888b01c221b223dc4150632001a21ec30b0ebe1dbc3bb83190ef6137c335843c83af0c2c23d81d705c2357223dc7b114721d6a20ac7a109de1d7a115c7790eda08ac3ac43ed899a32821dfc7770ef21db43bd87590cca2462127c24f1c810e3e0b083ec862b11cc3b9428988c61dba048c997012108ae25f8d8e8123205c04888750ce60132048c2890022013440b831510e208ac0484315902e0c54580866910f2101439c882b08c60e3c3f48acd039a32a4195c5c907461b6436883bf13a617dc04084150d220cac48f43bf8aee16242678ca10dbd0e3e202800917a10c5640b866910f222443d782710bee15c432184ad1c7a32fa144c289102e0c542388404862b11c40da428988e212fc1d6828907a62ee41cc8d8e8513241c25f88f31232156448387490b7504b628c8c9b0c79017614483be80a311a4252403589be27c443f865e802300d43e6846f0eba1c740088a150f8500d64c280110f8600d43eb80510cce108c02e875d05da029c0bc80d5008204b440d405d8d6600d43eb8051084600443e186670dc20e843ed840d062a17e421f8507149e0e3c26d8d7f00ba176c3ec85a70c250c5601a87d700a2108c37087db090e12c455287d880a300443e1852f132900d601a875d08e600443e1805111de1f62028c0510fb6187c4ea863280a300443e180510a5e1d72028c0110f860144239840880a300443e180510cbe0cec18a80110f86265401cc2ed014e00e4383431580221f0c028865f02f621fc23d84df10f5014602889f10cb619742b584e514521114053899480a337f418a8c8d00a111ee00887c305da029c680405180a204ce26e813287af059c36d837080a300443e18d7f145212bc20d813508820ffc03080a900a10c5618a85ed0b722bc42de88aa862b00443e18023139e2f34254847a826b293c285851109c6245a008c31500221f6c46e87cc802304d42ae80110fb21b1c3e381351caa1f4c31c87cd09660f5c3e784670eba33541c085530fae19ac2cf43d787ae00443ec86c70f8e137c2298663073e0e942e185368c730f5c72a87d300221f6422f87cf13e219ac3eb85d38afe26b21ebc0110fb21b1c3e381351caa1f4c1eb87c10d6a174c0b884250c72)) (q (ReplayFast.packedGroup 6 0x1ee457088b483ff0e940fa823f1159044e1718d4b136e289408988208347227c0ff879912f6065c0d18a151041068e0ff8799113e114424d80290f721d3435e83cb0c6a18dc4eb86190c42068c58088b514460fd418b845a8347126c01487b9106a1d344498a7b0346148c743818683ff065c05182bc83bb00441768b88836b07740d4877710ea20240da81ff04462084176894108f605e41bc82530c7a1484014863f01ba2f3448184a50b423abc1528ad7137e3a22111c1ff036a202429081a90eee21d451988a108da211c54b80290f721b1433f87f3040f170c45a41ff88d221d20dac8090a4221d42348875080a2fac519882081bb10140da403180622fcc0f582230c6500a60ee80290451032e2348404805300a406e8799040e20840a7835b0616227c0ff858f05c21fcc18c88a1078e032a118c999002100a6118802901ba1e640a78df503fe11bc43a83010482190c2b787e6848308c40ff88a106021cd44f78bed069d00a645081ff01ba00a441042318462163c06e8799029e0b8449b87f28463163c175882083ff07fc103c2eb0b1d07fe41080dd0f3207fc0aa880b040e21343f9420781ba1e640aa82e1040d07fe41080dd0f32202c0ff88a10626165451d877683ff08c444f81e10e9a163c17081fe846310dc33e887508de08a62ca8776840f25446fa819283ff01f43f941a988de21d2080c4df0a1503a653d89ec81bb16543bb846f10ea02a4239898081b7081c008405d80ba03a2050c1f103e600f422a408d84620042039c6270e75011e39c80111b661e3c1cd88750cd621e41208aa4807f10dc4f085c910f1009e0538072801b009c0c8800d008e072415482c9015a11a42388463007e1e3c3c4879108b20bb40538a57126500fe0e482a914460c2c050400d804e11a40d48191004e0aa4511830b001a00fc023c1c9004e0aa416480ad119a2e6c1cf84591bed003652f88cd116a208c43b82ed014e0cac0088d490192072406e82a9059202b451183210582287c153831f03ce07a40ff808d04de00ac006862d0ac6157c06d82fb0452051c080804686571b5c59741a9832206a40e482a710f20aa4511852f0a9d06a623480268323009c0e482a915c622ba06ec37d0a7500be2398778804f0aa451183210616072416482a7119a22d42e18005005e0374013877b1146101433e80b188de0132013c2a905920a9c013866109be02c426e84df05520b0450f82c9063e013c5b380b3105a273c31f8bcd09fa0f6c1ba85a104c2064400840dd86161d8c2a780b3004e27c440c40b198221de2017c0050552288c18581c9054e00bc2a7847b1145023613885f4805f23340e482a705520014511830b116a170c32d802792761024411400585520b040e482c914460a9c18f88cd116a18941bf832b004e03240178043199e13245258633197a28844d885ef0d461b940f38bf90d521aec0d480050172113c29d404385520b2405681e1011a205c3c280a302da010c06e866b0056002c41081eb19323022046c409009a05e44d9404389660294288844101ba0edc0468042805f0c2c153831f0a9e21e42b986250992292c510889708320042013c32b058218941bf82a914460c8418581c905920a9c18f88b5085a1dec2a78879004e1e7466784c9197a00bc4d88868804f12cc01388a101621ae444b402782e6199c5cf8c67004e0042216c2c10c4a0dfc0e482a9059202b451183210616287c153831f119a170c21784c90b8a2d9c059842d0bd6004467181910beb09bc22d45c58ec61ddc204866109c6103450887588993189466786330c6a157c24e84c8885f170c0e485c5144200442178763081217ac3308ccf1362137c4b1876f17f202dc5fb88ca885f288400880ad016600bc21685eb199e26c447f442d9032100626f845686570b04312837f0552288c190830b03920b24153831f119a22d42e181e112f610b41958c371442004420085eb05e61e1444d82b8880322d42e281c90ef600bc62f8868865725ec312830b055210bc00884010a9e1e744508173065510062e185eb080220822f5c4090cc2137c27187031422176e3ac80b30f2110be3458ce307961322216c97b0552288c18588b50b8607242f5842d02f2102417680a10cc213cc2ed84e3002210345108798885b22d415488cd0582288c18583210c4a0dfc2f580c903920b2420088210b8a30dc30e842f085a1ab437244018b86100447345eb92f60aa4511830b03920a9c2a7857381421e722a7c30d137913ce176868088d718f431f84a5172110661768cba882f05e417683ed8bd60042195c66718cd0a26297804c82cb108c2ac84b1014e17e42838ca302ca13aa0cdc5a309110286577846b032e29da01fc66905da0dcc1b8878d02c61b6c4fe4035814200fc1d48035075500fe4458901007e2202066c4af17ad028640c88211026137c27985bd0fda128c5d840218dea2d9c01083a30daa31c434382c9033603340f4403f8a9e00fa04bc4190d221baa006c00d012e1a0c050427f809e09fc14484bb17a10a261448ded06550a26144827f9292008c31f877b0ce609fa195c7730656105c339866907d9105e5e6863d10ca0f6c032859907db1dec13fc77704fe1c6a195c76106562f34502432b8cd2194c3bd428989521cda13fc3ad036e1d8c14484c104fd0a2602784c11226) (ReplayFast.packedGroup 6 0xbcc18586b503c201c44b044cf800a1e3c227879b0e921e5429283810c3e133a227c5610b0e088c22745878ac2001433886428ac311cc3ac853b800a1e3c3a48795014e144c0cb8a188a270014637878e889f00142278a1b000a1e3c3a487950a1e1b1a279c9ed0c3e193c53284790b25126613a812288bb11943c4444f800a18f4341863e8893334466388fe882310442f4426b881205e4279401d880a0b7c4df89ca800b1c64234846f0eb20014177801c80cb07fc3b8400580ca1e6c0028785086a23743ce843704d61df445a85c30cfe254a135c469000a1e1421a88dd0f3a1e04237875904d61e241d4875708ba1e42135c0050f0a01943cd843511ba1e7421b846f0eb21b144a940a188361442032c46912a61584002878500ca11bc3ac844b01961e044628783075a10d43c3871311ba18dc319879d090e126400a84df0b7a1b443cc83a30a2614ec29b81c10392170c3be8e590bde0bbc49880a080cb00143c2846f0eb21e1c234845f08da1e443c480650f06032c04d878081970b8c2ce4065800a1e14237875908be1e4421a88dd0f3a11a426f846d0f1201943ca826b0cd61e642c38c31192a113a032c46f0eb210d4290857f14661e64224879c800b1a64065879b000a01944f643fb8cce182a193c3a108190196065879b064e01943cc4327864e397c15c43278ae2032c3cd85cf0f2a163414b8715036208cc102878d08d20fb2002c79d08d20012032c57f0d610016065879b08120c9c17582df0efa1e0400288b50f06170c03243278de20c9c3cc840901961e6c0bc83fb0b0e23143c1833306e50c9e20480cb0f361a6437083330cbe0ce43c1817b0f0218941f6800d0efa0c9c4be87948dc326ec34cc2ed0de1104626e8d0481971044065863f1ace2f343704411920a10443cc86730c5e11a4237845f08da1d643c887890c1626dc21184a50f020e8434c88b5081a166452644118196104448246f188de1d62208c79508221e044f48c730f3a18f40118291054a1b860288d048ac311b43c444118f2a11bc3ac8b7305ce15743c68335050a0dc21cac25f1285066e322893c82a308a41ed402188e6233c1ca802102a2228c62080070f7a066c4128897131e318c14b870d036210421cac021033620943338147019217e45a7419b88de053c0cd8879196a1e720cdc46f029e1bdc43c4151919e008433a879d02a2053c49d81470962066c370402188e60082192c2f30add008600387bd064a228c010839518c6225a1cac8cf019226845a74325919e156433e4021919e00841ca88a280430c9401087f70ac23002010c70d000e1ef41928297119e20e406485ed036210444c7846708ea2d3c4c188ab0392225c0108b9a864b209400387bd0de21e741b08267188a333c51d830b119e03245a789a1112e33f41928be10e66203a192c8390eaa0c9424e88688de31a84467410f87aa05ec08743af9242362c00a42cb84da372c38f82cb075d1b9637287b705420f52375c22907811b961b985a90f6d1b5e12083da8d971d9c237883c83bf077c0fc46c180521ee235dc2c31b5624f235cc30b0e651aa616188ec8d2706c447645cb8b9621c2348c5950e191a2e161800a8d0f029c5964683854a37c2340c4af07b5194e104800a8c5b08242e340278362002a008c0270021189e37880108bd717ac00844f389e60042235c46b0021181e60a80108beb319c008421b84362942048c21b012104b610d812c806f086c01b406380c600422f7c9eb002117164e88010836706cc00845bf94d200422ddcb65002116d636080108b6732b400845ad93c600422d5c86b0021168636b8010845f08bc00841bd837a00422cdc21b11311656422801081a7086c069428385060042151c2a30021163e10d86068ae735dc008456f8faa00422b1c21b140d157e10d872a8a9f086c349421584360852291c21b12d113fe3cb801082bb057400844cd928a0042264cad500211156513801088a336dc008410d821a00421f7c3ef0021113e51e8010885f22dc008442d8b66004220cc9d90021104667f801087f71a0400843f598ca00421e3c21b18110dfe381801086fb3604008433187f60042197c6f900210cb65338010865710440084321956a004217ecaaf00210bee4e380108587262c00841b983720042025c04b00210816102801085330a640084285850a0042106c20d002108b61168010854b16840084295843616fa149c21b0b7508261048010851f0a3c00841bf843606fa11cc239002108d611a8010846f08dc00842918b6a0042119c233002108ee11d80108483166c00842298b5a0042111c5ab002106ae0d58010836306c4008420b852200420ffc293002107a614a80108353086c43141a3865a357c428899a822721d401487b903521ddc0da889f08d211b422f88471102044c3f981a304462084176817903d215dc58088a11126187c10581ff1015082e4bd89dd0f3202b471341ff874a05e417681ff06de114c1b9826109fe0bf20ffc17905da0c2c19783d5066219445a984250996082c0ff850883d305e417680290f7207240f381e904c200ac1b784cd01c5088e0d4877710ea06d4234846d108e117c44081130fe600a43dc84511142137c111830b045208fe51182c3174908a643a81b508d211b4423845f1102114445084df0e51088e26f87290052))) (q (q (ReplayFast.packedGroup 6 0x228c13d880f02ca0e740c386430ae217f4209868b01b20f141de85310a79061e252869082cb12d42d9409f820221e4003846f0ef6015c3fb87bd075a20e43aa81651146026c407819110a6001424d88fb199e18dc5ff8619030e162c22f809f002a221421d86d107020e8c5cd83ba832304046fd418986ae00120b2c10110f211bc3bd80570fee19d41118643000a18f42ac8a49101e002c3168209167101e644b80070f7a09b40d0810110f211bc3bd80570fee0eb4631835d03ce28740f688a3101e071403c88a10cea15240028dcb138a2df40a3855908460c2c2888bcd05621eaa03cc57b034211bc2c18c9f0a5201e42ea838b0e01040600387bd02021dec01088a116e604043bd80211142001c3de8c61026f189c0024101814e04043454125814e38aa080c0070f7a015c3fb8b73114209b40d08c63143a228c33a8005138a20bc0b240ef85be03bc714889681df228c16f8c6304f5018e31e859911420a946b38897000e1ef4639851880870bac3d1401986a624d2002c0ef0e921e5400c8799024a1e74002879b0afe07f43be804300c61e042048b7304d6383409b87830c4a064431884870312070416483650202176a0e0c4090cc2170c2eb85f7149e302a0c4c1fd0efa03bc00c81250f3a018c3a487950f322dcc13582550eb104de2048ae70666197406d84e3149e049e1bf837480c703bc3a4879500321e645b98136808704943ce80190f321d243ca80ef05be2fec0e088371c190016092879d000a1e3c00c87990e921e5407780630085049607781251c1a0b7c3c081270f2207f43be80190f3227a41768759122610f2092c7490f2a00643cc80638b0607f422740438cd2018a019c667149e17d200cc01903fa1df200cc0190f3a085c021878301de00cc167830f06160f541b38365024a01c42658a0909a20bb400c879d042e187c32787810e921e543c387130eb20ebc4928245049a09246118b6703110b3e1678e0c861f00cc38c80190f3a1e04093879117360e7c18783e9121a11621f4c04306061e0a187c2ed01dd00ce167803301dd0b3e3a48795042e07f4631877c8087010c10bc0ef0f3619cc002878f0c7a18fc2cc8a7083fb134c077404380321e7402187870e921e5431580ef000a2a943198cfd12fe0fa424f8e0d08f20b7c36e878080871e1c3a4879500321e7431585ed01de33f46c5897f0086383469782df0efa1e0460b83230552085a09bce0d05da27ca021c7490f2a00643ce862b01de18cc4bf8571052e3004119878103fa167a019c2df1c19006600c8df301de19b4019877d00860c2c19983390f061e041548a230a8a33dc09b80ef0cda010c18583390f0200cc3be83330f060aa4511854519ee0cf4206865f08422bdc30982cf0ae223143cd404380661df4077866d0d2e196c2e188b50a72221c3c0403381de19b4002878f00861004164878915fa2b44682830f00d2017c019440188e20062164c0ef06160ccc19c8783184e1e02021c0ad08ae03bc33680ad00862bf414e80050f1e13942738d05061e0b242a2854b117d0c3e2aa8a29083a277c1e2803b00dd0b26056885c808703bc14e866d0cbe115c272865700862174077829d0a9622fc09bc5191a09010e2aa8a8c803303bc00c878100861df409b830b06660cec32f8783149e0aa416380ad059210042ed42c985e2227209bc0ef00861df414e86390eb204dc12ac4df0f95071e3368423061e095409a413781de19b429a8661149e170c2a28537026e1e444fb8dd0808703bc3a48795038e1e6c0218c63052d010e16480430f050b260e3879b01de19b43a4879506660dd46318a4f01b62b9a021c0190f0203bc1a980050552117420885e7116a07242e180430bd60b22208c45d00321e04077866d06161d2c51182290482104222ec1c70f361d246318794838f001450d401981de22ec00c84df0f2200143c780ef12e6137468284af0cda293c2fc845c803303bc19c8018826f222c0e383a8824b03bc185833314ca1e72087c667021e26ea01cc061007103be3c287490f2a03bc3ce812512fe1e6c09b871917421e642ac80050cfa1e3a227c8d90ef904de4f987490f2a1c643c28125000a11c43c4878f01de029c09b877d1d4636ec3c04137814e0bbc468803d19da04da077c7490f2a049407789a70f36113c2b8858315da1e62227c0050f1e1d243ca8125089e2364293877d032e0afc4f9444f81de04943a48795000a269c50d879a81df121c07784870e921e540028cf90f1d0f9e1f3838d0d2a1b4c3778ce3094103be09287490f2a160c0778798859f199416740ef824a1d243ca85710b1a03bc3cd42cf8c7616644964125824a1e0c35c81250f0614ec2c3878108a21df43c2844f0f361d642b087190c3e350c3a48795099e162c2bc8e0d0f0e1c4c5ee865109962b943c88457059e1ada092c53b0b0e1e04228877d0f0a113c3cd87590ac21c6430f8d430e921e54267858b0af21e1c3898313024a2a922b0c79d089e1e6c3a48795099e15e42bf87850ac21c6438980c90b0e1e04228877d10e61e0c6228be117be116c29b839f11161f2a2c3c44f0f361d243ca84cf0afe1e642b88e0d0f0a1e1c160809b05e61e0c0ff85138462002a267ce0d089e1e6c3a487950e321e1c3898527118a065c3c185130eb2002c0c08209099e1e7459f84190f02) (ReplayFast.packedGroup 6 0x1c211874910e2003c003882b0e7236d4002814f148e28ec1b087af061609842aa8d2f037a0bf4308873d046509be335800684ab137c00341eb85e20aaa0c6c29d0cce0b220c3c471108504f601e82f1053a15543254085800e21f431782f5010a04f43f7846908e221c442180a7088611141f98841098e00342b18aa10f6a0ecc1e7413d98fe382203bc11111d901660168059103900b601688070063003438c402d805a01dc10f88930062001c03fc9e90e3100c610f83a7086e18fc5e680310c7901de136835d100e00b40f0846910e211cc3b98997194e029c25482bd037e06342e3402d827a2254016826d0e8a20c46e583590e3e338c185831700ee216c1cd84d500fd01de32387451126179c45a81c908b601dc0f5413d912a1d1441882ca80b323bc4388405043e037431e8bcd0526159402c80070cfe2a4a02cc21f080a037431e8bcd052623ac4494031894a3ac2016c0071a8a00c402c855f005900c61e58ccf006221c202cc187000d00c62a18004805b224c00388310e8a16e440e861f0c5e04f436f86a30a8600144f68aa514ba15c42438667006236a413784cb005a236c3b9402d8de6001c01682ad015e0b1c02c891a8063001c41887450b722074333861f182e22d40e488070b8606643b9803116ce210c12a802c84df1a8c1378c591236193a09ec895022621c400388310e8a16e440e8469154a04f42e5420f8966111a0f2c66712e1071e23788708237046c002419985da1b9209ac667135504ce26d8040821b0b7c3338199116626ea010c667004103fe4ed85a5113d03e626d850881ef12b400240a98956001201ac7110e11008e2398aa30152008c25183db0192240401a800711160ea428c4035806a212455680a98e12248c0118ad9154500d62398aa3004612c43a48c788047008c40980a9019223844804023954611cc01a88430046001c07b884912fe0324011800700160f440d88a3f18021c642ca87a916a2305c3fe40f7954611cc25788d2815311cc55184af015221240338642815311cc064890109be001c27084cb18a21ff40058aa308e600d4421897f07a20824086800501f20c241858a3a806b12bc509402388e6102401184df006a2a8c44583a90152080420487b30a16197c52785d70cc102a62ad867e806b11cc2bb80238192240417f84730812119c011833b01fe04d425888828047079417f80c9120204cc2398409026a01a401184dd0886121405480f6804700d4064890105fe008c5144035887e0bfa011c4670046220c23984090192240409a82ff08ea1c2c0988881006a108c0e3828d10fa1ec4631832083cb119c23984090192240417f88ef110603fc0f287b108ea128c25783db0e1604c4440803512e2108c43e827b0562318c12040ff88ce04cc40186250192240423984090616197c19c887f0fd6137407f88810262292c53640ff81fe071c62987b08403128c3404133819211cc2338409066627c409982fe806b240420483531102071c01a41339202272457383330812102c107813502661a02098c1310402001a098c46708ea11cc09842f78d420012100c4730402222c2bb83a88403119c064820110060bdc08f887c85ef145c5ae420188e610242f683330e6104c630f8b9d0b9227b45df8aa51cde161423c813109ad05b617b82f9040203b40b64211852e17d40198a110422059c62643578946110a187c80710fa21843f742ff88de306a068c0d108850ba640e8a3310e10b3e54a87e8859305e455942b1851a2c1a13dc06f149e1932135c4a5096a2ec212ac261145d093e13683c7104100063ef87e900021fca124c521167a18c4122c48719f1085e22181fd815200120f3c8f500090716239875a8383333c671858d134e23a424e81a50d2a14920c8c58d0a4a33044d341878b2227b20b9c40d0449023e047800682db0f34361410182da001206fc84f01bd03be14883da81bb15cc0b286e30c7d029617f8004813f093c09885e2812331ec0024079814a0012031c9810009015e0868004803b12cc0024007988200740038b4e80a3053c0024007803a212c2368007003a212c43c80a708e21ba2003c051104a018c3bd8057000e1fda031c01d1699001e00387bd1146225c0288c630582018c43c81250649018e00e8a8480a3001c3de88a3112e0144631810080a300745a74021891e17e200ec89700f2027c00387bd003a1dec01080dc803b007443c80790a5e209200ec469112e01e4412809f003a1fdc04888a300a2101431e8bcd00c60a4a048c00718c61ef2028c6730c7e18f45e6859900a235ba00ec435012201e441280070f7a03bc234801c81bb2dcc450409180f2225c00387bd013e0ba4412809108d2037204fc82502021dec4678825013e04043bd847311dd027e04f8101161621e208bc1730009027e04f88a30e1a16843bd8021114215fc67c409f890e228c1d68839013e001408b81ef1141027e429880f0c4a027c08bc0210ef60406176827a813f35944504079800e1ef444b8353020221e4237877b00ae1fdc03c809f114209e40c38005111a045c45188390136370208bc8a109920644321863f0ae20a9428785fd1ade05b42098117090614220c8c4b90afa143c0314187912e040443c846900f2225c080887908de1dec00387bd00ae1fdc04f88a110721d541cd827906ba)) (q (ReplayFast.packedGroup 6 0x9ec18d41e787f226d20f2c1450b4e028c69d405f80c2017c19c81e4828705f40f384c28277050c09d43cd98060ae2190c5df06421ca21e5c2f102d60de2126c24d13ce1b221e3c54915190f16410821f10450cb612a8456810f0c1c241850d010e0cb400543bb967218fa08cc04b02310ede2a48854875f039c00e83a791c617e41cc439d8152110a1cbc1f7062d039e03c80e680cf019c63c432182860c821c7c5c306110e2e1858316807700ec2128383809602521b4c25508a50d463a78b8c82ff09042df40fd81fa05fa1a6c0fd098905f607e84c6822b03f40be405381fa014a002c1150009046608c800482c30584002417182e200121a5c4b900090d2625b8004868f129c002415f82be0012025c04b000905be0b7800482d705ac0024345897e0012051c0a300090d0e25e800481eb03d400240f381e6001219ec6470a1d0cee32384ec8673191c1a843338c8e19ea190c64709d10c7e32384ea800f1964003431b8cba001a18bc65b000d0c26330800685eb138c00342dd8812001a16dc55b000d0b5e2f2800685a30d1400342cd868e001a165c33d000d0b2619d8006858b0d2400342b18696001a143c5d7000d09f6199800684f70ce400342578caa001a117c5e1000d08562ec800684271514003420f8cae001a0fbc343000d073e3368006837b199400341bb8cd2001a09ac82f026906e61bd8694836b0b9c4df41b3859a0b420d3c61f0c9d068e16f81a2833f0b840fb4185853a26920c1c5710b55060625288d281ff148407f402388ea008a0b4ca33001d056e46e800e82af003c40b414b843e06d2091c63d054a1e4a04bc58304ea1c7452985250bfa05241c48096820f0e3c00240e7841e0012069c6890d1d030626e8006816b03042708456815712ec2d9405b801e11bc00b804e809310dc003404785be096c42882d6807f07840c08527004a069a00dc0b5000d005e234800f8e9200fc08988710036003c003882b008e11c402680170cca21da00bc58d1ab2149c4d38cd10382005c1f34047807e044c00780070cd6013201fc01b007e21dc13a882b0e72048a01fc0470f5e00fc3b5404780362dcc438401b8036011c02481130156001402d88770e8623146df405b9b6a016a05ac0db1351016e3d782790eda003c00387391002013421b8a7d0fd2003418683dd06be056c18f805b0e0a13d451540ab808e1ebc024811304f2003c00380ab009a271421b40ab8092044c007800710561ce443b874307361fa446288010686107a024c0470f5e21c40078007016a001402686650cd621dc0248bfd01560c2c0694049892e055441586bd17fa0c2c18180e70027041c08480130091034e0cf87e88093333c67e8d8b009102d602387af10e2003c003882b0e720134332866b10ee36d440088c50b1615e45ef8287089102ae007800710020134524866a808f006c023876c80e7356c141404785de38ba00dc01b008d01466df8004808f21dc01fc00f000e1a74026401b80361d0c1b48113083e003c003882b0e720d0c3f4839b0871006e026800f000e11cc335400f8036003c4e080b480370d4c007862f0c8e013433d85ed0cde011c0a5400f90ee055c400803f10e20d4c00d87af02d206145dc86430b5e0f6c4bb81b70156087c00780d306be06cc028403f90ee006c3d78977036e02ac0b4821f06a6003c069811310561ce42c1835f115217dc5d082e10b9a1fa44ab894b0d7e00fc35581ce807f0b144638c70801f21dc0b4821f0226003c00d87af02ae200439c81b9000a06ec055897708a234bc0db87e9007e11540a78871183e0d7c23b80810be217cc32780730c360b1416385270a4a02bc0c18017070617420ddc87702d205920dcc1571b7d06ce0ab88011af636620b4c01b0f5e25dc082c473036d02ae00d87af06160c6413e400f90ee0d4c0828169001e06e40828169001e055c400801b0f5e06cc2da80aa8373034c239821e82d321dc130801b0f5e055c400864706a601340b485ed04ea143c01f416983760adc17082bd009a044c4f085a31602145c2a88e470a2a360c1a6853304ae13140b48b3909020e5c7268547042a0edc0dc410580361ebc082897717a1041643b821f0226055c40081850c9100fe0dd84cd0b8a11543c9401b90ee0134109822f1372006c2fe85fb0ae200fc3578642803721dc3a48871045e26e40e8802710ee055c400874910e2003c109822f1372074408280c903c20d4c15b82bd05e602742da8005029e0d7c5e7830b063a006c16e41058b0217f41f083e5037a065c15e809d0b6a00140a7835f0e7e0412117c74908e6003a109c877009a1d240078279172906f61ef83e30a5106163c984a50972171c1098b2882af055c23989c282af0b6c43b821f06a60bd402689e1062618ac39c81bd0f5e22945ce835b02ae2f5437d84510d7e061400041bd90ee2004189804d06b2239413c89e082972004189862b0c6a121c0de80c902962834248414b837a0d4c02686470c5e19ec2f68801062620ac39c835b0636055c0a588c306b106f61a9804d100218ac31a86470c5e19ec2f683131056003c29084f2808f044c026866b000e087c43b861f008e15c43194047822601343358007043e21dc41581bd036e08bc17180470fd106f60898db5000a0134335800714760c643f48aa30226087c43b804d0cd6) (ReplayFast.packedGroup 6 0x82420c83bb061601240ac835e88b71a2c44a80bd014e02ac00587730a3a0f6c64e847300910b4605181fd0b9505660aa81590ee6028c354414d82b21dcc0aa8cb90f6a09e4449814d112a02f40c3c1bd0eb905362788cd1029a098441887450c6a18dc31288f9100e061c2c8893e830f224c22c815502b21dcc0a3845b059a0b44037804b168a061a22dc4f1154902e605c83a2860703cc1814459883223b2222c04b00dd11061ed843d891a01ba218c2f5063510b60298236883f05e450140b98daa1b6463886ad01711056213861284db0f84136441185ea38921f2c0a30569035e177803d12d623443a48933014e225422283810a56065c06b43d981fe20a21e9c2550635033625180cc8793085418b435590ce20321a7c895064320c404d87ee85a708541ed42758542073c1bb426d8426073c18b410584f60c5a07cc27b05ba0dda048c345012102f605e8169020a029c07c41b797fa0d6410f82750d810416495816881f3008c0db40bd817a05a407c826d05a625ac08242d3817a03e413682d302d1088e1a2822285a70784169831908e61052169c35306b623940a388d10df9085e1a2821684db05a4169872d04da002c4ae82e106421fba19ec46710f90c8618c8169014e28ec0db42d383fa09b6169800a81f302f407c816912be15c42588cf904d903e605e80f90209088e31f864304460cf2136c0f9020a1ed40b4821f12be224c2b882790bee075e2e4871882b7053c6e540f983ae056c07c8169014e328c1a98dbb0f4209b44e28345088218fc3218a290b320cf20ebc6ed02d1056e0b480a70dd20c640b48ca717fa0d1207cc01102d102f60b4889502b61eec0eb884901f202f412580a704da27141ce8dbb0fea118c7518321110502f621a824b03a2227c05e82e31c2e1fd2125cbc518dd03e60eb884902b61eec44a816906a61de423983c9113e0d542118883105e0bdc0a78bb71b96203419282fb016a0d3c037832b085a0c1c041824b00162c9c07c8594879310d40e8827905ee053c5db835f101a0c2c3b4435588ce1de2193c5710a2507ee5e282bc83af075c23a877883af0eb4701816882b722540b483271092075c50581e11cc20d841ac815b118211c45d0889f017a1de40a781fa83af0c9c42483c90632056c1aa81d708a21fd21e4c32702d20f2417788b8879305a41ad877911ca053c17b4327912a05a40f083c903f60c9c1ad8361063209843fa8e6111822e8444f8555165e06b474641fb83fa07ea1e4c15b06b6051c19388d103fa1de40ac8062864f051c0a788d10ef1056e185831908621fd205ec21f02b6029c07082bb0f76065c5e2826d06c2051c51b403781fe061405e81790cce0bc414e8377006e051446f4037801205e433382f1053a0ddc07f8185006e13e4214806f04be183c45e854a806f05cc20681790cce087c07f80410c2e184c12a85c304be01bc19c85ad006e100403683c911290c7e07f80410c2611fc18f820e817b087c229884880db0c9c333806d07a619dc2908557043e212433380ff080211942e188830c1a183c27c80bd08190f4e1d683d8864f087c21e813310ee12bc25183270ad62f5a193c21f0ef2199c07f8423064e0f4a1ecc21f109204cc43b84af09462f5c10f8be487a7087c29f4133843e10d409983d307b22adc211806d0a4203fc1f28411075611640c2841e88b3087c4118c2102d20404137845584aa01021f2c21f0aaa108c1f28823083f199c10f8435083e184c20683a11bf10f9621a852102d20f9220fc21f0a42170c10a840102d20434411413381fe04cc1f24411953a34321f2c26f0846087c237845f0ef2220c12a85a7045e184c1298308826710d4211806d0a42087c07f81691046199c0c2846f08be1de44418179026626dc1d08bd7080210342e18af680db087c290806d10ee0f941098169104611b442481351bf10f9610f806d0a4203fc1f281691046199c1db83d087cb087c036887701fe09bc1db89a280db087c25784a300d90c9e1938612852b03fc30785030c21079e214803681ff079c1f28571090e087c251815b01fe199c57d882281ff0f942b889ed052a0f94251815b08fe087c43b882301fe05e44fb40ff89460f9423680ff02b6204a1f4c21f13450a56251804d07ca15c4243821f05290f9610f826f07d20f94117841108fe128c2d3841e88230f9430185ff07d2108c1378aa687cb09bc1f281e687f31eec3da87a7038100b63f7802d10390fa6208845507f220f4137845f086e20fc22785650c020fa222ac41104de008c232846d0eda21b40ab817904aa0104300842907c20c221e8c3d11091113e12a8006889309f418d43d188da21da14acafb08de1de20c6c7d109460fe414a86d681ff113c176818d01fe128c1e840ff889e0bb4333818d03ca0fe4243821f0bda2adc22480ff1c05114e2328882889f15c42438afb087b087c21e44498ae22bea21ec779087711d442444379546330a14ac21f0ace0a52210c2ed044910462b38410883f2afc610441d88de1bf2208c3f910090fa6117894307d1102645a821288031eec45a87f487d31a7c1ed43e7949e0fb21f2c47f000d0f8e08b837887c30b2c164806e87bf15542118667125d05060a080c687bb09bc00343d18cce0fe410f841703ca2adc10f87490ac507960bc89bb06f20a340f2840c879f)))) (q (q (q (ReplayFast.packedGroup 6 0x1fe20683b880ef003c03b881c805b003c40e846908e621c4297877280570664015802d0ee6037c0538871093623b403f8893001e20741768a6f0c89037e0168773001e36ac40e402b801e2074016877302f20bb405180e5001e2074016877305da01fc0f587b501460ad40cb8893005607b413886a881ab05e406f80d480ff003c40e802d0ee60bb40cc866700fe0f8c14e81e480ff003c40e802d0ee601fc3da813d1086380c6d1407f801e207401687730332199c03f86770fdd02ee18f851080ff003c40e802d0ee606640bc80bb058201fc43e845f10e205044d9407f801e2074016877305da0664087880700fe305c09a8e0312f621c20a6c2ed029902ee0168773001e207405d8175084102ee007881d0176199c0ccc00f103a00b43b9817585da24544ac414d81460ae205dc00f103a00b43b9828d0f1a0bb41b94085839e0bb40b5837306f20b2c206407f801e20740168773039e0bb405d87ef00fe1ed414e814d07c205d41fa81e7001e20740e7802d0ee60bb40a683e102ea0fd40cc8085100d0536007881d01761fbc03f87b5053a00b43b981cf0332201c17682a3044a021623180848177003c40e802d0ee60bb413d8d4b161e21f405d846302e503a60e7830905ea05ca03fc00f103a00b43b981cf0332201c006826d05da05d41508378805b003c40e802d05be1fbc17587b500fe0c2c1b3836508e6070c30f86510996081c44980e908de2e74194887105ee053440383d5041a000c286420d884a008a103c00f103a00b416f87ef0386187c03f830b0ca2132c0d385c308e60d941b18367038e10a41ea880714d60c3a0e3c50d01fe184a0e1c00f103a00b416f87ef00fe0c2c13e88070552119c43e8473058e02b419641ad847e1ca20cfc6170c26081c2a4407f80fe003c40e819f08e6199a0cfc00f103a00b416f87ef05d61ed403f81ad13da15c4239802308ce067c43e41b786ea140430941ad801e20740e783170353170c204407f836e11cc007881d038e06b4016807f06d6293c11e800f103a00b417587b505be1fbc0d4801b100e00340e141a9801e207401682eb0f6a0b7c3f7862f035101fe007881d035a00b417587b505be1fbc449837506fe01fc21841c788e60bdc0e341f185b60f6a0e9c01b06060dfc037816f06e9070e1438316836f224c007881d005a0bac3da827114f617dc2e181ad01d20c5a0d6c473005a003c40e836d05d61ed416f87ef112618bc16e832908de21c407482f703531a2c15988ed0352201c0a6c323029906a61188209081602341fe85b6833f108c09a83a1116a1034526418f84261854214826c82db21bc005404784f6011a0acc55d02be05bc1bf8706829b0aa430f883111260a9c31981c30aea16140b640d186e20dcc1428a4e805b00b415b407382f6325a031c21b069900b60c788ec801f01cc03180d1001e053444a802d0936153a016c0d106a60ba42e5800f08d2117c43e8255005a224c61d844f0636097c1668943141201ba016c7451062018c0a68895005a0e6c3f7402d86a603442e5802d0f6a0bbc17481f71ac100b6068800f06a60ba42e58073005a07dc22d414d86a6034417485cb00e6053440381590f6a00b40fb84fa82b30bbc155414d80c601cc1a9814d0fde00b418681b6829b03442e58073029a21f414f8d4b1bfe1ed20a6c0d108be003a097c317042a147a090c30b0635034609781590ee60534090802308ce11cc43e832d06d2095421f800b07660ed41d8819f01a214220acc121194d0536090814d194e1dca0a6c33d08e604bc00581ad004601cc05e80631a8a224c0a687ef063228ea0a6c0b5072104be03980630f6a04bc0ad8772825f01cc1a987b5005a37fc053821d05c6249a090c487024212c444a8aa5024212c444a843500e620c43a28499024212bc25183db096201cc1ec889318760854003831709f20c2c4b2861282430c5409087b505de029c097412180e60d4c01684730ee6029c17180891c11018e09085cb0ee60b44239806282430b4409082ef025f04bc15d412180e60d4c16887b5005a06a410e40cf858a0b52039c14d1a5e01cc16882bc80e70534697812102b218bc1068807069e0b8437f809d014e002c3b981d3029e01cc0f8802b05b202b406742fb9a5e0b8400581d31ab613fa106c14d1a5e04846378773029e1ae41ad414d82420d4c0a683250b4223b20a6c14d05a21a2a0a6c20d100e05343b9815908e6053c3da8c6114760d84449830b04c20bf4180861f05f6106428f83ba86030c9c319420d829a1dcc239846710fa1ed4106848718c22edc23a889304aa30ec4c88842841b25e40ac414d8242029c349821c8243172c09086931a450486007835f1126172c09087b502ba122a090c35305d20564007835f0642201c00d87ef112604841858301041a11a413783bb116a170c18482f501821102090c35305d20564007835f0642201c00d87ef112611bc3a2835906b6099c0a683bb174a288c090861b11f624a21ddc26f04261464047831707b60b3421e435f82b218bc1af8807069e0d7c40385cb02b20b8c47681b10776116222dcd4b1525116616882b4877725ec007435f86a60ba41af87ef03ee1162181c2cd06050d7e476815910621d141cd805682b3225405e81871126116c2e588ed0c8a0b8c17787ef0f6a09e41ae88070b2a) (ReplayFast.packedGroup 6 0x15e466788fe825f003c3b2870f0eee04bc12287610d7a23545ef8ccf09dd074663183248243003c21a812118c209e40fb81d10dcd09e608f87608243003c090827912121d7a162c42305aa0b120ecc1d9062d0b163f688050a0d076616282b100de10a40ec80c107b90b560608681010504be0fb83970426106409742d183ee1cca15dc03505730494007426d8ff61c8c47f4245893a165a0d6c027043904862bf82c10c66154c30d837b143e0e6a01ac157006a2c4c00a815708de00d4007808f01961ddc23686cb084609bc12a8041028e04841ad40cb88de07940c44035801e055c00a808f006a0124137811316e6003c122811303ca09e413680cb0fea0d74406876904aa0c2c0d6426d801e07944d14245822607946fc403582ae005401a82450296044c6fc844f04aa170c117821308022c0c2d383a8849f0304283424584f2091412a8d7b063509160078245193e170c1c58b7c848b03746fc423f909218f431f84a5102900d60078157011e126c0f28113006a108c03480bf0c6e15c42c6832b0b7e170c11789430a6e2d4c037839f077a32145a240bf84260edc2b88636806b11b422f883f04aa08fc3f182e3017e1c8401a423f8352001a0f2c49b19b504e62d3822f057102a621180690b4e08bc2df4015801e005441180490152055c24484b10272013c3c5825506d210fc2c48066827302a43768156815302a4237804e8153087c024846b049e068422f881904aa113c0b0831b04d6097c16d894308da287440987df05c60ac44e64015801e00543b1846f02ae02a41378821022b15fc122811c810717e42118139022a030404181d9042a0f6c514822907fd02a600a8763011e11bc0ab80a903ca04ee12a832d0fda08fc1ed84a30276142c3d98114847f085422741e5802a30a20ecc17f047d063e12081508317085417a84f902fd02a600a876308de055c410811d090e307440c825506d210fc28387b3076210aa00ac015015209bc4108987023902a600a80a70886003c00a80a9090e12bc402811d104208540c5842300d2318c0bf418b90321194409411d99b6003a054c0a706ae062c65387df095e0f6c054844e802b003c0478157031e09bc4108cf30afe11b4291881308be005420984250afe126c408872712f61fe400d85250c622c742fe806f0712188c08e8962802b204c40c80150fbe0b8c5128d4b056206ca00ac8191026126c408897b0ff2006c292863107020e2400a86d107462e6c1d2841100a9063e0ab81d912e901a6034818e83b309540f287df05c628946a58b03127a0ac40ec81b30751079612a815703ca06a422741e5811e003c4108cf308da25ec29188130ff21d0400d81e5063505860248255089e142c1ca831a811f023c0b0875b05ee267a0fdc2990f750586047800f02c2318c0fd8188847b11bc0ab41fb88de09b20b0c08f001e07ec0b0826c8313013c3bc4161886a11bc02787650e1e308415d8189028e05840b8806f047a006c3b0835b06c20c4413b85c08313062424842bb88de0aec3bb826f068e0d241ed8215089e2c4a15dc43508de013c610857f118a100a15cc2c506110aae00e826f0bf2108c0b081710a0e01bc060822f02fe16fc1148bb0851b008c3b141fb811e2c24136408f811e07ec14687ba83f7023c080800f03f609bc15583af02ad0aae13783e9084604cc28841fb851a07ec047889f05432dcc0074299809219f20fdc08f051a028c0fd428d80920a161a5863e811f023c0518bf111d2003a047c08f04db0bdc0ab420781ce0074080826f074d07ae1c08552811f0404007808f03d6083459e8206841b09bc21180410a220bd4060834901fe0f6c10a85be840f083429341eb951e023e0f58101040e09bc04784230a22010407f82f5065616fc1178b53070601ba047c0a304da065c15a82e3011e15c41428ae908da09c2047cae903522314575826f011e07b42ab842905321852136c0a3001e149c2b8826d08da36ec3f1428584de023c0f6855708520a6430b426d801e06a4136838504e3209c04d87fc84db09bc04781ed0aae2f02047c21304de14640f6808f047f12341ed4207886a081c089420d832e028c15e4207801e028c5f88cf283db006c181806e83d7003c0f5858d0a4607b40ab80e7070214a20f6c10103da09bc23688130846010412a897483db003c679882083d71e9408080a305ee055c0f6882104de2a0c21181eb0a2201043ef80ff05ea06a42df41ed8202028c007857f0c6618dc31284870ff2046c00d8303088907ae1718c470569079e12f81e5859a01ba0e1c1cf078e09b20dfc30b034d03e60df80f90eea0bd41e741bf84f60b9452a8a4e833303fc283418f85ea169a0c5c0bf065905d61bb84310ee9050614e854b05ba063a09ec3e1062d02a62e188b505b5001608d8005015203ea07ac04b0236001407a84c30ca60cc2079c16b06de0dfc07986530609043e1bc837305960dfa03bc31b06ea0bd41bf405981820f6a016c4a502f21aca015c0c1079d003e007805900ee1ed2007c02b112a003c40e802d080a037202cc10f0fde00ac44a802d00b104d631f858f0c79043e0f0802b112a00b4007881d080a0b7c60080d1037e062c08787730a5e28945498870821f003c40e802b112a00b420282df03460784064867d079a037e1a581170b6103462ae88b301a1)) (q (ReplayFast.packedGroup 6 0x3a02cc00700b2025c0c440a18142033428540a184aa0304441846510922f5c25780a081530b6c18b40a587a6220a04dc09b0e82268a04dc2551bf10166003800f00ae025c3b086250eb60b74525877703520a5c02c8a4f05920c240db80c1031d016614b82dd06ea0b2c02c83e0812f0b740bc82ed021d021e00382dd010603041e483c0810712bc4714059885212340bf8059038d01f6130837f0bee0bd41c740698072380a032ca4f06e9015e16e827d0036293c03b405581460bb406a403b84fa074a00ac2e702b1001e01d8299002a015c00380690fe9001e03e8007019200ec007801500aa053c02b8065010e09bc09d843500460eb40e080c50fc101960648083005209bc0328022810711d4038404988a2012202bc055000e032401d801500ae020c03e814f010e09bc09740878e3a00a2041c055000e015c16080c9007601240a7835b05821ae41aa4057800e003c01d8435002a015c2c6807d00460eb474c81c080fb0bdc01d40578192008c1d6805700e200a40ff826f02b60b140c5808280e3154c1bd81ee80af0b040648048800f005400380570ebe01a6170824680af001c38787650ef2003c01d843500aa005402b8499005209bc17b813b12020eb40e0405780aa001c3bc870f0eca00ec00a81e105ee0e6c014807d03fe09bc3b087330d72006c166835b001601bc0a382090b2a128c04340078076005417780a70d0a110c07282011286141427e82d7000d01260fe83928077015400a803b0092087c014806900ae0954464831a80d3005401d815708de2914027405782ae11bc01d804f002a117c1778d348077055c00a800f0076015c23686cb00d2095423781890b1a174c014826f08462af428340698272015e01d815700aa005400780570896095414f80710ea21fd42368849013600a41778069195e217c04b409b84de04cc4c84071802a015c225829f04aa01542368071005209bc0b080cf0136056c14585a6813709c43f14071801e0154236801500ae0bbc2c6844b053e01c4057806880e31f8c39788270a4e0e6c0cb83e480d304040518afe80af37e400a800f00d200a41378057080d01a617781e50202028c57f840680af108c034826306a20eac109403b82ae0054007812104aa059401d802903fe09bc0ad84368077059402a815708de003c00a8121007617b469782e1014a02a4141806f0196041c025823b011a1d4c2b48b2d07b6015c1a480fb023100ee0ab846f03121c3c3b2825503c21d7c01d802900fa09bc3b080cf089e0c6c03885c304260c2c29c81cd01360d6c0a485c0813705c41068436807711bc3af870f0eca06241cd809b086e00ec3b04165948a00520b0c1771411056e21181990ee10486090813984d2117c0ab403b83da05c4105803a8243055c6fc80e708da0794014815d11f9039e69782ef07c902961588b1080ab02943b18015001e04e402a804904de208c0ad802880ab048402a80e7043e122410d81610912159c4884161814a0a32073c139024202943b1800f1046056c073882082b7204423a81ee8273048400a81fd129e0af2090c0a5047a1d8a067c255089e079c18d40af893629ba052cc490029015602a88230532055c58480551046012422f881904aa113c18d81610b86097c13582db08da204c3a0806f08220e7c29b405580aa005469780a5001e033c3b180af104209bc073c13b0f150196211806501fe020c28340af8afe204439388c50ff2114449e87df007e106415680af08f9033e00a81e1017f24d465940a983aa033a02ac0a5001e02a43b1805510420aac01140a9814a0054007820701ce07ac01440a582ae0054054826f014a00a2054c157002a02a4410846d1026108c03280ff048208a41278bb08153055c052c0a5001e11b440881ee814b00540ab81e11a5e2c24047c0a3126a0ad202ac57f118a029200ac015011e1eec024867d00aa005404787bb043e01240ab863d179a0a4c2b2844f0c51023e02a80150f4a02a4047826f017e1b02047c0a9086a003c02a858d0c5e00543d2808f017e1b04090813b0f6211941fc4121814e2fc429340bf886a1c5c3d384988153003c02a858d011e1d1c0ab4055802a01543ad899f03f600543d280550eb6023c0a7800f015209bc3608a4b06b6189418587330f4502a600a808f00aa1d6c4cf8325001e02a4360813b0f9102a6168811f0f45015600a80550f76012431e8165024218fa02ac00f002a1e940478055024a055a02ac00f00aa09bc05486c080ab003c02a87a101521b0422f846d0f621ea412a813881531e9c23681ee80ab126c38b87a7073611b436087a9084601a405f832b0c6e15c4054861304aa030410a822f07560f044a1805507e617e2090c4a5006b0a941e04015811e005415d812102b60aec0908189002a023c01a804904de318444f4035857604840c48015006a023c33e8c61113e04ec44181d9042a1194162823e83b3048401a808f002a0aec33e818903ee31840ec889e83ef023c00a82bb02420c940adc15b031104be09d853e8243005401a82bb011e003c090812f04de1ddc0a78dcb0e9a20d41b0835b04ce09dc18581f70e66202a097c00f18c6005401a82bb001e023c09081d1025e053c13c835b06160c5c10a82c5004509e60a7800f106a1d34168880b1212099c13b81f78c4a09141ad86330622) (ReplayFast.packedGroup 6 0x12a416087190d721ccc00f80251732095c00580c3007e115c15681cb058e02dc3b7405b80ea005a024c01100b60324237804902ad016e01a804f0c5e003c032805b086a0d1432186a50455019601a802b8056019201ac00708e6004401a80710ef201d66978c6e80e3001c00b804e806b013c0088007001e01c400b802903c211c401a85790b1602043b38555010e01d417d875e810300a423880350b1615e40f080e700ea34bc053815d043a1f8a03ac15506c22ff4121849714be321c6688281010201d427b810b0212118c04c80f1171e136201ac0351a5e25bc53a403592de00d2043cd2f14e901c602780070022003c04380171a5e11c40388a74810f15fc00b803500af125c66d404f800e004402b81e10ec611a40ab8d2f017d00d603c8b1a8023001c2398011001e1d6c0928011009d004e14880348023001c2398007010e00446e7801280c72f3431e80630c7d004e009800f002218bc5b98089086a0d1465383be8113044c0de80438c7e2f3431e80f71c290046009804302ae00442608324808710d402180878ec601f600382b9003101de171819a80d7028c70e406988d2019604881568027004c02bc473000d004e007804100261eec3ad80a7057a065c4748055814e06ba009c0550082001c0098779014e015c17180891c61015e003805702aa372c1254057801e1fd4053801103423a8c21a851900d633c2009c0550082001c00780570eca1c3c6318013026d015e02b8041001e029c10e819711d2029c0d64057801e0744020800f014e06440084013892e05545fe8ccf163a0d846638d8b04ce23fc094801280ab010441187630f4a003c63180a70d75013e00380170f49010e00b80068083055c015c469000d006e0e48b9b13ea02e200cc46902ad001e003801900360b7402b83168037001c16e801b07c205ec00c837903d209ec33e821f0056024c003817b05ba115400d804f000e05ec00c8b2280570bfc016844e8033006400d800705ba0414032802a805b010431e402b800e0b7400d827b020a00ac1e7802d0086293c32082d701dd01065e680408033015400d800705ba006418b8065843e18fc25a80410c79015600d800705ba006431f831b00870b7417a84fd024d01062b28292805b001c16e80768033006c00382dd0cfa0064058804e8033006c00382dd0cfa0d941f0800f008201543a08043005a113c0a98387003207c2021c00700360b7433e82cf000e0b7400d821f008219f4021800e80ab0104003801b043e0b7433e800f04aa0b3c021c12d0033052c63980188083001c00d82dd01b9006e00382dd0036010417280f88083001c00d804305ba0194020806900aa1de2034c2dd02f205d2020c0070036010c16e83e10082095403e874100d20f42020c3e102f6220c2338041031101f6045877880ab119c052404380fa006c00382dd008600a414e8087081e089402a4087800e006c021802900fa0b741788087149e01561178055018a0c22043c2f102820b7406380ff030a0ea41b48900808701f400d800705ba003c04380430546026c0bc857f0e3204c4447409b80fa006c00382dd06ee09843ba82f50612170c331408785ba0862021c1e1023e010a03ec00707c20b7400d807300cb001c175801a80af0f5c1b94055845e0f7a020c2f11ae5006e020801b000e0b7402a831b05ba022c1f0405584aa14fa00dc04100360154007800705ba01f42c688c508921e8a02ac0af0037001c16e805500361b0414b8057010e0c241178064810f001c16e8a0f07c1015e003801b0d8209543d880570136117c04387ae8137030417a82dd149e140411785bf02fe1baa02bc0c105ea0b741f0820f085212340bf83c08037001c007809b0afe015c00d80a88137003c003857f04fa02a203ec2550f91015600382dd00820154023800705ba01f418d82dd05ea03041bf8375149e140404d87f3045e16fc0bf82291755026e16e82f506fe0dd428082f506fe030412a82dd08ce22040d481b702fe054200dc2dd06ea006c527407d800e0f840bd82cb06fe0b74045825508ce008c44084230175015600382dd008e015202bc2dd00f901560078041000e026c02a8057014101562bf82dd118a015418485c30bee22d4130828700c9015602b80548137026c02040a19912292a04dc00707c209f4007857f05ba231402a808b90fe008a02ac25519dd010600382dd001e010402a809b03121fd40bc827b05ce0ddc045889f00da0282045c2dd04f60b9c0bc83770bda166c12d8d4b04a2220c037808b01ca029c22f887681370154007809b18c61d6a063c5110a16108c062c2551201026e020800705ba05e404d87a104f60b9c1b940a9918a1e8a050c17301d20bd4302850c813702bc02ac041000e0b7402a80470ebd025e117810480b3045c1ba4055812e001a020c00705ba003c02087bb0312026c063809b00b201040c4800702f2003c3dd82dd18e602a4050800705ba026c02087bb001e016463980a9031201540bc88771346117c062888303ea2adc12a813e8137010400383e10312026c0348876813701040c4800705ba026a02ac00705ba0152063c89f00da06a41fd83091092095422940c582f20b7433c850b083603045eb40418582001c16e80c50eb605e4176837306f20b2c1f08093011601040718255018d031602c80af98c6))) (q (q (ReplayFast.packedGroup 6 0x242dd40218d82087c0048007017a0f143dd82970cce00840bc82f1006e00fc041850b06ee14440a2842900de097412c8053165e06ac0f986090469008610f87790876087c00486670846061407f842f0a0e136c29f40178d8211a43d78d6b02ae0bc400482970aaa00f46ef4009802e003c0108b73009200b4004805a805b003c0108b73001200b401d80470f521eec3d088ef080a01040d181b501bd011e01d802d008e21240b687f4808f00b401d80090406259a01dc02d007200b40048405007623bc026403b805a002416080210bda001c01d8047002100ee016800900220bac2028073022205e42308a9f0e1100b600380bd10460024010800f0b0600b40ab84b119f100b60168009002100b600380bd003f31243d2400980ae001c05e801f005a208c3dd87f5001200ba00fc01f005a1eec0178007004217b419d871900ba00ec406402d809200b400f40498192001c05e8049032e20ea00fc007017a007c3d2405b88ea062202bc2a1004101260108a35001d011e20282ed008e04d423d403b800e0c8c01d4047880a05e4176847b06f2166c12983388083101416f81b5079900ee0108ba7000d00763338117003a17e201ac66705d60a741f14021802e00d400380bd078a008408988ef113d0086003800f006a02f41e2803b008201b402380210045011e01d8023006a001c05e83c50082087c3dd800f00da199c21185f902ce293c20680470fea0b7c19a81930015011e00781a1116a170c5b88612808300d400380bd078a01040238049004600ea024c035043e0f7c0c2818d0ac61594615404188de00ee01a8007017a0f14333800f031205e4176803b008e029c04180e5008201b41fd89388083029c342403b800e00d410f80bd078a0624007804100da00ea020c21f006e00ee1fd89a2806b005c01a881f006a001c05e88210a5e044a01ac03b006a0102023c04d0ce621da020c47308d20104023876d0ef219cc19f404788d2011c2978876808f19cc144404188d2001c0ab82b90df900ee2398469001e00ec2c68043163611a4020814d0ed9010e05181fd0ed90106234803b02ae07f40c8800e807711cc01d80410ef219cc0214041829a00ee00380bd104601a437e403594ba001a018c4730df900964f68006802f003c4bf8006802311bc0c44007800e11cc0088017001e01240038031007600942388767006a1ddc5e88cf314be065c3b082bd04fa10643434035839e0104023875f035200342ee402585da009401a82ed170233ca012c1cf004900ee00b801106a61eb42b740318062003c024862f000e00ec5e881fd08860e741a18833028500ee008800f00920bb441983e48063005c02b8011006a073c042803b00621d8201ac1dd0eed00c60e780310069015e0038017002211a4014c0290eb61db40fe83ee805339640144049800e11cc00b804900221de4027c2ed1cb9012600b8011000e01240dd863d08d2060a024c017002206ec303404184260a5c0e1403f851e0f2a01ac353008e0fc200cc0ad0166177c44140178e32001c0078017006a00640d088e9005d00660078035002e004400380190d8200fc02b802e807f001c008801708e61d6c234876d03fa34f452d40398f7600ae1758d4e803311cc0e7802b00321de2015c1c505d600ac14d877507c2057c1b9402b86e200ac1bc4035802e0044003802d88e609fa015c16f07c1005e0038471002d00a61a9808e802f001c00b84691c0620f2012c02b06e216a41b94017801e00942c188d9000e00940078583002e00a43dd846916b61eba014c017000e00942f68011037618fc0168029068a2632014c063007204f2012c011000e003c01a81a1007e0094631889e804b073c014802518c61fd2014c1cf035200a446c403f85da06ec31f8047007e1fcc0dd885708fe00ac1b983710612058c36d403f83760bb450e846904c201341b8803907c100d600780170022001c36081cf006a1eec2c6846916b6013201ac0170d8200440e78007055e18f45e68599078212a44c6402b859601fc1f040298ae20c5c16583e1081a1052012c09705ce09ec3c6827515f201ba00bc00f03c2005c3608a35032e0afc6698006802f004401e82f100120a740e7855503be267411787250c1d004600b8011000e007e239801f0ec5005e03e80171692001a00cc58d12dd005e0038025002e055438e8018803f11a40154019800e003c01280170022007c00c8029075a00fc0174029886a2f4200cc00f000e004400b8025003e00a400c803d05de155405388d112d633b422186a70e9e03f40be81f900c2109c5f3856303be150200fc0290aaa0eb40aa81bd08d2055c38c801f06c215c41308b1f0c76183c25d82d2803f0554293836106b60694110826504e600d42438495003e14941c683810d9e111c34d809d0252040a01ac15506b6149c0ce81a504420424085801f1d3204a404c80d2805703840ab402580560094003821717a100ae0158025802e001c0078025006a00ba01fc58d11d218cc31b81a50c46188424981b91ab100d62c6846902ae07f46a64025800e0044012804101ae3672012c011001e005c05182ef0b1a35242934017802200d400b81870051005e0088007002e29142288b58802f013c0038049006a0044524805b002e02ac03d83db09523274321857119ea003c003854d1d32) (ReplayFast.packedGroup 6 0x1ddc3b0829700050016007800502ae00040048007044600140068007001e055c005894d0df9003600380bd10450016002800b88e60002002c00d000a002c2604005801a003c00280170ed9001600680090002001c00a816b05ce0cbc008807900090046004800d02d600541738007001e000419d829706de1b340258b451ad5003638c8009001e001c00680110eda1d7c1a2837d0eee22242014011801a0244009400d8012003c01480110ebe1c64004800d0805004638c801100f200241a986ba802300240078001000e1db43f4816b002227a4006887510020a5c02182ed01e603d41ea401783fa2fba002c33b052e0dbc366833700960012009c00f0012010c1618b288023003c0008009000e1ebc00b803f0bda0cea007c4690001002e0518bee800708c459640018002000c005800900a2006c00780190002000c0058157022e20ac0048007002621dc1768417003a0f943a1819715f601045de84870a5a004424f87e908f21b7200dc0010006002c004843900320004001800b02ae045c003801b10ee1244243804d15f6199c3a1401b82ae045c1a584908033000c00587af002621dc0ab80010e72001c0b48035007621d2009c0010006002c0ab84050509002e00080130016001c0018169001201aa009c007083a002e001800b0036004c00f8113000e000408b80090cce17d400c830b08522994265841e803f004c00d800b160a001c000811700120a5c333837500320c2c21481a714ca170c26581c6802700240018001022e006c009801d85da0fb408940138036002c00380130002045c00480030922044c07f82970cce016418581a70b86184c2118436803700dc00540118146046c02581da8017002c0084013800e004c0008009000605a43d280e70839004e000800900261b0420b80351791004e003802d0012000401c834b00250006003801b0006007443b861f0002003c0268667149621d200ec0010006006c202804c803700040018009000e006c010801f0936007408982970cce043457d857108de1d7c21b8423033d007600e801e8043009401080010012006c003800302d211bc3ad87ad003a008a012c003003610da010c0010012008420281230025008e36089bb07ce097c1ef40138302285c2dd801280431eec004800107de006c0018c02803f004400dc0010006002420b8113003a0004005c009009e0bb40bc84050246101450b8379045a0ada000c007000605a4005801f0016000c00381690012006c2f680770002001c4f48b32803b001c548800e8037003c00580c9000e000c0b487271022055c0048113078a187c5ff897b0ff211b422f88131032108c00e87df003615241d286bb0786009c06c82b6803b0b8c6a58a25068206ca005c007000610740ab400385ee001c00e894d000e007455680210006007400386fd001e00240058023176e053c51d89ed19fa09146678c450d1a0d8418e857104c208c413640238012000c00e80070dfa110c2b782b300160094011882113da15c42338819016a0cac0ca8232804b008400181e105e600242b74023801e009400ec003000e02f441184b1078a008449e86430a3615c4020401987aa17d2001c52f003200f417b80030042001c0048023005600cc14b8667003a108c02f8487094612bc07f8613085a25e42b68d7c8067001c3f989511016305c28d402b804600ac14b8667003a108c25180ff154e184c11885490b8622d4595402b86a625443f88209046207a41134003807a0024001802385be04347164003807a002401187770ebe0a5c0158003004600640078007007a1ddc3af8009052e00ac28d86870eca111c1c080330ec2333c1538bb3048a0932019c009088e1f9414b802103c22d040228399046e0fac06d8a4f006602541ea402b804207840038c17116a155c3b085c3052a002400581b1041200aa01ec03d0031010600780070b92149c0f18acc807b0454007402b801210fc03387e50471006601080090056006402087f5113e00f414b8667003a108c07f819e808310142588c9d12b500660c4803d0042001c004802b11de1fd44f4801913ba20345e28b2f056e082420c8595044e0c1c1b3848310fd00ae16f8c0101a210145e24021800e003c010802b008e01043d240478042001c0158009008e1eec30f800f0bda0922023c405096232740098640805700ac0108047000e17b43178333001e15fc0eb83f6808f003c003802b001202f441184b10c8615c42268c3280570084007802511de00aa012c57f0049010667080bc807b008c0c4403b8e32003c003857f0c3e00242e48d3f013e2efa01bc007005b187c525800e8043002402a8021005a1d6c01b87a505ee053c003861f00120d841ad826106260c043d140378d8200dc2118021005a002414b8667003a121c07f84a3095e184c1e085c30cce001c00489790f4606fc108401d803a199c14b85f90016293c0bd81b1040a0234119822900a500de0038021129a00b44b6875a805b03840108007005a002436081ff0dfa00ec01b878b000e187c004803c806f001c37e800903fe187c01b803d85ee28ec1808e18806f001c007844b001207fc21a87df05ee00dc3fc893d046215c407f8cf8806f187c19182a9006d00ee360803b0aaa002417d403b800e00b401186fc806f187409582f90ca203ac0768432805b)) (q (ReplayFast.packedGroup 1 0x55c00482ed1c5d002e00180a700121aea001c007000200c4001800b04fd000e000802f0002001c01880050002125c08e80070012297c57d85710016) (ReplayFast.packedGroup 0 0x3a480030002001c0028a5d0179000e0058003001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h30 h44 h52 h58 h59 h60 h64 h66 h73 h90 h94 h113
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4056,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1046 u5 5),Z1958,Z2888⟩,⟨⟨(R u7 Z344 7),Z4143,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1205,(R u101 Z2311 101),(R Z3316 u124 124)⟩,⟨Z661,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2470,Z3821⟩,⟨Z811,Z1712,Z2765,Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4075,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1088,Z2053,(R u57 Z3110 57)⟩,⟨⟨(R Z464 u26 26),Z4164,(R Z464 u26 26),(R Z464 u26 26)⟩,Z1228,Z2354,Z3386⟩,⟨(R u7 Z710 7),Z1565,Z2541,Z3906⟩,⟨Z877,Z1773,Z2788,Z3982⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4107,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u7 Z1135 7),(R (R Z2165 u105 105) u108 108),(R (R Z3208 u94 94) u125 125)⟩,⟨Z538,Z1341,Z2375,Z3505⟩,⟨(R u71 Z748 71),Z1591,Z2639,Z3925⟩,⟨Z917,(R Z1868 u108 108),Z2805,Z4001⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4124,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1182,(R u44 Z2227 44),(R Z3262 u123 123)⟩,⟨(R Z596 u108 108),(R u90 Z1422 90),Z2415,Z3666⟩,⟨Z788,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u37 Z2710 37),Z3944⟩,⟨Z970,(R u37 Z1907 37),Z2841,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1054,(R u37 (R u7 Z1974 7) 37),Z2897⟩,⟨⟨(R u71 Z365 71),Z4148,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1213,Z2332,Z3321⟩,⟨(R (R Z676 u30 30) u142 142),(R (R Z1499 u89 89) u125 125),(R Z2483 u108 108),Z3854⟩,⟨(R (R Z833 u49 49) u145 145),Z1729,Z2769,Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4082,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1101 u30 30) u150 150),Z2057,(R u57 Z3117 57)⟩,⟨(R u90 Z485 90),(R u57 Z1248 57),Z2361,Z3424⟩,⟨(R u7 Z719 7),Z1571,(R (R (R Z2564 u49 49) u52 52) u178 178),Z3910⟩,⟨(R Z889 u26 26),(R Z1814 u97 97),Z2793,Z3987⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4112,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1145 7),(R (R Z2169 u108 108) u122 122),Z3226⟩,⟨Z546,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2380,Z3548⟩,⟨Z761,Z1597,Z2679,Z3929⟩,⟨Z926,(R u37 Z1883 37),Z2811,Z4006⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4130,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1189,(R u60 (R u44 Z2235 44) 60),Z3294⟩,⟨Z602,Z1428,Z2432,Z3691⟩,⟨Z795,Z1641,(R u101 Z2736 101),Z3949⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 Z1913 37),Z2855,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4065,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1064,(R u101 (R u71 Z2000 71) 101),Z2908⟩,⟨⟨(R u71 Z369 71),Z4153,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1220,Z2341,Z3328⟩,⟨Z685,Z1556,(R Z2487 u108 108),Z3896⟩,⟨(R u65 Z849 65),Z1750,Z2773,Z3972⟩⟩,⟨⟨⟨Z161,Z4091,Z161,Z161⟩,(R Z1123 u94 94),(R u57 Z2074 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z499,(R u57 Z1254 57),Z2367,Z3469⟩,⟨(R u7 Z725 7),Z1582,Z2586,Z3916⟩,⟨(R u90 Z895 90),Z1845,Z2797,Z3991⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4116,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u71 Z1161 71),Z2188,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z573,Z1384,Z2392,Z3633⟩,⟨Z771,Z1605,Z2686,Z3935⟩,⟨Z943,(R u101 Z1891 101),Z2829,Z4010⟩⟩,⟨⟨⟨Z334,Z4134,Z334,Z334⟩,Z1195,(R u60 (R u44 Z2240 44) 60),Z3304⟩,⟨(R Z625 u5 5),Z1437,(R u44 Z2448 44),Z3746⟩,⟨Z799,(R Z1654 u94 94),Z2753,Z3953⟩,⟨Z1017,(R u101 Z1935 101),Z2869,Z4045⟩⟩⟩,⟨⟨⟨⟨Z88,Z4071,Z88,Z88⟩,(R Z1075 u69 69),Z2033,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z392 1),Z4158,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1224,Z2346,Z3380⟩,⟨(R Z702 u94 94),Z1560,(R u121 (R u113 Z2525 113) 121),Z3900⟩,⟨Z865,(R (R Z1761 u66 66) u97 97),Z2781,Z3976⟩⟩,⟨⟨⟨Z185,Z4101,Z185,Z185⟩,(R Z1127 u94 94),(R u44 Z2128 44),Z3198⟩,⟨Z515,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z2371,Z3495⟩,⟨(R u71 Z740 71),Z1586,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3921⟩,⟨Z903,Z1860,Z2801,Z3995⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4120,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1169 71),(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨Z586,(R (R Z1391 u89 89) u123 123),Z2408,Z3651⟩,⟨Z777,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2695 u124 124),Z3939⟩,⟨Z958,(R u101 Z1901 101),Z2834,Z4015⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4139,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1200,(R u37 Z2278 37),(R Z3311 u124 124)⟩,⟨(R (R Z647 u69 69) u73 73),(R (R Z1470 u30 30) u157 157),Z2463,Z3756⟩,⟨Z803,(R Z1658 u94 94),Z2758,Z3958⟩,⟨Z1021,(R u101 Z1939 101),(R (R Z2883 u64 64) u184 184),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4057,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1047 u5 5),(R u37 (R u7 Z1962 7) 37),Z2889⟩,⟨⟨(R u71 Z362 71),Z4145,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1209,(R u101 Z2317 101),Z3317⟩,⟨(R (R Z673 u30 30) u142 142),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2475,Z3823⟩,⟨(R u1 Z814 1),Z1724,Z2766,Z3964⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4077,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1089,Z2054,(R u57 Z3111 57)⟩,⟨⟨(R u90 Z478 90),Z4167,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1229,Z2356,Z3388⟩,⟨(R u7 Z713 7),Z1566,Z2560,Z3907⟩,⟨Z880,Z1787,Z2790,Z3983⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4108,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u7 Z1137 7),(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R Z540 u73 73),Z1355,Z2376,Z3524⟩,⟨(R u71 Z749 71),Z1592,(R Z2645 u123 123),Z3926⟩,⟨Z919,(R Z1869 u108 108),Z2806,Z4002⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4125,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1183,(R u60 (R u44 Z2229 44) 60),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z597 u108 108),(R u90 Z1423 90),Z2418,Z3668⟩,⟨Z790,Z1637,(R u37 Z2716 37),Z3945⟩,⟨Z971,(R u37 Z1908 37),Z2843,Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4061,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1056,(R u101 (R u71 Z1988 71) 101),Z2903⟩,⟨⟨(R u71 Z366 71),Z4149,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1215,Z2335,Z3322⟩,⟨(R (R Z678 u30 30) u142 142),Z1553,(R Z2484 u108 108),Z3866⟩,⟨(R u65 Z840 65),Z1732,Z2770,Z3969⟩⟩,⟨⟨⟨Z141,Z4085,Z141,Z141⟩,Z1109,Z2060,(R u57 Z3118 57)⟩,⟨(R (R Z488 u66 66) u73 73),(R u57 Z1250 57),Z2362,Z3427⟩,⟨(R u7 Z720 7),Z1572,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),Z3911⟩,⟨Z891,(R Z1817 u97 97),Z2794,Z3988⟩⟩,⟨⟨⟨Z287,Z4113,Z287,Z287⟩,(R u7 Z1146 7),Z2170,Z3231⟩,⟨(R u44 Z553 44),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2382,Z3551⟩,⟨Z764,Z1598,Z2680,Z3930⟩,⟨Z932,(R u37 Z1885 37),Z2813,Z4007⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4131,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1191,(R u44 Z2236 44),Z3298⟩,⟨Z605,(R u90 Z1431 90),Z2434,Z3696⟩,⟨Z796,Z1649,(R u113 (R u101 Z2738 101) 113),Z3950⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1932 101),Z2858,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4067,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1067,Z2011,Z2909⟩,⟨⟨(R u71 Z370 71),Z4154,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1221,Z2343,Z3351⟩,⟨Z696,Z1557,(R u121 (R u113 Z2516 113) 121),Z3897⟩,⟨(R u113 (R u65 Z853 65) 113),Z1752,Z2776,Z3973⟩⟩,⟨⟨⟨Z163,Z4093,Z163,Z163⟩,(R Z1124 u94 94),Z2086,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z503,(R u90 Z1328 90),Z2368,Z3472⟩,⟨(R u71 Z733 71),Z1583,(R Z2593 u122 122),Z3918⟩,⟨Z897,Z1847,Z2798,Z3992⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4117,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u71 Z1163 71),(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z575,(R Z1388 u89 89),Z2394,Z3635⟩,⟨Z772,Z1606,Z2689,Z3936⟩,⟨Z945,(R u101 Z1892 101),Z2830,Z4011⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4135,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1196,(R u60 (R u44 Z2242 44) 60),Z3305⟩,⟨Z628,(R Z1445 u124 124),Z2450,Z3752⟩,⟨Z800,(R Z1655 u94 94),Z2754,Z3954⟩,⟨Z1018,(R u101 Z1936 101),Z2875,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4072,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1076,Z2048,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z398 1),Z4160,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1225,Z2348,Z3382⟩,⟨(R Z704 u94 94),Z1562,(R u121 (R u113 Z2529 113) 121),Z3901⟩,⟨Z868,(R (R Z1762 u66 66) u97 97),Z2783,Z3978⟩⟩,⟨⟨⟨Z186,Z4104,Z186,Z186⟩,(R Z1128 u94 94),(R (R Z2142 u58 58) u170 170),(R (R Z3205 u122 122) u125 125)⟩,⟨Z525,(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2372,Z3496⟩,⟨(R u71 Z742 71),Z1588,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3922⟩,⟨(R u90 Z905 90),(R Z1865 u108 108),Z2802,Z3997⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4121,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1171 71),(R (R Z2222 u105 105) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨Z593,(R Z1392 u123 123),Z2409,Z3661⟩,⟨Z778,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2697 u124 124),Z3940⟩,⟨Z961,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2836,Z4016⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4140,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1201,(R u37 Z2285 37),(R Z3312 u124 124)⟩,⟨(R (R Z651 u69 69) u73 73),(R (R Z1472 u30 30) u157 157),Z2464,Z3757⟩,⟨Z804,(R u37 (R u1 Z1666 1) 37),Z2760,Z3959⟩,⟨Z1022,(R u101 Z1940 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4058,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1050,(R u37 (R u7 Z1971 7) 37),Z2895⟩,⟨⟨(R u71 Z363 71),Z4146,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1210,(R (R Z2325 u105 105) u125 125),Z3318⟩,⟨(R Z674 u142 142),(R (R Z1497 u94 94) u125 125),Z2477,Z3824⟩,⟨(R u1 Z823 1),Z1726,Z2767,Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4078,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1097 u30 30) u150 150),Z2055,(R u57 Z3112 57)⟩,⟨Z479,Z1231,Z2358,Z3390⟩,⟨(R u7 Z714 7),Z1568,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),Z3908⟩,⟨Z883,Z1799,Z2791,Z3984⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4109,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u7 Z1139 7),(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3210 u94 94) u122 122)⟩,⟨(R Z541 u73 73),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2377,Z3525⟩,⟨(R u71 Z751 71),Z1594,Z2674,Z3927⟩,⟨Z922,(R Z1870 u108 108),Z2807,Z4003⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4128,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1184,(R u60 (R u44 Z2231 44) 60),Z3292⟩,⟨(R Z598 u108 108),Z1425,Z2420,Z3670⟩,⟨Z791,Z1638,(R u101 Z2729 101),Z3946⟩,⟨(R (R Z991 u28 28) u148 148),(R u37 Z1909 37),Z2847,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4063,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1058,(R u101 (R u71 Z1997 71) 101),Z2906⟩,⟨⟨(R u71 Z367 71),Z4151,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1217,Z2336,Z3324⟩,⟨Z679,Z1554,Z2485,Z3868⟩,⟨(R u65 Z843 65),Z1734,Z2771,Z3970⟩⟩,⟨⟨⟨Z155,Z4087,Z155,Z155⟩,Z1115,(R u57 Z2067 57),(R u57 Z3123 57)⟩,⟨Z493,(R u57 Z1251 57),Z2365,Z3430⟩,⟨(R u7 Z722 7),Z1580,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3913⟩,⟨(R u90 Z892 90),Z1818,Z2795,Z3989⟩⟩,⟨⟨⟨Z289,Z4114,Z289,Z289⟩,(R u7 Z1148 7),Z2183,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u44 Z555 44),Z1372,Z2385,Z3613⟩,⟨Z768,Z1600,Z2683,Z3931⟩,⟨Z935,(R u37 (R Z1888 u5 5) 37),Z2815,Z4008⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4132,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1193,(R u60 (R u44 Z2237 44) 60),Z3299⟩,⟨Z609,(R u90 Z1432 90),Z2435,Z3699⟩,⟨Z797,Z1650,(R u101 Z2742 101),Z3951⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1933 101),Z2859,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4069,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1072 u69 69),Z2025,Z2910⟩,⟨⟨Z386,Z4156,Z386,Z386⟩,Z1222,Z2344,Z3352⟩,⟨(R Z699 u94 94),Z1558,(R u121 (R u113 Z2519 113) 121),Z3898⟩,⟨(R u113 (R u65 Z856 65) 113),Z1755,Z2777,Z3974⟩⟩,⟨⟨⟨Z164,Z4095,Z164,Z164⟩,Z1125,Z2117,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z505,(R (R u90 (R Z1335 u89 89) 90) u94 94),Z2369,Z3488⟩,⟨(R u71 Z736 71),Z1584,Z2594,Z3919⟩,⟨(R u90 Z899 90),Z1848,Z2799,Z3993⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4118,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u71 Z1165 71),(R (R Z2218 u105 105) u108 108),Z3247⟩,⟨Z577,(R (R Z1389 u89 89) u123 123),Z2401,Z3644⟩,⟨Z774,Z1614,Z2692,Z3937⟩,⟨Z948,(R u101 Z1895 101),Z2832,Z4012⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4136,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1197,(R u60 (R u44 Z2243 44) 60),Z3306⟩,⟨Z635,Z1447,(R u44 Z2453 44),Z3753⟩,⟨Z801,(R Z1656 u94 94),Z2755,Z3955⟩,⟨Z1019,(R u101 Z1937 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4073,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1077,Z2049,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z440,Z4161,Z440,Z440⟩,Z1226,Z2349,Z3384⟩,⟨Z705,Z1563,(R u121 (R u113 Z2532 113) 121),Z3902⟩,⟨Z871,(R (R Z1763 u66 66) u97 97),Z2784,Z3979⟩⟩,⟨⟨⟨Z187,Z4105,Z187,Z187⟩,Z1129,Z2161,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨Z526,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2373,Z3500⟩,⟨(R u71 Z745 71),Z1589,(R u113 Z2623 113),Z3923⟩,⟨(R u90 Z908 90),(R Z1866 u108 108),Z2803,Z3998⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4122,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1172 71),(R u44 Z2225 44),(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z594 u108 108),(R (R Z1393 u89 89) u123 123),Z2411,Z3663⟩,⟨Z780,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2700,Z3941⟩,⟨Z964,Z1905,Z2837,Z4034⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4141,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1202,(R Z2299 u173 173),(R Z3313 u124 124)⟩,⟨Z652,Z1487,Z2465,Z3816⟩,⟨Z805,(R u37 (R u1 Z1672 1) 37),Z2762,Z3960⟩,⟨Z1023,(R u101 Z1941 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4059,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1051,(R u37 (R u7 Z1973 7) 37),Z2896⟩,⟨⟨(R u71 Z364 71),Z4147,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1212,Z2329,Z3319⟩,⟨(R (R Z675 u30 30) u142 142),(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z2482 u108 108),Z3825⟩,⟨(R u1 Z828 1),Z1728,Z2768,Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4079,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1098 u30 30) u150 150),Z2056,(R u57 Z3116 57)⟩,⟨(R u90 Z482 90),Z1233,Z2359,Z3412⟩,⟨(R u7 Z716 7),Z1569,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z3909⟩,⟨(R Z885 u26 26),(R Z1813 u97 97),Z2792,Z3985⟩⟩,⟨⟨⟨Z264,Z4110,Z264,Z264⟩,(R u7 Z1143 7),(R (R Z2168 u105 105) u122 122),Z3211⟩,⟨(R Z545 u73 73),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2379,Z3545⟩,⟨Z758,Z1595,Z2677,Z3928⟩,⟨Z924,(R u37 Z1874 37),Z2808,Z4005⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4129,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1187,(R u60 (R u44 Z2233 44) 60),Z3293⟩,⟨Z599,Z1426,Z2427,Z3689⟩,⟨Z794,Z1639,(R u113 (R u101 Z2732 101) 113),Z3948⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 Z1910 37),Z2850,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4064,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1060,(R u101 (R u71 Z1999 71) 101),Z2907⟩,⟨⟨(R u71 Z368 71),Z4152,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1219,Z2339,Z3325⟩,⟨Z683,Z1555,(R Z2486 u108 108),Z3895⟩,⟨(R u113 (R u65 Z847 65) 113),Z1749,Z2772,Z3971⟩⟩,⟨⟨⟨Z158,Z4089,Z158,Z158⟩,Z1121,(R u57 Z2070 57),Z3158⟩,⟨Z496,(R u57 Z1253 57),Z2366,Z3449⟩,⟨(R u7 Z723 7),Z1581,(R u113 Z2568 113),Z3915⟩,⟨Z894,Z1831,Z2796,Z3990⟩⟩,⟨⟨⟨Z293,Z4115,Z293,Z293⟩,(R u7 Z1149 7),Z2185,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z567 u28 28) u140 140),Z1373,Z2388,Z3632⟩,⟨Z770,Z1604,Z2685,Z3932⟩,⟨Z940,(R u101 Z1889 101),Z2824,Z4009⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4133,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1194,(R u60 (R u44 Z2239 44) 60),Z3300⟩,⟨(R Z621 u5 5),(R u90 Z1434 90),(R u44 Z2442 44),Z3745⟩,⟨Z798,(R Z1653 u94 94),(R u113 (R u101 Z2745 101) 113),Z3952⟩,⟨Z1004,(R u101 Z1934 101),Z2863,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4070,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1074 u69 69),Z2031,Z2911⟩,⟨⟨(R u1 Z389 1),Z4157,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1223,Z2345,Z3353⟩,⟨(R Z701 u94 94),Z1559,(R u121 (R u113 Z2523 113) 121),Z3899⟩,⟨Z864,(R (R Z1760 u66 66) u97 97),Z2780,Z3975⟩⟩,⟨⟨⟨Z184,Z4099,Z184,Z184⟩,(R Z1126 u94 94),Z2122,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z509,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2370,Z3489⟩,⟨(R u71 Z739 71),Z1585,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3920⟩,⟨(R u90 Z901 90),Z1857,Z2800,Z3994⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4119,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u71 Z1167 71),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3257⟩,⟨Z578,(R (R Z1390 u89 89) u123 123),Z2404,Z3645⟩,⟨Z775,(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z2694 u124 124),Z3938⟩,⟨Z952,(R u101 Z1896 101),Z2833,Z4013⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4138,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1199,Z2276,Z3310⟩,⟨(R (R Z646 u69 69) u73 73),(R (R Z1469 u30 30) u157 157),(R (R Z2459 u64 64) u176 176),Z3754⟩,⟨Z802,Z1657,Z2757,Z3956⟩,⟨Z1020,(R u101 Z1938 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4074,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1080,Z2051,(R u57 Z3106 57)⟩,⟨⟨Z447,Z4163,Z447,Z447⟩,Z1227,Z2351,Z3385⟩,⟨(R u7 Z707 7),Z1564,(R u113 (R Z2537 u97 97) 113),Z3905⟩,⟨Z876,Z1765,Z2786,Z3980⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4106,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u7 Z1132 7),(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨Z529,(R (R (R u90 Z1340 90) u94 94) u122 122),Z2374,Z3501⟩,⟨(R u71 Z746 71),Z1590,(R u113 Z2632 113),Z3924⟩,⟨(R Z913 u66 66),Z1867,Z2804,Z4000⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4123,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1175 71),(R u60 (R u44 Z2226 44) 60),(R Z3261 u125 125)⟩,⟨(R Z595 u108 108),(R u90 Z1421 90),Z2414,Z3665⟩,⟨Z787,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 Z2703 37),Z3943⟩,⟨Z969,(R u37 Z1906 37),Z2839,Z4035⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4142,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1203,(R u101 Z2304 101),(R Z3315 u124 124)⟩,⟨Z656,(R (R Z1494 u89 89) u94 94),Z2469,Z3820⟩,⟨Z808,(R u37 (R u1 Z1677 1) 37),Z2764,Z3961⟩,⟨Z1028,Z1957,Z2886,Z4055⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
