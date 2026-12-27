import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2462517 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12080021511) (lf 286739) (lf 286739)) (lf 102816082649251) (lf 7315628109) (lf 1941737)) (node (node (lf 1140957193) (lf 105564659515436) (lf 1140957193) (lf 1140957193)) (lf 12953460905) (lf 16711885001) (lf 14093884496544365527102)) (node (node (lf 88521223397517) (lf 2031683) (lf 88521223397517) (lf 88521223397517)) (lf 9224227823600260169882) (lf 53332690051105) (lf 3359011)) (node (lf 125905424130211) (lf 46734143692805) (lf 15638241449) (lf 3473749))) (node (node (node (lf 11074084997) (lf 12080021528) (lf 11074084997) (lf 11074084997)) (lf 103915728511147) (lf 1712209) (lf 2056419)) (node (node (lf 10109185075051814354963) (lf 13087703092) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 1482805) (lf 14967070875) (lf 2072801)) (node (node (lf 6375596059) (lf 14228774996) (lf 6375596059) (lf 6375596059)) (lf 139100905906333) (lf 15369789603) (lf 3457327)) (node (lf 8412490009117514285188) (lf 7822338331541218279556) (lf 15906726115) (lf 3490145))) (node (node (node (lf 40134926082057) (lf 94568469331996) (lf 40134926082057) (lf 40134926082057)) (lf 4228243499) (lf 12470404363979179180050) (lf 8389615675)) (node (node (lf 99516339626117) (lf 13893058618) (lf 99516339626117) (lf 99516339626117)) (lf 12416606375) (lf 68725718556701) (lf 3449251)) (node (node (lf 106113677893777) (lf 16644735060) (lf 106113677893777) (lf 106113677893777)) (lf 12953575599) (lf 1062977070778040516) (lf 3375425)) (node (lf 1035923583082487970) (lf 12101532530700077023240) (lf 16980484331) (lf 3309933))) (node (node (node (lf 112709673787525) (lf 98967321215016) (lf 112709673787525) (lf 112709673787525)) (lf 35737416605737) (lf 121510330671253) (lf 208915598884972)) (node (node (lf 32437539397651) (lf 126456722931776) (lf 32437539397651) (lf 32437539397651)) (lf 136901614280873) (lf 9298167940976811344076) (lf 3457297)) (node (node (lf 1351717) (lf 17047683198) (lf 1351717) (lf 1351717)) (lf 12953575585) (lf 57731273498697) (lf 3162443)) (node (lf 8560118005452542083208) (lf 1679555) (lf 1957999) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 13422362631) (lf 1597603) (lf 1597603)) (lf 1053944579064430763) (lf 13758931085) (lf 1071986469257216176)) (node (node (lf 3288473609) (lf 11543371820) (lf 3288473609) (lf 3288473609)) (lf 1466419) (lf 136904298930377) (lf 1148555359906676926)) (node (node (lf 121508719763613) (lf 17046683715) (lf 121508719763613) (lf 121508719763613)) (lf 103916399665309) (lf 12986944728738600452128) (lf 3326247)) (node (lf 99517413531813) (lf 97926090784102505085681668) (lf 16712016073) (lf 3391835))) (node (node (node (lf 11074183301) (lf 1597464) (lf 11074183301) (lf 11074183301)) (lf 130303739125901) (lf 12396576851988690042896) (lf 1859763)) (node (node (lf 46730922074131) (lf 116560312827956) (lf 46730922074131) (lf 46730922074131)) (lf 1387137825643986964) (lf 53332555817045) (lf 16711950529)) (node (node (lf 35736342749209) (lf 15302516836) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808193998979228) (lf 8634112179769926238370) (lf 3375413)) (node (lf 1368103) (lf 12027628456416746422278) (lf 16846250155) (lf 3391845))) (node (node (node (lf 110512261111941) (lf 10469531676) (lf 110512261111941) (lf 110512261111941)) (lf 91277957943850287122169894) (lf 1744981) (lf 17114833147)) (node (node (lf 98966516703364) (lf 126456320278586) (lf 98966516703364) (lf 98966516703364)) (lf 12819259559) (lf 123709890978005) (lf 3227913)) (node (node (lf 123158188531868) (lf 126458870415456) (lf 123158188531868) (lf 123158188531868)) (lf 140200551866543) (lf 1062977070777794724) (lf 3506497)) (node (lf 26940786663433) (lf 8560226109437932765320) (lf 139104127639725) (lf 3342703))) (node (node (node (lf 918820095555379332) (lf 13087604776) (lf 918820095555379332) (lf 918820095555379332)) (lf 11215841098488869093392) (lf 990909030104334484) (lf 16980599021)) (node (node (lf 10404369013426501148690) (lf 13422362691) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11585104751532957909018) (lf 9298167940976408625308) (lf 3424537)) (node (lf 55528894275619) (lf 565315) (lf 15638257893) (lf 3293515)) (node (lf 32438747504683) (lf 1925327) (lf 13503516619794991923246) (lf 3539325)))) (node (node (node (node (lf 4630585349) (lf 15301640199) (lf 4630585349) (lf 4630585349)) (lf 59926403964965) (lf 663631) (lf 974899)) (node (node (lf 10805715081) (lf 125355869110316) (lf 10805715081) (lf 10805715081)) (lf 3959840803) (lf 6241869907) (lf 17114833089)) (node (node (lf 8117414157133615939732) (lf 116561655005256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021021) (lf 8302034753247350751392) (lf 3522857)) (node (lf 125906229469349) (lf 112713432342661) (lf 9150634525732254580904) (lf 3211615))) (node (node (node (lf 73735) (lf 14227767320) (lf 73735) (lf 73735)) (lf 8707709976289488486540) (lf 14027432081) (lf 16712016089)) (node (node (lf 29139004497941) (lf 16644472884) (lf 29139004497941) (lf 29139004497941)) (lf 103916265447573) (lf 68725718605853) (lf 3195139)) (node (node (lf 35736342732825) (lf 2031823) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956091) (lf 59930162274341) (lf 3506485)) (node (lf 10847144907794593103878) (lf 1646665) (lf 68726792478765) (lf 3539301))) (node (node (node (lf 1155085) (lf 116558702215196) (lf 1155085) (lf 1155085)) (lf 16040452267) (lf 1531274456545771588) (lf 17114816747)) (node (node (lf 1261025489527668744) (lf 12885450816) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12953526453) (lf 123709890928845) (lf 3244301)) (node (node (lf 87650737709102135901454371) (lf 126459138850916) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738356162593) (lf 108203214755541699262988326) (lf 3227973)) (node (lf 10920688686960707141640) (lf 647245) (lf 16980484301) (lf 3424627))) (node (node (node (lf 647199) (lf 116559507521576) (lf 647199) (lf 647199)) (lf 106114751783081) (lf 1777863) (lf 1139548160517701820)) (node (node (lf 14631256219) (lf 14227767363) (lf 14631256219) (lf 14631256219)) (lf 105015911211163) (lf 12913153249393756454942) (lf 3195163)) (node (lf 55528894308389) (lf 1614019) (lf 16712016103) (lf 3244369)) (node (lf 10994736874783114616866) (lf 1053962173398220994) (lf 17114718439) (lf 3441023)))) (node (node (node (node (lf 2483200005) (lf 17046683655) (lf 2483200005) (lf 2483200005)) (lf 90673421184014633310388236) (lf 1712335) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 139649520484396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170915) (lf 14967087323) (lf 2089185)) (node (node (lf 2214846491) (lf 16644636744) (lf 2214846491) (lf 2214846491)) (lf 106115557073053) (lf 6778806307) (lf 3391789)) (node (lf 125905692565637) (lf 125908377247941) (lf 7315742763) (lf 3342687))) (node (node (node (lf 22541666164741) (lf 2031640) (lf 22541666164741) (lf 22541666164741)) (lf 3288719403) (lf 15101206673) (lf 2056315)) (node (node (lf 46732801155093) (lf 12482797626) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163571348) (lf 68725987057741) (lf 3285391)) (node (node (lf 35736342700049) (lf 17047347326) (lf 35736342700049) (lf 35736342700049)) (lf 69823216705567) (lf 13134568224772871192612) (lf 3440955)) (node (lf 15503532199) (lf 57729259970569) (lf 68726792233005) (lf 3457383))) (node (node (node (lf 9887797112474236461060) (lf 16644276252) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1450033) (lf 1531274456545656852) (lf 16846119099)) (node (node (lf 153933775577096) (lf 13893107776) (lf 153933775577096) (lf 153933775577096)) (lf 16711688377) (lf 139103053717709) (lf 3244303)) (node (node (lf 15235063971) (lf 16644882534) (lf 15235063971) (lf 15235063971)) (lf 1441187619047604256) (lf 1071984270166999206) (lf 3408201)) (node (lf 128104447402149) (lf 876623) (lf 139104127590573) (lf 3187075))) (node (node (node (lf 1695889) (lf 16644374568) (lf 1695889) (lf 1695889)) (lf 11879686313) (lf 14564368585) (lf 69826438225983)) (node (node (lf 10478164982626875818004) (lf 15301640259) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 9224227824150620029098) (lf 17114587355) (lf 3391773)) (node (lf 55528894275589) (lf 1613893) (lf 136904835915945) (lf 3342675)) (node (lf 102816082665643) (lf 7315529805) (lf 1958125) (lf 196615))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12482723847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167055019) (lf 14832771277) (lf 1941713)) (node (node (lf 3288473613) (lf 11543273516) (lf 3288473613) (lf 3288473613)) (lf 11879653521) (lf 123709622493385) (lf 14093884494345342271550)) (node (node (lf 121506840682651) (lf 2031811) (lf 121506840682651) (lf 121506840682651)) (lf 106115557187765) (lf 53332555735073) (lf 3178789)) (node (lf 99517413499043) (lf 55530236715013) (lf 136904835899593) (lf 3490133))) (node (node (node (lf 13221568645) (lf 12482723864) (lf 13221568645) (lf 13221568645)) (lf 103915460059301) (lf 53331750395977) (lf 2056403)) (node (node (lf 1220629) (lf 109963242962996) (lf 1220629) (lf 1220629)) (lf 1387137825643986964) (lf 14698569883) (lf 2072769)) (node (node (lf 6375858207) (lf 15033172047) (lf 6375858207) (lf 6375858207)) (lf 7084401006900703232156) (lf 15772475619) (lf 3178801)) (node (lf 8412526037914533249156) (lf 8412634141899923931268) (lf 16040943843) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 98966515908636) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468971) (lf 1745107) (lf 8523833451)) (node (node (lf 117108525670533) (lf 116560715481146) (lf 117108525670533) (lf 117108525670533)) (lf 1515699) (lf 68725718491165) (lf 3482023)) (node (node (lf 123705863938193) (lf 138552693194836) (lf 123705863938193) (lf 123705863938193)) (lf 17114341567) (lf 1062977070778040484) (lf 3408193)) (node (lf 1384489) (lf 12101532530700077006856) (lf 15906726061) (lf 3342701))) (node (node (node (lf 95118293082253) (lf 102265856147496) (lf 95118293082253) (lf 95118293082253)) (lf 26941055115281) (lf 990910679573217476) (lf 208915598884956)) (node (node (lf 50031738724379) (lf 16644571200) (lf 50031738724379) (lf 50031738724379)) (lf 1116998273120764072) (lf 8265136760400524181660) (lf 3358995)) (node (node (lf 29139809902627) (lf 139654889193596) (lf 29139809902627) (lf 29139809902627)) (lf 12953559225) (lf 57731273498665) (lf 3195211)) (node (lf 8560118009301034123400) (lf 1794253) (lf 69826438324327) (lf 3441021)))) (node (node (node (node (lf 13020446852) (lf 1695751) (lf 13020446852) (lf 13020446852)) (lf 1053944579064422562) (lf 15906611405) (lf 1007735)) (node (node (lf 5435957257) (lf 13892943916) (lf 5435957257) (lf 5435957257)) (lf 3959857203) (lf 1117015867454554312) (lf 17114833145)) (node (node (lf 121508719730837) (lf 17047249022) (lf 121508719730837) (lf 121508719730837)) (lf 139100906021045) (lf 1585320401457250336) (lf 3408169)) (node (lf 95119098552453) (lf 97926681079912863791333380) (lf 16712016041) (lf 3178845))) (node (node (node (lf 13221666949) (lf 13422362648) (lf 13221666949) (lf 13221666949)) (lf 103915728511117) (lf 123709085556937) (lf 1728691)) (node (node (lf 29139004465171) (lf 123157382692916) (lf 29139004465171) (lf 29139004465171)) (lf 1387137825643986964) (lf 68725987057755) (lf 1843393)) (node (node (lf 53328528793625) (lf 15435874383) (lf 53328528793625) (lf 53328528793625)) (lf 1564735) (lf 1876069) (lf 3391797)) (node (lf 56627600613411) (lf 12027736546106338197510) (lf 9224444023324234498218) (lf 3424613))) (node (node (node (lf 110512261177481) (lf 13087506460) (lf 110512261177481) (lf 110512261177481)) (lf 12819243183) (lf 51132995624981) (lf 16980599019)) (node (node (lf 116558702747780) (lf 16644522042) (lf 116558702747780) (lf 116558702747780)) (lf 1466535) (lf 139103053766869) (lf 3326217)) (node (node (lf 123158188531856) (lf 16644833376) (lf 123158188531856) (lf 123158188531856)) (lf 17114325167) (lf 1892455) (lf 3522881)) (node (lf 57727649128487) (lf 8560262138234951729288) (lf 16980484325) (lf 3482023))) (node (node (node (lf 385041) (lf 109962437656616) (lf 385041) (lf 385041)) (lf 11215908654132681342992) (lf 990910679573102740) (lf 139105067049149)) (node (node (lf 120409073885339) (lf 13423370312) (lf 120409073885339) (lf 120409073885339)) (lf 11585104751532957843482) (lf 1826911) (lf 3473689)) (node (lf 29140078370853) (lf 581699) (lf 136904835916005) (lf 3342667)) (node (lf 32438613270563) (lf 1794243) (lf 13503584176538449985582) (lf 3359103)))) (node (node (node (node (lf 1409392645) (lf 15435874311) (lf 1409392645) (lf 1409392645)) (lf 26941055082509) (lf 647239) (lf 1007715)) (node (node (lf 11879456905) (lf 126455380754476) (lf 11879456905) (lf 11879456905)) (lf 3959840787) (lf 6241869851) (lf 2089209)) (node (node (lf 8117414157133615939724) (lf 123158724870216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557138605) (lf 1859683) (lf 3195179)) (node (lf 125905424130181) (lf 125908377215173) (lf 1925227) (lf 3244383))) (node (node (node (lf 319495) (lf 15033171992) (lf 319495) (lf 319495)) (lf 8707709974640019669132) (lf 15101206729) (lf 16712016057)) (node (node (lf 46731190542357) (lf 138550545711156) (lf 46731190542357) (lf 46731190542357)) (lf 101716973625493) (lf 53332555767885) (lf 3227907)) (node (node (lf 53328528777241) (lf 16912449615) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956079) (lf 13134568226422340206660) (lf 3522869)) (node (lf 11342766243) (lf 40136939708425) (lf 68726792429645) (lf 3359079))) (node (node (node (lf 24740152582149) (lf 123155772080156) (lf 24740152582149) (lf 24740152582149)) (lf 12819226791) (lf 1531274456545771540) (lf 17114816731)) (node (node (lf 1261025489527668744) (lf 13087801408) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12416622761) (lf 139103322218709) (lf 3326221)) (node (node (lf 11208532131) (lf 16644866148) (lf 11208532131) (lf 11208532131)) (lf 1441187619047604256) (lf 108203214782563847118569510) (lf 3227975)) (node (lf 10920940888539839889416) (lf 745549) (lf 16980484269) (lf 3539315))) (node (node (node (lf 647215) (lf 123156577386536) (lf 647215) (lf 647215)) (lf 11879702697) (lf 1728711) (lf 2089087)) (node (node (lf 1286173) (lf 14228676692) (lf 1286173) (lf 1286173)) (lf 138001528610971) (lf 12913288357382577569822) (lf 3244315)) (node (lf 55528088969221) (lf 1630403) (lf 15638257865) (lf 3342673)) (node (lf 10994736881380184383522) (lf 1679437) (lf 16040911023) (lf 3473791)))) (node (node (node (node (lf 4630683653) (lf 10469212184) (lf 4630683653) (lf 4630683653)) (lf 11068532857727317475340) (lf 1695943) (lf 811059)) (node (node (lf 1812111379) (lf 102266661453876) (lf 1812111379) (lf 1812111379)) (lf 1532083) (lf 16846135515) (lf 2089153)) (node (node (lf 4228128799) (lf 138551887888456) (lf 4228128799) (lf 4228128799)) (lf 103915996946589) (lf 6913024035) (lf 3440941)) (node (lf 125906229436549) (lf 117111747289221) (lf 7449960547) (lf 3375457))) (node (node (node (lf 40133852209157) (lf 16912449560) (lf 40133852209157) (lf 40133852209157)) (lf 3288719399) (lf 1728595) (lf 8523849851)) (node (node (lf 29139004465157) (lf 13087752250) (lf 29139004465157) (lf 29139004465157)) (lf 828761849185206420) (lf 53332555702301) (lf 3293443)) (node (node (lf 53328528744465) (lf 123159530176596) (lf 53328528744465) (lf 53328528744465)) (lf 11732696719070832476190) (lf 13134568226422339960868) (lf 3522875)) (node (lf 11745419427) (lf 57729796874249) (lf 13429720636300764741676) (lf 3539303))) (node (node (node (lf 9887797121270329483268) (lf 138548935098396) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26941189365801) (lf 121510330785941) (lf 9372081034554964132026)) (node (node (lf 1261025489527668744) (lf 116561118134336) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16711622825) (lf 121510330736797) (lf 3260687)) (node (node (lf 11476983971) (lf 138553901154406) (lf 11476983971) (lf 11476983971)) (lf 1441187619047604256) (lf 1044962122311188646) (lf 3424585)) (node (lf 6789194545579406164104) (lf 876635) (lf 130307497500845) (lf 3219847))) (node (node (node (lf 1695919) (lf 138549740404776) (lf 1695919) (lf 1695919)) (lf 12953460909) (lf 16711885013) (lf 14093884496544902529118)) (node (node (lf 10478164982626875817996) (lf 15302418532) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 9224227824150620029082) (lf 1144037465621479630) (lf 3440925)) (node (lf 88255274378863047984037892) (lf 46734412161093) (lf 128108608430249) (lf 3375445)) (node (lf 102815948431523) (lf 5436448781) (lf 16040960209) (lf 10469212167))))) (node (node (node (node (node (lf 1335429) (lf 12885426183) (lf 1335429) (lf 1335429)) (lf 129205167022243) (lf 14832738501) (lf 1941681)) (node (node (lf 5435957261) (lf 13087637548) (lf 5435957261) (lf 5435957261)) (lf 12953460881) (lf 136904298930389) (lf 115457101795695841518534718)) (node (node (lf 86322065875085) (lf 16912449603) (lf 86322065875085) (lf 86322065875085)) (lf 106115557187741) (lf 1585320401457348688) (lf 3227943)) (node (lf 125905692565667) (lf 55531042086981) (lf 136904835899561) (lf 3539285))) (node (node (node (lf 11074117765) (lf 12885426200) (lf 11074117765) (lf 11074117765)) (lf 130303739125925) (lf 53331750395921) (lf 2056371)) (node (node (lf 15944596496403) (lf 12080242740) (lf 15944596496403) (lf 15944596496403)) (lf 169328347856932) (lf 9224371956933029675162) (lf 2040033)) (node (node (lf 1318945) (lf 15034081376) (lf 1318945) (lf 1318945)) (lf 9298023808194401697964) (lf 15504007331) (lf 3309873)) (node (lf 8412526040113556504708) (lf 8412670172895966150788) (lf 16040943787) (lf 3539297))) (node (node (node (lf 92918464454789) (lf 102265050841116) (lf 92918464454789) (lf 92918464454789)) (lf 7449468967) (lf 14698586323) (lf 8523833435)) (node (node (lf 117110136348821) (lf 123157785346106) (lf 117110136348821) (lf 117110136348821)) (lf 1564857) (lf 105180088500219139439820828) (lf 3514795)) (node (node (lf 123708011454621) (lf 139652204838996) (lf 123708011454621) (lf 123708011454621)) (lf 12819325103) (lf 1044961022799544484) (lf 3440961)) (node (lf 26940786663461) (lf 8560262142083443769540) (lf 139104127639781) (lf 3211631))) (node (node (node (lf 95118293049477) (lf 105564391079976) (lf 95118293049477) (lf 95118293049477)) (lf 35737416605713) (lf 990910679573217428) (lf 1711436586065690716)) (node (node (lf 10404224882845128286226) (lf 138551351017536) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1531963) (lf 9298167940976811344028) (lf 3375385)) (node (lf 55528088969251) (lf 12953559201) (lf 57731273269289) (lf 3244363)) (node (lf 8560118009301034107016) (lf 1925325) (lf 69826438324271) (lf 3473789)))) (node (node (node (node (lf 1089541) (lf 14227767303) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 8707854109071898083468) (lf 974947)) (node (node (lf 5436219409) (lf 116559775957036) (lf 5436219409) (lf 5436219409)) (lf 3557187619) (lf 1794139) (lf 2089213)) (node (node (lf 6936696433977169445004) (lf 13422420040) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399599773) (lf 1585320401323032608) (lf 3424553)) (node (lf 125905692598437) (lf 117111747322053) (lf 15638012073) (lf 3277149))) (node (node (node (lf 13221798021) (lf 647192) (lf 13221798021) (lf 13221798021)) (lf 6936768500368374268044) (lf 14027432137) (lf 137454121795762)) (node (node (lf 46732801122323) (lf 125356405981236) (lf 46732801122323) (lf 46732801122323)) (lf 169328347742228) (lf 68725718605909) (lf 3162371)) (node (node (lf 53330676293663) (lf 15436734566) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244527) (lf 59930430971973) (lf 3424565)) (node (lf 56628003282983) (lf 15503794375) (lf 1941613) (lf 3457381))) (node (node (node (lf 92368641532036) (lf 10469629980) (lf 92368641532036) (lf 92368641532036)) (lf 11745452199) (lf 46734814781461) (lf 16980599003)) (node (node (lf 116560313417877) (lf 138550948364346) (lf 116560313417877) (lf 116560313417877)) (lf 1564839) (lf 121510733455517) (lf 3178765)) (node (node (lf 1335331) (lf 138553498501216) (lf 1335331) (lf 1335331)) (lf 1144019871287689390) (lf 108203214782563847118798918) (lf 3547567)) (node (lf 26940786647049) (lf 8560262142083443769480) (lf 15906676941) (lf 3359091))) (node (node (node (lf 647185) (lf 11274936360) (lf 647185) (lf 647185)) (lf 97318524526761) (lf 1777875) (lf 16980484285)) (node (node (lf 12483526811) (lf 1695811) (lf 12483526811) (lf 12483526811)) (lf 11585104749883086422042) (lf 69825498701915) (lf 3490073)) (node (lf 55528357437477) (lf 680003) (lf 128108608659657) (lf 3178833)) (node (lf 58826892337187) (lf 1925315) (lf 16040943847) (lf 3383707)))) (node (node (node (node (lf 2483134469) (lf 2031623) (lf 2483134469) (lf 2483134469)) (lf 59926672416805) (lf 778319) (lf 1007699)) (node (node (lf 11879587985) (lf 16644407340) (lf 11879587985) (lf 11879587985)) (lf 1482931) (lf 6376087579) (lf 17114800353)) (node (node (lf 8117414155484147122316) (lf 125357748158536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557138589) (lf 6913040483) (lf 3244331)) (node (lf 99517413499013) (lf 117111478853765) (lf 7449976939) (lf 3277151))) (node (node (node (lf 581639) (lf 15301640216) (lf 581639) (lf 581639)) (lf 8707709976289488437388) (lf 123709085524113) (lf 16711884985)) (node (node (lf 29138736029701) (lf 139650057355316) (lf 29138736029701) (lf 29138736029701)) (lf 103915996881045) (lf 68725987057749) (lf 3252619)) (node (node (lf 35736342732817) (lf 16913129596) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956063) (lf 13134568226422340206628) (lf 3359035)) (node (lf 127004935774371) (lf 44535120453641) (lf 68726792429613) (lf 3408231))) (node (node (node (lf 24740957921293) (lf 125354795368476) (lf 24740957921293) (lf 24740957921293)) (lf 16040583343) (lf 1531270608053633044) (lf 17114816699)) (node (node (lf 153933775577108) (lf 109964048269376) (lf 153933775577108) (lf 153933775577108)) (lf 16711622837) (lf 123709890928797) (lf 3162383)) (node (node (lf 11476967587) (lf 138553766936676) (lf 11476967587) (lf 11476967587)) (lf 175926223028272) (lf 131407143526599) (lf 3342663)) (node (lf 10920940892388331929608) (lf 876621) (lf 15906480301) (lf 3252619))) (node (node (node (lf 9961593105864873607174) (lf 125355600674856) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751766697) (lf 122060287918278) (lf 69826975227999)) (node (node (lf 10477894764999764770828) (lf 15033172035) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 138001260044443) (lf 15101321435) (lf 3277083)) (node (lf 29140078338053) (lf 1728707) (lf 15638257833) (lf 3227987)) (node (lf 10994736881380318601250) (lf 5436448837) (lf 17114718383) (lf 3506559)))) (node (node (node (node (lf 4630814725) (lf 11274616856) (lf 4630814725) (lf 4630814725)) (lf 11068532859376786243596) (lf 1827023) (lf 679987)) (node (node (lf 3422724115) (lf 105565196386356) (lf 3422724115) (lf 3422724115)) (lf 1466531) (lf 14832853147) (lf 2072825)) (node (node (lf 6375612447) (lf 139651399532616) (lf 6375612447) (lf 6375612447)) (lf 139100905971885) (lf 15504023779) (lf 3457325)) (node (lf 6641602578041397330052) (lf 125907840311429) (lf 7449960491) (lf 3408225))) (node (node (node (lf 22541666230281) (lf 17046683672) (lf 22541666230281) (lf 22541666230281)) (lf 4228259887) (lf 6107603027) (lf 8389615723)) (node (node (lf 46732801187861) (lf 109963645616186) (lf 46732801187861) (lf 46732801187861)) (lf 846776247694688404) (lf 68725987057693) (lf 3326211)) (node (node (lf 53330676293657) (lf 125358553464916) (lf 53330676293657) (lf 53330676293657)) (lf 12953575611) (lf 128108474425541) (lf 3277119)) (node (lf 15503515811) (lf 12101424440460528091144) (lf 13429788191944845393964) (lf 3359083))) (node (node (node (lf 9887797121271134789636) (lf 139648446742556) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 35737416622125) (lf 121510599237781) (lf 2072701)) (node (node (lf 1269787) (lf 123158187999296) (lf 1269787) (lf 1269787)) (lf 106115288703145) (lf 139103053717661) (lf 3293455)) (node (node (lf 15235113123) (lf 139653412798566) (lf 15235113123) (lf 15235113123)) (lf 175926222913568) (lf 1071984270166769830) (lf 3457353)) (node (lf 8560118009301034123428) (lf 12175328519692063703106) (lf 139104127393965) (lf 3375485))) (node (node (node (lf 13825851536) (lf 139649252048936) (lf 13825851536) (lf 13825851536)) (lf 11879686289) (lf 15101272265) (lf 14093884496544902529086)) (node (node (lf 10478164982626875768844) (lf 15435874371) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 9224227824150619963546) (lf 1843297) (lf 3490077)) (node (lf 95119098552483) (lf 55530505183301) (lf 16712016101) (lf 3391829)) (node (lf 129204227498147) (lf 7315497029) (lf 1958121) (lf 11274616839))))) (node (node (node (node (node (lf 1597573) (lf 1597447) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 15906480325) (lf 1908913)) (node (node (lf 2214731785) (lf 109962706092076) (lf 2214731785) (lf 2214731785)) (lf 7084346957107568115856) (lf 136903762026697) (lf 17114718399)) (node (node (lf 121506572230805) (lf 16913031292) (lf 121506572230805) (lf 121506572230805)) (lf 103916399665325) (lf 1585320401457348640) (lf 3309863)) (node (lf 125906229436579) (lf 55531042021381) (lf 128108474212521) (lf 3359067))) (node (node (node (lf 13221601413) (lf 548888) (lf 13221601413) (lf 13221601413)) (lf 130304812884139) (lf 53331750363153) (lf 1859795)) (node (node (lf 29138736029715) (lf 13893009460) (lf 29138736029715) (lf 29138736029715)) (lf 169328347856916) (lf 1810525) (lf 2040001)) (node (node (lf 35736342749213) (lf 15301640271) (lf 35736342749213) (lf 35736342749213)) (lf 9298023808194401632412) (lf 15772442787) (lf 3326257)) (node (lf 8412526040113757855876) (lf 1630279) (lf 15772442795) (lf 3375461))) (node (node (node (lf 110510650499205) (lf 105563585773596) (lf 110510650499205) (lf 110510650499205)) (lf 7449600047) (lf 1794259) (lf 8523833403)) (node (node (lf 117110136283269) (lf 125356808634426) (lf 117110136283269) (lf 117110136283269)) (lf 1515687) (lf 105181121517887267174711324) (lf 3547567)) (node (node (lf 105563922071696) (lf 125359358771296) (lf 105563922071696) (lf 105563922071696)) (lf 17114325179) (lf 1062975421309026468) (lf 3473729)) (node (lf 22542605918217) (lf 7969930299079227113608) (lf 130307900350637) (lf 3285391))) (node (node (node (lf 112711552966797) (lf 11274838056) (lf 112711552966797) (lf 112711552966797)) (lf 35737416572945) (lf 972894631594852500) (lf 208915598770268)) (node (node (lf 10404368998033204142098) (lf 139650862661696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11585104751532957909034) (lf 9298167940976811278492) (lf 3408153)) (node (lf 29140078338083) (lf 7121298999747529801888) (lf 57731139051561) (lf 3260747)) (node (lf 1400875) (lf 1794255) (lf 69826438291503) (lf 3506557)))) (node (node (node (node (lf 872488965) (lf 15033171975) (lf 872488965) (lf 872488965)) (lf 59926672416811) (lf 1695823) (lf 974931)) (node (node (lf 82209907429036952849055752) (lf 123156845821996) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3557187603) (lf 6376104027) (lf 17114833121)) (node (node (lf 8117288054694580748428) (lf 13893173320) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021037) (lf 15101305049) (lf 3457321)) (node (lf 99517145063557) (lf 125907840344261) (lf 136904835670185) (lf 3342685))) (node (node (node (lf 7231862348606289805445) (lf 1695768) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8707709976289488486564) (lf 123709085556881) (lf 8523800679)) (node (node (lf 15944596496389) (lf 126455917625396) (lf 15944596496389) (lf 15944596496389)) (lf 99517816152213) (lf 51133398294557) (lf 3187075)) (node (node (lf 18143888220177) (lf 2031695) (lf 18143888220177) (lf 18143888220177)) (lf 35738356244511) (lf 59930430971941) (lf 3473717)) (node (lf 10847144907794660253702) (lf 1035941177416278210) (lf 68726792478821) (lf 3506533))) (node (node (node (lf 109960827576452) (lf 13892812828) (lf 109960827576452) (lf 109960827576452)) (lf 12819226795) (lf 51132995510293) (lf 16980598971)) (node (node (lf 116560313360516) (lf 139650460008506) (lf 116560313360516) (lf 116560313360516)) (lf 104465954128038) (lf 139103053766813) (lf 3195149)) (node (node (lf 2885984291) (lf 139653010145376) (lf 2885984291) (lf 2885984291)) (lf 1581121) (lf 108203214782563847118798886) (lf 3178821)) (node (lf 57727649128457) (lf 8560262142083443753096) (lf 15906676909) (lf 3391859))) (node (node (node (lf 253959) (lf 13892911144) (lf 253959) (lf 253959)) (lf 11879702701) (lf 1827033) (lf 16980353213)) (node (node (lf 14631010459) (lf 1695939) (lf 14631010459) (lf 14631010459)) (lf 105016045559979) (lf 69825498701855) (lf 3522841)) (node (lf 29139809902597) (lf 811075) (lf 128108608659625) (lf 3211601)) (node (lf 58827831877675) (lf 1925339) (lf 17114718443) (lf 3408255)))) (node (node (node (node (lf 4630618117) (lf 16912449543) (lf 4630618117) (lf 4630618117)) (lf 11068532859376786292772) (lf 909391) (lf 1007667)) (node (node (lf 14027071633) (lf 138550008840236) (lf 14027071633) (lf 14027071633)) (lf 12550840499) (lf 104576584825608357357961242) (lf 17114800321)) (node (node (lf 8117414157133615890572) (lf 126457259802696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472885) (lf 7181475939) (lf 3309867)) (node (lf 125906229502117) (lf 125907571875973) (lf 7315742819) (lf 3318163))) (node (node (node (lf 1122313) (lf 15435874328) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 14027399313) (lf 136904768684216)) (node (node (lf 46730922074117) (lf 105565599039546) (lf 46730922074117) (lf 46730922074117)) (lf 846777897163571364) (lf 53332555767837) (lf 3260675)) (node (node (lf 53330676293661) (lf 17046683727) (lf 53330676293661) (lf 53330676293661)) (lf 69823216705583) (lf 13134550210374361710628) (lf 3391803)) (node (lf 11745435815) (lf 44535120437257) (lf 59930162339885) (lf 3424615))) (node (node (node (lf 24740957888517) (lf 126454307012636) (lf 24740957888517) (lf 24740957888517)) (lf 8781505959783715651750) (lf 12544200348022960848916) (lf 16846250171)) (node (node (lf 153933305774088) (lf 12885549120) (lf 153933305774088) (lf 153933305774088)) (lf 12953526441) (lf 123709890863261) (lf 3211535)) (node (node (lf 12013838499) (lf 139653278580836) (lf 12013838499) (lf 12013838499)) (lf 175926223028256) (lf 1071984270166999238) (lf 3375433)) (node (lf 10920940892388331913224) (lf 745551) (lf 139104127590605) (lf 3449251))) (node (node (node (lf 1433745) (lf 126455112319016) (lf 1433745) (lf 1433745)) (lf 97318390276241) (lf 15101272277) (lf 69826975096895)) (node (node (lf 85837127537679366701088780) (lf 15033983072) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 7010609527555859234970) (lf 17114603743) (lf 3326235)) (node (lf 55528894341157) (lf 1859779) (lf 136904835915977) (lf 3277139)) (node (lf 96218878664867) (lf 6241787981) (lf 9372022478413690945710) (lf 3539327)))) (node (node (node (node (lf 10000343173) (lf 11543085080) (lf 10000343173) (lf 10000343173)) (lf 97318390292645) (lf 1958095) (lf 13651140118577370775602)) (node (node (lf 5570256915) (lf 12080144436) (lf 5570256915) (lf 5570256915)) (lf 12550824099) (lf 16846151899) (lf 16980582593)) (node (node (lf 4228112411) (lf 14227767375) (lf 4228112411) (lf 4228112411)) (lf 139100905971869) (lf 15772459235) (lf 3522861)) (node (lf 8412526040113757855906) (lf 125908377182341) (lf 109412288176133265261609002) (lf 3440993))) (node (node (node (lf 40133852274697) (lf 92369446043676) (lf 40133852274697) (lf 40133852274697)) (lf 7449485359) (lf 5704933395) (lf 8389615707)) (node (node (lf 46732801122309) (lf 12482895930) (lf 46732801122309) (lf 46732801122309)) (lf 846777897163456660) (lf 68725718556749) (lf 3350935)) (node (node (lf 53330676293649) (lf 126458065109076) (lf 53330676293649) (lf 53330676293649)) (lf 106115691405487) (lf 130307497435301) (lf 3350935)) (node (lf 15503581351) (lf 12101532526851584983048) (lf 15906726117) (lf 3195245))) (node (node (node (lf 95117487743109) (lf 94569274638376) (lf 95117487743109) (lf 95117487743109)) (lf 35737416622121) (lf 119311307415701) (lf 1711436586065690716)) (node (node (lf 32437673631771) (lf 125357211287616) (lf 32437673631771) (lf 32437673631771)) (lf 136902151184565) (lf 139103053652125) (lf 3326223)) (node (node (lf 8338730055520019054755) (lf 16913465468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12953575613) (lf 1908841) (lf 3490121)) (node (lf 8560081976655523119240) (lf 1695949) (lf 9298226494919463764140) (lf 3391869))) (node (node (node (lf 1187857) (lf 98967589650476) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 16711950553) (lf 14093884496544902398014)) (node (node (lf 88521223397525) (lf 15436636262) (lf 88521223397525) (lf 88521223397525)) (lf 9224218816401005428890) (lf 53332690051153) (lf 3522845)) (node (lf 99517145063587) (lf 55531042054213) (lf 15638241481) (lf 3424597)) (node (lf 129205167038635) (lf 5167947789) (lf 1958065) (lf 11543085063))))))
set_option maxRecDepth 524288 in
private def p2462517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x189417b49a584f605044d24b1182e22242587c49b093a0bea4d2c43713490e961b883a48f671fb43d94b0d875a11d2226c619089a14da585c41f08361572584c1b7059d1cb631d872c960f178433e4403880a100c1e24341868201f2582c17702d621d2581c7e30cc509c613f827096030a6c18282fa95ff198c30a845095fb14742ab44e98afe1502272c4e907c6139252dc04914b52bee308860f15c12b9e39682a694831474573472d8e5a29043314af98a3a147c2fb4af78b4a081a57ac17d03f608b2579c1fb02bd2bc61418aef8096078a576c28b05552bae3f1865e95d318ec33f46ad8fb21ab400147518faa1d42364c7d50d912b9e2f8855695cb14943164ae385c20afa570c2a7137326e42294adf89ba2b76221846895b7190456cc4bd0cc52b5e058872a8ed71dac1ee4ad581721caa569c297060e0af2568c5890c6d2b3e06c8a6906b91cae06d872b054d2b3626584a49597169430446ef8b5a16d43774ac98f3e1432563c315057d2b1630b861b0cca2b0e3d6853495830c2415b4abf896a114a55ec61508a52a3e1bf8a8e95770aa455cc61d08a528d651a8452956f06ac2a84ab582661432504c65f0f5b28243d649ff86260ada376c9ff0dd91ba63eb86e88ddf08d444c46c78d8e1bba559c47b08c91b5e36b80748eb325b43ac42a385462ac639580da955f031415c4aad81e2044a387c06704651b0e361870e955706a41674aa98b1e2a9e2408636954b0b4c551c1b9059d2a4618e818915212a8616882b6953f00a40654a9d9306075a386c7d70e192a6e0cb82bc953315a42a14a97816629f254ac1d706b6260e4c1870c8ecb1d941ee4a9382620d5a548c2d3056d25ae485896a937b1c3c3e586ea8efb26f43be4a8f8a2a14ca546c57112b92a2e05c8a89827a0352543c649150b1a744b04a838a6e186422a4a8186fe116253fc13d14f129f60998a7894f70b6c43e4a798082036a53bc6210b0e150a53ac0b908a929ce0d982ce8f1b0e642a347678f1a1ae61ee86b90ecd29c6033823494df188c1c6847908c529b63d186ec94d703541a9c35314d3260c3744a678516269a532ca51032607842a18545080e008c1d0456d8a3a0eb42b6855a944f289c3304a638a6a184c3304a6185f20bdc32c80ee94bf04f44e9866094ab132c52a41a781720ab20cfc19f000a069a52ec49d01dd1cf61818297056d0cee03a833b0db61f1c39e4a5b8326078252cc09500f9295e1cc846294ab11142344a538a3a0e4c2b6854494a3064c1cf8544949f13d42238474949b04941ab47eb8fd61fb4394427384e601f2525c5bf1493147c2a04761871a118a357c6af0ec20f72523c63b0cc1291614582ab148726543304a418fae1f8a043c089010e0d6a250c4a109f51a0e05c82a70c3a1152340c6830c161a0251fc64705cd28f630886170cfd28ee3098617147314dc4bec97d054928de458817112a528d63f1877f8fae1dfa38dc6170cc51bf603e81f90df9086638d821894670e4c2a04a31887a12b422b4a2f8a42150a516c76307b91bf61a282f88d8b1b1437e4a2b83f60bfa514c4dd0886119219fc33f00f9289e33f87f10fb928964dc8454944707ec1174a2193de0d7250fc51d0a81287618e8183057928460c18a108df31f8437c4a1b86ba28664f782ac942f172c2a14a158312284e13c81e494230c7415b4a0f8c7616d43304a0d8c82198a505c6150cc51c7610e871d0cc128263e587e4940f0e4c2a24a0580160dc41b983ca94070aa4500c97d0a6d27fe3d187e693fb092c03e49fb8832106c1e646ff8d8e1bfa38ec7e50f961c72138c27100f91ea63f087a893f305fc15b49f785320ada4fac4bd01f927ce1d6855a8de31f6c37847198fc21c624f8c279050222024f7c96d0e851c4e3ed8712931b263437c48f391e6002a4f6c433079927ae490807c8f571f5c3d548bb9176002a360c7450d821ba406a49e9888e18b24f3c7f10f35279614a82b693c70a5415e49e18a4215124efc5270c59277603a83dd0dae1f6c3b149db87de139a4ecc37908cd275e26a846493ab134c23249d393120d723d0c7a30f41274628387df8fbe1f843ce49cf8e860d724e6c4b7026e141a3f8c7ed0fd51ede3db87d70fe1272e327862c8f671ecc2a749c9888618b24e3c47b0c6d2716222862c93870a9c399c6c70e6527062218474937f035c395c72b137b1f8437349bb8b5a19823e6c61f0cc61f343f687dc93731e0c39849b78982198a4dac16103c926ce3e6861e936300dc06c49af818a0af24d6c06304691b7e3aa86bf80ea1afc36f49ab80c601f24d4c4bd0a0d269e0b582a4934b018c04c49a382ee0a924d0c14100f926762be899c933f173c0cb8542933b173c2a1499b81460ae24ccc1710549265e153899592e21f8a3c1c6c50f05264e14582a6932308d411881550415262e09e898a931f26241ab498d8fc21d0a4c5c3570cc626263a189878fc21f7a4c2c7ed0f65260e3eb8744930303f407c805701c2037c4bfc00300ea1ac43ed86d68d6b000c359c6b50d6525f6397897b8f961eb24bcc28b05491d2e363874a92ef1f843be497581460af24b9c00307ba1acc3ea876492e31b04396496f8c8219824b6c7e10e550bc618682f10461050e0a1807c92d705fc0c7800a92d315d40dc81e292cf0dfc22843ed87da002a4b2c39308c5) (ReplayFast.packedGroup 6 0x19343348b2d07e6122c4a9816d177a2cec4ac862f0ac619f433f81d70bc6179c01e8b64967706f459d855f0ae6075c5dfc04112312cee4f9855b167624625decb55057a045c01281a089172ef42b4857f075e122c5c34bbd8a8615040c3840916aa045a336c66d0ce12e160598a888cdb1a844a589310b5a19b42e585c10ba2254c596816d170a111c10e88590c5a014428981170a6a2d542b1852512b12ab609e8931063a174c338864b0c9a2cb45568859016612dc54987430e921be44bb87a101fa1164286805106f210842064aad863a2ab43384b85816612dc5c280f90a0e10ec06e84eb09492ab6498864b0c9a2cb40338aac9777192c2e286709773256428e8543176f066c0c387c68d1f2d341ae8331027a2584347894a976b27bc1524b4b800e2d2a5d9c33115252ec629b87b10f5e1ccc3c182a90c3a29d25d7c04101ad043e078810e975b25b41564b5791b22d5a5d5c28b175301044df8b52974f264c1988ba08f47001c3d14b1182d62c425d2c7310f0629d2510ca2113252e8e1988993027a2e864f78356973f1b1c06b4b9d8e622e6e53680d4973305ac50d4b9786660cd435d4b9585522e4e3988a6d15112e4628a85630a691abe21486af0ed92a5e05984b7152e1b9c4bb8a8097171c443638b8a971f04f41ae4b59914e2d625c6c16d0a692e2e14a81d702c20aec05180d6971304f40988852970f13ec23a4b85816612dc2294b838a3a15ac2a14b8185aa18da5bfc35d16fb1d143748a8896f7160c5534b79858e156a5bbcb6d058e15b24f2c2d513c92dd61bc853696e70dfc29b4b71884e2dbe2118b6496db12045b5c5770c6d2da628a855096cf056431648bb800e22ea596c00716592d9627684ef13b92d8e01e813b01b52d8608b8b5f80ca1f1a28dc1eb0a3605425aec03903a5098e131805504392d6e21f845296b3002400387bc96af002400387be96ab03043e34b5381720a9a5a8c29903060ada59dc3a70082159c59d4b4f80061c5c0f8497582c225d25a6c26106a922ee00488ba8f4700243d14b4b801223ca5a2c79509e12cb600487c69603104c36f83aa959b15142a184070741291653480da945b05b40eb490b897a04dc07c422d861a018c1164907861a26b2481c6bf0f3123fe0fd8b2d001123ee32c84a491ef147c31648ef853e0faa475c38d0856134420648d38452089401748a181d619645804885851a0a3c35a48698816101c234484b85360d1c32a82f89053011404c4807893a19641f587ed853e0bfa3f0c62b08d11f6e41f817110a91f6649081fb03fe001c47947d786e211a2381c02700d105ee35686b50e061d942d9817a8fab08c411685c30b9e002400381a28fa723640ff800703f61efa37ec30d0df91f463208a4487e3193456643af88360eba1d5c41307550ea620983a887570dac1d543a986d60ea2004c00907e1001e00383f0801723dc00547cf920e002a3e5c82900151f1e481800a8f7f234c00547bd9142002a3dcc8ff00151e8e425800a8f2f23ec00547899216002a3c3c86900151de6442800a8eef23ac005477591de002a39fc80700150fae1f5800a86e70dcc005437586ea002a1f0c3e100150dc61b8800a86ef0ddc00546bd8e7e1af2393c73f0e4d1c2639f87088def1cfc37b46d38e7e1b4a365c73f0d950f763cb83dc80eb1e5c03a40038f2e000a35bc7c70d6d11063ea84408e0b1f5438247538faa1d4a3b4c7db14591ac63ed86b08e9b1f6c3df46cf8fb61b3a36ac7d90da91c463a687108e3f1d3438f47018fae1c023adc7d70eb51b8e3f086e28dc31f8437047378fc21cda3afc7a30ebd09263e58248811f1f2c047475d8f961ee2390c7cb0eb9167e3f6859e892f1fb424b41518fda0542050c7ed0141187e3e9861e8e031f4430f46e38f9e187a2cfc7bd0b3d125e3c384968dc31e2424b44418eea110236ec77908811b663bb844087bb1da41ee42498e4209220a8c70102a1028637180a0811f1b8404740758dba01d236ac6d500e91aee36c807480071aec00146b78d6e000a35ec6bd000529960038a648dfb0a6c37e4763882e1d8a580c33d16012bc62c68af0959b11145664a1d853228720d8c033036106be01981ae88830db422045eb882e17aa214c41108510e2e1b4838a8bd3105c2f444f3882a13ca278c41509e10e261b48388808700c402143ab806a0eaa1d4c03507512be620f8af895ef0d1c5a24a11853228421d0c371074113ee20e84fa87470dc41d1452986ee14a22fbc41f0bed0ebe1b983ae84a3094457b4a5d820e2972250c41d09412d2655e8662968f0eb42ab42fd85fa01d2589c4c116252d1632a868896870a3c146816f0d692d0605c89928d631ac40014b3f808a076a59ec7370fc21fba59dc37f077d2ce60fe822e8e77283406e87e905d21d3439d47358fda1cd24fec09513f92cde290815e966b175411840cf8052033a599c8df02e22192598c65905f526ce3f689b2965f07ec17c4b2d8cae0be2359c0e700061acc379476387ba17a43b187db0f892cae37380d495732ae41534b298cc62c9e4ca82ac964b13dc3444b23946a198a590c00d0d692c7e14d8b1b861a2c6a58ec29b1637195c0ff82f8963320740b8883484db09b413b807c84df09f4137807c962f173c2a44b15889a1142589c0bd15cd1b6e31d866285fb1f1c36d42f785fa)) (q (ReplayFast.packedGroup 6 0x233c31d86a7116e208c35288c5027a200c45c88bf090216245c0863711360b6c4318d131186110c68a80a3016a119423384a70726198c46387e902e21d2c3998cfd054a303c4428b969a2b04f431d8d131186110c40188b9117e344425384b9095625944638171055a25c43a287e3189a16bc5234d13896a02e4688c6631a1f2e6c3f34c7798ee0f0a686c3e307ca149432d862c99bf337c3ce4d0b81722bea5a1c2a716860ab2684c44312c9341e0518b9a9a0b1f7c3334d038e86185c4b682a49a030a9c67fc0a308c933f61338c3714361d0c051898708ca129c3314cfb98f2058429a87ad0ccd27862be89e08ef70de4299461f8a2a3252298c61f13661ccc3bd87dd0556115c298866499f319c467bc6210a8533866708c0e99eb1b54366805899e711c42ad4ceb8c8633aa678c13f06b933be0b089e499db110c2314ceb8c8a2772674c5230c59339e30c853899cb0ebc5c34ce3816229f25c8c171172133864f782a699bf25dc2294cdd8d8e036266dc13d06b5336609e8cd780820362512c56706fe02e45124cd582622fc42294cd393661ca2668c39f00521522667c47912c933362758cb2999700ac1bb4cc98a92117c31b4cc782c231e2662c47b08cd330e28e855a953b2a741ae4cc185a60aea65fc64b0c5932f623c84669977160450b4cb9873e0dc2009c01300b532de096835695ab04f456a4a358166130451a8c58996b26243304cb388f62702658c2e1176132be216840c840f09341034cad8f9e2cbe14f8b2e840f056c1034273850609ca5d8c189052e0c1c15b468392da25dc3414a2582e22ec430d8619144a0aa2655c0f901fa047c02d86cf0dad2ec60b88bb08dbf153c2a681ad0dbe0ea25f8cbf10f0932a62318465194f00ac1d14ca5807202bc06d4ca3840a057a650c29d06e1327e1c98545193b189c2334c9b93a6199a64cc6e90f3d325e14a82d506360ae44f281830dc5325664685b50fcb25ec3f28660992726541524c9182c207425ecc459170a0dec4ee444d896a198c3f187ab0efe1f741bf85671502321463e84510b6616bc30e860f087e11343b58bd902e61af2634c0b3098231a462c4c8f932a2832646c5b51719322e22a8c898efa035a643c197162d32161bf8567190714cc30c8450990314844cf46f785ce0ba42cc80e70dee1daa63fc0b3026229e263ec43d095a319c3314c7b896a31a432f4c7985aa0a5415d4c778e421e02614c31b185131d614c87c698e312d432f87e30efe1eac6384c738eb61f8a614c2d5052a279415c8029185131c616a829513ca0ae40b080a30a6a186455f4c6f814611524c5c4b5131531b64e9866298d70de42d6854098d31f8c3bf845898cf1f8c3bf84509873248c61c4c65875a244a631c19b030e0dc2630c26114bd317e28e899e989b30dc6264c5d87ea1d9262dc4eb15d130fe0518c3e98af0cbc62b83568dc703044794293852610fc3714c598c8226da62bc11905d1315611f876298a706c40e94c518eca146435a4c4f84c22e3a626cc4b13ba04a419a83569897097c199835498931c4c36b4c478ae6311629281bd0ab127fe0cb89fe935b26b41b34a838f5225dc1c381731505304e60982e684d71c941354c438b760f743e04c4185da0b9c08f80e6987f065c4f14c3d8bca19f261dc8191212277261cc80f11ea277261bc26702720d7261ac8530636223a3b3c767098930ce42980c1001530c602083c0985f066c0cb81870ef130b620884150a0930ae1b6836908a1301e28c8c0684af07dc12b4c2983061efa613c8890ffe220c4ee4c25807e036a4d6c9ad0681308e0948356984304e435d4c1f8a420dda60ec5210a8d306e01c817303ad30660e680d8982f053435a4c15815225ca609c2930d69304649a8009000e1f3a607c13d06ad2d2e4908b4a981b172c606412f807a04bc06d4c0d9252174400480070f2d302e2e58890981322143b24c0782ca14d2550c29515413016146828f02de1ad45cb4c038272036a600c13706ad2ffe06087ca97fb0cc45a64bfb847e19f25fcc4a90a0d00c601880d897ef01943c44bf5852a0b4415c4bf387ee0fd422c4bf18d8e03525f7ca8917db29b43a4835697d70dd41bb862c97d3104420a850a97cf04a4197835697cb097c196835497c704a406a4b4585fa2d125f0c03d027603625efc43d095213b424b411d8236047433f4bdd882e105433d4bdb86da0dbc4d94b3b8c8e13bc59d4bd982ca146422689b28917122c43d869d10f12f5e07e845900a20de40174ba590de2e925eac0c1032a0afa5e9c0b9174d2e9600380090f0d2dae1bf8ba50555122e2458943107623344af8b6b11661a9c4728bd185aa2a9c48d80410d261a944b1894d06622f3e09e8bcd86ae2f2e3a286e901b12a9e2c48aa696d71a9c47280b916d52f26214850a96d71a4c352896317462532244c48916d52f1e0c187ce978b0b545bd4bc38572054c01487ce89171a74465848b1072250445880b90d461a8434688e312962e8c4b04bc183322ef60c287c6970b10f4254845296770ce433f44e9871e13a2556c0b301a91a3e1bc840c8917122c336c6a311c5122e14a88cb126224bc40a883912822404350868d1296258409e83310c8e2ab444a82610d1e1d043a187450e921fc437c871912ee1ea4374870d0eb61e845c28859063e19b431086230c96) (ReplayFast.packedGroup 6 0x31f631f8c7c8a370a4428d4b3f84ee2cfa547c561151d35de6bb89fa99470b6c6544b0b85b62c2a54cc51d15312f7e14f8ca28c8b19145ef44e98b9a13a2580c035160135ee3528d7a9a8b15cc6a24d498b963522371c0c50dc5302e2e98c0a9177230445d4b2d92622cb26b0c6571ac11c0e204870297ef0c345fb8116844724e4003822282b7056c0e049bd81b226f40e84cd5898233526f2c18f0575378e05189d89bc30b8415d4ddf83061e22112c9950ccd088e49c80090f11087e16d8aa88207110c4a040ef8a2a158429a405f80be00b40108223043e089417d8099081a040c07749ad863226b213fc27f1ae5377602287c69bb7030c3e34dd981720dfc22a4dd7867a375a59fc18b167d375e14d82ce9bab09c44f94d9f9b4e07740be87c693e706e42bd8d9f13e5296e2c38a5a9b3f18a40dc857b1b3d29261c9858714912aae14d8aaa9ba7025c2064cc38ade330a6e8cca11389373e0c9839f0a9137360998d6883c3024c02781e09b970a6c0db8345059d332e2318ccb08c931de63b84509b9309fc6e3c04503c9329e6598b8707c612645598ca708c52da62b08b688b3f178c0f7859e9b8b063c0054dc3803e0792343c6870c6d109e213813f0a193706213850a9b7f11ec4184dbd9aae346a6ddc427078536e631d867a9b330c246cc4db789260ba2641c6650fc61dfc3d58c829b6b05dc1554db3818e1f2a6d8cdb10c560aea6d8c17f031e0dd257fc977130e2bfa6d2ca51073e369428f8daf89b613340034d999b3219826d6c39b005d36ae2338465080a0e8a682c133097a34142864da9836e0d2c1674da783ba00840f14a73853a29ca6d2ca510186189c2344da386f225dc53a4d899b122c8a6b6c28b1ad936862108037079135b605c84b51ad9367e16781e300960d02318c1b90ab218c41674d9d8c5e0ccc2f3867c99bf04dc25b8cde9b3705fc0c787ca9b3319042a949f9853227e26c8c0c11b21365e37f8caa9b2b02cc2608b229b27193c14b830b05f536460c78ae2942f064450b4d8f8d3a25326c6c31517e9362e18289a106cd362630e8d6c9b0f1a9c34e88e49b0b1a9c6c1c69311cd360635388e09adb35b41554d7f8d4e1efa6bec3f50a71337e66f85069af71a9c46e4d7989020f12376c6ed01a535de1ef841908360e941e24d7586da0da422b4d7380960792465c30b062e232c19888e29ae302d401d80da93ab11dc4ea4d6f896a198a1d2c023074935b639889710f061f8c5a44ba197420ab26b5c29d06e5024e0ee809303c1359607782fe8aab02f4058883084ab06e42bc855504aa35926b4c4bd1179359e31d8ad8961715e431b868703722c2c6b2c5ff03c51a1e0dc84710d0d358e28e819303020dcc2ad4b0b8af218dc2388255837215e458586870ab618843148525059e2fac12a804500f9213e4b68987054a185c33247a3909e1e8a654c5790c6d175e221847709a632a22e2c9310b8a175c59645d1926217442e08b2c9ac3193c32c8c1084a7093c129815e93d3194c4f44d5f830e27da59cc5c31671357655e865e9ab70c6c4d74d5982e20a3c05382a89aaf18f42d7866098a3145c6284d559586283a68ec4b11a39354e0bb85b5054a185c330474f8d5a1d3c1c44a0188ca118c051837914020ab26a8c23d0a1a141c04681230d751c1638286ba847708fc11d854e9a9f154c4654d4d82d205e444286b1015702ac1534d4b82d21ad26a4c569143d317e2b48c5e9a8f137c2e886709a8b17b42918b469a8717b429185589a8309e45384a418ad2290269fc25903c534f60b38b6e9567110c5594d3b8c7a16c43304d398f2a13ca69bc7ad148d282e4c38977096a282c55f4d3580ee013a699c4ab09721da264ccc9901b134561538d150cc534c609e8d2f896a141a4f3c67f13ce141a27dc49909f534b62d7816512e534ae06289d69a5302a405b86b09a4f12b44ee4d2581460342691c9870e1534862c286369a3f12ac68ec63f0cc5346e331866108023466255876499e3099c6784cc78146331a68bc0b102622ac655882ac9a2b028c25384649a270ab41528cfd816a22125b7c6d70d761ac444280a7054d274625a89b9817226e43f487e30e661dfc55c49b981721c6c3318b530c2a26e23f2c1710a7628ec3f249a982e20ab2464c333066a2772463c58f117f121c31b48bd93a2198a45cc7f115d11f7e3ef8662908b007c01481e0900704cc4d446878af21572318c68704aa0d322a9ccfd117a1a744668693119e18ec35388b710461a94462813d108a200c318847b118612d44c586630fba1fa43f389850e961b1c3d0835d0a1a141c12c86770cf2335c43180d9006e0ed41dd896903c623240d485529007211467e88bd0d3a233434988cf0c761a9c45b88230d4a231409e8803117222fc31b85710b1615f446483af10c6231c3178041089a230c06c844313821b943748b8709d61fc43a2879f091a19ec574850b189630dc2f1833508462772422ccfd117a1a9c45b88230d4a231409e869d119a1a4c4678803117222fc16d82d50c6a218c44d8041108a1cac06d86e70dd225b43a282ad181e30dc6024845918a04f4467863b1a26230c22180411182200c45c88bf014602c42328467108a129c20284cd06f2198c5c388bb0fd21f8c3f383a70b261d2c3ad87a1077a312c61b8b6f0a0d33f634e88cd0d26))) (q (q (ReplayFast.packedGroup 6 0x3324505892098e324c434e89350d4a249420d841d181b38fc4e8882e95fb05ac15649fb82aa0af2496c30b0571230609e804119b91e8e0cb8ad28eeb1654278867a87d3062c70443e7818a36321efc9310eea16b41f383e907be24a460685cf1bde222c71c86a711b2098435289250bbf297c417446d95fa01ec16a8b81052a0b3c0e0852108d90f7e1f483df0a561e8c34e85de88db11b431647a38eea070c2d6841b07ce107c2e98deb0f46388433988c1125a15c42ab85130a4a34dc4fd81610a56070c20d84190346291c010802d0fc60f243d5890f0ace14d24fdc9e5032a0dda460c5ad0ac6388431d81c31c92229c460890f0b121a9449289fb18e224824fdc41b00f2106424383c513f60e5402648c19c4218ec20d841d1c7e230425a8a09151d39264fe8e208f470f9c6f585ad0f46388634989388f471e8c460c6a512491e8e476880b081e0f9c1f483df148e1fa43a587330d4e236446088a702e225e46a7830d0f4604dc71048c187ce0fa41ef831b060e1e8c46081371c8f0cc41ab4e3f996624823bac5ad07ce21bc71f85cf0ba637ac49489310b161a4c49c8775148e1f8c3d581b905b624b44e38aa91c8e24823bac2790b160b6c59a8da702fa1dd271cc3e707d210741ef841f0c8218ec71c88ba9c8f2a3c4874e3f90de38fc4984e4384ca277271fce3f1c86391634e89349c871a9c46c82db1c852bf620d841f15f9390e1f483df0cba177c34989390b1616b452386050d4a1fa449286c71c860794417813d1361390e0a98e449c7f0fa41ef8e3f0bbe390c0c08e4583261dd2721c3e907be177c2c089310c0a2cd2720c73312f125f64be85349c7f1a744984e3995ee24e26bbc4811aed35e616f82b69a6f24e431d841b083221bc4f288a702e219843f187ab0a6a14e42b383791af2243a59ac2db03b92bd66e5807c94c70d544c48a0e91df0b844fc4253861a07ec1298a6311dd2bce49e80b91069298e1378b3493fb34dc5c848ef861a07ec1298e39000a23bc2e1800891ff25440b888ae8fdb1cbc4b8897b0fc6298a179c25303f60014477830d05e638e22eec0b910710bce2ee8dea836b06d4579422d84de0c3400288ef045a23fc03381fb05e60a7c71e87d485e709b457a422d853e38f4129822d0fda0bcc71f422d861a001447781fb04a60a7c71e89fd045938fe14f81fb061a0be4129800511de09bc116c22d0fa91e360c285db0f191fb60fd800511de0c3408987ed09b6002271dc5c71c75094e00288ef00ce018c00486570df908b60fd800511de0c3414f817d15ea08b403380090a4e094c03e45dd8bba172400447d5846217543ea4e3d8306356a71dc5db001126ae231810708cd10160fd800511de0c3414f8e3b080a061429082531c7a0e6400485c7135608ca71ec521030a118c2a384db0b8e0022202ce3b03f60014477830d1b56101423184db020e1fb4004440583f60c3414f80050746101c20284090e1e08c40ac89fd02260bcc3164e3b83f60014477830d11fe136c0338463080e38e613782309c6f0e3426d84629c6b0e5406184669c6700b41b84e31816204c450d4e2f90321a544074e2d92c238ae34c894a9c531a4c4ab4e2792da261c712c71b054d388e14b82b893b70f944ed4e2186ba0d5c15682a504ce2e5c05dc0bb110928ae326867091df0c34075865911de28aa70fc48712c9387604480da9c3702e42294a83816e2a0a70cc0a916b5385e03382309c2b028c5594e13832e356a708c1751109383e10287ec9c1b12d422c4e0b851636d238ec5b502da1c72704c0650469091e33f82470cf535764bb89871ab92aee4bb8aba9c0b16d40bb8e048fdb195c3f64e078b7e150a702c64115da26543324e038cb2380607582fa9173303c45c874093d70a6c2218cb3170e128432c89c509320c040ae8cac8fb300e405a80d080bf23c448f880d02e2017c6fd87d90e860ccc19a8c370d7637fc3f488c38e66344a02fc171027a23c448f880d0c2e18e4320863d0c7e0a94461873112e21b143a287e3171e30dc12c825f04c2223402f89dd0aab16cc25c866680bf0cac08f829b0aaa21441868b1f05f20bec0758b4b00be1754538405f83f6017c4794555897a155407c405f83f227ac0ff805f16951f664a28171065623c4490891f101a37ec3a18b8f186e096412f8261111a38044b887e31aae198433185ad0b6612f4255885113ba0cbc461829b0caa0c3417d86fd05f203ac48381fb0fb2017c4794e01928a05c41958921055a25e4152855511860a244288655061a0bec37e82f901d607ec3ec88f30baa29c402fc43100bd37fe31d8d57148e198c6fec5b3095627726fdc96d130e0ab41528cfd1b7937e63a58c0e9bef0b3c0af824f069937d65f583ed07d6196a6f9c589117d37c60b781630d6937be2e685bf182137b64fc8d910f9d2bce14f852502fa2bca6d7c4651b5e36aa516c567145925d63c287b108aa25d429b4deb8baa170c6084de981d604526f3c1ff0b8617b42d548fb81d623ea6eac6270a8135d664e854099ab02cc66a49f385ae27ca343c5790d0d275622189d497bf149c5ef4bd99aea2f626a8cbe91aa12dc620a8b7096cb10545b24ccb85ae3752656c62719951d3e1b4874e98770c346564a65926e30ea47fc29f11fd296e52d8a648d0f0b6c3434d638ade358a6a0c5d51a81) (ReplayFast.packedGroup 6 0x1cc453680d112e21d1461b8c4b0e5e1b0c39487f10e6a1f0c0f9894b08ee11240e1834f05420b8c3178959102a24bc09481310d7e1e3c3e484c5091a0f6c247849311fe28dc2f4868106560cc41a88d4f1556074247fc4430c16184428e8ced073e0e643e38b2d053a06f431682cf0cae0cac1748d4e8f8701e412581f30c5e184449c83b1008227ac2248c0b1256204c4a483af08fe110c52788ff0a562b5c494893519da0a9c395802b07320dc44b881390252328429080090e8a1f8c31685930cae312c52386db1a9e1afc2008bfd0f8616ea56bc62f03e6302c4a489eb1272010430884d510ae04c456b48ff8c5e110c150860d0c2223fc4a882a50ace25c450087e300f5302e2b886a5181530362218a00981727ac49c824b03e618343058611088611ec605894702e2159c1528a01160725c42538b02981707cc3088c0b12e20a944d38161114e223a605c51d049627ac0f9892311ea203c3a287e3148e1b6c2d684a708022e0c2a08ab300520e646058c4d0b62223c0c2800a981701e42468371037a350c00449eb9272092c0f989eb0d4a24ec51289470a3a15ac5d4c60f0c2202e45a9873112e21e0c3f1845518d6291a4f5c1f30c5e27aa49cc1f30c5e24e44f5c6a5129124e60f989390d4a27aa5bfc57708fe18dc5bbc2c700f211fc1d68a4f0aee15742ad85a30a4a0ddc003842b872210ac1e249eb92262ddc4a34939849607cc339861102e20a944b887450fc6291c36d8d570b661a9440788f51246244c6328c4d090212342568b87088624ea125c1f30496257c352894c84971a741254929814602e449a424f8f0a1ccc5a9424b925207cc1a781c30c5e19cc150894b12b224e44f5894102062754231802b05c61f1c064829d0a4a06f431682cf0c961934327834d165a37dc127824b080e0e64204819f064208c2579c9d500560eb41c687c7149e2cb414e8525197d27ae49c860f0c222d4c398878313d62b561bc8a7493d718bc4ac81f3129627ac4a98a2512320eb42b98433078927ae3178d4912b124e60f9894b0c2211dc23e8941123202e45d44929925224e44e7c6a512bd23b602088ec9273129c269869d1a162502494c1f3124b363c4a548ed8c1e02e46448e1a8e0b0fbc265888a8bbf2564081894112320eb420f89c1170e127c24c862d08c611940158ca084932acc061837313d507ce09e862f0c161844476816102e207cc12485df124a1c1452f835d0b5a1d0c4b682a7014624a45c18934924b23b40b5817102c218bc49c4705849207cc476816b02e204f4317892512b6224c49a80a3174e353c1878704924b23b40b889250d3a2552492c16b02e205845c1880b9816173c44b45df849207cc476816b02e2058431781cd124a028c49c8929126a177c5c18c0b101524e64ac8895114e254a2efc8ed02e207cc12481cd124a028c31789290bbe24d6559893e9253028c5598af28bbf05ac0b08a990b5a173c523888911061ffc2ef87e8924b04f4308872a914f173c54c424991da184412481cd15a9092609e80b916fd07ce476813d0c1e129c12481f30172386c3c2877f0e961b1c3cf80db0a0e0734492424991da04f430880b1049107ce09e84a703e619d630588bd0cc619dc4c741f3894e23b409e861103e6092639582a7039a24a20f9c8ed02de058c498813d0146029c45381f3181e0d7433b81cd1932141a0f9c16302de05ac3a187450e8e1d244b686e90f4200c45f4850d0a0e1ab400186770cea13bc3b6871717c203645b78041038e0734214824907aa07ca498c13d0c1618445d383311c8e028c05387410e8a1d2445387350dd21e8417480310a0e125435b84ef0dea039a476c13d11da243a494c73112e21e843a28507124b19dc1ad490f8c222ed41ae456d92b224642b689528547184401c80b5054523b648788ec9243250442c84dd12bd243e09e8611054a1cc44b887a10e8a303c33b83f78a0e0fdc28548ed84ce097c09e8611054a1cc44b88a6d0f421d140188be9181e0cd433b86d50a161db446cccd70851229e480884911e2241423d8a289117250c42d84db099a3042437c95f112a193c417c5d30ce1202e55989428e0b193c60586708bbf1ccc3a58611181e0a9461b8c4b066a05bc0b18b6e88db1b1c3a582cf065603641ad80371a7d107e2928627075a11e44e08b87093232b220ec58b12b1106616d8636881f029c05a86bc87bf0fdc4ee40bb81760ab20d8c70503610a1e6f88885015a0a9a03dc4a70db501e6417828712620f7c437807900f50f7e49882db050d01e620e88d912621a94492813d07be106420f82870c66182412c869312721a7449a863b00f224a4476880b081e05c46fd89ce883b0a1c16c8930850f24c414386a711b1106e0998ad6850f01e4494893107be106420f82870b16182412c82790d3a1a94349888b126a249449c85b50c76177a143c9311c8a106c143890e883724c403c8589117e35da143c079125221bc71c893111da202c20d840f083a1a94492844d1c7d01e6498807918e201ee16a88a680f324c434e89350d4a249420d841d00f23034453407980f20f7c20c841f126215f4304807b0d4e24841438693133e065c3108629056e0c1c1a6846c924324c420f841907be15f435388d90d4a249434e89350c12096463888a705c206442a1882f0c522e3c15d87430146)) (q (ReplayFast.packedGroup 6 0xe8a2bdc13d0e6225c43d087450fc6303c19983350cee37046ff44c78a3a0e64316848f8cae196459644738c1e123c15181f310f218bc4ac8473085624640dc84c70a46254c6ec87850e6618445a945238ade218a263c48f054607cc43c862f12b211cc21589190172183c305861105ae238c2638d4f16820cc4394873115f61cd43c184a705d229d46ec80dd06f2254c2b78a1f0b8a13d4223864d0949131e15181f310f2123c317895908e610ac48c860f0c220a6c3278b530e621e0c53a8dd906f2254c2b7851d143e18b422385c4885706e42bd847d075a293c2ad85230a4a2cb421587c688e701e424780b9054618bc4ac81f310f206e430786111296131c2ba84731a9e2e8c471828113e6077448c886302c22dac4a9447383e60a8c43c862f12b215d4263894b03721ab431384730ab5131e24782a3129602e456a448f8d4219cc317865d0546250424783b1020625640f988790542252c48b86050d5a353c26388e3037215d4140886303ba367c6d381a50a4a33ca263c2a3102a24043058611027a0cc42638ba28d5b01e4151862f12b207cc43c81b90c220a6c3278dd715ea0b3c31688e306561474292813d12a61f1c59f889502ee2ed41ab46058cba0a8c4a58815120207cc43c860b0c220b5c471813d0c0a353c51c8331098f391c05a80b1014e1d043a187490e6a25b43d082e705d225e40a789310d5a1adc249878b0dea131c07384ef07ed181615181f310f219cc317865d1282123c4a583b1020625640dc829b0c9e18b428e857515aa028c058885912420c446a38adf0ce20e8c01680230c0a077a56ac2a303e621e416b88e3138704f430888a6922f0a8c4a5862f1282040c4ac89c31a9e0a8c4a08917174619b2555c46300561192138c07904e128e616b8ba311c5270e14d864f0c5a148c292847f08c6119401587c6922f028c0588a2910b111fe26584d916590a8e151862f122e11ec23f893f129202e44e1869d12b5270e307860b10ed245e151847f122e095415149178d3a0a8c0f9860f0c1621cc43d847b10e223fe05c8877896a2c8a12ac1b905b61a1c2bc825519e5218e28e8d6314b60782151c6a50c5e218c151893f12921a744e8895a90c71a940f982a3194621c4439869d13a221ea202c51d1751093e1278dd8854707cc31782a310ee107420c42a380f219cc31781f305460ec42218611194621b443387fd0d4a1a74353887310f6219409e8675094e12f425c84ab1566118c41f80a300562e9c3958ce1054e1e1c431803f06660cd44b8840513ba1f8c69d885e914f2e6c39882a68f1f265452342a3914e0a8c3c789c708322ddc43548a790ee245c16d88c68f1f0a8c4e38419083e21aa151c5790aee21aa0f9c78f094e229c15181f3054228dc39644039a8a15cc1d689c108061264596478f854607cc4a9878f0c5e2564224810311fe24642b382a1146e183430889c3014611a41bc8a38938701044e148ff88f235141d689c108ca118c015838d19421f1c5968525093e18b2453c1f311fd1f0e49488e2891f257c224810312b2246423c85df09a62bcc23141f385461e3c0f9848f0d4e18bc33988e111be05c42b886a5138e107c46a8567098a129c396c6110a7b1cb415245038a46195c6f344c588f6110c30686111566118c05183791405107e20f83ad16f1123e0f98d86854718bc29e8959098a353c3e182a3094e323c3088a67054a22540b088a6854714f40f988e3091e14f431789590ad214f43c784490206333c48c862f12b2147455587c3008213146a7862f0a7a256428e8815120224bc3c781c30542182c308889502d60a9439889710ebe1f8c5068d3b0cc212e42558d1b0b5a1dac3a985410a860eac1bc839f033a0ef40a685030e560a8c05386bc9557173c2a08543073e2ef23acc75905491f0e29e895f0a7a1f0a49cc64b0c9a2cb249ac0290f8d1316317853d12b214743c784490206182c308829b0c5a193c32b865912be2cb449a84a709b6131249ac3990a3a18442318a6f08d211dc48c80a31296010449a885901861f1c3c6889502d624e249ac61102661caa29ec78f03e618bc29e88e10a3a15ac4e38b79075a07cc317853d11c21e3c2b589c70886147449a862d053a0b046bf89ed8ab20e7c2fc8540926b14f40f988d50f1e18bc47080410ad6271c28e8611058e15646a185f9170615040b0839916ae126c55982a5014626fa29ec78f089218bc339860b13da1aa416c8aab1292110c23d89c716f60ebc6598b8709d6127c24c8dcd126a118c42b80c30a7a37424f6c2d913da2aae2b589c693db1a7c4ad49eb888e23ea3c7c78f03e627ac46d80b90d3a23946bd84b515f523b625a88ec93d71a9c3c749c38c2224e64df82a892531a8c4af478f92821e3c47fc95f0f8707cc336478f83e6238c30780b90c222d4c3988783157e123e355894a84971cc45368bae83e7184412587c3125e240440a81f312822d4c39889710f061d143f18a470db616b420084ad189a355c2d8889512a62f04317895912a615a43078ad50a9107ce0f987c31296092c3058611091e129c26a84c58cc621643f480b11385123e3e181f3129611dc221824b098a25c43f1848f0db513163088d00891f1f0c0f9894b08ee110c31789590496291c20084c519fe123a262c477006e010448c83ad0ae627b2247c611054e) (ReplayFast.packedGroup 6 0x240054c4d80120672282c4290a09302e1cf839915c300241b846918c1e1844348895f096a2b825e4c7c70a4218b220dc41b03e707cc1298bc18d3625825dec4e916592ed61ca837097531f1c151c4db05452dde3f682a4960b11f42698d0895f7007c064441b84a6106c27e81f31c59106e20d825311c62b564a58ad51281106e129841b10f1176e32a85da921f030c23445db853618b220dcafb04a60a84305892f12022054471894b12be04f448789190082106c4a98a370bb5106e12988e315ea243c48c80410c2204f439580a3083621642248103160a04f43058b77094e2e8e3318b7f99ba1fa25bbc469073e2dac60f862c96d70a743e34b058ca2194c5968b0389b60e64234490f827a094c40a8901125e0a84305861107622b9c4a98a371bf60a9448787430f3a25c4133825f06ae1f8c3318d57097212ac4ee876902461dbc5e44ae78892182c3088393020611e46678467094e028c5734afb8d1a2bd612981f312c12bce48d8955144a250a20dc611083526c61ab8dfb0e85094e349825290ef028c06a45a993620792129caf303e6094c4a289d10b51094e43b825315bf162c4e34a5994b20a9a43bc69310ee07cc2d448778d2621da476c39f194121de579887703e621f448e8adf11da251256fc1f315be157c2be84c512ad2b7e12989c690ef07cc43b86930b5121de307860b15be02e443b8af38d2607cc572c69d12c52b7e2c4825303e622fc349894495b31ccc4d34ad78be2156256ac61116a629663988a6d151528e626c8b56932f265c39849f3827a0362262c60b0c2205c41528b03098926b6305861112da261c68a499794da0362377cb051622217a33ac4a71565094e34982db03e6094c44c887d05b205ac4738261121e04f42d4c6a5129d094e16d82d904a515ee2d4815e8a470104567425384a618d431986a503e62a1c4b188e70c22253c2bd885d0162265c291457b83e627444a2813d10fa0a8430586110cea255c0b8857b054a243c6a7897104b201e418686570cb21f8c111866100ce136c15181a30ddd19d631085cf0a8606140cc87888a47182c56c425383e61a744b1860b0c22094c42e80b1054e25c435287e315b2253a129c1f30d3a21f429186a504a518162218cce84a707cc319863512c6239c308894f027a27444a284430c0a19d46a7857b12ae173c129891d075e01044e08b870e56126470a4253983e28ca03cc07904a5268603c8dae926301e4665491780f238ea3eac0790fa923fe03c89ac85e701e4179422d80f208b2431c0791b151e2e03c8a588dfb01e46d246b780f22682139c07904e5001e03c800684db01e4136400980f200221a0c079068109be03c826e8d5b01e437e433f80f20cfa03ec07900f9050e03c81428ceb01e414d825317d518162218aab1c6a1334672452383e61a7443e85231a9e1a9431981f312c6239c4a789d1128a15ec4ab851d0b9e15045c1839f030a1e222bdc13d03e624dc48488190c1618440b889791bf6243c39489710e86097c13387350fc6315c33086631aae37f2291c6330c6a07cc34e887d0536148c48e86a5008207cc4b188e7126e242440c860b0c22253c09e89d10e562514051857b12ae05c42edcdfb0dce03622bdc51d0b9e35d46f389c50732088a291c1f30c661a744b18b7f129e107c4e88944849f176c12744738caa0a7c5724405821a045c24e80f084eb176c13a42a381860e6c23542758332093e1ce8548842301e4587800717d507ce151862f12b207cc43c81b90c1e1844108842b123210142918953049e0a8c317895903e621e40dc8473080a0844215852312a618444a0810308ee15ec13a88e30cea1fa43998db50d5909d615182111282040c23b857b0c5e25640f98879037211cc4af84050856148c4a984fd120224bc3058611054e1ca44b882750e6a1d143f18d4f17661b6c5238d57066210046db8766880b0a8c0f988790c5e2564108842b123211cc4af860f0c2218145a987310f0637644a9856f08091816151847312be07cc43c82d711c6084440a8901125e182c3088941020611dc2bd82a70e5225c413a87350e8a1f8c6a78e4717ce1b6c52383310272100417382e906aa1664249823913b915ee05180b113ae216213ac29b12be18bc4ac89710fc61b6c25384631556131c4a98a0f112a06d43e34211854611cc4af860f0c16252c47f82a308e6257c4a586051a9e0844471862f12b207cc43c81b90af6250433a87e90e6609d444a8611054a268c0b086b712a509d60dc82750aea367a35bca530a4519d608189410c5e25640dc895f0db6129c33a8953141e1ab62ba82811b3e225233acccf0a4508461518815120224bc0f9860b0c2204f45d183311c8e02d405387410e861cd44b6898705ce0ba415286db148e053c2cc8211092605ea302c079054618bc4ac81f310f206e42bd894b0c220a6c6eb82cf11c62bd41958c0f0e8625b415281610aea024a2bdc2a308e6257c4a58815120224bc0f988790c16184416b88e3027a19d4255857b1a9e28e41988e47016a029c3a087430e6a25b44c382e7054a291c0a78599042205ea2bdc2a308e6257c0f9887905ae238c09e8675097a216425389d102062504317895903722054480892f0c220a6c56a80a308ca11a423c8919098e254c2ba857b13460a9444a8161061a09e40ef8d410046)))) (q (q (q (ReplayFast.packedGroup 6 0x188c32c86571cd93a4631482ba967b2cf451f4daf934626545074d4d857606446d74a178aea285a05dc6d70d76353405d4e8f82ea3a360b386b09d17026c0734e898fc6339e3d5877f19ce1142743c189057d3a1655488a2942f147450b412d89de04b209fc13f06b602342864e83882e10543404e81910a059c15244fb9566119c1c983af09f632ca116c22d061a18ac311844506ea0be415181ff000d39fe2c18a329cfb04dc25e8e7092cf0e5c2a4443b8876259a5adc0ad16b539ee0758006850f18ec25a86630fd21d2c62587330d760a1c04e4e798a1a021407b472580ea1c941344a238306288a730c1731cc139de0ca82bc9ceb022c2864d8f8cba363a739c267026a0d6a738c98f0db539be70d8bbb0c461934736cc0b08d1009e01383a29cd709845314e69852e24b2733c565123139960cd800a9cc70a5c4e54e61870e14da6d5cdab005a119a699cd330dad37de3208e2085df06cc53985211bee0bbc0af4a138b16284a72fc5710c6d39764298e5b898202ac3f486da9c430a2c710497d8c2e184c4be4e59830637d272bc955124e204447c8a1910a939561ab87410e861fc44b68a3d054937664428dbc9473132c51c4a199ace1fa4055c74b0e6602aa495c16b14322d32409c95b102624aa47ec94311fa24ae3f48d6691fb1ccc3a5891f101a23c405548138e661d2c40988fd125602ae6f38dd9051e02aa6f3cc4b1bce0d5c6fe835c9ca712f47134e518a2a158c6464e4f872615fc1e24e4d829a07c2725c30b056d392665b8c4b0c761b6c33084b90956310c4ee813f1c112fe62768bf8992b3254723426d82fa09b40ed427784ee01f2722c27303c937160bf8dc49c7f05fc0c787be9c77028c15d47d786ea1f5a71cc67d1b3a38de2f18b64817b130405e4e2199a625e255cc5cf04de08d2126c96d12ee2ae20adc29b05f20b3c126815a9c37172c3384d69826e35a2704c26106b9145e39a89b305d20bb428b832d189331240f84dfd84ce2e5a6f3c127026a1aea6eccdf101750fde28383f709521da265bc335196d02ee05d82a4848f091c4ee4b1586fe1ea44bb8b15150104b609685069ba31eb429d4dcd848e1d8c33d4c9593de25e25ccc16b0ace32542da861b16ed2c4e1308b98817b02f431d8b130c3a2c8a6e0c16b1b8102fe1868d4e813b18ec25a86630fd21ccc3ee87f1054a0ab404e828d017e1ac435a86d7172e13bc5744dc192f227bc5fe44478c46111c6dbc5d10ce136d60bf818f0f8d36be15d818f1b5536962b88b809b1704f430584b5131619dc45e4b59899a136c5ac4ac98efe1084564493593f20ae449a82b68c97192c6744b0b8a4a2c2a6bfc021005a0f22515ca2b165928a60628a2895cf031c5f543998c5206e457383989aef00ac2a24d6f800e00243e54d638ca2194c00441b1806606c26a4c4a714010b062e3854683bf077c160883895872b0c33044f98ca613e43444d3f873e06642a34d3792c618bc4ad42c18d4e0b02685c8950baa34262e18b2c9a0317342df8b2c99ff064c0c087c699cb0e7c3df4ccb800e00243cb4cc3899a302a644c60b1add0b060ef82c1107125fe0f5897e976b0e5423349df93be2cb25bcc4d116592dce3298c0a961706f42ad4af591ee302a160c69305812b6630789668583077c1608ad910712b9e2b78a5a95b3077c585872c8583077c160883893db1cd451f44c58c1a159c5b942c18d4a077c396869d058213124d6cc670db513162b881df103a20cc41e883b138e1312396c83d0c5e20da160c1df107a18bc41b88251066207434e883b0582131641884b50e5a058458c8ad917050b060ef883d0c5e20dc40e8633083e20ac16088350ace1312160c63503be110c4d687430c5e20dc40e8633054214745bc82c10c5a2b6454c81610e5a129c5598cd1103a27b43e581bd030a350c40f8c0b17fa19644114ad983be18442d685cf148e207c56c87e893db147450f85450b9e17e4622819c8583147416089ed1ad52b566058a1e8d2313f471641df95ea1a640ef44df8a4a32b2129c1230675077e0ef8af504a6252c4a080b909be1a4447144df84a6077c56a41f3899e137c59641df83e6077a4e1c6290372156c6d38d6a8e4f1334596441b8ca223da1ccc1b91ad6330a0efcaf50836070c129860b0c2224bc480881511c6252c09e8c8903be24644e180b50162029c42c8399054a05843938953134605a400186b50e4a36f43f4874b0d8e2e3c1ab823d15cd1c9e2c08ce48733094c497890112962bd448c89c3014604f420d81c30c161cc44b88a6d0e8a1f8c5c783570cc2198c11e8401094e12ac1cc89531aae16d43b5872715cf09a412bc03f01b1077e129813d102a2404497841b0386182c3088ae70b1a254c66580a3016a029c5da8971054a268c0b08169112a000c35a82790e4a36f43f4874b171e0d5c195823d04d201fc0ef807d00921f1c0db85f504ad077e0ef82c703c92ed623c860b0fc6198c6de84a70d6a11ac0a68bb4999704f420d81c30c161844153873112e229b43a287e3171e0d5c33086631aae08f420085b509561dac3938e1d04d10e662218add0732332c32886531659339637e8bc90c4219443298ccf981615125e4cb6b08862f22665c39f1993328464cc62d0a420dc2644caf504a61a344af4c71888611e471b4c6b88ee302c6764c65800e) (ReplayFast.packedGroup 6 0x158c0d4853912b216b433886210c722c1c2ac43f7923224041fb84eb088e190c338882f0ba2225426784a51a9e037432382eb0cfa07bc1218b648c87240431086390cfa38e42f08a7512b10fde5f4850b0cfe10a432183f70edd193670d8bbb0c4219345de4b4b91fa2a2c3a2813d0a1a04b43a087f10dd233644808bf917d220545a5895316b60fd61fa83f919cd2d2e47e8a8b0e8a04f4286812d120e1d043f886e919b224043a1897717f22fa440a8b4b16b72f845654b4b97e6028c579cbb713c52b2e214876f0eda1da436a864318792aee1308a2c9517303c47e4a758ae62d1a52cc8150cfa17843048569120238e44ac49eb9bf21e922e0c5c11595133e26789ea925b02cc37386e90df225dc3a280fd08b20d741ab8c4b186e005c1ff82611955241e34e8039116123f634e883891e30b4c4fc480d85a639a23bac5cb0322160467c4747804a35fc08b843702951b4619583310aa60a5416a82cf061624b415b815300521f2a297c29505aa0ae201cc039104a237446d852f13a22392282c6bf16ca1dcc28246318cba361c471452f8cba00e429743998a3a0e64318452f9b0e00e4471405f88b2143406d808b17e60edc21480430d961dca01ccb931d4600e4418893b101a23c448f8943027a14bc1958331066a0ccc2a986d102c2017c43882db1b961dd4446816702ea1d1c5cb8b6f0d6a1cc40538b9a8eeb0b6c50980370eea2144058877d8dda359a3bac29b163e0c346a08e031695017e0b083310aa6250c47e805f02d6214449e872311191b46418893b128614bc198855306660cd448f88f1101a1b4443882db1b961dd44b887450fc62e3c36d84b909561df4405cd3b1c851df648f880d0e8e1c923bac831123e23c44068d13172e1d1e03f807c8da3250c31d813d123e23c440688fd00be0174394873112e229b43a287e319e2291c36d8e49172e12ac2cb80d5016a029c047c885088226ca02ec63b027a344c15686d1172e02d461b8267007a1d043a1874714be1fc44c386db1a3612e469d859500ba19ec27f808e8ebb25c43f18dfe8a5f18ec48f88f1101a303c45c87410e8613b43f8896d130e19f452386db0b2a10043b587651a261d740b381750a5e1af23aec09d0eca310c2bcc16902f205ec297c885014e338204ec17102d6310a01ccea31726027405c8039124623d4407894d0a5e0cac19883350666154c3ae81610eea21cc3be888f02ce05d44dc84bf0fe61b9c06a81390af22dba3f9c9871a7630223bec2db0172284c01b877d10a62e2426080d11c4e1b9a3bec29b061a2c7c6a08e0318c91dd60b0880f11ea248c0b8816b128e223c2be85cf0a8618841348e5c8ebb02e40d3873114da15e409c8e1d143515e64b887e30db612b452384010e521fc419983350c76203c49186bf18721e643ba452f8c76203c47a892301721bac3be88730b16202c5a081a716a6154c0b0861b120e223c13c8579129226d41ab8355027204a43928d9d0fde1fcc4c3875d148e08ec2d6852f04d233dc4a349b58c761d043a187f1130e389c33e8a47095a12fc2f18c4302f23022483c0b910162d4c14681a70c76203c47a89231c2205d44dc84ad097e1d9469d87dd0fd21fc43a586c70cfa0d5c1aa8be3047e04e45b7480b8c761ca44b887f10e8a1f8c33e835706aa291c36d823f027204a42008595095a30e23bec6eb101e23d449180b91256093c4478b41034e154c0b08171128e1c8e2be85cf0a86188413446eb90a62e24154c4c11ce109a6356827d120d093e31d872912e21fc43a287e30cfa0d5c6258c37148e1b6c09486d708021654256876880732e4c751809d13a204f45e98553166a0cac01c887b0b160b6c6e58a7315161b9c374896d0e8a069c1ae816104b201f46e387ce8073274405c803910b612dc74c403993a202e409e8b13112e0cac5e985531266205c186824f04ce2e5c01c8a58849f0cac09e8bd30aa6274458e829b04d205840b88955101615f42a1862118760bec1278e7a84d3274409e8bd30aa602e4134807f16c600f435686e70dd618846b0896d12ee2aec36185d500ce0aa425381d70c3a157c53a83790a8232bc579426993a20cac09e8bd30aa624cc40b8b970e4600e640b890501721874134888512aa202c00680390afa30ec06d86210dce368c2a0472381722e52143c03901b509a605c861d110a00e41c380db0efa29d204ec833107609a4195833506660a1c2c582db013a0cc42a9409d94e61fe4413882d1b9601f413987cb00fe01144da809c850f12d436d87e90e961fe4413882d103a33c41434269896a1b6c3f387a10fc61dfc3f4874b0fba1fc431d87f9104e20b4574867d09de3a940e1835516b604fc11f809d0dae1b543918e8f04d13a9625a86db0fba1fc457484ef0fce1e843f4874b0ff2209c416881d189604fc1434c0992da389c15384ad18110a1e04e816f050d38465a98e11034d2fbe2e481ff045d2cd609e80b917dd15e62bc81b916693a8e34e8b929d43147c2a14e9f8b1e106274dc7a50a192aee4b68aba972725045c9894b107227444af4b939072252c4a0813d17a6353c3278e9b094e12dc42c83111c36254c5c981771d3d2e4e4a580b917260ab274fc8951d3b193c188882e9d3720e44a5894101723a661268e978dce2a2274ac08901b13a4e37980e8844b268c2da82249cdb)) (q (ReplayFast.packedGroup 6 0x12a431a87a50d8e2f8454480d90166010407285c08c6b21841998335116612d409e88a5113e200436d87e90e961b1c67880d907ea01042e0c8ad16f6228a254c8b3096a18ec31a86330fbe218445984b50db61fa436384a90e9630da254c13d096a14342108333066a229444f880107ea1b5c45684a9151203642118d29006e228c0a683cf072e28122cdc8b30c76262c41044a580f22d5224ec03900a622c4252849d06560cc419a8333107204f440a895f096a1b6c49789011a9e1fa43f382d30e961e846e58a7300fa0d7403f8ddd04b236d41fa81e50b02254a252c03900a622c425288390b3621e409e826112be12d44e986da8b3721e42cd80b312be16de5058e968b3704f440a8333066a0cc44af84b5125e240442c88951a9e0c2403c829516aa2a6c4a986db0fd21f9c3a587a119e20fd2072c4b50c761b5c37883f50f361e744bb89871c32197c07285b30b5e19144ee43f58d7e1dcc25a863b17f214341fa89dd085216bc271c37f1d12197a1fac5b307ea2baa254c333066a1afc3b988d8894b014c24ec83912be122e31d898a87f303cc1fc844b8a5e2a7c4f2443b91de3644005405380a6363c4a580538d3a014a02fc4b701660cc402f43f986161974337848a80a7241c02983f911f9109600f80ca87f70a546da82ba87f30c7c42c88cb043312dc059805f827a0862029c05311fa241c1fc805e8433300410c808a80bf04f402f8356825f0984535408b8e921e8409e812f01150fe619583310aa60a5c32782f9076f14bc4f2802902aa2faa1a9c13d16c6099c1a9405f8e8a1ba402f80d486b720fc42f807901821e1a10cc7450e921ba43d08e7501b5080e060873e83a323bc571818f03121de2097c4ef025a279c3ce89771579022e2868bf90e821d0c3a287f112ee1ba4035c0311d06036c22c8bf306d201aa02fc0a30a5d014e02983310656241c02f84a7096e353c42c864f1b2619c407585d081030a5416982b8801f003c67a405f80be23f409e881500a60ccc19a83310656241c6a782951b260374043887904c2020403f808b10b202cc07b408b8c9e0be4075807d1a8e080c5964087852a190a040c64f05f2079c6c980dd120224bc09e808b01ee21640758d470ba22cb43388593040a041c04087c7057a066c043895281ef0d744c680f8811724bc36b864f05f2079c6c980dd1202028c0598d29057a21640a680eb0f8e351c0cd8b2d12a6164c0408087810e0e142db850d19ce1e7a043c3f507f60fe410c408196ca27746758507087a1b843ce405f80a60cc402f84a7096e353c44a8e9d10b1017e47e813d102a014c199833506620cac483892f1a9e225458e864f1b2620bc06e849d03e6138c42c83f30166017c43c8087010204bc37386e90df21e7c73c40818d7e1b543b986cd0852020474d4087816624bc09e892d14fd020636386ff194a016c07b405f852a2a42029c05310b212dc47e80b3102a2404497813d00be30043a087430e8a1d243f886f912ee1ba43d080fd08b2036c5fc812d0a1a0ffc02a806a80bf014c42c84b711fa02cc40a892f027a02043fb87ef0fea1d2c36389770f420d6c06d8459025a143409f801117e60edc214805f0eda097c36a408180a6216425b88fd01662054480892f027a02043a187450e9225dc37487a108b2036c5fc812d0a1a022c5f9806a810322540298859096e23f40598815125e04f4483835b01021e943ce86c712ee1ea406d8459010e0de455e89e70cfa13bc11f87250082073c0e88919070a254c2bf8c8683a313b433e8815120238e44ac8c5518be16542cd853512a5020642c813d096e02cc286808117e22fca040c13d096e1434210813f025a27345fc8bb31a9e0a5c1ad88950ba62054480892f1596020454888788103096440a8901125e097c54b8ceb14b2254a035c3b71595014e47e843b120e074421284a7094a170444a877512a6240449784a9096623f409e881501e6112c33f867d09d613bc60787410e861d143a487350e321ba43d083f700d609943258d4f00a616543b287630a2a0a4c37b82910d6a02dc5444053843a085c029808103de07ac60a80da8b83191c6a782970c85112e253877512a612a4259813d102a0dfc2e0844b0e8a303a325c64f099e36da225c901125e1ba406c80d5007602a42258c510e020a24321c2d3126917063ba89530c72184c30a86470ce2353c2d682970a721ebc6da878318de0af2252c189105e350449c442591fa109421dcdf90fed109647e81d1120e10ec4f58e83027a20545fc812d0a1a108460787430e8a1c644bb86e9120224642c684a5112a170421283fb07f22fcc05180b7015220346a786470cfa087410d823f12fd17064808e83027a2054565808b01b112960c482790ba6350411785c103e628aa21dc8fd13d63a0c47e813d102a0744079890717f204b4283850d084e108c4808c0f0e821d0c3a2873512ee10ec6a786471c72256450b89531c320dfc2288ce70c3a1bda21dc90109d6193c14b84cf1a8e2cb42528e3912b2285c325843b12a5129630a845308a2028c1bf82bd0322254a0e8c1d110f1113e5fd872483a323f44f581d0888f159c58a41d191fa04f440a8be917f22a2c3a087430e8a1cd43f887a90dd21c344808cd912322d2c25384b30c9a254c1fb826716c600f405b80a9089e075c0e88c510abe) (ReplayFast.packedGroup 6 0x17c4a5406b84c21304636405f85aa279429782cf0052054c005400f869e112401c800f1162003c1a78449007201ac34e88b2801f01ac07b837b088e257c1a9800f02c2278c03580f706f6111c4af808b020e0c7c6a7805f10b1022e10c837b011621e442c88f116a9086622380f70431022e223837b01ee01ac4af808b06a70c7c10c88588117003c07b837b088e0584035895f13c6028c04584b3096e129c1a9813d102a303c3a087450e921cd43f886e90f4229e41fb885881170d4c0458c0e888f0dec41c41078616041a1bdc00f02c201ac07b821318f2028c5be8c0e84271a7441d41078612086442d40f78662353c007806b04260dec07b82d310f103de007806b0656084c41c829702c2257c185864f057a03dc25384b71c36095c0b6895281ef058414b830b057a028c6c980dd0c9e04f4223889504c205b407b895310b2041c70d4447852e0c2c15e8d930c9e297441744218f422fa21bdc3311a9e05844af82971c95084e198855305aa0a5c0b082bb056e028c1858307061220ec44b8b8910b612dc54486e70dd21be43a280fd04260d72035c34f089200e403588b100d60d3c22480390842208400782db06f62182210c34f089200e403588b100d60d3c22480391042122c1a78449007201ac198889b05360cac167800f10420dec43081b9115e06a409e8161084222b428a84b50c761b6c45e8e850fba19e42b087b2884304f42c284b50db61fa436382730b5103965aa885880d70394035800f05aa0b4c43c837b827a12d436d87e90e961b1c60c8b8e81cb20e416a806b801e0584072806a84af2254252885881cb18ec072406b907218ec007816100d603964c583311a9e0a5c15d80a30b6d01ae25a800f02c21fe441386db0fba1f8c3f38aa70fe21dfc3d0882b084e31e40518b8500d6154c1988ae9096a1b6c3ee87f10c760cc433e84ed0fce1e8421387e30efe1cd455f84590c3a0dec51f8e39048616743b1406b896a1b6c3f387a1025a1f8c3bf87e90dfe1d2c41687f902c20b9414b82bb056e028c1838309157e207c40d843f026e242c07480fd0dea084c17e833306b1003e1a784490072014c24e80e505aa0d3c2248053093a00e40728295069e1124029800f00d621ec24e883b0842154c3238331181e1d043a287f10dd22a9c48d8447096619f42f0867f027a241440b868712b6095c71c44478662191c60787410fe219f42f0813d0e921e8433f8905102e143421384231c721a1c4ad4421869e1124029800f00d621ec24e803901ca20ec223885b043212dc2104447861237b2210c00f069e1124029806b10f600e424e80e5107604f41958dcb059e29cc254814910b602cc54486e70dd21be43a2879f01fa0d74286805104b2108403e88290f9d04be18d82b7088e0ae2035c673069e1124029800f1076127401c80e500d6154c02f885b08962a9c48d80410c6a225c18d812f05322f543e74635827a0bce5e58b4c825f0c6c15b82b900523962035c34f0892014c24e803901ca003c41d844b027a0a5c03584b710b60c2415b82b90052028c3e782f3025e225a035c34f089200e4029849d01ca003c41d844b13d601aa223c029178d01ae1a784490072014c24e80e5052e003c41d844b027a2fe4096850d154e246c22388970432098442d8cdb0612266c0354447852e023418389550572111c05186e714f1112e1958331119a0a5c16784a910b612dc22544a9852e0c245e182b688970cc4466829706560b3c0d4813d154e246c02080d9137a1b9c1308447112e02344aa436d852a0aec0cd81871be907b6046881f04c20d6409b881b06120ae46af8bfe811b0c1c0cb82b6801f12d431d834f0892127401c805301ca18d419583311a9e0a5c007844b05c20b3c6e58a730b82198c40d87e9026e1d2c03e8d9b0f960d7402282590b160792007c34f0892127431a84b50c7600e402980e5027a0b54254850d001e0234321400f9a6212d409e850d17d20cd4199863b06da198c3f487e30e961b1c38f877f171e00c46158261172e1b5c3648a8901b202cc05b8d290086108c5b8800f0b6207b410d436d8662353c195836d0c8a217c6e58a7300fa1de40c780450b163912322c297060e2ec415b82b900520fd60c1878686db04f425a863b06da2a9c443804117450db61988d4f052e12d431d83070572028c1fa836d16450fd61988d4f052e0c1c15b8183032e0ae4014813d17d20cd4199873f07ea1e5a321c66313122e3a31ac4b50c760d3c224849d0072014c072848b0ff2112c41682e10cc61f743f487e30fce2aa43f8874b0efe1e84415867d027e0d5465b85e1047e0a5434388370bc6366c71d8bd88b37065c2e7899f0c1208bc0fc8af8850f02dc143406b8e8a1ba43a189770e821fc409e835300d5112e24e803900a6039441d881d096a166c19583310aa60a5416a82cf0db61fa43a585c1103604dc1ae8261103e0c1c22545c1861214bc4f2815317fd166e029883b096a00e424e80e51cfa206c2e082d51cfa166c40d45c190760c6c36d881f130e1d0c5a6459b852a0adc2978bff0306061c40f8e6b106912a625a863b0fbd03962cd83310aa60ccc19a832b116612d431d882101ca0b6c2c58dcb14e61f7c09e88a5113e2004139807d0f7a01fc02283f503ca064c45640e586620ccc19a813d114a227c40088b310c2))) (q (q (ReplayFast.packedGroup 6 0x4fe221883514022acc6768aab0a26170465083a30c5a01e41f183e50cb504b63fc8827105a1a944198a191036077c4058831025a04fc41585830c0a136c2668d6f0587147c2df8a32827f077c40588310d4a04b433983b1075e110c4e08b87093e0b0c31684990a4232b2096c8370ff2209c41688331432206c31d81c3106a2c642b1851501d2207c396861f181a129c26d84cd0a7a198c6b78ac50fba1fa43f385930b661fc43a587a1027e04b46ce85048c3f0d3c19583311046187c368472d906e20d428a856303862c6433983b1075e1cb241dc8210dee070c0ef880b106219cc31b855f0d4a397c5688837075e15f441a8b190a2a1cb622189c1170e126450046f79042077c4058dbe8da30a6c1868b1f1c0635ba30fc0790b820c342ea84db00ce045c3e5839b1ba6052a2e0c0c30f9500d601a82d5107112be18e84b3057902b62818822806b00d415080ad106220e440e847b0b162e0201ac035042620e201ac035054202b44188839106e0fd62b889c686a7100437b41ed8ac6145429b87ad0cc503a62b1861e806b18ec32e8295054202b43398831107200d440d80c5155e0c2418d881f1be620ac2b2861f06da20d201ac8270ff218bc2a5863b1be620ac1d785650d4a20cc25e80350a5e271c2be88350a2a33ec30f86630b660fd43ee87e906621fc43a58ae91ce638e201ac62f0c76031c3e580e9106a187c33180350fba0cc43f88ccd15d103a62be8b8108be061c4f04035903e0fd41a94033806a00cc2a840ad90721a7441082d5131202b433986a5052a183c305883b10661cb425a8c8916461fa43f180a30e961dfc63c8ad9106a06441b681ed103902b64c488210cee0cc46a7832b10721b4405682d510420a6c16780e91072170440d40e99076182c6b48832815b1a9441c4055866a02b405981311c221bcc5cb805501ea03f425780e893f322c443c8b1311291a1e43c89f916aa1a1a52dc00700122faa52ccd771599291644a8257146312cc56946d190721b44410472d8e5a20e45b6882a85df060417744a38616128a517c1df1bed100e23c8402811b0a5c0464505985a1412124c47b049114c60ef85308c971a745e843b7852a0eda2b7c3110c950bbe14e82ee89470a5c25143998ade0e62515c1df1c41288e1b78c50942f01e45fb405f852a017a502c30f17dd27ae1838a228f1b14843c6470588921c124f3c5d31bd5274e2e58dee939b0a6471e40278812009a4dfc1ff1ac902b605689bd851e0a9a4cfc01700b504d609a835c93370b4c4c6c8590612225412b8e869313202c41c497f986e349c36d492d916222546a782570f45249625f85b30cbd07862c282e10322078431a8e9114b5241e0c889e491fb283c0bb8b2686f704a41bd48f1937e2d0246ccc7f119b29a45d948c582e2069c4b8824f0e8a1f8c19983350e6e30dc6ab84bf1a4d226e02080b9137e069a42ac63b0a7a198c30d87e30f5614da422c1730d69071e2b185150e821d0c4c287a90aa2071c29b480d8b5a291a1efc19515a5035e37380d6878701043a087570fba30dc5f38c4b07861b6c6ab83de87ef04c41fb480b8d4a003a3d9c12918411ebe09884c106b724b463f405380a6217c1ad8ad28f2f215418d89e5032a060c3cb41d5808207523bbcd611c0230423bac139186e00f4522473f817212b459480b9095a198c3f487e30e661dfc5a98a31003a221239bc0b90c76198c71387e90e861ccc61b8b53180a069a154c13105511c0600f81da8df3064436646eb8aea06e4370c27308760772366c58d04e61b240db81dc8d9316341398d7300f91a1e21d82be8c9b06cc3e3464581061c92321ca730f8d18d642281e0893b18ec24e45b7941e16d43f187ab151d16a60ac83768947193c7318d6509460bfa244c4890eed12ce0ca81830f8d129650785b502da374224ec4c118ce26da245c56510f1112e33087e30f562a3c4a94447895a198a21dcdb510f10fe628a856317190fd64118307103d014e029818902fe063c3bc405390be06541fa400f801e249400780531295022e12e880a80d718ec39b8987147e083c3304053801e01ac4398673069e112401c88ab05c220cc02983f90dd603cc045888f052a10ec3a18987141e251c0c882ef186631e221dc34f089200e400788ab00a620cc035887307f21bac079835504b2162c6e282e118f207740d98c3287f30cc4462830b061225344298b890c760fde26080b31a21022e183821906622312029c00f069e112401c88ab01162534029816113ca252a045c08b001e01ac439834f089200e445588330dd610ec4a540f7847e1c92035c00f1296003c1a78449007222ac07b81c300d6253418f885302920fe2035c34f089200e400788ab106601ac07b8219111e0984375835514c603cc3a18947130e36642d6857d020e30cc7328c7886f704e436b4219863a0c6c375894c81ef003c4a5800f069e112401c88ab19de0d3c2248039001e22ac035883300a6253431d86eb01e60864007834f0892014c4a6883300d61bac0798039115603dc007888f069e112401c88ab06a7060c4f2421984c22d345318743128e261c33085ad0afa03dc083c187145d03de619852e80d70d3c0078833089200e44558331118a022c1858307061225344478853171218ec035408b869e112401c800f11560cc446282970656) (ReplayFast.packedGroup 6 0x112454e8261112e01e41868b1f1c06222c3bb89e700ce0bd202ec0c3022d000e097800300ba209c43a405d870604bc01a8003122a249c47c881103be19cc02086a5128e395c50c8bcf06560cc46a7829b0e1e01745888b1f00f20c341248e0309b6332a387c13d0082265a377c33506662dba001c12f08f6110c31d8383006a19cc00186ef0d4a14cc1d78ca310da1ff4433886b10e6303c5e78743007625b44c38dd91a291bbe001803508f619cc1958331066a0ccc6a7829b0d4a14cc1d7854b194620ec435813d06de20fc38786ef163e01e418682491c06136c5d2470f827a0dbc41f88670ffa21b431d86731bf61d0c3ce8b8f093a217c3928079084e129c124449d941e09943f488c30d750dbe0588d0f1acd0da600587430dce0d74068803f0e49002e0b4817902ee1272001c63b006a05c41b786a500062434474880910a2244a001c67306de1a9429983af0a9600d40b887b91cd611ec221863b03be01042b38369179e203c429870f000615c46a784a712f22acc394800b0fe22c1c622470f911e214c2818079001626821b7c1710c7600d40ef867306620cd41998d4f0d4a14cc1d383af0a960dbc48688e91012244c6fd8a190e86017461b875c86df077c210817100820ccc19a832b1a2e11ec22181710ace0da4020863b173219cc387813d10562a743f182670cc637fc25387ff0ff601e4124436986d20dbc6a488548feb02c455844218c762f7449187f5027a1082428cdfb0e86303a41dc87312920b6c551483782d205e40bb813101620d5c3a1849d92da261c1538a471aae3474147817a88db158428a872d06660cd431d803b007e1c945cb8e311a2611b424e87ec906b1ba444287451bcd20ce54e81d70f661c2c4b68d128017030c005470f8536159c31d8b9902e2070c150880f11ea223c4298003163e0c3403c84a71c06319403385d505eb0bd40d1802d1066103431184310d590bd62ea8067061a09a411a870f05ea09640898125153920ce0d1802d121d20c671880ab04ce1fa468e88c88f7304c40588ba08e0f1ee403c8892870704bc1c18707116520ae02086e90eb629fc6f183be8e43098454e438387061c84456482785b62b7a411c0790fc92086203881f830607ec11947f988f601e422187e504922c745ac47e589aa1e162318aab06e11d9e1848aae8c9700dc50a4383870604bc339847b0c961a9437b88af19462182368c0c51b6234aa1c1c3830e42228a1c1c0350da204bc1c187210ece22ba3c0c44309aa33b455583710746328403c8d0c8ecf210c01a80410c761a94455813d103621fc5e686a50ce60cac1988d4f0a0601e45ac82488e4304bc383c6730e0d0e0e02086730e0e200444f88a507051c1e35286f788f614cc6d283ae8da3192c0974383826218ec5e68acf01b2099c373898707061982325c54b075e19cc352853388f6110c65344c58c7607b436d83790fd2119c3638d248707355c68e85b3119104be1c1812e893b16cc228438383be0d3c35280388007159c0b8853d10aa1b6c146828f07061fa4001874b0e221c1c6258c5288db077c689888519a5114630e8b770a7a16bc24887668847159c1be85b30fc904be01a86a5025e086645488b31156362c405412f825e1a9401a82190c5e1bdc2118255127d108e317842304aa256a211c62f06d7362c12a8948843304bc3528035101624444a1893d127604f42c5803510160b8410c888d0312284c64b80370da2214210cc2e1052a202c2da8a0f0fba1fa43f189850d8e11b43d581a9037224fc28a856116d214cc1d980d8825f1a9401a881f0c1a183c09788a91002227c45288ad1166228c43088ab00820dfc2b384b5027a2b6463b87850f021dfc21186c712f61e7c53f8287098a14cc5fc80a91a5904be3058035025e250c49e88710ff224ea097c60f0c1a00d410c895510f6246c4a6829505aa01041bf8567152e216c325812f1a9e225c1848261171625d210cc0350c1e086443a886b10e60dfc25a89ac843308646c589468433208410c8d8b1225086610682d50c5e183c306860b00820dfc2b3849d08a21e143c0877f17161c844bd87e304be099c1df84c50a660dac20983ab160205842d78753066a279468d821888a3183c22a8451014612d461a852e9043182c41088871036244a410c60b06fe159c252888f11061ffc444844c903f00d4352880b1152250c49e8871127618ec3fcc81b0ff2223240ec2bf056e0a64371481b8b6a31823fcc035122221c40208c9710a21b440ca818311e51cb62da8d548def0b8431b8ca908391b4601a813113ca31e418380a31a9e233406d4035806a20e232dc51f1c0d187e2648b78826b099c09a44c7898e0eba2e0c51d0ad22a642a08b0b1c6515de3238a2a8a27188c32b86591816118a109c659001102b61308267189100d601a86f7015a2074096c58b083102b610986f71042077c40588310ce620ec352812d015a20ac09fc577083d02b63fc8827105a1a944198a191036077c4058831015a15ac09f84db099a35bc2df85ed143e31141cf87ca827f14742b581df101620c42218ab319da2aac2e08ca1037a31143168d430bf2302c5c18659030a208c6e0881e815b0ec43fc8827105a1a944198a19103618ec32e81c303be202c4188673106a2c642b38b99103e04fc25384db099a14f46b7828b0159)) (q (ReplayFast.packedGroup 6 0xd4198863b125e205448088b1146e0d4c1458a2508460dac4bc845117ce312c1aa8b770e5228ac2d787350a3202b41734351800602f46a7833112a6257c01a8e6b112a2464020829506a225041ad83570e861d144c386e90db6129c221836988ee34942324351800602f46a7833112a6257c01a8e6b112a2464020856709fa18ec4978815120223641bf885918fa0c6c1e187350fe20d445e68125025204e41b486110c1e0ba44d680dd094e04440518c8a86d318ec574867d09e21e4c3ca875305fa0eac2f284210d710d461bf8c7d008218ec2258d9d0b6616bc3b4837b179902f61a881c30006254c4af8919125e205448080350ce6107445880bd103e216421c895906d2250423b849d0f02225224eca0f02ee298c3f4825d093a1d2c6114369806a240440a892f12be070c40f885901720da447e8894887300d44808815125e070c40f88590a2a1584396889500f20da44a0810308ee1f921b4c37f0d061d0c0daca4d087102f6001895306a21074458895f125e2054480803506561c2c44a80bd12b206d43e3818b06d221643bdc30d10410da601a8901102a24bc0e1877a817b000c01a8901102a24bc4af895306a21074458870b112a0cac0e184fd123202f44a0847706d220ae42c846d80f22ea441143698e160ccc19a813101620da4058813108da2ac205ec953006a240440a892f0e16225431d837f137202e405e844b0d0631f425f88590b5e1b9c21c88c9024a3092410cd41104510e603c82791042208c1a2807d0872018c41487c690470c3414d8b1f1c062cb2410c079061a35040c587c6903f20dc3dc472d82ee1cb23bdc13101620354373896d00160ab2385c333066a283c0bb87e9093a1d2c399835d1a261eca20ec29b0386000c4af891905a61c2c4048941020611dc6a68bb1018e22543e3843b0b6a283c0d98bdf0c6a1f8c30f855f0aea10743d58ced0a2a1dea404c2d31b9600d404989590b6e0aa44c6409385a6070c0dc857500fa10ec049470b85a60a6c001895f12320cac55289590c8612944a0810308ee031c6a644a58c7600d42db83f713190d4601a800310f2254c4af891906a239ac44a84a5116228dc51287b91282040c42c847710451296001887912a6257c01a83511cd6225414d8919094a2504081847707320c1c1ab8743130e291c36d85ad094e33b43c28027103d0d4614d8003123200d443c804112a6159c497881512020d3c195833306a20b8c4588a37059e20cc0d4826703a62e5c385896d04910d46195829b0006246401a88790082254c2b3895f101225642528941020611dc1a88721112a0c1c281861f19da1e14555802710420e8a390c16d0e4112962b3892f102a00d41bf87af094a2912404c00312be0a6c31d8919125e205401a80e9112a0c1c58e8a4501e61ebc4a0810308ee187c3c281fb14c11d7642c84b3135d0d4601a804106a20e645078d23145912a618489ae88430df42d983bf18e619821ccc89506b704c412ac859011b12cc6ad400380060234352835b04aa19cc1a782db15be0e644a18d37101509562c2841904aa10821adc08d0d4a000c01a887b06b6353c198891b00822f3c4a6435b90f6253448d829b084215ac28e835b1286110c31686570cb2274c56a435b8a3a15ac09e88171266202c0ef88b305aa2e0467984a910b612dc1ad44218ce634dc405894308f61f52046c08d104e10822cac5951a35127e2e6854088431a940468003006a1d744048d4f0ce612641d7851d1b4a110c198849f03be0a2c2108353181e0d54439826110550d4e1b5828b03be18ec3a08bdb06a520ae447899d02c2061429e84a70f09127e1988861114622ac0208bce8933110c6598b870932127c6768aab19912026339829b08861f542b5851d1b4a18b432b86591816287c23385450b9a173c0148c4c8fab110c14d83af19662e1c24c865919da2aac64c47778cb227123aec47b01191b8e32c862c8c97196460545138e821d0c3f8896d130e19f412485e31a350dae09880b1174d0d4e145833103be18ec3a087430e6a1fc44b6898705d22ba44c98a47141a048424a80a706a50bce2898443149e23dc635408d869e1a9404681e183be00e2046c6a5000600d41a7808d0b0a0bcc454893b03c20644170813d06d6353c19883570e8a1ba448381b318f21b8c05183270c96036a1b5c1910b0a0b8414b82b706120aec17082731b86032a179c80b0c5e16141b58418811b1a9400180350ce602346a7833105e62444454893b10e204f41ab87450dd229fc051838385aa0db2179c80b0c5e18ec33982a9131622ac4a482d50afa14746d2836d19e606f4619408d87061d7448888a9127621c4020813d05aa0234179888c8ebb18ec154898b1156214c16a830913ca357c732438387062444454893b10e2010416a813d011a2234382c261159d0e0e195880b1b16203c4918913115621cc3d7805f0612214a17ac74b0e6630dc5cb82499a2637c40538b42825f04c40588d170e56036c0b78834800704bc0018249104e21ea124c3830006255448d8035025e05c402086a5129a04f464a8d171a9e11ec42d89551236159c0b881c3054209241958345152a01f412c8261112e01e4186806305ea1e1422287cf13ce030c178811485eb216c18684490e0a222c0ff87d48493255448d856702e20a8414d885b0386) (ReplayFast.packedGroup 6 0x1ac23b84d505fa1fbc3f2879515d20604278865b091a31aa1b4c003011a24644af809300760adc4588245128200d42c082ef10b21bf45b5810303be24bc40a890106b610844a5813d181e22e43a1874509d613b44c386e9148e1b6c69d8d710802129c3b2888511f6338460580a315b90bbe001895f056e22c401a808d00760dac73e8d4f0872252a122c03503be24bc40a8901078626e425684bf048a1d0c3f7835706aa2ba4094813904ba2d1215bc00312be023401d8093006a19cc1a7819105a60a5415b82bb05de2d5442c82a9128208ee06387c6807f3674392403b81260234001895f123224bc40a8901006a0cac1988d4f05360da44a081030842252c09e823b11620dbc42c803b112a01e44118ddb160500ee09e8335007600fc3f48a470db61004255808b159d00fe09e8cdc80770ccc19a803b007e2e5c35f83a10fd21ccc69e8d128743291c36d838189560bca11dc19105a608ec321436986560cc46a7892f102a240401a838110b20e744588369137212fc25680b9048a1b9c1a8803f18050d46199833506a22e5a1cec29b03220b4c56043818c760fdc01a416782ea059c3774369912a06343bd435193ba38444ca8d3a848b02e434183810fe5024e046800312be18ec4978815120200d443c80931a9e0cc41228443073a22541b4885906a222c40ef83530516303c7238c4b12960dec3d985cf08ee1f943898249029a06143948a990e6a1fc44ac8a3f0cfa178c0f8436980060cc448c803500822a4c3a18745130e1ba401a81310886000c4af8e7d0db6252c2538368873b0914001895f0126353c48c8879073a00d44978bfd06a622c442c80c50e86261c221833100821b6c253846508ee2f3c4a5439d800600d44af80931a9e24bc43c8bfd06a622c43a286e9041a2464020808d069e03cc0988327176e34944f14351852a384a122c00312be024c6a78331006a21e40468919125e2054480894111b221641a88895073a22c40ef8244873b173c0cb831b13c62d5406085210a8e0e842048ab886a318ec198898b17fa1d043a187350fe2261c52386db1a76100425687690f220e74094837b09e207a451e82e6848b093c5a04093806a000c43c808d12be18ec497881512020a6c049824506a222c40ef84211296303c3a087430fe225b44c3867d04921654523444b80f20c345b043518006023414d844b06a22162225c0350262000c48c839d80822f32179c5b90b621daa122c093006a000c43c808d12be24644978815120225041548859048a22c40ef89b90172093c25684bf12562d0c15688950eca058403c85cf04d2164c3108659165a151c1ce87c6848b00d415482e5008218ec497881512020a844968261169a262c3a087430e8a1fc44c3870d148e1b6c69d85ad080212b43b487910a4604a41bd84f11b3a1a044ac824519222a62049c29b0006246401a8879008202344af892f102a2404049844b11620bd43f486db094e0bcc4a5813d0e1e2b3c1248dfc889702341958003123200d40208213112a0984225894b089f04f4567444b8006023421cc29b0843110c179861f06b7195c47b42f388ee110c67684c705e5084e3d18307018e2c743e3878d04262cba1a8c309176e26ba049c0031282246401a832b10f20104046892f102a240404988b1025e216444d816102d62254186882300ce2ae2049c003123200d44a0895f05ca21e4020808d0c7624bc40a890105421ebc42c892d04c2024c09c835101460d6c5cf87e91a76291c2dc88c886b712b421e8b2286a30c2457940938a4621e2046c08d0386000c049894b12be254c4978815120200d41a88d4f06620f0c4a0835b1cfa22c442c841d85a603141fd43c38c76262c01a4351811a070c01a80030126252c09e895f12a618ec48c892f102a24041a88e7d10b20f0c4a0841d1162077c24e835711721d0c27689871bf636f46ab8579148d107614d82d30ecd0f0e01a89d1101222c21a8c08d006a000c48c8093129604f44a9895f125e2054480834f06560d4445881df00721c2c44a836f10b201e4186882300ce136c6ed81170f8e052c048818b1b590d4614d82d3154a190c4ac818f094a250411dc0c7057502360018919006a21e40208093129604f404680bd9a9e0cc45e6408d8006257c4a98093129621e448c80bd006a39f442c829b0c76206c44a892f102a24042268c0f12821d0c4b689871b7a092404688b0817b00d443c892f102a2404020813d17960ccc19a8041027a33c45bf8dfe8127000c01a8901102a24bc4af8953017a353c1a881c306b622c427e8093128219cc1a7823a86b70cc431d81df06a60a2c24e834d9c8e2f9c1aa8139069908ee169823a869b1c9411f8239167a19f211dc295126a110c23b83fb1a56031c19386430f8e06cc1a68d3504d9024e001891906fe070c4af83310c7624bc40a8901006a024c45881df06a612745e9868317ce0d5409c87ef089d024e00181c305a60d6c169800312be246401a837f18d2216463e81c3066224bc40a83c317ce0d5c1aa813904b208ec4ac81b90aea024c4b48da71a6908ee31d85150ac216dc3928d9d0f6e08ea1e1c63b125e240401a87410e861d143f889870dd22ba450789251aae225435c818906361e5415f84f101462f8a1adc62f0dd625621a8c0bd1a9e13f4001895f123221e41a889530ace))))) (q (q (q (q (ReplayFast.packedGroup 6 0x110c6598b8709422cc2085c035069e0adc40581df043102fe18880c881271a7400180930b1e0c3c24384188127000c0498583069e02fc243839316f6181422184670562042c19485cf025f334406440bf8006024c2c186a5006a0d3c24080bf056e2f1400140bf9016077c5c0821881271a9400183b1006a19cc18784870126077c05f8933120a205c4a6895510f604f40b88589192a353c6f98443083e256c28a8563025e225c186885b0f7202ac718833506661ec43dd82670dae2e4429b86df0e9a0ff42f185bc825f158c28a81df16263824097872101460e9c2338379038d04be0b88e090e421d0c01b87a916ea0f2a05fc67300061a9418780bf027e2a9a05fc6a5006a0c3c0498449025e0c8c43687fd10ce21d42038c0f103e12741a9883f017e217a203c8670ffa21b401a813d06620cd4199870b1a9e217c186883f07f7359c05883a10fd205e40b4874b0e661bfc5b78b8f010627d2191c035027a110c31d81df0006121c191881111f2249c72b895107f6144c60743fb924e23e4408803506620bd46a787e9061a1b6c44884a71c2a2c4a191c035027a18ec40d8171192a353c1d08323080e0fec60787430e8a37ec3748030880f2224186884c87f70ccc19a863b103605c41d0832307860c343ff8dfb05ea1d0c3f48c371bfd0f0e0b888570ff614542b182f500f728043f4807a8743359c0588b26825f18ec01a887311ea248c4a38949025e05c428a89fd0ac603a43dc85b3111e214c228830d145e353a1b5c9ef1c110c8e424830d110504be0b8892311ea203c01a83310e160bd46a7888f0fd20c345238d57025e214a049c003061e121c2c48093170222ca049c30f064622b443086a5115600d431d889f1002229400185890ce637cc20f88af0c5e024c60788b90e821d0c3a284ef0fe2261c3748d9d17c237fa049c5630a2a18bc01a863b103604f400183b106620cd41998d4f0126359c25e87dd0fd21f8c3f389850e961eac3d08b8f186e379c36f86bf0ea619e43b983a90a12154421481c50b6635f2191c0030b120c3c2438b80861f1a941a781e1006a1a9410c822f800616245c08481000505965238d57025f16cc41840f7994a02f61c4853702ca07c4609409380d2210c186887e80d30c241838840800700d407b8901102a24bc48c80bd1162077c0018d4f0662191c145836b129604f460787410e861d143a487350fe225b437487a105d228fc59d867d0cfe35c4187859d048613b45b8850d00d2053c4bc40698d661ad425d87648007000c1d08449012603dc05e88b1123224bc40a89010cba00d43278323112a20bc4908069008204ba034c0f7006a000c05e809307420c8c44a864f105e11fc2e488b10cba112449081ff09ba1364497881510f209e4117823102c2062c03487b91c6201fc19a83330e490c8e07b8035000602f404983a10646252c09e864f089222c432e820d0786386c23f89210a3e02c44fc8cff19750f0e07b80bd1162083401a800301260e84191894b027a112432e895302ee057419582ef0f7213ac42c89210add0576221829b1396193c17c815d0b4e094423f8529040e19c43008cad08e21572191c64f0886134c23b89d50ce2118c55584070bae171427a84cf0191024e01a80f7017a22c40ef8919102a2404001834f0126353c198864705160dac4a5813d181e1d043a287350fe21ba41748a3f167619f433f8d710b3a090c276830f064622545a78321029e1ee442c4323841a07ac19180f30d650c3e05380d4812703dc04983c300060e84221829b139614842c085cb1b9e1f1a049c0f7017a22c401a8003062221640588131061e22544a9817701250f0e07b80bd116200d4001831110b202c4098830f13f10e8607b8003017a0dbe45881df069e1a8401c436991e2353a05ec0f706de021c07b836f06d6252c01a813d1232000c43c83c3017a0fec6a7833106d22a4c3a283a10dd2225461f8a7886d3112432e885912420da21fdc4430c9e0a5c70d835b08fd02f607b8953006a000c07b836b06de0f0c4a5813d10f2246402085670e42225405e864f052e20bc265847f09ba26fa1e1c0f706de0dac0018919006a2504007860d0c1e18bc4ac83c312a6172c5db8a9887870a5443c8041129604f42b3837f12ea1b1c3888a790146278c0b084b303ae098444a436f806a03dc48c836b129604f400188cb063a0c7c44a885918021d1437483a106de21e21d0c13d00821c1206fc64701be13bc51e82e886df0b4c43b83fa86d71a840014369818a39ba177c1771ca900ae01582be856f22a40ef8039115109160b8897881ef1a740014093973a0ab2046c63b13160d5c1aa81290272097417e86bf0f2a0bcc2788a2680d717342a4403b852e12a2001c00312be02344978815006a024c01d82b7116201ac44a818d01ee250408182ef10b209146a783530516303c4a584770fca275c0d9829d0a42028c0af82a703ce27b43944245800600d440a892f12be0234049803b056e22c4035889501ee25041778859053601e42108ddb1296303c3e38743073e261c03d8adc81ef06340ef81c30c76160458b83790d061d0c3f7835706aa19f4094813901ed01ae001895f056e22c4046803b01262464122894102060bbc42c806b06d2353a035c0350b02077c497881506a60a2c5f38c0f06ae0d544a5813904ba) (ReplayFast.packedGroup 6 0x291c0c6c5ad02eb041c5db89670f8d04be03d8055006a0aa442c8003025e22c40ba8879011a22540c685cf14ee09a2046c035017201ec4978815120202343a1896d130e389c7088d3b095a12fc3b2408d806a01ec4808815125e18ec0ef835706aa0234094813904ba1cfc35d4175806a02e40ef807b05522164001857f125e2054480892b049e22540d385cf02c22c5c134838f091d04be03d8055006a0aa442c80030afe29141ce830910f22d343a18987148e16b408381aa80ab01ec31d8003006a19cc19583311a9e06d4458821910f2015442c8175112a063413c85cf025e0c345384175806a02e403d892f102a240410f813904ca0d7450d874302ea389c25f87f2843f00d419983350c7601ec497881512022e5c35f873f1c220bcc3c74055806a02e41998335066218ec03d892f102a240409889b709821fa43a587330dfe0d7407e80550c89086601a807b0ce6000c31d832b0662353c0da88b10afe24bc40a89011cb6216410c8895025e01e413a83e0843301ec480892f102a00d439b84bf095a02e4589813906a106d614d8433036a072643c82d30df106d62bf80bb10b204c44db87e90e960d7412c8261112a0c1c2cd40bb8612380c05d81ab96aa2bca05dc57f0a42061c274865b165900fe03d894112be00d401f80ad9296362c007403f80f6254c4a0895f015a22c403d8901125e205401a81df118a21e405c88fd000610cc31d842b12b202ec1548859036a0d5c1aa81ab025204e46a7803f0fd6264a0dac0350172077c03d892f102a24043a189b5175906ae03d8895036a21e205dc07b120224bc40a803503be231443c80b911fa225413c80030b1a18ec339832b06620cd41998d4f01762164097830d163e019c2ea82310c1207e42fb40bb817204c44db84c10fd21d2c39986ff06ba0ac405d413f8e4a1cd411c8a3e825f01ec19583311046353a056c07b12be0724001847d00f625042198953006a07fc4ac862f0a2a0aa442c80ad10f21634169812f1a9e04fc44a818904f20c6c0ee82bf03662d5209fc63b00f624bc40a8901006a283c531825d0fd21d2c1ab808d06f612b421e813e825f21e416983090d0d02b601a862f0552145427e807b0c7624bc40a890100060ec47358563148a353c05687410e8626143d489870526398449286db1aae12b43b287530d6a0ea455b40ad8ac6145401a8c3718960d545f380ad0fba355c09740ad80060ec403d8815125e1afc3aa83a90f3218bc31d8735130a1fc436f855115d2178c0d584f1015a125417541c9800611f403d89410866254c19583311a9e07fc4ac81c910f20b4c321818f0d99072628a862f00f618ec497881500060ec401a856301d2291409889b701661f743f489850e961b1c1ae8de70ea60ea406881c90aa107fe1d6857316160f141e687c707220e9209fcb230f9a0a44694412f8c7601ec4978815120200d4492897e80f7000c10f807a82170ccc19a813d07f502ae2908ae680f71a7403d4093871a2b8203dc07b0ce6000c352822f1166077c4058943154e00d409f895b129a04f4221887b0902024c0798e35038e25542b1851502e2280464a888b1a9e195c14d830e812701ec33980030d4a08bc45981df1016250c5538035027e256c4a6813d088621ec40b890512661204049885b01622c4c44b80ab12aa160c1c9860509f62c5c10c81610f7102ae0588b130ac614540b889a90156280471887b90e621ec4253825f04ce0cd43628b910a6e1b5c07e83fd0d9e267a03dc0030ce61a94117810b154e04fc01a822f00061a94339810b08861204049807b18e238d40e3812f10da1ff4433887310c221d40ff8c0f093a0d4c42f8d4f00f21e1a0ffc8670ffa21b401a832b06621c2c6a7885f05362c747018ba4838f110c2408e3518e2181424c84cd06e6148400485bf1cfd04be0018c710902110c224863b012600d409781c7181e1d043a187350fe225b43d489871d061b6c2538ab319da1e14051837903fe204447c88ad12a209240ef8d1b0bc619f20ffc6db095612e4741863b00060ec401a881b1aae26a4400889f115e21fc3b283dd0ac614546ce80790ea21c5c29b8d4f02e602f20e3c0f3089218ec47a8923115625244a381df02e227f407485630a2a16cc4478a0108a2129c26685770f9a07b46328d4f05120de432b81ff13560bfa097c4430006120471a8c710c76024c01a867306560cc46a7829b038e380c09782b71996195c187c62d0a4e2faa15bc29b1c06110c40d87070ac6145415b81711402129c0f6837306f200244d58e0e856f1fe443f412f8656203c47a89231156251c632870b163a223a03dc035045e1a945c4812f00f621b43fe886710e6218443a883f103e359c25e80b10742389c3f4816902f21d0c39986ff0dde2e3c158c08301f904be01a86a5171208bc00186730216110c24080930b06181427d84a704320d5c3a189870cce16b4097421986560cc46a7829b161e139c2e6812e80f700d43528b89045e000c08584430c761204158807b1086214c424884d0ff61f6c1e189b080f7042c22180030902024c01a867300f639f419583311a9e071c1d382188563251c72b88ac843301ec6b384bd0fba1fa44c2874b171e071440988ae838b18bc2b185150aa207140e484c480f7203c47a89231156252405581710ac6145403d41c78536)) (q (ReplayFast.packedGroup 6 0x2c2e580ad001e077c0ba88b0807f01ec005836f00f625040058003069e0a54055803f00f625040018035026202cc056894b001e12dc307808d1592114a056c6a10015023631781ff12b100fe03d800b000600fc458847d1d4500fe03d89410016000c1a78295007e0234055c859063e1a84007862f12b215cc1d68d45161607cc5aa82bd0e8e1f1a046c0350262015605986c106ad00fe005807b1282000c01a867306560cc46a786a11b26252c00784a10c1e18bc33b89591a8a00fc42c81f30add00fe0598cde801701ec4af8055006a002c4a5813d007e24bc001808d116202ac1ab8e7d06a621640568d4e815701ec01f800300aa0cc46a780ab10b202b614d844902061814638835b0e4d02ae1988d4f05360cac03d808d116200d4005803f000601541c9895f129604f4224892f102a240450c84bd074202c46b3887902c2389c3f481030b0e1d0c39986ff0c0a152450380ab01f20d6c20586210a42225406e8211044e0c02046c03f000601541c9807b12be002c4a58449006a03d40468c0f0e86261c081860508ce129c0638667176e1f1c2d68c1c811b00d403d8003007e0a5402a80f5011a21e44af800b12960cac1988d4f042622541308b8f0e86261c2bf80bb10b212f40c6866680ab00d403d800b129604f401f895f0c7624bc40a890112a6015445880ad112a03d408583571cfa1d0c1a988591bf6353c03c8a3708da0d143e382cd00fa21e41628b3e821703d403d803512022054497895f00aa22c40568895007e002c4a5832b0662042c4158d4e80ab01ec02a8895052a257c005894b007e04a473e8254825301ec02a8895052a03d401f895f006a002c4a5813d089224bc40a800307620cac1988d4f08da0c1c42c8087163a12f46b388790fba1fa408189850e96379c5c7875304b20ea409481c5025e03de201895880ab01ec4af80350016252c09e803f0c76000c507881b0fd221e43a582d301ee0d6412c858d0876015207bc07b006a257c005894b0c76206c43c82d300060cac1988d4f0c86372c0c786c881eb00fc05ec479000502ae01a807b125e2054480813101620d74156826502cd002e03d800b000600fc2bf86050586187a046c3930b0e06442a28c9f0c4202aa005c07b006a240440a892f12a6257c04688b1015a22540ef8003007e120c31d800b01ea207c42c80bd1a9e0d4c145834c81eb002c03d803512022054497895312be023445880ad112a077c001803f090628dc3dc88590866135405e8d4f048a325439481250fe2316c28840bd89aa11b403c83451bb6050c225400b80f600d44808815125e254c4af808d116202b444a8003007e120c1958331066a0ccc6a7846d10b204c405880bd01ea0d74718800b0e8503d603d8879006a240440a892f015a225442c82790006163421980b10262077c31d834f0e4a01fc04180f50fd21fdc36d8a47094e16b430485e10cf613ac0a3851081eb1ccc37f82ad054e03f407a8179051e12c44428e92817b01ec4588953125e20544808035146e0bd43f48164815b1c2c24e408d80f6254c0468895007e000c05e887905a6062405640bd852a01ec0468895007e02f43ae807b12be00fc0468895027204fc6a780030906112431d892f102a24041d8803502622ecc3a087430e8a1cd43f887a9130e1ba40da86db1a3a355c25384c30eca0f743a88717035614542b18d9d01ed06ae480892f0eca178440a89590ec6311c121878505d60b9c1ba80e105222c8205ec07b12be00fc0468895027204fc6a780030906112431d892f102a24041d88035063621640988bb30e821d0c3a287350fe21ea44c386e90db634746ab84c30eca0f743a88717036a02f411f8c550a2a158c07b40bd800601ec4af863b007e1124241808d112a04e409f8d4f006a0c6c42c8bb30e821fc40da85e10e86261c52385ad0db6129c21981ab0c12088411588eb017a256426f8c470f0a188c22285ab165902f603d895f006a2ecc3a189870db6130c480892f1aae34741ee87170eca1d443a2870d0f521d043f88735007e112431d881500060ec428a85631b3a306c05e41b58cfa1a0431784eb12b2040c58641ab80f6257c01a8bb30e86261c36d84c3120224bc6ab8d1d07ba1c5c3b287510e8a1c343d487410fe21cd401f84490c76205400183b10abe15cc60d89590a2a367405e413f807e01ec046889502720a544af8003090600d41838a450732021c07983570e86261c36d8a470866129c2d6812f13d600140c181fb04fa08cc02687030c0e0f3a09cc2950006120c03d832b0662353c1838b1d0c3e04bc59786230cb2118c1c68b2c825f1e143118ae7146104a61838b2f13d619642ea8b2c811b01ec4af8a0f0fd21d2c001803f090600d40468e6b06ae21e409882d30da22162046c07b12be283c3f4874b007e000c241863b006a0cc46a7812910f20b4c3688859026202341ae412984c21c741ae8051024a04c442c80c509aa0c2408b40ad8b1a09e402a408d84b216346da8055852a0aec0ee80c70c9900fe03d895f006a2504056807b12be00fc4a0805500f624bc40a8901006a04bc6a781ab1162077c05c808d17a60d4c4c9828b025204e41aa8729049e04fa0d5c07b00aa00d41548859000615fc14a81ab112a32040cb831b16aa0af20d5c07b0006072402a807b000615fc5a68743130e) (ReplayFast.packedGroup 6 0x21640a6842906360394226812880df0c6c70b40618d2a0162006c0690656003431282d31b521944329807d069e1a4c16981c3165a190c21d82730862018402282bb013203040a4400d8d2a24bc19580690c4a0b4c6d48a73038600146a7832d0ca2194c32e834f0d2a01f43218815165a01fc21d8935001a0fcc15d80a301820394193813118b213041068d970fd101a60028d4f065a0cbc034800312c2353c320806d80da253c09e84b50cc622f43f187e70efe1e844a784b505aa24dc40c865d154e247421386bf0f3213cc5c28c7d01460dfc1c1895680db000c0da4069800a353c197832d06561a4c6a78003102a24bc0348859026202cc62c84c10fd21f9c37f87a101fa03e407186911296059428684f3010a240a034c92f102a24046a7864100b2252c09e84b5117a198c27587e90fc61a243a586c70efe38642fe85f90bfe17d42f7805f10f233c41438c4f0d76225435a831b029a2d7c4c8405f85a6190c03e818f1b8d0166001869080a709cc04440058656001420a892f00a6248c09e8059109a02cc0b24059925e014c4918003126e19541ec83d707a201cc038806d052e0c2417c8059184e2cbc0218bea80b304f45f4879d130e12d420a81650cce028c2da82bd124e05540cd8bea80a7000c34a89368087030473b4005800a04f409881250656000c0298059052e01a417c813f00be010c34a825680b3195432b8659129e226442e822300f2135c50b80c10f11014e002813d0262000c1958053052e195442e896105aa0b3c18489e5057200a40a9878880a7083414b832b02720be40218e2d05aa0b3c02985a5040d014e3498052800b02fc0024053964a252a002c00506ba1d0c4c380bd0e921e840018059052e0cac00181c50272014a02cc4b51a5e042c0918d3880a70be4021805f0d2a38b2021c3b712c100160298261047a099412c82e50006016400280a1017a34ec64486630cce022c30985b9042a01bc0918d3102ca1e6c3d2879d015202dc4c286c712ee2bfc06c8c2b05e61da436587090f8a010c2f583b90766153410781af028d02863f487e70d8e1e8401882531a5d00160e48297065611240e281c100be0bec17c81ab014629740c6800504020814065807d01d6041407f8009085e026401b80d10dce25dc4c386630cce18542d6868f08ad01660e4832b096a12b425f81c5025e07040ae81ab03a20a5c17d80a305f2079c06e80d50dca1b9c38c897702ce016202fc05f1295016669d80a30cc2185c30a80a108aa016400b801d043501663b586d312e601640a6821b19de03920e8c1c10356028c68741ab852e07240e282f913f60a5c0e481ab0a5e10ea045c0bd011616e433341c9861221743498858838b19540e0c94f036b1a944b041ab857a0636619869501c9022e1328d3b14ca0634045869310290636349890082cf059c34c887282cf16d434c8853073a251a0aec8f50d32242209cc30910ba1a644294053817e014a07ac11f01060cea05fc3f70c2a3352029c069052e0cac05f8237047a0d743a187450dd203d4029813f0146095c5058a7905aa2794167805f0052054c24481c0817f000c0ae81390246059409f825700d202fc4f281830d4a30ca0b2ca0b0f3a34ba09cc00301ea014c0ae806905ca1dd409c833b0ffe1fec03c820281eb01a407a8257196223bc3bc8d9110810576051813e828f02f438d815112e504fe52280690a5d04e619d852f102904be717881482532a6c3cb89528217261c05e89770cc6199c57f8c2b0c7a0ff435c40f580d207444cd40ed897e0e1457f40bf91321a6444740bd8c7e111a05dce950e4902ae5ee863b12650226025809880d70224392403f84fa1ab201ace810d69003e1c7806a8007003c005807b000600fc01a88950bb202ac23f851f015b15fc519403580f600d4001800b001e00fc582894b027a112432e820d015a22c405584cb08fe24842e280b1149227e2056c07b0016003c01f8449052a02ac26c847f1272040c47b40ab8006003c302803f8016003c224865d00f6000c01f8859124202ac44a8321105e19a449c838d00ce32ba055c07b015a252c01a813d001619740078449007e248442c8953015602ec4588177192a353c327829b0ce2174422288fb1c0613ac19582ee817701ec01f88590016003c0018479145102ae03d894b006a04f4005831f062222c46a781771929023630d8538807f01ec4a9800f0016197401a8131015a00fc45880b1174e353c04680ab112a21bc23f8b1d06561ee41378161140902ae046807b12a602b401f88b1006a04c40588ba71a9e003c005820d02ee1ee4195815c811b01ec4a980ad007e22c401a813101622e9c6a7800f0016023433784490206119455580be807f01ec005800f0892000c14a80ab112a0c74046803f09b211fc49c81030c5a149c57384ae807f00fc41740ab852a01ec01a813101e6002c007844900060234055808710f209840b6835d0e861ea405e84d908fe24e408180ba817b021c43c80bd007e19c205ec5ad0ba217e4222878508c6311c1bc89590ac614ea055c29500f6002c007844900060ec433988cb06160d5c6a787410c8e1fc408185df0c5e19fc27580ed07e202ac23f866b017718b429387c715ce2ed2055cced0f0a0e3449c89de811b02f4007403f8c461d8449c400f800601ec4a0803f0afe))) (q (q (ReplayFast.packedGroup 6 0x119401d84791a9e009c320811710360c6c44a404381020b544a9883912be0f9c47182d310f2015414a80c5088601ac232803b129611e46a78641103622544e6831b00860e8c0a5806107ca01dc105408180aa0a54324831f0ce2036404085a11391020632482950102296a06cc0550c920c7c33880c5088621a2040c295063e26bc06283e3088a020452a40bf8a42110c234841b16e618b2037c055018a110c65c84688077015406284690076176c01685a880ab110c037831b0612136c26684dd018a01546a7829501e2194405f862d0a4e0ddc07480f510f222544af895901b2254a07acc79005a3312078c6931659015626d84cd052a031420d8b2d08f60152074c29505a63792040c0951c6501be14a84db135e110c04a80c50a5e13340408a5b11ee01bc3e3408189b613343288b2c80df136c26680070ca20a544d78025018a13541f384430c5a169c425806f052a26bc01680c50886119c23c8080812b358c5b34081818a020414a89af0a5e136c2668007004a194405f862d0b2216842d185a71096101404a80970c11036632080e88197238c21d88391296254c6a7889512be190440d40bf8ca233a205dc0c5052a0b4c04082bb0212063c0bf87d6816f1114078408b82a6055c1674087852a0b44167408382360362035c44308ee34aa02fc4cd1bd101562338cc308c900562e38ea0801b1a4c3468879120224bc40a805f041a257c04388b1002a1a644a5813d016e353c006805510b100563398015027a38b200ac95f00be21e404388b1000a2504480892f102a19cc00a86230c72195432986511a9e2cb4196832f0d22252c03580a3016202d4053885909b611a4605839b12a602ec6de8c170f8d01ae00a865500d6353a00ac95f00be21e404388b1120224bc40a86730d32252c04580b1097a389c050874306ba08f400a87e90e360a9c39886c513ea03d44854015847a02c439986ff055a0a9c4fa890b051a0054041811f16dd022e02f88790d3221640068d4f065e0cb44af86411296021c458800512822404497881500d602d405380bb141a12e4255808b12a636f451186b5088205a451740bb925e205410687e90e961b1c05d835c80d70cbc196805f10f2021c458892f102a08340354055816212f402a40b7851619041ab87410e861cd44b6898705ce0ba44c98979141a19840a785990136124c05a817a80d70a2c510806b0e5500361a3865505360c3441185d50019021e0028941010e0a54169818906360aec42c80a3018e04c43e381b314e60cac136803717da034202fc69300bd0226605849e80bf022443c868d12be21640988895000a250449788150ce60d3c71684bd00be22c40588e2700aa1d0c1ae826504ba028419d811f12161bec36289710fce3892050ca0d132a264a02fc087052a0b4c1938da900fa19541a38283059e29cc02f81d915ce0aea04cce2716550226349868d112a21e4339895f011222c40508953016e05dc2da8005128224044978815094e135426d84cd109e252c59687430f3a04f404c8593171e0d5c112866704ca097419d811f0246185c30d861d0fba1fa43f184970a121ccc3d58d1318ba14e205bc879112a257c04488b10142254c0bb85b5120224bc40a86731c5604f404c80b70e6225c43f68a6d0f421d143f18b8f06ae198469d866704ca097419d81230c7e12e43b4876f01b2142c1dd8428816f04f40bb85b5000a2504480892f102a268c6a982ad016e186c14687e90fc61f9c05180b504ca09743a586c70f561e845b783570a7214d4091837908d611e406c850b0776246205ecd4f0c82290c4bc40b782ee16d46a98d130fd21d2c38f835d06aa085c12087b2814321e44af8089116200144a080a1016e188431186390caa194c3288d4f181611a40518ddb132606044b885470fc626ea050c005128221e44af80891162129c26d84cd165a02846a785810cb628340b08e410fd102de43c800501162502050c879000a25042c086fd014102a63b2863f1a3502862218c1f0bb5026614586410cc2297c3ee87e904ca097439a874b0e66315c4c989790dae02d40538e8c8117160437e8bc88113001420e894080e705dc077405982f2352a006c07905f20f840fc827707d10016001800d12c21a944a7805910fa001445a89d115c90016001800d0d4a253c09e800505aa0d5c5538745123a01a63748cd680b3000c00689610d4a253c09e80050d3a0d5c4b1874313a2262c50588b50c82028c05988cf03920202029c43700a501560348356801b0034098800500a90036346800500b2003445989cf166a2532006c0590d320032038c347059d0166349805912be001442c83091a9e19044c58e2a80db263c330405992be016414a8005129604f44c583570c821d0c3a48d4f00da1e8442580a31a620af427584b302aa094457b406d92be282c4a5400580da000c00289630d3a01b4001896080df052c202406d8d261a344af800580da001400188b513a20702036c699000a0036349800c80d3389c3a1400d916227444a54005800600140348639001a233c196832f12c2000c03640618baa09bc037400d8d26018400680051a9e0cbc19680690ca2194c31c8625120220544978b2d129621e41f9813d096a198c3f487e30fce1d2c363877f0f422e3c61b8c4f050e38642868d510daa225405f86b50eda) (ReplayFast.packedGroup 6 0x23e0ef808e82ab01043fa414f8e4a092435d4147896e2ad209fc13f12b1050e6e4807c812b05b404a40df8672037a09fcd8100061a4c4ae405d80ca017209cc917183904be33183810cc104a602c8d12824b0e4c65e411b814e26f2077c01511c503660ef828b0c8e26ca060c1931b9102de2ba89c31545024e72885b5141102061ca809280d70024003837106ea118a02acb7712fa186c561403f8982197c3f380b30f06116201ec16102ee27c40f2403b8aca075201cc24b034d005601d8693104a36146bd8d87002a211c08d84bd0266236c01e889d007202c41d088651c4e05840b886e711be29e42be8b170726235201ec6a50d2620946c38d7b002a211c08d88db05aa030200ac6a51b0a00ec614889d03c211ec6c386a51b0a00ec00a8c29113a078401f88b7025a110c44e828b10ca015429e84a7007a036406187850102017c46f405582c205c446f857d162e017c672403d851601aa00ac03b185222743528d8503c200fc6bd8d87104a005423d8c29113a22dc145880511ae234402a80a301b2028415387bf09721ca44b887350fe21f8c02f88df1aae00f4096886480bf14844ce40559852227445b828b00aa019c3df805f16ae1114266846480bf017c035c6750a79017e29381611672267413c8b3280ab22dc14587bf00d6129c26684db0a7a2d5c0b081fd0b8608ca00ac03b185222743528d8503c200fc45b828b1b0e030c03280550546017c16d863310ca01ac25384cd0a7a2d5c0b08171002a237a035c465016e045202fc6931be6397c31b83af0afa14ca02ac03b185222743528d8508f6078201fc079061a01ac3df806500be00fc26d8ab2807f2d5c3e986570b8600fc118403b80aa1a9434982d5007603066f981290ded00ee02a8825007622046bd8d8711b604bc08d8309108d015644e86a50d2636140f08d7b104a22046c38055090e37cc2c48e9f10ca05ac1d08847083e23840e388df141e1eb472840558d4a1a4c412803b1b0a22046c388d503c211ec02a88df0a66283c0bb83af0fd21f8c65187330f562194152861b00850156221847b05361f5402a851d024a18b201dc03b116e22046c28d870c7635ec352880511ae23440778865025e030444e81df02d6299c145853d0e521cc44b884b909561cd43f88a6d0fc62cec0788d3b17c22772097cd851b0e18ec6bd86a511b6078425a889d05aa27942978aa702c200a446a80ff0f7e357c46f40ef904e078444e8e3f13c903064f2806f0a5d00ee34e8327064a22046c28d8705aa00ec46d8df30252031446a88df18f216d450781610fc61eac07783f511c100ee34e832505aa0c9c4408d851b0e18ec6bd8449096a00ec3f18aa70efe235406088df1502331c07f40c185aa1a4c34e857d06da0ad406087bf0a422b3201dc69d1b0e00ec3318129096a236a094c2d50afa271a092c6570c95048e31e85af0cbd046e05984c1021e046a090c7510ee1046e09986e71559043e4bb89871691042e19c82e9024219fa084c317154103fe2da84e281eb0a2c4d1408d8b6a283c3f487e30e661eac04682a480d701e403540e9840a0be206ec003128a001441e4081913a0324190808081b301bc44e80d911be00a40b080dd033e068c07486310192020647288650146201446b88d100f2209445b8aed0e5225c439a87f10fc6020436d8d570fa2100401e40818102237201ec1df0c760a2c0788b3b09561dac35f803d02761caa078c33705ce090c33e40e99b0a238a06ec8e301b2237c6c2806f113a00a405181610f7e05f44408d870b6a2c9c52340d980520364471869d11ca01bc44e80a302c20ab44b887e301ba2354432882501d21a9446e40e9814601bc44e8161055a1cc453681df0052201446b88d114f22d8c09587bf030a22046c189710fc61ca43f8863b148e1b6c69d84010956140412340dd91c61a7447280dd01d2387c34984a70db6239a074c3930c4e11146ea84e90b7e2d5a06ec57d11c503660c087be819700a4064406f8052058415a82af1c7e0acc3df8187030605540ac806f110102fe23d8cec812b04cc05f406f91be1efc0a68865018a211c41280a3100a235c468808111ba04cc04a806f116e18c447280bf897a02fa037c82511ba219403784a311c901be42381330b6a12f4037865905fe037407c86fb0d8a1eac3f383f91ace2384473844508e501be42384bd0b6a04cc6b2806f0c722d5c33287e90d8e29bc53c88d4812b1efc0a688650146129c22e845b012a22dc4038d650c72193c47285b50cca1f8c3d583f911c2397c4714095894e209442388dd0266219440288d711a2025405f8a3911c902fe2da86410cca1fa437f871f04c6260405dc1e904b6085a04accbf13b5020635288e280df195c6b2406b81861efa02ac57d0a3a287c2df85cd0eee2d5a021c567191900e60ef88e70b161a9401c847b083100ee46f88e5110222dc2da896e804f031402a8add052a00ec06282bb18c6031402a8ab3018a0a5401d82bb004e38cc1c682950076031415d84430129009e062829500760aec01682b906360c7c184805507ce009c1d183e3021e02ec0d0808b0696050c065403b80aa0a54062803b017e01ba01dc055018a2b74021806b05aa00ec4a5406182da16d440d8c4f0c261d0c3d485388077020416a89531072257c1f388e305a621e402a80c50886)) (q (ReplayFast.packedGroup 6 0xb5c17a81f30502353c48c81e303ba369c05b828b006e013c195834300fe25840b08443049e33fc3e3895302b2080c0e481ff074e17840f482ab014636aa0f4c6470e521cc439a87f10ebe28fc34281e903de2d945b8837d07790ba6001800d12c1046645881df034e06bc41c881512820a0c00288e305ae0bd40f982811a9e078c0ee8da7016e0a2c01b8161009e0cac1a182ab00fe258439487310c8e1cd43f88a6d05d20b9c069811903d207bc15787c90bd219f2012c02510510c0631d8d8880d70fb41f583e104ea01aa087c4c1021d026e136844301350bfe136846a85fb063c2a142fb818e0f82179c5b505e50bd616b81af1bad088e26d84cd044505ce0b98b5c85e705dc02a409d92d6027441e8005128a089c063802703660b4c4b088c70b1618d204ec09d11cd09661a08b0900f902763538960803b007400d82ac8077260c01d409b84b211d200cc01902c602742cc815d05ce047c04d86b28433196c66740f9888a08644b240a581c2029407c4265852a18b2105c4eb0886082a03dc2650d4e0994543807b002902a600188e28017002c054405980160162097c00b025d053e005814e82d3002c0b441b1801606c204ac00b01290bbe00586ae813b002c04e42eb8016145a172c00b1b790b760058d1a85b7002c5b742c780161b7a161c00b08990b0600589dc8573002c62142b780160f72159c00b0d710ac6005876a855f002c35f42a980160bf2153c00b0dad01d60058074854b002c3b2429380161aea147c00b06750a0e2ee894084fb061c1f04265950e083e001866c83fb2d5c0f6c009000e04fa064c0f3019104b613283c68157001441c400b925e002c48f81ed126604b413e84b5185a1e6c3f880ab052504b613e860b03da24cc005891f096a1f7c616400b925e11ec416800b025a21b2005c92f08f60a3c141890d03fa22940f68041041e157c31b82df0015083e141890d125e07b449984130822083c1e0428f925e0a3c31782938d2624da147c92f02fe24bc0fe88a5050f11ec5c04283925e07f445282d51be509f60f6892f048e002e34988d7001624da105c1c5041507b60f689370d2624ba0f6c92f000607b2078c64701e1042e323810a81130f8c04440998d46026213bc62f12c1052e27e814a84eb13f4273427389fa13820a4c4fd029109be27e84e48433132410c426d88ee0862134c47d0431099621a821884bb10cc10c425989ee086212bc4d10431095626b821884a71a6410c425189aa0862127c6ab04310936287821884971a9410c42478d520862121c485043105160a282188483120c10c40998d1a1a8404c419f838a067a0fec1fd0d261a9c04c420f83fa086420a84170eae1d6c3f8879f1b722fa409e89370d2e235a100c2d9117d07f649786950d5224dc00188d683db1a7c46b41ab97d2354425c8d18813303bc0f6809901ba000c4b08a8d138e0b1c0ec409981de000c06e896103da11ec10080ef01ba000c4b081ed02fe271c23d8443043220f404c81ab12ae04f443e817103fa24740aa804110ba2ac405189a08357088c0d5818f0111026607780dd0432083c0f6800312c220f409e847b0482090c0da8cad094e0262121c83d12c20904222823f114d090605180b11566133442e423f85120a2c31686591a9d084e08d8128841f03bc001896300062a120f6c0ef0006258406e883d0542084c48e84870b1207b44ab8393149608fc2e6860304460f3c2228e1f041e133457d423f8726121c73f8d750a42334401341ed81de000c4b08213123a037434e89631be611244848819107a24dc10c8515047e16cc2d782db10fa05c42b1824102360a9412489a90c2e0a343b280b50e9e12ac0f6424182e204f4398872f12e229b44bd87e30a6e02a43a887d9071108fe077800312c2084c48e80dd0d3a258c2438241047d08b603c822d0f0909060b8856300a908fe74f887c842703bc1d881890006258406e823f0426255a11fc3b1031214ac2994239897a02c4594405980b2310a11bc31317e908ce06383de82b70d1c0ad422f8c0223fa086c28b0c82045c08684a70e7508ae0c780ac844f0a546604225852a0b4415d42218afe281a10fc2dd13ed086610c894a80e30a6c03842198d26253c0018d7a842b117c15d4127865e049c1ab421388f61262108c1fb00f2359208ec4ef023a141a107c48708cd082e23c8474827f1f2c013c0270f9e000c09f8788804f000c3c487c7000a23cc10587bd0cba0f841b883eb004e1a5427380be8417001447987c708f6000c3c4800511e60dd41bb83e106e20fac1f6846700d6028c25380a10bb622ea09fc68b0f8d02de05b813e840f2b5c09f42058b8204fa0adc54b02b5080e585813e8403328c09f41ff99e604fa0fec41f027d07ce498813e83cf140c09f41e5968e04fa0f0ca1f027d07666a1813e83ab2a6409f41d1948204fa0e4cc45027d071e529813e837f06fc09f41bd837a04fa0e2c3ad027d07062f9813e837317b409f41b58a4a04fa0d7c1b9027d06ae2b5813e834f15d409f41a38ae604fa0d0c559027d067e2ad813e832f155c09f41938be204fa0c7c51d027d06362a585f68313152c1d741818ad204fa0bfc571027d05ee0cb851f058102360bb808c82f313041264169865e0cb46998a0c80b301643b241678a420a74316416599fa0ab20aec28b05d9) (ReplayFast.packedGroup 6 0xa060ca818306e9050e31181f3046608441ba413f8a5e031c09f818313c900960a1802480d701ac012427f9a7e0092116c22d004908de11b8024846708cc01242118422009213dcb1b004909e65a8802483cf079c012405d80ba009202fc05f004909de259802484e71c8c012407980f20092138c7a3004909be54d802484db2cbc012426b93fe009212cc8d30049093658e8024848f2c7c0124235943a0092031c063004908a6114802483ef07dc012420d8b8e0092032c065004907ee0fd8024833b08340ce4209841a0822118c2310049019e0338024845f08d4012422785e2009210fc5d5004907fe2e9802483f3176401241f3860e00920c1c183004906560ca80248333066401241e3863200920eec30d0049076e18d802482f30c4c01240d782f2035a0aac13302a907660fc8024827304e401241b780ea09aa0dac2af0ee506ce18e8024835f12e400c41a9942200920bdc17b0049069e2e78024834b034c458419f850a18220c5c9570006237a07bc1b508f203dc65641859a0207840ec8c0a82fb11144b24009830a0092003c009000e0dca0accc8f12f105360ef864117b605a20a1c003032a377a08cc003013a21f432086630fd21b1c16a8c791be6028c53e891c821b1f2c01387be80d70c4c16f8b51048e0434035819507c20fac1f3827480d7112415f881d00d504361898b5104de2f54086406b818e1174035410d87c20fac13940ff962e009207cc4b50cbd00ee12f81ad00762f92074c27b0049034e3538693113a000c45a40c1897a0302066c34905f1030609b8c9a817318ec25a816d01fd02de158814d0d79023e4b887e312dd022e16c8014810f195c14f80e880b312f455a4053872a031c233401b848203e2008c3890036004406d40518c7a18fc152404f986e0b6a025c26d19d901160de81b50346067a01bc0c307c1009644a86930d4e2264001888080470564127802502b2008c0f1895e8047012c4b080511a9e009443c8159009e09dc01181b3035220e421d829505ae09640d389410f8e12d436d87e70f421f8c3bf87dd0fe2261439a864700fe205448080451b9200dc2af80a301ca2c8c40181470c3a18645f980f11c6e153a028c025052a21e40ac82d7060624d2025c69b02b100de3f1877f0fd21bfc5638859016604cc5eb402582b21a6c43c804f035e05640118037128206cc41c80250b020b3402582d70c8609643148a5080970b5c2c080c10f8d012623c83ce804b22c44a9804b004a00f604c895e804b14544b081a9004a2464127805902fa022a012c24f06be0ec44b0804910b225842c682d7007a09fc21b864306ca0092024c515102a240418283191a9e225450785b502ee1f743f187d10a3603643d580b5014e103c29c86dd07a61d3a01ec2d7069e02c46b387e90c8609643998049051200f4155404b9162254c4b08941036606dc0d482d7049e02644af808f0b1a012c42c80b10266359c3f484790dfe27d4028805306ce190c0248395010e0f3a029c34106c2014a025c2d70d6e0d9c1a086cd009610dc01289a50349023e28a8941123205f444a805910b21adc6ed836706560d0419e8063021a353a02cc91903be02c425e81331ace1f743f487e7130a1b1c3d08b6901a60ed428640378d360b3401b895f049e12d441c8961116202e40db82d70db60c043f487e302c2190c37f877f011e216435b886306ce353c18c889500b2050a047c4b50172112416b80f3026603345eb804505960962045c1191129021e04b807c80b30a2c2af858d0b0224644a9851506fe02da011c879035e05640278087004625044588283011e022c41c809911620cf46a7828b05ae257c0c5891903b6254c28a856106fe280c0b0805903b9076e2c0824f03ba05846b6418b86820b5c578417d8ac21cb2047c087004622c4141894110f2056416b81af009e0a2414d8b6b1a9e369c047858100b31a8c4af8059096a093a08cc31910b102de0bb8a0280b3190448c855f102a24044a985151c0a0dfc2988c83140610f421f85af0b660162047cb6b0b1a369a011c087004601ca045c2d7059d01ce4af8037813222c2011c087116221e40ac81af009e01cc011832b06820d0c19e808b049e225416b8037097a216418c814100c6045c6ed8d9f02fa08ba01bc895167e01fc01b408b867a0d0c16b889506822cfc03f832b094e00de6a7828b12c218ec5b5865d03be205450687dd0e6a1fc408582e701e219f42ce80750e2e39346fa402380e6225445882d710720b3c3158b6b0316076c01b801f00460464233824d1782022c42c831909b6133468483e8811702c40f4407380e6254c16b8cff0b020772039c8b10892077c16b8839102a240428a85b51bae353c145864100e61e9c3d887ab0e6a26cc39987e31c16199405880b5014e124404786dd0de6103c0f58c4080e722c40bb85150a56083416b80730a6a24642af81dd1b4e02dc04581a4810f10ec0ac829510f20b5c0d781db010e0aec0d38b550849021e0ac8879010e0d7c10f41ef8a4e15ec31641e982661df20f1c43b021106be43c827102b1069e11d822682b3238c174883882332dac3f080290e0102de16b834104e22bba027c879035e20e40d3804f04f20ba447182d71b3d013e43c81a7035e013c16986e0809f225443c81a7035e20e440a89011162077c08c82e911c6)))) (q (q (q (ReplayFast.packedGroup 6 0x2dea01ec1cd01de01bc1d8801f1202250401e86a312be093c02685ad034e34042468bb700ee01cc41c4077839a2a8407740738c7603e43f387a10fc61dfc3f486ff0fba12d418a83030106353c09980b31b2a051c07e8bf30c3202142cf82ee809b00f42af8174807b01cc00f8941039a03bc0d2802990722744127401f839a157c014808b11c603dc2b18953034208340d2803d07260124302806f041a070c03b804d0726007c01080ff193e06e4120407780de08341c98a4b00ee06340dd819f034e06e60d28393149605ac0dc8b2d09b6020c1d088388343022c07b856312a6157c014806f034208360fb823b024907de2908187140d06861c98a4b085a2cb412e81a50132257c0dc80ff02c206820dcc1a502d6068641c81a5088a0e4c1d08083099a11a40518ddb055a14844b88a330fc6203207bc08b0052157c0e2847901ee07940e0807d086e0f3402380450f8d066e1f38082817b069451b83a10106228405e415381ee2722045c029039a157c04588be818b083413f402980de088c10a81cd0abe00440778e67031e00a417e81e106f20e7c06281a5049e054c2f081b91816111411f81e31a9e066c0048370833700440d28161123208141d381df102a24044bc87290e6225c439a87f10ebe1f8c41c80f11b7234ec0208b710779054e0f0839f05fa063c0d0815306e10316111855f0022399c5dc802984460044733818f039a03bc03782150c76157c2d681a71a0206ec2fc80290a8a08b40cd81f7088a24644e4849b1072010406241f78a8a055422f83630579066e222818f034a05ac0f181f71a9d00a6222818f0386058429f819b034a072411f8028833711140c7819b030e31d411d8469093618b2062c4650146031404184bd02661bb433341f78516324c0fb4029888a06940ce802908d2129c29e422d91da088e00889190ace254a10ac1cd042700443e141f9851218b20fbc9bb03a907c62a282bb06f2028c706419f886e067a0f1c29b0dc5073e2668082839b000c037411b84ae295a01ac11b055a02d401a41bb8022093c0548e2c836b228404141af802202a20d5c011004506a60ca835d0c2e32d20cac36b134d062e06280828137026c0374125888604920b7c393003600da0b1c01110f105760f18082829f06ec0fb8b36826f04dc5894145828a020a0a1c1f102b904e62228142809f25e40b7816317ca2f9c0274129833609f2073c521015903760d381d4804f031c0138db281a3004441c408380222162037c01112c100de0048138802b031c13f862904dd0046349806f010600540018a7b010600dc34980150006004442e883d01a602c4125813d10321a744b1810d097a1d0c37380a1026a2a4c1ae823d051e017e08f80d11216073437d8971055900de16a806e802301bc16a869301060054001806f14f600dc3a1898712da1a4c041801500062a144b180d3049620f44848819049200444d38d3b0c2e0b72008c06f0496020c00a86930006206448480f3150a258c06980370e821cd43a1896d130e017c2a982c50021017e68f828b0c8225e44c98a0d035e25ba01bc693010600540018a8512c6034c0ef824b01e620f409e89091032303c1ae832b047a04a46278c370022353c145864117ce053c153872912e21bc439a87e31a3e05344b785990b2e0bb44d9809f01cd004634980830022062c02f801501ba000c14d824704e60774701816904460664605803706ea11a2094c06f01060054001869314f500461258083002a1a4c0018a8500de29ec06e800308f6110c4b1883d002204a40698025018a2764030412992c6242440c8128802303740018963107a1d0c373879d189e303c61b801082d3091c0ee8e0303d9004619580031032242401280d302e2060c23d813d089227cc02081cf00aa16cc2d781ab0ea2344c008897114761f8c3318169094e08b42a9412992da35640944183827a2e3c50d8743014e04a64b68987025206a2041c2d900df020c0374155842a151209fc0fd010a10a407881b4813b05ac0aa40838d260d3c00180dd107a37cc48e813f0316092c04e81950082060c0018909103206a43f4874b0d8e2e3c6078c370106097c14941958d26000c0ca80dc83530b942aa8050813b1a4c00180dd013a065656f887c813b0274349800301ba37cc48e883d04960d3c09f818b1212206402085670306313c01280d302e2092421180550e6225c45c78c0f186e16bc53687e304be020c68f82c083071a4c0018ae4813b1a4c1a7813f0316000c06e8df3123a20f448488190e861d144b6870d013a21f40208abb004a0924069409d8d260d3c09f818b000620f44848819013a084c069413f8d2615f44e380dc80bf002402f41198dd225c4018814e803302c414587430e8a25b4374897900620062005c6b5001504360588e5280d730bc0fc8546804b0094035806f8d4e0052035c69301b90096012806b02f20052035c06b004a14bc34b806f13c901ae16a811900d606cc0d4810d018e065415f41198d3e01ae08c8183050204fc03582b0827f04640c18195004a1efa08cc11903e6279208cc119052a0aac63c4119804a0a6400a81791af1009612580030d260a144b1813f03e6076c6a7885d107a00940c184bd023100963498285027e07cc14a82ab004a31e2158c47b0f090aae0638df4850b1a4c001865d15c9) (ReplayFast.packedGroup 6 0x50404140ab860a020a053c3150105019e03380828143136c041409981d6020a04bc105010501fe080808280df1a6c03740798ca601ba03bc65100dd01ce32a806e806700cc163401f896e007a038c009029d017e14f821080bb147c062404f8022342a025c297027100be0088d008033009413b400b8132002a006c0111231002e04780710016006404180b1097a028401880aa801701c409e808f000601bc0068261189e2c4c0ca81a90e8602d4053828d0b7216c44c380490062002a00cc019011e00bc00281170096353c0ee807900fe01741b8404b811e00bc001806f000a045c02f8091073e012402785930095017e038813d011e000c03780730019013e038808f00be283425c896f1a3e14ac15c401980e20d3c0a4813d011e00bc1bc800300de0034002811700ee02440308019009e01cc6a7407780ee023c0178005022e0e7c001806f0ca20fbc650844315e901de047802f000601bc002811700ee0e7c02540918022254a03bc071069e052409e808f005e000c037800d000a045c00c8091009e353c03b8073806201ca03bc00300ed0246038808f005e0de4001806f001a018403bce2912a5013e14d807902d20e6c1b84019811e01c4001806f06560d1c60780191a9d012e60584450ca6059c1f5402f80ee013c017828b0096000c037800d000a045c05881310142129c235824304822efc3954077809e012c00281170106094417f404f805e017c00c8adb009d006602f8a0d097225bc68f813d0c82000c037800d0e821d0c39a807712da00644c9404f800a045c017805f141a129c25c896f1a3e0a2c001806f001a04f40ca8641171e30dc5f38be50092046439c80bf000601bc0068be517ce30dc1458815009e0b0415487310b321bd453682ed1d16035202fc00300de00343ee87e900ee1d2c399804f0063004440a402f800601bc0068d4f00be02c40418071027a00bc253807f189e00c40ca407f800a045c26684db03da000c03781dd023500c63a189870e3500be0258005022e11a402f80b500e2001408b804b0062000c0378d4f0fc21954058808303ba033403c813d069e11141ba806500ba04543c5814b0122025c017816100fe16b412c82f90656303c681806c80ff089c206827b03d900c609e800300de00341308c4f032a06a43a187450c2e16c44c386e900920b74018888480e3000c07b405f800601bc129800300de00440658193000601bc00680e70e8a2e3c12f8c0f069e070c15082e3102a04f45898d4f000a045c1a3829b00e22bdc0df81bd00fa01fc147805f010605a43e3846f0545039e09e800300de0034002811705421ba44b88a79055a24640b081c7146d032e1a7800300de00340e182a100220b8c40a813d1626353c32a80ab010607740ad404b8022012a055c00300de00340868743171e303c61b825f051e017e0868743181e2e3c373813d000601bc02f800c8097000c03782530146012402580830156000c037800d054204dc08681a70dce338c48c857f01961522055c815000601bc00682a112a628dc0dd82ad030608e439889710f72099c12f863d0c7e1b143f1890b0aaa047c160404b800a045c6ed80a3000601bc00680ab1a9e01e41308afd12e2012c3a28b8e8157001408b8ddb102a028c001806f001a264c398897114da1d14025813d00e629e462789531232069c073404b800a012c08b408f8022257a024c0111201008605588e2803f02cc09980fc801f157c0ba83931496055c290801f165a10b4007804900420f8200fc1570a4205d41c9855f003e1524047819906ed023e0ba83930abe007c2a4815102ae14840e1819d19a2049200fc17508f205440d2809912be069c0b585ad107205d4047801f02fa129c4278743189e1a6c47141578abe05d41c98a4b003e070c04480ad04422cb40d38653088a18b40ab818d18ea06720c6c0210c0601220bac01f0abe399c0c7820703260744044844302ea2cb4525841b073e35aa0bac9e9059213e20a8c01f0abe054422181750ca609920bacbb7043105463108629031e148457381251ccd02261f28088829b1a34037413f832601ba066c1d90199046e1a3824c822f00444a040ff868e01ba07bc25300dd036e1e983db0b75023e00d8241072609742bf84431c9e292c08d800680ef077c320828b17b5012e128804a80e709144b887e30e8a1ca41458d5719e205341ab403d82da14640f58291180e05440e582168057045c041401f802220e4008855f039a00f411189530ac601cc015801e807f04cc059803f1aba0de4373879d01b6368402c402b834a238c18182d11bae06fc0de81c500fa1f1c21b80471afe00ac1e4401f80e6069401e801112a6158c00f8941039a238c40a8223076201bc6a78077011e24a407b8083008a2d546c640f78c8e2b6c51a8c69026602cc3ee87e90c3a183c2968385117a1cd43f886ff1a0a13bc09f408f896a24a203bc011039a093c471407380220734471824f003e00444a081cd11c62744494403d8022073447189291072157c00f803d1cce07344718073011e069403b8940811f063c04582b514b1022e5db822480e7007c0e688e3011601cc0d2408b8d46257c4a0883900ef27440dd4073976e2a82026c08f132500f62af803d0022071410187c7031e07940e2839703c215142fd8d7e807b0734077803d05b2)) (q (ReplayFast.packedGroup 6 0x1740004005800a036a073c1f10001003e007800081cb07dc00040dd81ba000200ac0150001038e0aa800081c3049400040df82de0002035c06b000101c6038800081b30664000402f805e0002062c27f000100260048000818305ec00040bd84d6000205dc185000102e60b38000816f08ac000401b80360002056c0ad000102be0948000814b063c000409f8302000201bc0370001025e0ea8000812b081400040939cda0002048cc1d0001023e5db8000811b041c000408b98160002044c60500010206002856c80ff09c400040779a420002036ccd1000101962bf800080c30e5c000405f800a0e2a02dc39f000101562a0800080a3151c000404f8a920002024c5210001011628f8000806b069c00040318b0a0002014c191000100761c98000802f00040c0829505a209ac0c784490206005c0c381bd0392057c0f7873d0382082200bc0010476022a003c001031e060409f8089000e2722002c52b0003007408b80111072024400b8005035e01b40d281ab02e2000401a83a11251000600281af00921a8c04780d1002e02440d5802900da00040d2817102b2353c0278028800302440d5801700da06940b880510ac60154018801700da069401a84b9095602440d58051000a18bc28a863b01a205742d685af000201146a7400181220a9402d87290fe21cd415b87170566007400b8005051603c400080d88067057419e824d0065014600e811700a206ac04880d1002e01b40d2817102b2353c027c01700da00d4002805f0b5a004405e804e80bf005c0ae8045867a093400880338066057402280e9009607ec17b80970461014601480910356005c03681a502e2034402f8055006200d425c84ab012216bc03082a500b613fc02887530e6200341d5875f1861017e01a84b90956129c0d580050c76034400e80170122157c1118117006201b40d281df02e20144100806100be164c0f38dcd1a9e39043fb406183be00d425c84ab000a18ec04885af054a37343f5805a80bf007408b8223006a005c00280bd009e2cb40408067195d016e0b881651331014600e820b022d01160158105039e2cb2019c15d016203a419f807d03b2014411840018db2000404f81428053045c00ec011000a000c07789290022039c0d58035096a001431d8091002e240440a8839003a02cc03082c30cc6043c3f487e30f3a1bfc3bf8147003e116404284290ee61b4c1c3805a803b00740d580910446158c01481a5008a0394014805f0349007601a8839102a24040d584b5012200a40d28033003a1fba019c0350052069441c8815120206ac25a8091006600764bb898701da2a0c70c812300be028c00e80e4806700d40028029034a20e40d584b50c761ed4373879d00be028c0728b6300c22ebc40a8901006a00140488919008a1454317811d0066178c2f3850480c300d4002863b012216cc1c28c7a80bf0b4400b815d00c100ae01580c500ce019404c8b2d00be1f1a036c179004a08dc16882790475017e32b805e807f009c3df403d80fa076417b4017802e00d612780110152001200ecb85016d005e06880310092001400180ef003a0244008806d0c76005c25e81ab012600d44a082d1007a353c1818dd71c4606f411d403d8122001450787e90e3e16d40b682630fc61eac37f87dd0fe21cd425e8133007a037c0528095015e1ac405d82a6806b12f404880050c76024c50787e30f561dfc00885b5089204440d181c5007d005e0028011000603bc00e80a7002e04044a0401783560074002800301de029c036863b012216d400880f901721f8c48c87ab1ca2068c0e28203002d007603b81a500da06ac04885b502ee00c40248005141e1fa4399871f01a2356401a8daf011a0bcc07a8715051a00742b3874f07aa0ffc10e821b04b607d203bc011034a01b4014c005000600a4077406d800a000c109406180320afa028c07f05ed012e05a87c680870284596401781ca2fd2002c06f000a0044009c1c3004500160a68163011e034407b809101de005c00282610b6a0302002c005022e002c07b81a5027a0244018804901fa00940218d4f15b61fa43a586c7186e049c5f28cd71232004c025856300a20fcc03b815280a300c456d87e90e9630dc5f28127055e1dcc3f387a108520162009c2a70d9e2b6c3f486ff097a16bc2d982c101c603ec009890a809704f425e8adb0fd21bfc052874b17ca00c461b812705261f8c3d58049180e211456d87e30f56301c3f4874b024e30dc3ee8641097a00c4024853500da2b14306861901c20baa021c07303e608cc02580ff0c5a09b41bb401781a203bc07b813d000a0244089881b04c205b42da8c4f00c2184c64d80490e8612e438c87a900a208740218751002e0e22089c005022e002c0d280c38316030c00c89e280db190409e8a5f12de01b412f82670fd21f8c19782930e221eac60385350d6a14540d8817282232504642891880f3009441c407780f201dc0f640cd822e0014068408381320334041833f04520bda031c06300f904160508067005504060c58bf481fb0a5400581a481e709b401340eb800a045a04dc1890135039e0088020800f188403c8077000e065a06ac44503c503360318082819703cc13a40838226020a062c1110105030e0ed8082817f0954041406380c6020a032c065010502d606180828163) (ReplayFast.packedGroup 5 0x4bc0d682ae8043000c0b589191072010448088150c5e2b7404983791a9e0a2c53381590e521cc44b884ab09721cd43f8875f0fc603c40858dbb1a760b0200bc04b002d00260d2800712be20e448c8023001204343738ce280130574004804b002e02840e780211659002601a80e9053a00240388063045d008602e83ec802f016c3eb4015811e0422000c1ff002e0054000401f9a0e0382003c6a3049e00844af8007076200e401e883905a20a5405e894100de02cc25e8d67021e1fa43f1879d0dfe1dfc02c801f08b22fcc02b8085005d00f600e84430112038423c80530002099424d80cb05f6102c0578090807300e40d2803d107100e600381a51072008c01c816b074201ba01cc00701c2019401a806d0191001e01081bb005a001a007c019006a0194046804f001e0dc2003c007006f257c41c89d10349001e4a0819b12be069401180390092001c0b580371a9e0cf405581b50112021c021403792f225c43f18641006e198201cc04b01c100de2d680ac800f012400e815d001200dc0288445039e16b400384691a9e028c026402b8c4218a40228a5a80070044001402185b22a9a001c003128200ac35180208057000c4a08021049e000c4a0895f004201bc015829505a200b40018941014a359c04f87e30efe023c073402d814e023c550400b80160692015c1a500161a8c0d2802b008e008c0b589190006250441c8283007100ae0d2800b0046011c48c88390082000c4a081a5050600ac19e83688057008c0238919107201040018941034a0a0c4af80d700062504023891910720694011828300aa00ac5d58d4e805705140ae81b5049a342c59680bf00ce03a4016802a80ab069402a895e808f257c02f83b10102071413481bf037a1f1c03e8061008e04b202fc1a500ab20e4001803d93a22502017c4290242017a016c0cf045d003e03080d9009d001e04c808301620cfc01e40038022001c005806f041e001c4af88390006008c052800f0b5a291c3f4873314ce353c06a802e801f008c05b8919008202dc48c802302d6003c052809f012e01541bc802d0f8e02540de83a701760efc221823f0eb1000e00388390152257c1278035000500ce253849b0142056459686571a9d000e01180b71232010400780a9000620540ef80a5013e037402a816106f20e840198d4f051625e439487310e5e1cd43f8875f0d862cec0788dbb036e075a02dc05b016a2b7200bc1ff018a01ac0ff807b036619c41b884610469002e41c800b11c5001e00380d302fe0a1a003c1a5002e06bc003403f818e00fa045c08b03fa087c0284007852a001a00bc0170349000660f800080bb))) (q (q (ReplayFast.packedGroup 3 0x199c00284f2801f003c0034011800e0094009400b801203fc0038015001201cc0f980f300fd001e00380110015005e04d80070032007400d824101be030401f8c9d0115005600380ee8013001c0d7400183660002003c24f00de00440048015001220e401680071232008c0208017044a028c0f44017811e002200ac01512bd0026008824f00de1a8c01b86a31282001c0d28009002e20e448c809d0045005e0018013000e257c48c848b004605ac2218017094e02840e780330a7a00ac0fc4017888620544808839004618ec48c8041005e028c00b8021017100be001816b055a2ac43978971027604ac36187e303a6) (ReplayFast.packedGroup 2 0x10400a800104c2113a001c015000e0194072802701c100060018007002a002403c80eb002e00540038079004a03ac00880c302c6003c48c8131000201a43a240018006001c012801500f203ac000895f0022058c00789190016353c01d80c3097a20540048135024e230415480750f4a1fa43ca87c11006)) (q (ReplayFast.packedGroup 1 0x32000c001002a03f4001800702c6313c3a4813d003d001e003801500520b8403b80310012038c0248026801300a46f04003800624640098163000b) (ReplayFast.packedGroup 0 0xdd8015019a034400a80fd0006001c0b18001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462517 : (runProg 6 (evenMask 217) (s2462517,get4 s2462517 0) p2462517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h60 h64 h75 h91 h107 h120 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2462517 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3903,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1060,(R u37 Z1913 37),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R u7 Z335 7),Z4002,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u120 Z1226 120),(R u107 Z2257 107),(R Z3235 u64 64)⟩,⟨⟨Z680,(R Z4097 u60 60),Z680,Z680⟩,Z1499,Z2439,Z3477⟩,⟨Z894,Z1727,(R u120 Z2686 120),Z3712⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3942 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1104,Z2011,(R u121 Z2939 121)⟩,⟨⟨(R Z410 u11 11),Z4021,(R Z410 u11 11),(R Z410 u11 11)⟩,Z1288,(R u101 Z2317 101),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R u7 Z720 7),Z4115,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1546,(R u121 Z2523 121),Z3540⟩,⟨Z913,Z1760,(R u101 Z2732 101),Z3762⟩⟩,⟨⟨⟨Z161,Z3961,Z161,Z161⟩,(R u7 Z1143 7),(R Z2086 u43 43),(R u57 Z3112 57)⟩,⟨⟨Z483,Z4055,Z483,Z483⟩,(R u91 Z1369 91),Z2348,Z3333⟩,⟨⟨Z798,(R Z4137 u60 60),Z798,Z798⟩,(R u91 Z1584 91),(R Z2588 u122 122),Z3614⟩,⟨(R Z966 u67 67),(R Z1843 u44 44),(R u120 Z2781 120),Z3816⟩⟩,⟨⟨⟨Z286,Z3981,Z286,Z286⟩,Z1193,Z2161,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z605,Z4074,Z605,Z605⟩,Z1435,Z2376,Z3395⟩,⟨⟨Z864,(R Z4166 u60 60),Z864,Z864⟩,(R u128 Z1642 128),Z2650,Z3661⟩,⟨Z1020,(R u101 Z1890 101),Z2806,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3915,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1073 u69 69),(R u101 Z1938 101),(R u120 Z2908 120)⟩,⟨⟨(R u7 Z340 7),Z4006,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1235,Z2266,(R Z3263 u123 123)⟩,⟨⟨Z694,Z4101,Z694,Z694⟩,Z1532,(R Z2459 u64 64),Z3506⟩,⟨Z901,Z1734,(R u120 Z2690 120),Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3947 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1112,(R Z2034 u56 56),(R u121 Z2943 121)⟩,⟨⟨Z444,Z4025,Z444,Z444⟩,(R (R Z1312 u28 28) u58 58),Z2330,(R u128 Z3309 128)⟩,⟨⟨Z764,Z4121,Z764,Z764⟩,Z1552,Z2537,Z3563⟩,⟨Z917,(R Z1787 u43 43),(R u101 Z2746 101),Z3776⟩⟩,⟨⟨⟨Z183,Z3966,Z183,Z183⟩,Z1151,Z2117,(R u121 Z3132 121)⟩,⟨⟨(R (R Z487 u73 73) u76 76),Z4060,(R (R Z487 u73 73) u76 76),(R (R Z487 u73 73) u76 76)⟩,(R u91 Z1378 91),Z2356,Z3353⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4148,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,Z1594,(R Z2593 u122 122),Z3618⟩,⟨Z976,Z1867,Z2788,Z3825⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3986,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1205 u56 56),(R Z2168 u122 122),(R u128 Z3186 128)⟩,⟨⟨(R Z625 u5 5),Z4079,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1470 u30 30),Z2381,Z3434⟩,⟨Z873,(R u37 (R u1 Z1666 1) 37),(R u120 Z2674 120),Z3668⟩,⟨Z1025,(R u101 Z1896 101),(R Z2829 u56 56),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3927,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1083,(R u37 (R u7 Z1962 7) 37),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z365 71),Z4011,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1253 57),(R u37 Z2281 37),(R u128 Z3294 128)⟩,⟨⟨Z701,Z4105,Z701,Z701⟩,Z1536,Z2483,Z3515⟩,⟨Z905,Z1751,Z2697,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3951 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1126,(R u120 Z2053 120),(R u128 Z3095 128)⟩,⟨⟨Z452,(R Z4031 u60 60),Z452,Z452⟩,Z1326,Z2339,Z3319⟩,⟨⟨Z770,(R Z4127 u60 60),Z770,Z770⟩,Z1557,Z2560,Z3569⟩,⟨(R Z943 u27 27),Z1818,Z2762,Z3783⟩⟩,⟨⟨⟨Z247,Z3971,Z247,Z247⟩,(R u71 Z1171 71),(R (R Z2138 u44 44) u58 58),(R u121 Z3142 121)⟩,⟨⟨(R (R Z567 u11 11) u28 28),Z4065,(R (R Z567 u11 11) u28 28),(R (R Z567 u11 11) u28 28)⟩,(R u91 Z1421 91),Z2366,Z3375⟩,⟨⟨Z833,Z4153,Z833,Z833⟩,Z1614,Z2618,Z3635⟩,⟨(R Z991 u28 28),(R u37 Z1873 37),(R u120 Z2793 120),Z3837⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3990,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1213,(R u107 (R u75 Z2205 75) 107),(R Z3209 u122 122)⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z4085,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,Z1487,(R Z2404 u43 43),Z3443⟩,⟨Z879,(R u101 (R u65 Z1692 65) 101),(R u120 Z2678 120),Z3691⟩,⟨(R Z1046 u5 5),(R u101 (R Z1904 u69 69) 101),(R u120 Z2837 120),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3937,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1099,(R u101 (R u71 Z1988 71) 101),(R u57 Z2926 57)⟩,⟨⟨Z386,Z4016,Z386,Z386⟩,(R u121 Z1270 121),(R u101 Z2304 101),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨(R u7 Z707 7),(R Z4111 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1540,(R u57 Z2497 57),Z3528⟩,⟨Z909,Z1755,(R u37 Z2710 37),Z3757⟩⟩,⟨⟨⟨Z155,(R (R Z3957 u60 60) u76 76),Z155,Z155⟩,(R u7 Z1132 7),(R u120 Z2057 120),Z3105⟩,⟨⟨Z456,Z4051,Z456,Z456⟩,(R Z1337 u122 122),Z2343,Z3324⟩,⟨⟨Z775,Z4131,Z775,Z775⟩,Z1569,(R Z2566 u58 58),Z3593⟩,⟨(R u91 Z952 91),Z1834,Z2773,Z3789⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3977 u60 60),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1182,(R (R Z2143 u44 44) u58 58),(R u121 Z3150 121)⟩,⟨⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z4069,(R (R (R Z571 u11 11) u28 28) u44 44),(R (R (R Z571 u11 11) u28 28) u44 44)⟩,(R u91 Z1427 91),Z2372,Z3385⟩,⟨⟨(R u65 Z847 65),(R Z4159 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1630 u30 30) u64 64),(R Z2642 u123 123),Z3653⟩,⟨Z1000,(R u37 Z1880 37),Z2797,Z3866⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z3996 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u120 Z1221 120),(R u107 Z2251 107),Z3231⟩,⟨⟨(R Z675 u30 30),Z4091,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1495,(R u107 Z2420 107),Z3452⟩,⟨Z884,Z1712,Z2682,Z3706⟩,⟨Z1051,(R u37 Z1908 37),(R u128 (R u120 Z2887 120) 128),(R Z3895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3907,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1064,(R u101 Z1933 101),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u7 Z337 7),Z4003,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u120 Z1227 120),Z2260,(R Z3236 u64 64)⟩,⟨⟨Z682,(R Z4098 u60 60),Z682,Z682⟩,Z1527,Z2450,Z3488⟩,⟨Z895,Z1728,Z2687,Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3944 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1107,Z2022,(R u121 Z2940 121)⟩,⟨⟨Z440,Z4022,Z440,Z440⟩,(R (R Z1309 u28 28) u30 30),(R u101 Z2320 101),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R u7 Z725 7),Z4118,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1547,(R u121 Z2525 121),Z3545⟩,⟨Z914,Z1761,(R u101 Z2738 101),Z3763⟩⟩,⟨⟨⟨Z164,Z3962,Z164,Z164⟩,(R u7 Z1145 7),(R u121 (R u107 Z2093 107) 121),(R u57 Z3116 57)⟩,⟨⟨Z484,Z4056,Z484,Z484⟩,(R u91 (R u75 Z1370 75) 91),Z2349,Z3335⟩,⟨⟨Z799,Z4138,Z799,Z799⟩,(R u91 Z1586 91),(R Z2589 u122 122),Z3615⟩,⟨Z970,(R Z1844 u44 44),(R u120 Z2783 120),Z3817⟩⟩,⟨⟨⟨Z287,Z3983,Z287,Z287⟩,Z1194,(R Z2164 u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z609,(R Z4076 u60 60),Z609,Z609⟩,(R Z1446 u76 76),Z2377,Z3401⟩,⟨⟨Z866,Z4167,Z866,Z866⟩,(R u128 Z1645 128),Z2651,Z3663⟩,⟨Z1021,(R u101 Z1891 101),Z2817,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z3918,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R Z1075 u69 69),(R u101 Z1939 101),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z341 7),Z4007,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1242 57),(R Z2275 u76 76),(R u128 Z3291 128)⟩,⟨⟨Z697,Z4102,Z697,Z697⟩,Z1533,(R (R Z2460 u44 44) u64 64),Z3509⟩,⟨Z902,Z1735,(R u120 Z2691 120),Z3742⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3948 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1116,Z2048,(R u121 Z2944 121)⟩,⟨⟨Z446,Z4027,Z446,Z446⟩,(R (R Z1313 u30 30) u58 58),Z2332,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z765,Z4122,Z765,Z765⟩,Z1553,Z2541,Z3564⟩,⟨Z921,(R Z1791 u43 43),Z2748,Z3778⟩⟩,⟨⟨⟨Z186,Z3967,Z186,Z186⟩,(R u71 Z1163 71),Z2124,(R u121 Z3136 121)⟩,⟨⟨(R (R Z488 u73 73) u76 76),(R Z4062 u60 60),(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,(R u91 (R u75 Z1381 75) 91),Z2361,Z3359⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z4150 u60 60),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,(R u91 Z1597 91),Z2594,Z3619⟩,⟨Z977,Z1868,(R u120 Z2790 120),Z3830⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3987,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1206 u56 56),(R Z2169 u122 122),Z3194⟩,⟨⟨Z635,Z4080,Z635,Z635⟩,(R Z1471 u30 30),Z2382,Z3436⟩,⟨Z875,(R u37 (R u1 Z1672 1) 37),Z2675,Z3670⟩,⟨Z1028,(R u101 Z1898 101),(R Z2830 u56 56),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3929,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1088,(R u37 (R u7 Z1971 7) 37),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z366 71),Z4012,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1254 57),(R u37 Z2285 37),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z702,Z4107,Z702,Z702⟩,Z1537,Z2488,Z3519⟩,⟨Z906,Z1752,Z2700,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3953 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1127,(R u120 Z2054 120),(R u128 Z3096 128)⟩,⟨⟨Z453,Z4032,Z453,Z453⟩,Z1328,Z2340,Z3321⟩,⟨⟨Z771,Z4128,Z771,Z771⟩,Z1562,(R Z2562 u58 58),Z3570⟩,⟨(R u91 Z945 91),Z1822,Z2770,Z3784⟩⟩,⟨⟨⟨Z259,Z3973,Z259,Z259⟩,(R u71 Z1172 71),(R (R Z2140 u44 44) u58 58),(R u121 Z3143 121)⟩,⟨⟨(R (R Z568 u11 11) u44 44),Z4066,(R (R Z568 u11 11) u44 44),(R (R Z568 u11 11) u44 44)⟩,(R u91 Z1422 91),Z2367,Z3380⟩,⟨⟨(R u65 Z840 65),(R Z4155 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1627 u28 28) u30 30),Z2619,Z3645⟩,⟨(R Z994 u28 28),(R u37 Z1875 37),(R u120 Z2794 120),Z3841⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3992,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u120 Z1215 120),(R u107 (R u75 Z2211 75) 107),Z3211⟩,⟨⟨Z652,Z4086,Z652,Z652⟩,Z1489,(R Z2408 u43 43),Z3445⟩,⟨Z880,(R u101 (R u65 Z1698 65) 101),(R u120 Z2679 120),Z3696⟩,⟨(R Z1048 u5 5),Z1905,(R u120 Z2839 120),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3939 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1101 u30 30),(R u101 (R u71 Z1997 71) 101),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z392 1),Z4018,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2310 101),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨(R u7 Z713 7),Z4112,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1543,(R u57 Z2503 57),Z3530⟩,⟨Z910,Z1756,(R u37 Z2712 37),Z3758⟩⟩,⟨⟨⟨Z156,(R Z3958 u76 76),Z156,Z156⟩,(R u7 Z1135 7),Z2064,(R u57 Z3106 57)⟩,⟨⟨Z457,Z4052,Z457,Z457⟩,(R Z1338 u122 122),Z2344,Z3325⟩,⟨⟨Z776,Z4133,Z776,Z776⟩,(R Z1579 u27 27),(R Z2567 u58 58),Z3596⟩,⟨(R u91 Z954 91),Z1837,(R Z2776 u56 56),Z3792⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3978,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1183,Z2150,Z3155⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4070,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u91 Z1429 91),Z2373,Z3386⟩,⟨⟨(R u65 Z849 65),Z4160,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1631 u28 28) u64 64),(R Z2644 u123 123),Z3654⟩,⟨Z1017,(R u37 Z1885 37),Z2798,Z3868⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3997,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u120 Z1223 120),(R u107 Z2252 107),(R Z3232 u64 64)⟩,⟨⟨(R Z676 u30 30),Z4092,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1496,(R Z2432 u79 79),Z3454⟩,⟨Z887,Z1723,Z2683,Z3707⟩,⟨Z1054,(R u37 Z1909 37),(R u120 Z2888 120),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3909,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1067,(R u101 Z1936 101),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u7 Z338 7),Z4004,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u120 Z1228 120),Z2261,Z3237⟩,⟨⟨Z683,Z4099,Z683,Z683⟩,Z1529,(R (R Z2456 u44 44) u64 64),Z3501⟩,⟨Z897,Z1729,Z2688,Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3945 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1109,Z2026,(R u121 Z2941 121)⟩,⟨⟨Z441,Z4023,Z441,Z441⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2325,(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨Z758,Z4119,Z758,Z758⟩,Z1548,(R u121 Z2529 121),Z3550⟩,⟨Z915,Z1763,(R u101 Z2742 101),Z3764⟩⟩,⟨⟨⟨Z179,Z3964,Z179,Z179⟩,(R u7 Z1148 7),(R u121 Z2096 121),(R u57 Z3117 57)⟩,⟨⟨Z485,Z4058,Z485,Z485⟩,(R u91 (R u75 Z1373 75) 91),Z2351,Z3337⟩,⟨⟨Z800,Z4139,Z800,Z800⟩,(R u91 Z1590 91),(R Z2591 u122 122),Z3616⟩,⟨Z971,Z1865,Z2784,Z3820⟩⟩,⟨⟨⟨Z290,Z3984,Z290,Z290⟩,Z1196,(R Z2166 u122 122),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z620 u5 5),Z4077,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1447,Z2378,Z3432⟩,⟨Z868,(R u128 Z1648 128),Z2657,Z3665⟩,⟨Z1022,(R u101 Z1892 101),Z2821,Z3877⟩⟩⟩,⟨⟨⟨⟨Z35,Z3921,Z35,Z35⟩,Z1076,Z1957,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z344 7),Z4008,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1244 57),Z2276,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z699,Z4103,Z699,Z699⟩,Z1534,(R (R Z2461 u44 44) u64 64),Z3510⟩,⟨Z903,Z1749,(R u120 Z2692 120),Z3746⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3949 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1123,(R u120 Z2049 120),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z450,Z4028,Z450,Z450⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2335,Z3317⟩,⟨⟨Z768,Z4123,Z768,Z768⟩,Z1555,Z2553,Z3566⟩,⟨Z924,(R u107 Z1799 107),Z2753,Z3780⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z3969,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,(R u71 Z1167 71),Z2126,(R u121 Z3137 121)⟩,⟨⟨(R (R Z489 u73 73) u76 76),Z4063,(R (R Z489 u73 73) u76 76),(R (R Z489 u73 73) u76 76)⟩,(R u91 (R u75 Z1384 75) 91),Z2362,Z3372⟩,⟨⟨Z811,Z4151,Z811,Z811⟩,(R Z1603 u79 79),Z2615,Z3620⟩,⟨Z982,Z1869,(R u120 Z2791 120),Z3833⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3988,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1209,(R u107 (R u75 Z2200 75) 107),(R u128 Z3199 128)⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z4082,(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,(R Z1472 u30 30),Z2385,Z3437⟩,⟨Z877,(R u37 (R u1 Z1677 1) 37),Z2676,Z3689⟩,⟨Z1030,(R u101 Z1899 101),(R u120 Z2833 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3933 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1089,(R u37 (R u7 Z1973 7) 37),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z368 71),(R Z4014 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 (R u91 Z1265 91) 121),(R u37 Z2291 37),(R u128 Z3296 128)⟩,⟨⟨Z703,Z4108,Z703,Z703⟩,Z1538,(R u57 Z2490 57),Z3521⟩,⟨Z907,Z1753,(R u37 Z2703 37),Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3954 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1128,Z2055,(R u128 Z3097 128)⟩,⟨⟨Z454,Z4033,Z454,Z454⟩,Z1331,Z2341,Z3322⟩,⟨⟨Z772,Z4129,Z772,Z772⟩,Z1563,(R Z2563 u58 58),Z3589⟩,⟨Z947,Z1825,Z2771,Z3786⟩⟩,⟨⟨⟨Z261,Z3974,Z261,Z261⟩,(R u71 Z1175 71),(R (R Z2141 u44 44) u58 58),(R u121 Z3144 121)⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z4067,(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,(R u91 Z1424 91),Z2368,Z3382⟩,⟨⟨(R u65 Z843 65),Z4156,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2632,Z3651⟩,⟨(R Z995 u28 28),(R u37 Z1876 37),(R u120 Z2795 120),Z3854⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3993,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1219,(R (R u107 Z2217 107) u123 123),Z3228⟩,⟨⟨(R Z673 u30 30),Z4089,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1493,(R u107 Z2409 107),Z3446⟩,⟨Z881,(R u101 (R u65 Z1703 65) 101),(R u120 Z2680 120),Z3701⟩,⟨(R Z1049 u5 5),(R u37 Z1906 37),(R u120 Z2841 120),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3940 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1102 u30 30),(R u101 (R u71 Z1999 71) 101),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z395 1),Z4019,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u121 (R u91 Z1276 91) 121),(R u101 Z2311 101),(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨(R u7 Z714 7),Z4113,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1544,(R u121 Z2516 121),Z3531⟩,⟨Z911,Z1757,(R u37 Z2716 37),Z3759⟩⟩,⟨⟨⟨Z158,(R Z3959 u76 76),Z158,Z158⟩,(R u7 Z1137 7),(R u57 Z2070 57),(R u57 Z3110 57)⟩,⟨⟨Z459,Z4053,Z459,Z459⟩,(R Z1339 u122 122),Z2345,Z3327⟩,⟨⟨Z777,Z4134,Z777,Z777⟩,(R u91 Z1580 91),Z2570,Z3610⟩,⟨(R u91 Z958 91),(R Z1840 u44 44),(R Z2777 u56 56),Z3801⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3979,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1184,Z2156,Z3158⟩,⟨⟨Z599,Z4072,Z599,Z599⟩,Z1431,Z2374,Z3388⟩,⟨⟨(R u65 Z856 65),Z4161,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2645 u123 123),Z3656⟩,⟨Z1018,(R u37 (R Z1888 u5 5) 37),Z2799,Z3873⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z3998,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R u120 Z1224 120),(R u107 Z2254 107),(R Z3233 u64 64)⟩,⟨⟨(R Z678 u30 30),Z4093,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1497,Z2435,Z3456⟩,⟨Z891,Z1724,(R u120 Z2684 120),Z3708⟩,⟨Z1056,(R u37 Z1911 37),(R u128 (R u120 Z2890 120) 128),Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3912,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1072 u69 69),(R u101 Z1937 101),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u7 Z339 7),Z4005,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1229,Z2263,(R u128 Z3246 128)⟩,⟨⟨Z685,Z4100,Z685,Z685⟩,Z1531,(R (R Z2458 u44 44) u64 64),Z3505⟩,⟨Z899,Z1732,Z2689,Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3946 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1111,Z2029,(R u121 Z2942 121)⟩,⟨⟨Z443,Z4024,Z443,Z443⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2329,(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨Z761,Z4120,Z761,Z761⟩,Z1550,(R u121 Z2532 121),Z3551⟩,⟨Z916,Z1765,(R u101 Z2745 101),Z3775⟩⟩,⟨⟨⟨Z180,Z3965,Z180,Z180⟩,(R u7 Z1149 7),(R u121 (R u107 Z2102 107) 121),(R u57 Z3118 57)⟩,⟨⟨Z486,Z4059,Z486,Z486⟩,(R u91 (R u75 Z1375 75) 91),Z2354,Z3339⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4147,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,(R u91 Z1592 91),(R Z2592 u122 122),Z3617⟩,⟨Z973,Z1866,Z2786,Z3823⟩⟩,⟨⟨⟨Z293,Z3985,Z293,Z293⟩,Z1199,(R Z2167 u122 122),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z621 u5 5),Z4078,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1469 u30 30),Z2379,Z3433⟩,⟨Z869,Z1653,Z2663,Z3666⟩,⟨Z1023,(R u101 Z1895 101),Z2824,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3925,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1080,Z1958,(R u57 Z2921 57)⟩,⟨⟨Z360,Z4010,Z360,Z360⟩,(R u57 Z1245 57),(R u37 Z2278 37),(R u128 Z3293 128)⟩,⟨⟨Z700,Z4104,Z700,Z700⟩,Z1535,(R u128 Z2473 128),Z3512⟩,⟨Z904,Z1750,Z2693,Z3749⟩⟩,⟨⟨⟨Z87,(R Z3950 u76 76),Z87,Z87⟩,Z1124,Z2052,(R u57 Z3010 57)⟩,⟨⟨Z451,Z4029,Z451,Z451⟩,Z1322,Z2336,Z3318⟩,⟨⟨Z769,(R Z4126 u60 60),Z769,Z769⟩,Z1556,Z2554,Z3568⟩,⟨(R Z942 u27 27),(R Z1814 u67 67),Z2758,Z3782⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3970,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u71 Z1169 71),Z2135,(R u121 Z3138 121)⟩,⟨⟨(R (R Z490 u73 73) u76 76),Z4064,(R (R Z490 u73 73) u76 76),(R (R Z490 u73 73) u76 76)⟩,(R (R u91 Z1389 91) u123 123),Z2365,Z3373⟩,⟨⟨(R u1 Z817 1),Z4152,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1606,Z2616,Z3632⟩,⟨Z989,Z1870,(R u120 Z2792 120),Z3835⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3989,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u120 Z1212 120),(R u107 (R u75 Z2203 75) 107),(R u128 Z3200 128)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z4084,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,Z1475,Z2392,Z3439⟩,⟨Z878,(R u37 (R u1 Z1678 1) 37),Z2677,Z3690⟩,⟨Z1032,(R u101 Z1901 101),(R u120 Z2834 120),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3935,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1098 u30 30),(R u37 (R u7 Z1974 7) 37),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z369 71),Z4015,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1268 121),Z2299,(R u128 Z3297 128)⟩,⟨⟨Z704,Z4109,Z704,Z704⟩,Z1539,(R u57 Z2493 57),Z3524⟩,⟨Z908,Z1754,(R u37 Z2706 37),Z3756⟩⟩,⟨⟨⟨Z141,(R Z3955 u76 76),Z141,Z141⟩,Z1129,(R u120 Z2056 120),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z455,Z4050,Z455,Z455⟩,(R Z1336 u122 122),Z2342,Z3323⟩,⟨⟨Z774,Z4130,Z774,Z774⟩,Z1568,(R Z2565 u58 58),Z3591⟩,⟨(R u91 Z948 91),Z1831,Z2772,Z3787⟩⟩,⟨⟨⟨Z264,Z3975,Z264,Z264⟩,Z1177,(R Z2142 u58 58),(R u121 Z3149 121)⟩,⟨⟨(R (R (R Z570 u11 11) u28 28) u44 44),Z4068,(R (R (R Z570 u11 11) u28 28) u44 44),(R (R (R Z570 u11 11) u28 28) u44 44)⟩,(R u91 Z1425 91),Z2370,Z3384⟩,⟨⟨(R u65 Z845 65),Z4157,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2641 u123 123),Z3652⟩,⟨(R Z996 u28 28),(R u37 Z1879 37),Z2796,Z3861⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3994,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1220,(R u107 Z2250 107),Z3230⟩,⟨⟨Z674,Z4090,Z674,Z674⟩,Z1494,(R u107 Z2414 107),Z3449⟩,⟨Z882,(R u101 (R u65 Z1704 65) 101),Z2681,Z3703⟩,⟨Z1050,(R u37 Z1907 37),Z2858,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z3941 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1103,(R u101 (R u71 Z2000 71) 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u1 Z405 1),Z4020,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u121 Z1279 121),(R u101 Z2316 101),(R u128 Z3303 128)⟩,⟨⟨(R u7 Z719 7),Z4114,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1545,(R u121 Z2519 121),Z3534⟩,⟨Z912,Z1758,Z2722,Z3760⟩⟩,⟨⟨⟨Z159,Z3960,Z159,Z159⟩,(R u7 Z1139 7),(R u57 Z2074 57),(R u57 Z3111 57)⟩,⟨⟨Z460,Z4054,Z460,Z460⟩,(R Z1340 u122 122),Z2346,Z3328⟩,⟨⟨Z778,Z4135,Z778,Z778⟩,Z1581,Z2586,Z3613⟩,⟨(R u91 Z961 91),(R Z1842 u44 44),(R u120 Z2780 120),Z3811⟩⟩,⟨⟨⟨Z285,Z3980,Z285,Z285⟩,Z1187,Z2158,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z602,Z4073,Z602,Z602⟩,Z1433,Z2375,Z3390⟩,⟨⟨Z859,(R Z4165 u60 60),Z859,Z859⟩,(R u128 Z1636 128),Z2647,Z3658⟩,⟨Z1019,(R u101 Z1889 101),Z2804,Z3874⟩⟩,⟨⟨⟨Z334,Z3999,Z334,Z334⟩,Z1225,(R u107 Z2255 107),(R Z3234 u64 64)⟩,⟨⟨Z679,Z4094,Z679,Z679⟩,Z1498,Z2437,Z3458⟩,⟨Z892,Z1726,(R u120 Z2685 120),Z3710⟩,⟨Z1058,(R u37 Z1912 37),(R u128 (R u120 Z2894 120) 128),Z3901⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462517 ok2462517)
