import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244399) (lf 155653) (lf 155653)) (lf 56627600613411) (lf 1712209) (lf 9224444023324234498218)) (node (node (lf 112711552868493) (lf 17046757502) (lf 112711552868493) (lf 112711552868493)) (lf 3288719399) (lf 53332287348809) (lf 974951)) (node (node (lf 84023517438318590189256710) (lf 13087752250) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 9224227823600260169882) (lf 1008927827197329612) (lf 3350935)) (node (node (lf 10805829783) (lf 123159530176596) (lf 10805829783) (lf 10805829783)) (lf 125908377247941) (lf 125909316706469) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (lf 22542605918217) (lf 5839151123) (lf 130307833036972)) (node (node (lf 2214731785) (lf 16644243480) (lf 2214731785) (lf 2214731785)) (lf 1450033) (lf 123709622493385) (lf 2056315)) (node (node (lf 88520954912905) (lf 14228652116) (lf 88520954912905) (lf 88520954912905)) (lf 4228341807) (lf 140202699612375) (lf 3358995)) (node (node (lf 106113677910173) (lf 139653278580836) (lf 106113677910173) (lf 106113677910173)) (lf 8486466157489704943750) (lf 108203214782563847118798886) (lf 3260747))) (node (node (node (lf 581639) (lf 10200743943) (lf 581639) (lf 581639)) (lf 1400875) (lf 1531274456545771588) (lf 7449976881)) (node (node (lf 1812127763) (lf 16644276252) (lf 1812127763) (lf 1812127763)) (lf 20670021668) (lf 104576584825608357357961242) (lf 7315628093)) (node (node (lf 102815008776339) (lf 15033983072) (lf 102815008776339) (lf 102815008776339)) (lf 12953575585) (lf 15101321437) (lf 3178785)) (node (lf 11476983971) (lf 12175328519692063703106) (lf 57731273498665) (lf 3424599))) (node (node (node (lf 79791760605864921497911300) (lf 1695751) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 90673421238059478307602444) (lf 65426780905495) (lf 2056439)) (node (node (lf 117108525703317) (lf 139649252048936) (lf 117108525703317) (lf 117108525703317)) (lf 16644374680) (lf 53332555767885) (lf 17114718431)) (node (node (lf 8117288054694580748428) (lf 16644636744) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 46734412161093) (lf 15369789603) (lf 3375413)) (node (lf 6778363941) (lf 15906513101) (lf 128108474212521) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (lf 6912532515) (lf 5436416017) (lf 7315742821)) (node (node (lf 1187975) (lf 102264782405656) (lf 1187975) (lf 1187975)) (lf 4228243495) (lf 53332287332377) (lf 16712130775)) (node (node (lf 963853893275631750) (lf 116560715481146) (lf 963853893275631750) (lf 963853893275631750)) (lf 4094124077) (lf 69825498701915) (lf 3514795)) (node (node (lf 14966579355) (lf 139652204838996) (lf 14966579355) (lf 14966579355)) (lf 7822338331541218279556) (lf 1062977070778040516) (lf 3211591))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (lf 26940786647049) (lf 14295916691) (lf 8523735147)) (node (node (lf 5436088337) (lf 102265050841116) (lf 5436088337) (lf 5436088337)) (lf 3288703017) (lf 119311307448473) (lf 1007675)) (node (node (lf 7969714099905612644488) (lf 15436611686) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 69823216705567) (lf 9371954918371161129118) (lf 3375385)) (node (lf 123705863938201) (lf 99135754491495030974873608) (lf 131407277777063) (lf 3195219))) (node (node (node (lf 1630343) (lf 11274616839) (lf 1630343) (lf 1630343)) (lf 96218878664867) (lf 121510330785989) (lf 1657385143260479568)) (node (node (lf 10403094675) (lf 12886278184) (lf 10403094675) (lf 10403094675)) (lf 20670021668) (lf 14832853147) (lf 1711434935858593852)) (node (node (lf 1286173) (lf 15436636262) (lf 1286173) (lf 1286173)) (lf 1581233) (lf 15101305041) (lf 3375401)) (node (lf 8338730055520019054755) (lf 1794243) (lf 7047258185) (lf 3277149))) (node (node (node (lf 110511187435657) (lf 14228185172) (lf 110511187435657) (lf 110511187435657)) (lf 95119232770189) (lf 103367511432038939215052822) (lf 2056419)) (node (node (lf 954848893111279762) (lf 13087637548) (lf 954848893111279762) (lf 954848893111279762)) (lf 11585104750433446215706) (lf 6510321693) (lf 17114800353)) (node (node (lf 8117414157133615890572) (lf 14362001487) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 55530236715013) (lf 8634112179769926238370) (lf 3506485)) (node (lf 125905692565667) (lf 15906611405) (lf 1117020815994978472) (lf 3424613)))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 1335431) (lf 1335431)) (lf 127004935774371) (lf 1008921229322191048) (lf 893005)) (node (node (lf 1433735) (lf 109961363914776) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 119311441764553) (lf 2040055)) (node (node (lf 1261056276323049494) (lf 126456320278586) (lf 1261056276323049494) (lf 1261056276323049494)) (lf 499741) (lf 69825364451415) (lf 3211529)) (node (node (lf 1318945) (lf 16644751446) (lf 1318945) (lf 1318945)) (lf 1630279) (lf 1062975421309026468) (lf 3375433))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (lf 10920940888539839889416) (lf 8043744303020015894674) (lf 110621361574202983892762670)) (node (node (lf 14026940557) (lf 109961632350236) (lf 14026940557) (lf 14026940557)) (lf 106114751783085) (lf 136903761928345) (lf 17114816747)) (node (node (lf 10404368998033204142098) (lf 13423370312) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115691405487) (lf 53332690051105) (lf 3490073)) (node (lf 123708011454617) (lf 128107132035271) (lf 9076870068535266394278) (lf 3375445))) (node (node (node (lf 40133852209157) (lf 12482723847) (lf 40133852209157) (lf 40133852209157)) (lf 129204227498147) (lf 990910679573217476) (lf 1657384043480219696)) (node (node (lf 12013723795) (lf 11274936360) (lf 12013723795) (lf 12013723795)) (lf 170432221659158) (lf 14698569883) (lf 69826438225983)) (node (node (lf 88521223397517) (lf 17047249022) (lf 88521223397517) (lf 88521223397517)) (lf 581699) (lf 6913040483) (lf 3522857)) (node (lf 3020202019) (lf 1679437) (lf 136904835916005) (lf 3318163))) (node (node (node (lf 7379382255801213173892) (lf 15033491552) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 130303739076749) (lf 9076798002144061571222) (lf 1859763)) (node (node (lf 1677910035) (lf 117659287601196) (lf 1677910035) (lf 1677910035)) (lf 138001528610971) (lf 105180088500219139439820828) (lf 17047683296)) (node (node (lf 6375612447) (lf 15302516836) (lf 6375612447) (lf 6375612447)) (lf 97926090784102505085681668) (lf 59930430971941) (lf 3424567)) (node (lf 125905692565637) (lf 663631) (lf 109412288176133265261609002) (lf 3359079)))) (node (node (node (node (lf 873787397950718084) (lf 3506547) (lf 873787397950718084) (lf 873787397950718084)) (lf 1035923583082487942) (lf 5839167571) (lf 130307900350637)) (node (node (lf 1187857) (lf 117657945423896) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 136904298930391) (lf 16712016089)) (node (node (lf 10268893333) (lf 1597632) (lf 10268893333) (lf 10268893333)) (lf 103916399599773) (lf 123710025195735) (lf 3244303)) (node (node (lf 53328528744465) (lf 16644833376) (lf 53328528744465) (lf 53328528744465)) (lf 98531217821735768159698950) (lf 61029808365639) (lf 3490121))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (lf 11879653543) (lf 51133264076869) (lf 1076488969238724782)) (node (node (lf 11879587985) (lf 117658213859356) (lf 11879587985) (lf 11879587985)) (lf 864788446912512144) (lf 6376104027) (lf 16846119099)) (node (node (lf 120407194837147) (lf 14228676692) (lf 120407194837147) (lf 120407194837147)) (lf 140200686117023) (lf 12986944728738600517664) (lf 3277083)) (node (lf 11208532131) (lf 8560226109437932765320) (lf 9076870067985174806694) (lf 3490133))) (node (node (node (lf 40134926016521) (lf 1105987) (lf 40134926016521) (lf 40134926016521)) (lf 1053937981860438178) (lf 990910679573102740) (lf 1007715)) (node (node (lf 86321931657363) (lf 123156577386536) (lf 86321931657363) (lf 86321931657363)) (lf 16711688361) (lf 53332555817045) (lf 14093884496544365527102)) (node (node (lf 121506572230797) (lf 117661166649416) (lf 121506572230797) (lf 121506572230797)) (lf 1630403) (lf 6913024035) (lf 3457325)) (node (lf 2751766533) (lf 7315496973) (lf 136904835915945) (lf 3473761))) (node (node (node (lf 9887652997286160605188) (lf 15436144742) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 8707709976289488486540) (lf 1777753) (lf 8523800679)) (node (node (lf 5838675991) (lf 16644407340) (lf 5838675991) (lf 5838675991)) (lf 9224227824150620029098) (lf 123709890928845) (lf 3227907)) (node (node (lf 4228112407) (lf 2031823) (lf 4228112407) (lf 4228112407)) (lf 112713432342661) (lf 13134568226422340206628) (lf 3359035)) (node (lf 1026915284114751620) (lf 1712335) (lf 15906726059) (lf 3506535))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (lf 3154452519) (lf 6510223437) (lf 1941613)) (node (node (lf 95118293049477) (lf 85772107743256) (lf 95118293049477) (lf 95118293049477)) (lf 4228259887) (lf 53332287348761) (lf 974935)) (node (node (lf 118207768879251) (lf 109963645616186) (lf 118207768879251) (lf 118207768879251)) (lf 1548349) (lf 1008927827197264028) (lf 3449251)) (node (node (lf 12819112095) (lf 125358553464916) (lf 12819112095) (lf 12819112095)) (lf 117111747289221) (lf 130307766132933) (lf 3178821))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (lf 57727112241189) (lf 102157552558725185994768402) (lf 130307430383788)) (node (node (lf 3288473609) (lf 139648178307096) (lf 3288473609) (lf 3288473609)) (lf 3288719405) (lf 136904298930389) (lf 1040507)) (node (node (lf 10268876937) (lf 14362869846) (lf 10268876937) (lf 10268876937)) (lf 4228341791) (lf 140202699612319) (lf 3473683)) (node (node (lf 123705863954589) (lf 16644882534) (lf 123705863954589) (lf 123705863954589)) (lf 1646665) (lf 108203214755541699262988326) (lf 3293515))) (node (node (node (lf 1122439) (lf 10201653272) (lf 1122439) (lf 1122439)) (lf 10994520702001000833058) (lf 1531274456747122756) (lf 7449747505)) (node (node (lf 5570224147) (lf 139648446742556) (lf 5570224147) (lf 5570224147)) (lf 2523196) (lf 14967087323) (lf 208915397443676)) (node (node (lf 120409073868947) (lf 15301640259) (lf 120409073868947) (lf 120409073868947)) (lf 1581247) (lf 15101321425) (lf 3211553)) (node (lf 12013854883) (lf 1679555) (lf 7047274569) (lf 3490135))) (node (node (node (lf 92918464454789) (lf 1105999) (lf 92918464454789) (lf 92918464454789)) (lf 97318390292645) (lf 103367511432038939215151174) (lf 2023651)) (node (node (lf 117108257235077) (lf 102266124582956) (lf 117108257235077) (lf 117108257235077)) (lf 1531963) (lf 6510321749) (lf 17114718399)) (node (node (lf 8117414157133615939732) (lf 139651399532616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 55530505183301) (lf 15772475619) (lf 3391797)) (node (lf 6778298373) (lf 14832738501) (lf 136904835670185) (lf 3342691)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (lf 6912598055) (lf 6510223377) (lf 893029)) (node (node (lf 1302673) (lf 12886147096) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 48933972287513) (lf 17114783975)) (node (node (lf 963857191810515078) (lf 117660227125306) (lf 963857191810515078) (lf 963857191810515078)) (lf 4094124061) (lf 69825498701911) (lf 3547567)) (node (node (lf 12819095703) (lf 123159664394326) (lf 12819095703) (lf 12819095703)) (lf 8412634141899923931268) (lf 1062977070778040484) (lf 3227975))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (lf 57727112224777) (lf 14698602707) (lf 8523735143)) (node (node (lf 5436219409) (lf 12886179868) (lf 5436219409) (lf 5436219409)) (lf 3288670225) (lf 136903762026649) (lf 8523833451)) (node (node (lf 1269787) (lf 2031808) (lf 1269787) (lf 1269787)) (lf 8523341871) (lf 9371950412022486253726) (lf 3408153)) (node (lf 106113677893777) (lf 99135754527523827993837576) (lf 128108608413863) (lf 3227987))) (node (node (node (lf 1122313) (lf 11275395112) (lf 1122313) (lf 1122313)) (lf 102816082665643) (lf 117112149942421) (lf 1657385143260479536)) (node (node (lf 12013707411) (lf 11274838056) (lf 12013707411) (lf 12013707411)) (lf 4228177943) (lf 14967070931) (lf 208914457788476)) (node (node (lf 10478164998020239958042) (lf 2031683) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 1581217) (lf 15101206689) (lf 3408169)) (node (lf 1351717) (lf 1925315) (lf 7047258153) (lf 3211615))) (node (node (node (lf 110512261177481) (lf 14362001415) (lf 110512261177481) (lf 110512261177481)) (lf 130303739125925) (lf 122609976533143) (lf 2056403)) (node (node (lf 954846693886673028) (lf 109962706092076) (lf 954846693886673028) (lf 954846693886673028)) (lf 105015911276715) (lf 6241820749) (lf 17114800321)) (node (node (lf 1302559) (lf 14362992726) (lf 1302559) (lf 1302559)) (lf 55531042086981) (lf 1876069) (lf 3522869)) (node (lf 95119098552453) (lf 14832738445) (lf 1925227) (lf 3457381)))) (node (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 941365585509941392) (lf 892973)) (node (node (lf 1433759) (lf 10201194520) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 136903762043093) (lf 136905775456473)) (node (node (lf 1261056275853262856) (lf 16644522042) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 4094009373) (lf 69825364418591) (lf 3293453)) (node (node (lf 53328528793625) (lf 139652339056726) (lf 53328528793625) (lf 53328528793625)) (lf 56630687899719) (lf 1062977070777794724) (lf 3408201))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331929608) (lf 1744981) (lf 140203773485287)) (node (node (lf 10805715081) (lf 10469629980) (lf 10805715081) (lf 10805715081)) (lf 106114751766697) (lf 9150593986187843141784) (lf 17114816731)) (node (node (lf 10404369013426501156891) (lf 1695811) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115691405471) (lf 53332555800657) (lf 3522841)) (node (lf 8265006124671624741008) (lf 119310502125705) (lf 8781695141208057757862) (lf 3391829))) (node (node (node (lf 40134925950981) (lf 12483354682) (lf 40134925950981) (lf 40134925950981)) (lf 129205167038635) (lf 990910679573217428) (lf 1007735)) (node (node (lf 12013756563) (lf 13892911144) (lf 12013756563) (lf 12013756563)) (lf 170432221462550) (lf 16846119067) (lf 14093884496544902529118)) (node (node (lf 121506840682651) (lf 13422420040) (lf 121506840682651) (lf 121506840682651)) (lf 680003) (lf 7181475939) (lf 3195179)) (node (lf 6778298403) (lf 6241755205) (lf 128108608659657) (lf 3375457))) (node (node (node (lf 7379454313395251101828) (lf 15301640199) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 6936768500368374268044) (lf 9076770979996205891734) (lf 1728691)) (node (node (lf 47830433718291) (lf 123156845821996) (lf 47830433718291) (lf 47830433718291)) (lf 102816351084699) (lf 123709890978005) (lf 17047486656)) (node (node (lf 2080595991) (lf 15435874383) (lf 2080595991) (lf 2080595991)) (lf 97926681079912863791333380) (lf 57731139018789) (lf 3473719)) (node (lf 774711505958748292) (lf 647239) (lf 16040960235) (lf 3408231)))) (node (node (node (node (lf 1089541) (lf 3539315) (lf 1089541) (lf 1089541)) (lf 1035923583015338118) (lf 6107603027) (lf 130307497500845)) (node (node (lf 1140957193) (lf 123155503644696) (lf 1140957193) (lf 1140957193)) (lf 16040452263) (lf 136903762043081) (lf 2040041)) (node (node (lf 10805780631) (lf 13423345736) (lf 10805780631) (lf 10805780631)) (lf 106115557073053) (lf 140202833862875) (lf 3260687)) (node (node (lf 10625473221738958618640) (lf 139653010145376) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 127008023060679) (lf 61029808136231) (lf 3539273))) (node (node (node (lf 73735) (lf 3473791) (lf 73735) (lf 73735)) (lf 11342766217) (lf 12544200349672429731908) (lf 1144045712696787118)) (node (node (lf 14027202705) (lf 123155772080156) (lf 14027202705) (lf 14027202705)) (lf 12550824099) (lf 6241869907) (lf 1144052309766652090)) (node (node (lf 102814874558611) (lf 14362001475) (lf 102814874558611) (lf 102814874558611)) (lf 140200551866543) (lf 12986944728738600452128) (lf 3326235)) (node (lf 11476967587) (lf 8560262138234951729288) (lf 1908841) (lf 3539285))) (node (node (node (lf 40134926082057) (lf 1597575) (lf 40134926082057) (lf 40134926082057)) (lf 1053944579064422562) (lf 1761367) (lf 1007699)) (node (node (lf 117108257235091) (lf 125355600674856) (lf 117108257235091) (lf 117108257235091)) (lf 16711688345) (lf 6510321755) (lf 14093884494345342271550)) (node (node (lf 121506572181645) (lf 123158724870216) (lf 121506572181645) (lf 121506572181645)) (lf 1728707) (lf 106993846205060452603936802) (lf 3178801)) (node (lf 6778331173) (lf 100344827939109294114897932) (lf 128108608430249) (lf 3490145))) (node (node (node (lf 86321394720901) (lf 2031623) (lf 86321394720901) (lf 86321394720901)) (lf 8707709974640019669132) (lf 53332287348821) (lf 8523800663)) (node (node (lf 2080563219) (lf 139649520484396) (lf 2080563219) (lf 2080563219)) (lf 9224227824150620029082) (lf 123709890928797) (lf 3252619)) (node (node (lf 6375596055) (lf 17046683727) (lf 6375596055) (lf 6375596055)) (lf 125908377215173) (lf 13134550210374361710628) (lf 3277119)) (node (lf 1026915284316102788) (lf 1695943) (lf 16846282987) (lf 3539303))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375473) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003282983) (lf 6510223433) (lf 7315742821)) (node (node (lf 112711552966797) (lf 92369177608216) (lf 112711552966797) (lf 112711552966797)) (lf 7449485359) (lf 48934106505241) (lf 17114800375)) (node (node (lf 118208171548823) (lf 12482895930) (lf 118208171548823) (lf 118208171548823)) (lf 4094124061) (lf 1826911) (lf 3482023)) (node (node (lf 10671579287) (lf 126458065109076) (lf 10671579287) (lf 10671579287)) (lf 125907840311429) (lf 130307766132901) (lf 3195205))) (node (node (node (lf 9592613182895642705925) (lf 3375485) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 57727649128487) (lf 14430150867) (lf 1957999)) (node (node (lf 5435957257) (lf 92369446043676) (lf 5435957257) (lf 5435957257)) (lf 3288719401) (lf 123709622493337) (lf 1007723)) (node (node (lf 14563877013) (lf 15033958496) (lf 14563877013) (lf 14563877013)) (lf 8523341883) (lf 140202699579551) (lf 3490067)) (node (node (lf 88521223381137) (lf 139653412798566) (lf 88521223381137) (lf 88521223381137)) (lf 40136939708425) (lf 108203214782563847118569510) (lf 3342667))) (node (node (node (lf 1237127) (lf 10469212167) (lf 1237127) (lf 1237127)) (lf 10994736874783114616866) (lf 119311307530437) (lf 7315726417)) (node (node (lf 1234031379621265427) (lf 94569274638376) (lf 1234031379621265427) (lf 1234031379621265427)) (lf 2523172) (lf 14832853203) (lf 208915397443644)) (node (node (lf 981871590655615122) (lf 15302418532) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953575585) (lf 15101321377) (lf 3227943)) (node (lf 12013887651) (lf 1794253) (lf 7047274537) (lf 3539287))) (node (node (node (lf 110511187370117) (lf 1695879) (lf 110511187370117) (lf 110511187370117)) (lf 97318390292621) (lf 103367511432038939215151126) (lf 2023635)) (node (node (lf 117108525670533) (lf 12886310956) (lf 117108525670533) (lf 117108525670533)) (lf 11585104751533025091626) (lf 53332555767837) (lf 17114587327)) (node (node (lf 8117414157133615939724) (lf 14227767375) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 55531042054213) (lf 15504007331) (lf 3424565)) (node (lf 95119098552483) (lf 15906480325) (lf 1049465172316979368) (lf 3375461)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (lf 88859811084653856798556166) (lf 123709085556937) (lf 7315693645)) (node (node (lf 1433745) (lf 10201096216) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 53332287234073) (lf 17114783959)) (node (node (lf 1253401) (lf 123157785346106) (lf 1253401) (lf 1253401)) (lf 4094009373) (lf 53332690001951) (lf 3383707)) (node (node (lf 14966579351) (lf 125358687682646) (lf 14966579351) (lf 14966579351)) (lf 8412670170696942895236) (lf 8707908163813707907236) (lf 3293511))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (lf 10920688686960707141640) (lf 14430134419) (lf 7449927727)) (node (node (lf 9731940489) (lf 10469531676) (lf 9731940489) (lf 9731940489)) (lf 11215841098488869093392) (lf 136904298930377) (lf 8523833435)) (node (node (lf 32437539397651) (lf 17047224446) (lf 32437539397651) (lf 32437539397651)) (lf 8523341855) (lf 1843297) (lf 3424537)) (node (lf 123705863938193) (lf 99135754527527676485877768) (lf 131407143526599) (lf 3277139))) (node (node (node (lf 22541129293829) (lf 11543085063) (lf 22541129293829) (lf 22541129293829)) (lf 129204361732267) (lf 121510599237829) (lf 1657385143260282928)) (node (node (lf 14161191059) (lf 13087604776) (lf 14161191059) (lf 14161191059)) (lf 7986470951) (lf 16846151899) (lf 2089087)) (node (node (lf 10478164998020239958028) (lf 2031811) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 12953460897) (lf 8302034753247350751392) (lf 3424553)) (node (lf 2751766563) (lf 1925339) (lf 57731139051561) (lf 3244383))) (node (node (node (lf 110512261243017) (lf 14362402902) (lf 110512261243017) (lf 110512261243017)) (lf 130303739125901) (lf 9076798002144061571270) (lf 2056371)) (node (node (lf 954848893111279748) (lf 13892943916) (lf 954848893111279748) (lf 954848893111279748)) (lf 105015911211163) (lf 6241820701) (lf 17114603713)) (node (node (lf 2214846487) (lf 15033172047) (lf 2214846487) (lf 2214846487)) (lf 46734412128261) (lf 55531981545509) (lf 3359031)) (node (lf 125905692598437) (lf 8707854109071898083468) (lf 7315742763) (lf 3506533)))) (node (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (lf 127005338427555) (lf 1008921229322190992) (lf 7315693645)) (node (node (lf 1695919) (lf 13892780056) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 119311441764505) (lf 16712130793)) (node (node (lf 10330573015638421454856) (lf 139650460008506) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 106115557187757) (lf 105784551419033653416149022) (lf 3162383)) (node (node (lf 53328528777241) (lf 125359358771296) (lf 53328528777241) (lf 53328528777241)) (lf 98530627489893313900199942) (lf 1892455) (lf 3424585))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331913224) (lf 51133264076883) (lf 140203773452463)) (node (node (lf 11879456905) (lf 13892812828) (lf 11879456905) (lf 11879456905)) (lf 97318390276241) (lf 9150593986187708924056) (lf 17114816699)) (node (node (lf 10404369013426501148690) (lf 1695939) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 140200686117051) (lf 53332555735073) (lf 3162395)) (node (lf 1335331) (lf 8560262142083443769540) (lf 9076843046387410583718) (lf 3424597))) (node (node (node (lf 22541666230281) (lf 1572871) (lf 22541666230281) (lf 22541666230281)) (lf 129205167055019) (lf 972894631594852500) (lf 974947)) (node (node (lf 14161240211) (lf 116559507521576) (lf 14161240211) (lf 14161240211)) (lf 1396180759831953430) (lf 9224371956933029675162) (lf 14093884496544902529086)) (node (node (lf 86322065875085) (lf 13893173320) (lf 86322065875085) (lf 86322065875085)) (lf 811075) (lf 6778806307) (lf 3309867)) (node (lf 3020234789) (lf 7315497029) (lf 128108608659625) (lf 3408225))) (node (node (node (lf 7379454317793297612932) (lf 15301927012) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8707709976289488486564) (lf 9076798002144061472918) (lf 1126035161941164210)) (node (node (lf 2080579607) (lf 125355869110316) (lf 2080579607) (lf 2080579607)) (lf 138001260044443) (lf 123709890977949) (lf 3162371)) (node (node (lf 4228112411) (lf 15436734566) (lf 4228112411) (lf 4228112411)) (lf 117111747322053) (lf 59930162274341) (lf 3506487)) (node (lf 1026915284316102818) (lf 778319) (lf 15906726115) (lf 3424615)))) (node (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 5704933395) (lf 130307833233612)) (node (node (lf 2214731789) (lf 125354526933016) (lf 2214731789) (lf 2214731789)) (lf 16040583343) (lf 119311441666201) (lf 2040025)) (node (node (lf 10268893321) (lf 1572943) (lf 10268893321) (lf 10268893321)) (lf 105565801250972) (lf 123710025195679) (lf 3293455)) (node (node (lf 10625756950164884652048) (lf 126459138850916) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 7896134315035445444742) (lf 65427854647335) (lf 3195211))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (lf 15637749925) (lf 1531274456747122770) (lf 1144045712428351662)) (node (node (lf 7674638256168252833928) (lf 125354795368476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824083) (lf 6241869851) (lf 8255283261)) (node (node (lf 120407060603027) (lf 14362894422) (lf 120407060603027) (lf 120407060603027)) (lf 140200551866527) (lf 12986944728738332016672) (lf 3490077)) (node (lf 12013838499) (lf 8560262142083443769480) (lf 7047274597) (lf 3359063))) (node (node (node (lf 79790579942186610048679940) (lf 13422362631) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1417261) (lf 48934106488855) (lf 811091)) (node (node (lf 117108525670547) (lf 126455112319016) (lf 117108525670547) (lf 117108525670547)) (lf 16711491737) (lf 6241869909) (lf 17114816751)) (node (node (lf 121508719730837) (lf 125357748158536) (lf 121508719730837) (lf 121508719730837)) (lf 1859779) (lf 15504023779) (lf 3211569)) (node (lf 55528088969221) (lf 14027432133) (lf 136904835899593) (lf 3514795))) (node (node (node (lf 95117487743109) (lf 2031751) (lf 95117487743109) (lf 95117487743109)) (lf 8707709976289488437388) (lf 48934106603593) (lf 1040503)) (node (node (lf 5838659603) (lf 12886425658) (lf 5838659603) (lf 5838659603)) (lf 9224227824150619963546) (lf 123709890863261) (lf 3285391)) (node (node (lf 6375858207) (lf 17047347326) (lf 6375858207) (lf 6375858207)) (lf 117111478853765) (lf 13134568224772871192612) (lf 3326271)) (node (lf 1368103) (lf 1827023) (lf 16040943787) (lf 3359083))))) (node (node (node (node (node (lf 1106053) (lf 3408241) (lf 1106053) (lf 1106053)) (lf 6912548903) (lf 53331750363153) (lf 893035)) (node (node (lf 9961593105864873607174) (lf 94568200896536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243499) (lf 53332287332425) (lf 16712130791)) (node (node (lf 711652314142883974) (lf 13893058618) (lf 711652314142883974) (lf 711652314142883974)) (lf 499771) (lf 53332690034775) (lf 3490053)) (node (node (lf 12819095707) (lf 16644735060) (lf 12819095707) (lf 12819095707)) (lf 125908377182341) (lf 128108474179749) (lf 3227973))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (lf 57727112241161) (lf 14698586323) (lf 7449960551)) (node (node (lf 3288604689) (lf 94568469331996) (lf 3288604689) (lf 3288604689)) (lf 26941055115281) (lf 136903762026697) (lf 1007707)) (node (node (lf 10805780617) (lf 15302393956) (lf 10805780617) (lf 10805780617)) (lf 69823216705583) (lf 8265145767599913156766) (lf 3227927)) (node (node (lf 106113677893785) (lf 17047683198) (lf 106113677893785) (lf 106113677893785)) (lf 99135754527527676485877828) (lf 135805726957799) (lf 3490125))) (node (node (node (lf 1368199) (lf 10470088732) (lf 1368199) (lf 1368199)) (lf 10994736881380318601250) (lf 119311307530389) (lf 7315529777)) (node (node (lf 10134659219) (lf 102265856147496) (lf 10134659219) (lf 10134659219)) (lf 20670021668) (lf 16846135515) (lf 208915397312572)) (node (node (lf 981886983952621714) (lf 15435874371) (lf 981886983952621714) (lf 981886983952621714)) (lf 1581245) (lf 15101305049) (lf 3309863)) (node (lf 15235113123) (lf 1925325) (lf 57731273269289) (lf 3490139))) (node (node (node (lf 110512261111941) (lf 14227767303) (lf 110512261111941) (lf 110512261111941)) (lf 103915460059301) (lf 103367511405016791359471638) (lf 2023603)) (node (node (lf 702645114753925252) (lf 11543273516) (lf 702645114753925252) (lf 702645114753925252)) (lf 11585104751533025091610) (lf 6510321741) (lf 9408965512754617893054)) (node (node (lf 8117414155484147122316) (lf 14228774996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 46734143692805) (lf 15772442787) (lf 3473717)) (node (lf 125905424130211) (lf 13758931085) (lf 1117020816129196200) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (lf 96218610196643) (lf 123709085524113) (lf 7315693613)) (node (node (lf 1302663) (lf 13087473688) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 123709622509781) (lf 16577781975)) (node (node (lf 1261025489527685128) (lf 125356808634426) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 499757) (lf 69825498701855) (lf 3178761)) (node (node (lf 8191210140627843104918) (lf 126458199326806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8412670172895966150788) (lf 1044961022799544484) (lf 3342663))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331929636) (lf 14698569875) (lf 8523735087)) (node (node (lf 10805715085) (lf 13087506460) (lf 10805715085) (lf 10805715085)) (lf 97318524526761) (lf 136904298930329) (lf 8523833403)) (node (node (lf 50031738724379) (lf 13422362691) (lf 50031738724379) (lf 50031738724379)) (lf 11732696719070832476190) (lf 53332690051161) (lf 3473689)) (node (lf 123708011454621) (lf 99135754527527676485861384) (lf 9076870068535266394310) (lf 3342675))) (node (node (node (lf 22541666164741) (lf 11543830572) (lf 22541666164741) (lf 22541666164741)) (lf 102815948431523) (lf 119311307415701) (lf 1657385142991847472)) (node (node (lf 10403111059) (lf 109962437656616) (lf 10403111059) (lf 10403111059)) (lf 170432221659174) (lf 14967070875) (lf 69827243663423)) (node (node (lf 88521223397525) (lf 17046683715) (lf 88521223397525) (lf 88521223397525)) (lf 565315) (lf 1859683) (lf 3457321)) (node (lf 55528088969251) (lf 1053962173398220994) (lf 7047028777) (lf 3277151))) (node (node (node (lf 6198790635083801870468) (lf 15033171975) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 130304007577765) (lf 8191327264458147414166) (lf 1859795)) (node (node (lf 1237015) (lf 116559775957036) (lf 1237015) (lf 1237015)) (lf 138001528610987) (lf 6241755165) (lf 16711950529)) (node (node (lf 4228128799) (lf 15034081376) (lf 4228128799) (lf 4228128799)) (lf 55531042021381) (lf 59930430971973) (lf 3408183)) (node (lf 125905424130181) (lf 1695823) (lf 7449960547) (lf 3539301)))) (node (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (lf 783718705347707014) (lf 1728595) (lf 7315693613)) (node (node (lf 927837191354318982) (lf 116558433779736) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 123709622509769) (lf 16712130777)) (node (node (lf 1261056276323049480) (lf 1572931) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 106115557187741) (lf 105785658223678075989245982) (lf 3211535)) (node (node (lf 53328528777233) (lf 126458870415456) (lf 53328528777233) (lf 53328528777233)) (lf 98531217785703672605851654) (lf 61029942616103) (lf 3457353))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11342766245) (lf 51132995625029) (lf 1144045712696983758)) (node (node (lf 14026940553) (lf 116558702215196) (lf 14026940553) (lf 14026940553)) (lf 106114751766673) (lf 1794139) (lf 16846250171)) (node (node (lf 102815008792731) (lf 14227767363) (lf 102815008792731) (lf 102815008792731)) (lf 140200686117039) (lf 12986944728738600517712) (lf 3244315)) (node (lf 2617548835) (lf 7969930299079227113608) (lf 9076870068535266164902) (lf 3473749))) (node (node (node (lf 40133852274697) (lf 1572999) (lf 40133852274697) (lf 40133852274697)) (lf 129205167022243) (lf 990909030104334484) (lf 974931)) (node (node (lf 7748434236364146507923) (lf 117659019165736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953395353) (lf 1810525) (lf 14093884496544902398014)) (node (node (lf 121506572230805) (lf 116561655005256) (lf 121506572230805) (lf 121506572230805)) (lf 1614019) (lf 7181492323) (lf 3326251)) (node (lf 24741763391493) (lf 7315628109) (lf 136904835915977) (lf 3440993))) (node (node (node (lf 7379454317793767399558) (lf 15435874311) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8707655931444491223180) (lf 9076798001593970114710) (lf 2023543)) (node (node (lf 47830836387863) (lf 126455380754476) (lf 47830836387863) (lf 47830836387863)) (lf 7010609527555859234970) (lf 121510733455517) (lf 3195139)) (node (node (lf 6375596059) (lf 2031695) (lf 6375596059) (lf 6375596059)) (lf 125907840344261) (lf 13134568226422340206660) (lf 3522871)) (node (lf 1026913085091496068) (lf 909391) (lf 16846266603) (lf 3457383)))) (node (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 6107619411) (lf 130307833233580)) (node (node (lf 3288473613) (lf 126454038577176) (lf 3288473613) (lf 3288473613)) (lf 8781505959783715651750) (lf 136903762043033) (lf 16712016089)) (node (node (lf 14563877015) (lf 1695936) (lf 14563877015) (lf 14563877015)) (lf 1564735) (lf 140202833862871) (lf 3326223)) (node (node (lf 88521357631641) (lf 16644866148) (lf 88521357631641) (lf 88521357631641)) (lf 8486430125394151096454) (lf 108203214782563847118798918) (lf 3244363))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (lf 8560081976655523119240) (lf 1531272257522516036) (lf 7449976913)) (node (node (lf 1204243) (lf 126454307012636) (lf 1204243) (lf 1204243)) (lf 102266595197074) (lf 6376087635) (lf 8255152189)) (node (node (lf 120409073885339) (lf 15033172035) (lf 120409073885339) (lf 120409073885339)) (lf 1144019871287591070) (lf 12986944727638820388896) (lf 3522847)) (node (lf 15235063971) (lf 8560262142083443753096) (lf 57731273498697) (lf 3408215))) (node (node (node (lf 79791760533807327459983364) (lf 13422878792) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 90673421238057828838834188) (lf 52232641372183) (lf 1666398940256026706)) (node (node (lf 86321931657349) (lf 16644374568) (lf 86321931657349) (lf 86321931657349)) (lf 12886278296) (lf 6241869853) (lf 17114816735)) (node (node (lf 6936696433977169445004) (lf 126457259802696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1613893) (lf 15772459235) (lf 3309873)) (node (lf 3020201989) (lf 14832771277) (lf 136904835899561) (lf 3539297))) (node (node (node (lf 95118293082253) (lf 17046683655) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 48934106603545) (lf 7986798679)) (node (node (lf 5838725143) (lf 12482797626) (lf 5838725143) (lf 5838725143)) (lf 9224218816401005428890) (lf 121510330736797) (lf 3326211)) (node (node (lf 86441664369572614550798358) (lf 117661971955796) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 125907571875973) (lf 13134568226422339960868) (lf 3350935)) (node (lf 2751782947) (lf 1958095) (lf 15772442795) (lf 3211631))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x164a2c6c1ed0aba16325adc41908791d96351876496b31314261846c96af0f8c1ef83b496ab18945054b5383c2075446d4b518d8e196c21d4b4f8832119a5a6c3cd0a012d2e2028650969315742d74a9f8cae2cca4d8c7650585240635a890113611d963b28a9f0d8d2d1e077850508e1283e2828765141e1b4a5a2c5fd04b12d0e0f2824f04e52d0612781c8967f04ec0b14b3d860e0b1a59dc6a30dad2ce603f81a502d11bd641086f500091e1e40e8786966f03e40894b3581e2044a523c68b0aca19d23e0ca470f8104862398475085614a2059c0b3004e04840374b3385862cc64f8843c965f0d944d04b2d88ae116421284b296571aa4594c4e90d8d1e963d283c0964f12245914b2583b6172c11a49f38912045c3b1c9f30ec52b8e2a885c1157e2b8c2bc4b23822e2c864fa82c2963f19942284b1d884a12442294b1b880e0eb21d9c471076611da58cc30714d92c5e33785b8962b01b41dd4b1389c610f2588c65b08792c3e07a80f1138d2c360ed82c495c30c1c16147b38f660eac414879294a70d9457047638ec60b123a7ca530e9d2c2e3dc843c96131b14583ca1b0ca12c1607c8b038d060b42580c5df0b1d2bfe15b82b1012d1d6e156875b010d2bf63f5857695f7065429f4a638d861fae53187ea8e5b1cb440f87d715d312345744ad3891a2b4a57cc60b0d891cce40f872c8e171c2c39947178e2e021a57bc9b50f252bd62a8859e95e70b644964af191462bbe49682db134d26de0c481468e1b1c3434180f9136d2bb6042827a8e0b1c143a74aeb8206035a3a6c81f0e992ba6202853e8f3f1e7c1e04ae793e61eca572c57f15c71f9c3a54ae18aa215da56fc53102212b761b285c90afd2b6e243836508852b6616d88a295a706545694ad786be110a56ac48b15a7016c08b4ad18baa162a567c3770b111f261c0859083af075c11a47a18f921bf61e086fd0f412b36042827c9597080c19082ce8e631f743984ac986fe163a381c7650ece1c0c382882b0fd61b2432c8578955f15742ea8aae958f173c20283ac958b1574347839b0ba616d254dc6870bae2a6a561c681040e0b3a560c5790cb21b1255fc5c1040e08ba3dec2070b8e08c20fdc8350f7907d60fa800b03f52af618782c08ef71c6c401877a95770e042284ab98aba0dec2e9858e956f07bc1c3858e956b1464215846c9567072c1604ab193aa2a9a557c1e70b1520ce41988350ec12ab60718454955718ac28586d8955315442bc4aa78d461b12552c30715470b1c550c9d50d892a7e40f882a953b17cc31d829d052e0be254dc39b14e219bc2da4a998312133c2944a978832119236dc3ab014a0e9a36cc6db0ca61b6254ac9c3058129ae0ed899e8353069c0d489248f7320ac3dac81f0f691c263b287690e061c2441587b914d52a4e33e832505a12a461bd8588951f18ac3244a8d873611da3cec79d07811cf6384873c95170cec19e809695130c944964a87849e0bfa52bc33114ad2a1628586d694ef0bec17f818314ed2a0e1578096950312a4070812894ff19bc2294a7d94262092513c4e30a7d1fc651387f094f727c421f4a79857a0aec00c4a77852a025a53ac55d0b1129ce52883bb077a0ddc20a4a7187361a3c2394a6f8d46185c3624a6d8d521b1a535c4410cb61b1a534c6870d120e8252eca5d1491299e331858a94cb198417d4a63901a20b2530c37b0b1d083e0f282af041e08fa52fc76b058929761de83bb06ea105252dc01914b30d5c1ac83ba94af0ccc04b4a55851e060c04b4a538e0a1d9a528c3f907f60ef23acc80d0eb1293e40387e790521f9a526c33505f5292e213845294930ef41dd83dd071d291e38187d6946319bc2b08a3108a9291620c843e94871a342384a1f943e1eca520c2d9114128fe16d88de8ea7208c3a949399272006251eca3b11be0b6c4644a3b85ba28e616b892a946f19bc2284a3590d2259c04b4a33896212a44c34a3181b600623f4c81f0fd128be3698a2d94261f4a515c6710b1d28a64e48748944f20d44024a25864a1b5a3b6c76d106a1ca2511c08707821c5c411879c888b19bc222858e8fb71f743ed4a218a72209e4138a1f90521f5250ec42508e5286e4e788069433284c40247f5903e1fd23bbc70b0eed285e2ef858a942b1f94509c835106528463fa8a0f903e20e2506c185019e041a505c5050da528262128470940f20e43b8c81f0ee1281641c8a03903e1f02500c4270ce927fe0c384d493fb081c2d049fb85861dae385876a93f3109423649f7822627d63b189f390521caa4f8c9d30ed127be06d842908a5204e409865e93db021c030871510421c3a4f5c68105a527a626b86c293cf01fc13e471f8f1e1c0604387010e3d279603f809693c7075416049e1861e078416049df8382086a4eec2d9119d276e1af843e93b3076c16049d7858627564dd882a93a71c243dc49d1809602f212dc27d04f206ec12d49cf9052209a4e6c42f0ce9272e41a87f0939320d43b649c7800a021c37b88230e2d1bee00286f98df61be24e2c57913871d9c4e0c80d0fd526fe41487b2937b00141e086f9103a1e7a4ddc7030ec926e635486c4936f1db416849b590521d8a3adc71510421d6a4d9c31905da09e24d8c6b10d660f3a4d7c1ad0346025a1e5c3cb003126b634180f90906119a4d5c20b0c5a16824d4c37b08a1) (ReplayFast.packedGroup 6 0x1da43b387310f321c142448bd100b6173c56a8231158e064c1018ba097af205c56f843c97ab175c2d84bad801a2eb249cc93905892f4e284850f14452f4602a8199022d2f3e02d85cf04692c5e58b8476979b045c0888055161d2f2e02782308e33107407887188f5b00343d64bc9883a10f25e3c017002a00343fb4bc58ea21e6a5e1cbbd158d2f0633e82030c5e2efe1678a070da92eee23784730dc22eea5dec7970e5d2eee33785ae9773100c51147ad802a005c3d64aa5960a0b3c1688aa512152ede1cd83b6976b016c56347d1802e00543e84bb380b612345634829802e20a25d8c50914452ea61018ba8975f1f3c28a4bad802e00543fe4bab81f2248a5d4c1ff161d2e9e3ba87ab08cd2e963288ba38e9a20225d0c3f30e3e0e625cfc6870d12263a5cec5d10aba2e562c7858b16f30f941c44aa581de07f45344a9b8cfa0b3a53cc68b0c6616ba532c8d11196271a067c185019e042a52ec31900fe09ca52cc66b08a5293631985630c01277e1c380350c3a09f24a8c24f170a005a4a6c2bd16f200524a4c2bd16ce13fc09d80150d6e0bea4a2c40f01792506168893d858624e64da876e926b1ae426a493188de11c4347839e9233157c33a48e9857a0aec1e448cd919a2dfc13c83e708ad23361f483e508ad22be35a82f8911f018c05e48718d6a2932434c31505620adc42d48658cce299242dca57012e04dc17b485785760bfa423c66b08a920d633984568b6f22940ed88bc8b6716cc33185b69053005440a48238ce60aec410c35708ad1dfe125824f0efe025a40fc91f04a6003448f824f04a600543fb481d94e6296240dc31914f120663548aa4902f1a0c54d401990e20062405c84310151ff643e87fc8fef215c3fb481590d224e23f0c86d0fc11f7643c87dc8fa3211c3e847c790ea1f1a3e1c8810f851ebe42587ae8f5b213c3d6479d90be1e721e7c865079d0d6602483588dc70a74371441387f6104a406c04713bd0e861fd83a0873b0fec1ce439f87f60e7a3bfc8650efd0e661f98398872f0fcc1cb439587e60e521ccc35107310e5e1a88396872b0d441ca43cf90b60f3a00bc017079d003600683ce802b00541e7401992820062405c88f00311ff64a680188fef246400c47e1927a00623eec94900311f4645780188f8f251400c47c392a200623d7c8cd00311eb647480188f3b24c400c477f926a00621e4c3c900310d661ac801886b70d6c00c43c3878600621abc35700310d761ae8018800b1dfc002477d8efe1df23abc77f0ead1cee3bf873a87831f441e040878fa2021a389c7d10e251e363e8878c884720742114745903a1d12393c81d0e4d1e2e40e878a8e3b208c38e478590461e7237bc8230ded1e0641187848e0f2084383473590421cd20bfc78102fd1d463c087508e7f207c39f4795903e1e52392c8290e4913063ee84c087b71f741ed47158fba1c52012c7dd00491eae3ee87c28f331f743cc47a9901a202a3d3c80d0fed1e5e40687968be320d42f84719906a1c6232fc8190cbd1e8e40d865e8e7f205c32f4725902a197a2f8c7fd0be1156e3f0855a89831f1c26044238f56108a391c7af08451c863d684228e3b1ea421143db8f4e0f6a1e0c7a3078105fe39f817e818b1c8c06247198e42031238ac7250189021e38e80868e0f1c5404346ff8e32021a012c7070049001637f80048dc71b8c2f9863a94b3296452e4a79879229e2587c03d161d2a761ff8a9c94630d745184a4994b229224f6c03b13d92a6e23f8b9493571a044d5458d8baa1632534c49b1535083601f820c88470d4c211455b86aa156a1b9c34f06e518c61fb86308a2f0fd428b451587ea14521b8c34f06e1018601d806080bf00ec02f405d807601721ccc04107310e5e0208396872b01041ca4101807a0402209c35914d10e261ab838880e7010c039406f808601ba038c04300e101de021807687f30fe4209441587f21052208c3f90821042e022810a820f011408349df8526277a10cc047043118e61ff8638842f011c10b421b808e086a294c3fd0a5110c61ad843087170d5c1c5438d86ae0e3231bc3ff0c6d18ee1ff863a8c7b0ffc31e456986ba15a2295c3fd0a55149e1fe852687430d641d0439d86b20e721cfc359073d0426022810880eb010c03a4b45852e2d12059c04301652a661fe8a98941b01145064b9b8c562e662a885a0972f1a3c1cd85ae972b106407c8464962b0e6c58a466d8cda021a5c9c4ed16e12e4620186488def1bdc0024b8f840e08c25c6c6490ca218a41558a229717094413a4a5590561b123bcc8350ef102e605c8a5497130f8405e4813906a204a3f1c0050ab61bfc3bf87e2970f093c17c4b858d6e0be239bc25103911be609880050df21cda5c1c4710cde16c25c0c50508d92dfe1f483eb04f12df658586c696f70c645bcc6b704a60be25bbc311060e22a2289c5130a22288a3a0c741010d2dd6043819b0e831c54410874096e707b42c94b71862226c223ac2070c561692237c46f0cca11d25b7c6a30d8d200e077804b02511dee15282ab0e370cbc3bd80868cdb200c38d42fd88160aac32742f785fa19b417b4b6d84fa180c3614b6b83b623d25b4c3e90a0129e62648b6702be020c53c4b67898e132417d4b65921a2454285890a871f0d5c1c74b63858a2d863a7822e96bf040c2384b5d8c06)) (q (ReplayFast.packedGroup 6 0x29ea2f8c5cb03b608ba121c2430be1107e20f85110cf618ac1c98a049a5b1714316864e9a57181c35286c49a531bac48a8b651a4f1a8c31586d29a4b2f4408b81931a4718bc3148a229a4310645894a2194421b1a68fc4050b862a3a63ecc7d075d34761818c8e97b701642048d1b17b6193a508ca110b49346e2e183930759346636188270a6d345e3e0846295eb16f433c862b15e92e6e2de8b9a9a2b016c34082070f7a1db40ec8d13839a2c3a688c35f0aed343e32c86c69a1b101429e4d0b88e611b40c68cf5818e041a3bac7750ee21eac41c8cf49a130e8424d839e9a0f2fa4678ccf10b11341650f843a9a031aac6804c138832118a302c6051825340e21284509a031ab45114cff8a162f4c5d08363074d33f6077846e99f719742cf4cf98d5a1b4a67bc37d15592ee62058bb897eb076c5fa4cf588ca196c5424cf3872211a2678c035071133be5eb82c299db10142e7864e8fe31fc42cf4ceb8b3e1fe43fa87ab1072118c076c65b192103a6074800901d933a63b6811303fa1cac2da89b50aba2c34487476d85a61db40894ce7937e1efa672c9d30ee9338e3a78bce99c31d445e74cdf90261d8266ec69908a1336e2e282070c560b4c65485a099b326ac5874cd785b223f266ac1950221334e334858899a30f8c2c94ccf940e2f7a3ecc7970fb1333644482db11f9332e0f481f1079533262ae85b4998f03bc2828930998b19cc2294cc389521152660c30105f20c5c0a24cbf8e7e20aa65ec489162632ee4f882c299730c1c47e4cb78d12124c4fc4cb583c60b125c3c2bb170d32ce15e813b05f532c65828c81102d148e35c833d0a461b9a5ffc9b5058529ee0ed8bff0cba29ec1624bff83b62ffa38fc5a10b3e081438f4caf8e621f6c0888b470a711c7e38f8394995b13ec07084529957081c56185a519531e9c3b94ca788a2329622980330715328e068810a9943211c1f18a58993f107c21089bc8f03095c0e440f381ee03cc4e3471186e21e043884c9d86f6163c64dc66f08a931ee202848b00b6182c63d83650cb215dc5f983ae99331a8c315867914331b4c50c8648992f2a9c64aca1b0c95324e39987d6992319ec28586d2991f1b1450d8648991b182c0ed8aa2991727541604bf98cf607ec509846317f21b4a644c307190f0b0c642c9d51631320e34385b50b5e2b9e14d82168bdb10fc098cae70225030617380c105ca0b9c2f681310e761e925bcc5d116f12c2630982a9161132063d5877496f31a1c2ae85b50b5e18d410b800b03722fa45bc858e945f28bc29b4b0b883211fc2718b0b0d8531fe3da843c948b11fc5224c4f8b9e16545f48603189d31b624484e318da1b0a3d9c48b06a20d4c1a787b3087d31f63cb87b696b711fc5ad4c778912102c0cc8a26989f122c02d84e3080a31dc3618361104a20c4415882d105e1c2c3ca87a90fb62b5456386510c9214dc6278193054a2e8438b84190d06141c3c285ef102531ee244860b0b96016c1b28c7697d70c945f58c79940e2c1260ac4050b9e1b0c415882d105e1e543d487db158e19443248537054a0aac3158c1498ef138c2028c758d860ebc639c795105531c62448b1298df0c945618a0717cd0c8e19183210dfd31b641587b5088531ae4ad839b1315279e15b89e698d3141459d4c6782da05ec29c4c6582da044a631c5530aed318607a8c1898bf21144568a2298371e146198c1b144531763a080f50221316e19286d498b3064c07a81148f4318a436a44f18f4213c262bc2cb05cd31560b982e698a713ac628c6110d85313e1558c4d81521942625c3f107ea14da624c3f107ee19220e7c555039d0926124829e95af180c3608ad70b21311e2ae85d30b1531162158674951b1a3c54641d7809e075a621c2cf17520b42620c56106b930fe2b08590987b020c01b4c3b846a06dc1194c39810a0fb260cc32305a118366058c190c1a1e1261bc60d0c0a15d43d28005186b107421f482992ce20a2153c2a7046930ce196832b0e2d073e0e78578832f065c29f4c31845e00741194c2f86b60d7433a4c2d854a0a24146822f0aea192a615c2a50c9e19441458575045d30a620184e10a6d309e21e83d3087d30961a9834f087d308e34785d317c5308638387170f061bdc20e843d087e0f4c1b9474182de05c436b419d8e82067260fc3f707ea1b4a60ec35306aa204a193c6af064e306e31786d49833302c2bf836b0f0930464698c10982f18942d84c158a1e2e82609c60d0f3d30460068017002a1eba607c505181b18ac33c86d2981718142a9857889b3106c26c843c981318a4302864a980f0ddc2e98588980b10041f64c038cf62642600c09301160ae2414c00d10512ffe2bd8bfd94be1fba5e3c91f178d1f4600687d096d707545b5403b807a00ec0894bfb83aa2f3a5fcc3910c4a16ba5fbc0c902c92fd62a885c10af12fce3f3879297e303bc0894bef880a193c408870b15a9293e527864a97db0aa44724beb8d5e2a125f4c55d0ba2162a5f3c6af17bd2f962d785b5053618ea5f1c39b0aba2b142d7829b0c76085c2f981b90b1528163698a0508c52f862ae87970f52194432786030c4a16242d7835f07220e9a542c67b15092f7e33c862b0da92f7637f878b072d2f5e07c841909121d843b481fb0e62274c5eb4bdb8f2a20225ecc2c50ece1c1402d87bd058a) (ReplayFast.packedGroup 6 0x1fd43d5883901da1192675c5510b7a1682674c47f124533966728ce91302120c4bf4ce9891211fc4c54ce5912e226c23d889899b30384254845899af16ac1cf4ccd80560e3a635cc6b1136260446c899514f7122c2e68a7a9653002400981f6944313a451048b58d462ca23e8c8b50fa131e6682853698bb196c3694c4f872619ec240850b19d6196432e8a04988b016c246811685330a5414c81c8986f1acc3468c44985b005c00a800d079e0afc6174a0b94160b4a615cb110d85182635286090d89305621f865d0aed15d62ba8c37083610fa5f1c4050a6d2a9631585a089bf137c6a049f78dea1e0c1b847458e8a1bfa489c1d30df524160ed857e920706ac0d08096920315745628ae7172d23fe05180a50ca1231e05280a10a79214648983ab8756335c4634733884a124c22946d188fe03e44fb82c28d83023403843ab91fa24041d58911154a1744487860b199a1b042eb8903090a016c2dd80f90d06214447f8905080a2ec436881930e661dcc4168b0505a6080c38b871b0d46142c50c86c30c52136c27387848e67333448288510d822a942dd83ab1222175c48185d1121e182c368819301f2016c2428405176223fc382879713821ea41d781cf0ca20da461587170dee1084399872902251cce07c8683139207ec58284650a161dea368c0f900b612142028bb1022a1ca4397873313921c143cb87a90fae2c141d786491a1a30b4368850d0e352ec60cc82ab022a19445b2c7a90e5d271e10181ff138d2a9666688fd07561bbc36086eb122a31e4196832b08b62d94486848301f21a0c4288905154a016c02a86ff0f160e5c23487c50ed61ddc162822105a52a963608ccd11fa0eac48886870dde243424180f90d0633a408983910e5207ec2344a0b8442044a485c18d020d1b0648583ab12221a1c47e8ccd043a043436089030bae0e6c37786eb17c6243448a8d4b121e1a8c484860b09c6241e36189d516191b0634d88fd0d822406377890c8d83333402d88fd1216043442888ff120a14b424689010dd624546a585cf080a1a8c33e8391158e1e443cd879514261dac38587d710120b0c3608c150a6e14fc30886070a1e14240cc8c1a8d831b0426d84e71a4a1922480c909199a123402d83ab1222214447f89050b9e101463d8bd9121e072c2ae858f189e0d7c32d8c7d087d0eae6668681040e0eac4808479095a129c24d890d1212242c07c8d2119ca0b4a480c5c5154a242448086890756081c34088fd199a0434483890f0bba1bbc1bd86eb122a352c351862b0722282c2d287fb0fe61dac39282c50a9e072c2c74aa592021a241d5868111fa333442888ff120a1bbc375890d122a1224351862b14162c4c3d887bb0f6a272450988130e1620ac5528c5d0da6155c5e88c5306562ec2505c62b040e1a0420b865d19b6168407787f508e220e45054907961a270c5544901840e1a0447e8ccd121603e4169877110721a043778d2890a727244e582d30b4603bc1c884728757333410389030b8e3544485805b0d02214447f89050756214c23c849309322424486840517b207340ec876d120231dc66c8b0f13960a944028d2c92031f4c3ef89cb0e162f4466c4853999a081c48185c71aa2242c02d859510a60e7c48087490f6208cc11882ab054a241c34480ef08e6105c0e68d5a920f0eac34088fd19b6344a480c3ab040e240c2e3868111fa272c6a985a087570eac66682071206171c6a8890b00b61654429839f0d0223f432c85991aae240411987491392284c16980ef08de14143758d60920324144288ccd0b2a214c1cf890300b6171c1038d51121619641d585991aae35644df8551121e156432e854f0d121a04086890705560a946ad82d30ee220e46af8d5d121210944fc8d0b0a0a063422a81070702034433a89011ac31b4c48a4d5d840e3334340805b1ab9357e1038ccd0d02240c2ca8853073e171c6a8890b0cba15646ab890510a2016c32c83ab0b3235644df82ab054a356c3448a1d12123576245876c9ab71a2466688ff120a03bc5878a1d1212122c1b3843e9ab3081c340876f0e9620dc1698ac3046603bc07a877b141611ba6abc559199a081c2e38d511216016c34088ff120a11e42498499121224342028d570ede1d2c3c987d505a62b0c1198231075e31dc1418023161d355e32e8ccd1aab26fc63843ab840e240c2e3868111fa0eac2d28d538c56344e37589148757240c2e38ccd00b6081c3fd8751046208cc3fc87990eee354448586890b2a214c1cf868105a62b0c07783ab08f2122c50e890887570a0c666805b11fe24141d583ad004602ac6894d518d0203e424283931a9f353c233865d05a632a42d14d4f8d021f143bb82d297770e6c5dd4aa5999a2b0c552891085ab081c16a8bde98f31a8c666890d18f22a126a6c70b107d28b636b8a2d0a71352e21284930d1232dc50e8d0b031a114c261852885ab281c16a4d498d0203e41c98b4e977f19f42da85af03fa18945df4ae383b62b8a6a3ca1317bd2fce2bb8bf3074d351633284549a87136c6a0c6a70d8d34fe36386c507ae136c3cf4d3d8d02081c3de83a50b4534ee3618a1b151d345e68b85369a7314342838a229a6f1e9c3db4d3585522c1a699c4d708a52aa630581db15512c1e58386ca9a6315dc697c6590d852cc64eb86c70586196c5984a7b86ca))) (q (q (ReplayFast.packedGroup 6 0x1a1c6834bdb85562f6a4efc38313bd0fe602b83f898f7172463d47818ace1e02624c047009216ca311c3fb07fe16ca30fc61f078e188a610cc251841306e60f8c1a971b31245c64b558d1e2d525d8c40b17612fbe2e78bee8f7b171c3de4cfb8d06353a076c67f01d9336e2e38d3c97b7173c5ed49df805e277a1fcc48d07f12ee61fb8d2287e30fc45dc4cab87ea34e24e3c03f138d327e33e8cda81e700f40794bd38d0232aa289c3f50a25281633d8a0494a30fd45e9481d94a2207262fc67f19f52aa62e28aa893ef0d3c4fb4bbb8d162eea20fc6ad083d2cae1a98c9e916722cc62f485b862e216a532c84914c9254615d895086170c2c5954c07854a34b2480c5d312012e2e2448d2090470af44114a538c322e2a2dfc5bf14a51e0615d87809743157460349e78636279a53cc041174129363588a4c91db158c53c47ad91da1eb25d6c9791759335e0238cd69a13012468444138092104a1d0c04907410e7e024839e971707a45c54cad863205a40b1808302761f0a5dec97d001a361a4a2c07f1289028e342892d01462cbe16c88e081471a14051868913262ef407c8687134a19dc103893992720b4a3d1cb050bdb1ddc3d140a3977a1a1405189890d12264c34389a50cee32b42f68d8f03b6258c2ee89a08bdb25ec47085ed0bc6177c5978962995b2ef434280a31312072c344899308fe03e444084130d0e26944bd86770cc632b42f6835f0046163c4d0836512c635243b6804b1ab1352634289630d0e2694331858f134215445de80a313121a244c9847f01f2106444084130cee082c6ac804b02261b4439488130e1a2ef434280a313121a244c9897b1a921afc5ad4d598d2e0eea6a4c47f01f21ec43dd81fb0e16205c0888d59022517b623f80f9083217b421f801d0f621eec4e481fb0e162c1416988171a9204441058d5982fa02844f64cad977a1a14051898903961a244c980f90d0e269433b8663040e076c16989a10ede163c4df8d58977b1a146ca47bd8f7a2f141d64ad99b22266a349c8130fc90fe62038199075a2ef408a40a38d0a366434283f9014626821fcc3f90d0a1a244c98687134a19941c3869303de00c44708da308a91a4e1fc83870d0a1a244c98687134a19943318db70b1e258c2ef869311c211540718da087f31a1434489930d0e2694332866315b2362c4708d971b5a26846d18db712c6363c2e388a301c232b422a845313360f8c27b8d8707f21a542c543f98c06186447d830f080a0aa41fc4db78cc617745304db19b1e258a6d6c6851b162384051cad90d12264c34389a512f621fc33b86651b5a228c25580e108aa0d7c2e08551040e076c2bd87e50fde27244e5876b0ea20b4c16785a1058208bc11880ff051a0c1c051871a9b5b1a1434389a51b1623841038689132619dc07c8db09b2f1a1434389a51b1623841038689132619dc6cb8dad114636ce07c8db29b6b094c17f4db391c226846d8c2d30ede36be4da8b0c9b5b1a1434389a51b1623846cb89a10b8215440e58ad90cca12ac070845506be15ec3f7876b13422c344704d979b5a1a1434389a51b16238456c8689132619940f487c301ba368c22a837b12c6363c6cb88a29b5b1a146c588e11102104c34489930d0e26946d68d971146363c6d189630bba0dec1da83bb016e01ba6d6cd8b03e936ae1bd845499ab03e42418cd495b3362c56c4da7880a170c1d34d959b2a228a56cc68511c224b434389a50d12264c10386771b4e1d844e482d301f22b626d4c60b0e05369e34288c31b4b0c441614da3894e12ac4b18da19b1e228a6cfc65b1359344668884509b1f081c6c74d9d8c061b2a6cdc9d50d95366657988e09b2f1a146cac2db1259364e1b481e30af53646377892c9b1f171c6a84d8d890a2c8659081109b171a145794d898b8635426c3c97d002e00543e14cad8cca32b21fcc65113f620421eec3dd07f10fb64c384251321099e03e8009006a00a4133826304d60bec05e83ed02a605120c2c301030a33026c2c5c3072633ee0fd89cb19f6119a6c1c0dd1181360607287fc9aff0d9421f4cff8b92101424686a30c161b0c68c882b105a20bc28787950f521f6c324853f0c5218bc0cc8cfe9afb1a8c30584e709b6348c50c49db8a9e19744ed858e8aeb074c2ba4d078aba16bc5f283c70be6341a1cec049073935ee1af860318d931f663e843a9af319cc2364c4f83c2183c6894be78b8618ac6274a2b806628aa53eca7d17cd35de2b282110b6135d618c813b02cd1f063e084689ae7163c4934d718d461b4a32fc4670f56197a6b2c48d080a35926b7c8b9063623c23f8c7f10c9114ee282853a96a326fc4e78b509adb13fc27b800c9ad71154229835f09ae15dc3f586ca9ad3115422983e30715359e007800700221fda6b2c19509d214fc41386ca9ac71b1432d84669ac307b44724d5f8c16138c3258a1b94361b0a5aac39b172e2d542364d5d87c210526adc47b09c6142c351882b0fae20e436185370c7e32426acc35f1489339e1f2838e952f12242858d2119ce2a5a6abc39b0775354e1928be69a83182c6894d298cfa30cc38b8d258a1e1b5a689c5510b7a15e2321c6a30a16344c64886430c823462689c837107a273c3ed86c30c8e14da682c60b0d4634125cdc6791735341636186790c5620944e58cea81db142c3158ceb0ff2) (ReplayFast.packedGroup 6 0x36cc5ef4de18d4636cc2f28bdf132d36ce41f876b0ea22e3c6f146858d0a248a540c4fb0a991a4e05b8de08d0b0c7c492892d124e24a434285e487630c640c184a702aa0aec127866b05f20a744f280110b0a0bfc0c38d9104f2180c4d781b90d2e19bc3e4800b150e2e9420b8a9d08020f8400b85f307620eec2dc85bb1bc2251418f80cf15021a4c19a88c9193324a4542c9271a9e2aa2349c1cb19321a4c41dc9931146269434182071b651a4e351883b131a263c6a0867d0aa21a4a41dc83b132a226c4cb855101f2327a41dc6a3150a20fc41d876b0f522a3c6f1cb0d1339326646c88d711c223742858c989bc30c7c52b8a8b0f790ec61d885b10741364625380b9051e025c05a80bb13ca2a761df83b70bae0e824d7c3190306129c0aa866f0576093c33582f9053a1f2417f81870b0a00441398299017221a404b80b5135d2796225844902d126be0678a8105bd1f2612782bb03ca2d0c11c81c88307093c18c82bb0022060c25189e50cde19ac17c82ff053a061c3e481e516860ad414c80968f930c64008800b150e093c15d81830946279433582f9053a2e9433784fb0b0a1a5c4d78a9d0f912e960f4820f04f526be27d833b135e05a4070833505bd2a7615d824f05f20bfc0c380110a562a7405c828f0a9a02ec04b4a9d849e0aec13c827303722a723e4c31f0dd21bbc3dec92d124e232449486a317be1a1650a8aa88307161434b82bb049e00440058a870632060c07084ab13ca19bc33582f905fe0a740c386850f9209e413981cb0372033c5d28a8b066a2ce40d284ff0252005c0258de3124a248c48d88c91252120420283930f792e9616d86f28f93061c05c828f012e02d406781288d0b0a74127831900222d0c15a8a8b1bbd060e18c8183170e19ac34e8154836707a430d87c88307093c18c8011053a060c15080b9051e21a41a08187012e0ad40d9827b039607a4492888b1236249c464860b0b922f3c2028ba48bcb1a8c54241b38022002c543820f0c06060c14e80b90682061c1478097056a093c43482a1063e161449281b312451616212849302a906ce48d81b31bba172446d4341849e00440058a870632059442b84ff002d083e30c86848367246c2028651100a2724582888a83070a7434b82bb049e00440058a870632083c2dd834100ea09e413986030b0a06e40df85e51bc6005c27f83e503060f8404680bd120606cc17f8675029e109422c839d0b72189449184790322232448d8925080a1924408870b111603e46c841b38cd61a7c0aa418394ae2a2c54e82f102ca060c0d94a9d8cea2a746f04de38d6e17cc33a8de18b7210941ce429d849e00440058a8706320aec042807f002e295c545856710ae1adc0c3833f05320a7413886008683093c008800b150e0c6415d81e51686297404280170ace215c14c8ae4841f093c008800b150e0c641a081e5168629740428071002e083c42b8ae5830e025a1a0c00b00ea093c008831905be0d0452b807f04f202f41f084108d2f199434b81548d0b186c00b4155849e00440058a8706320aec4f28dd9002e25442b388570d6e0c7c0c386750d0a2b946ef81551bc2072c5a1815504f2180c576835f0d121a1c05186771bce378c37788c91bda249a6f1cde704f2180c6f184d708a603846f286a31bda26344ce889d01f20b526f6c57f1bd71fbc6f4c76b161937966f38de482ab05640aa84529bbf0a3c6ef4de384f2180c6f18de79bce172c2e2899c9bcf236c2de88dc9bc7378c6f2c8d911ae236c46e857f142a2aaa6f1c6a30d86209441589c90fd215fc561899c9a9f353c5614de1849e0c6415d8011053209cc6efc869067d2bb6228815708a92b961bd8dde93cb093c008800b150e0c6415d8ae515da07a42b082991bbe0e0400b861910ae09ec0c389e49bbf15840f484510b2213fc30c801695db2b94127801100162a1c18c8d6915da114427f815710ae005a576c24f06320aec008800b07160f941f183e715da09e40df80b9051e21a40b282f1030e19d4342833e95cb093c008800b150e0c645c3895105ee328427f8085026e0384228835f07ca0e045768279039607941508aff15c937762e585cf12b9376e305857e95cb222c48d8927119217343058ae5179d37661ba84ff08a1375e0dc81c1042a297442d4dd586fa039422a4dd3893e12c41ce4dd18ca61b126e7c92d1b9b1ba44924dcb80b22c6a54dc32515352d361e38b4c9b932b4c6e3c9f505912a1e18c813f0d7223a45434dc5894e26a22baccb50aea0b1231fc2ab054a2942317c63f0c5e14fc29b819914a11ab635685090da618fc29b48af866a22ba6e1c33105ed293e3158a4e9b83138c6444dbf870e20d26dec0e50e6536ee6458aa69b73095c42b4db789c6110a6d6c19900aa045212ac33104aa0be26d1c9bf139e30aa42bc6b710ad368612582729b331ae409f82fa970b17e45c2407b835601ec0b44b5f885a2d7a30ac6151b2f139c3654d9180b604526c5c1d9039a1bea5a0c2bb0aca07945a04d6d88a635b46b44d87884a27e4685818d1ad200240834cdb83b61544340820705a61dbc3b987e70e0a1e9c66d857a9ab30c6417d4d4f8eee1fba524c06f1491305e0fe8c169a9304fc0b34d3d89ca106423d8b329a731adc2fc83009a5b04fc49a4d238cde162260dc67d18352ec602a8bb09a0f)) (q (ReplayFast.packedGroup 6 0x215c09b8697119a2e942f8826e919b0c64008800b150e093c14e8ba51bce172c07d89268be30c640e5827310d217c2137c3190022002c5438951063e093c14e8ba504de02d464c426f8022002c54380170c060c6414e824f12a20c7c2f58155174a0aec43488af01f609bc52b43419a821a8c6a387e484df09bc4ce89a115861a8c667426f835602644668d130d2615fc4b98985128e21dc4d286550cb20dbc1b5836512be36bc3b7874b100e20dc62183410dae227c31f826f132d23363f7876b0fca378c41dc9c9158518360ed899c84ff172c0ee836f1bb502d607d83190022002c543824f053a2e9413f80b50be3076c493452b8ece26ec4e0882b158102d613f80fb063200440058a87049e0a745d289270a560a8413980b5125514ae18c801100162a1c127829d174a03ec493827f0b96159415d892b016a07240fe8b62816b06e407d8687016909fe07d86e3119109be034894481f70aec127829d063200440058a87174a0554371886904e614ac13f81cb04f2180c00980fb11be0b6c16280eb137605a441589e881f70aec127829d063200440058a87174a0554371886904e609bc295852d04fe072c13c8603115e20ec0da82c5133e269c4c3894b10f625dc3b087690ece26ec2e5867d14261c144e0882b18a6302c6ed86c3086e0dbc26b84dd02ca18343d2812b0f96001438a80fd01f6306c28a82ab16760b2c2f8483b8dde09ba295c319115e196435189a111c2172c6f5869284df09fc00881550016093c18c829d10d22a1c14882bb115e09bc37843b18d0e2f52148cb7f0a0109fe18c801100162a1c12788690dc60a7413981cb174a055413c8ce70c06375c15d88af0aca06d40c881af034e240c0d58d5d00de09fc198829f170e254431286610d420f44148845b0a56265446c83b1133114ae13981cb04f2180c295843111a914ae13981cb04f2180c2958841113a228c44b888d0b96138c6af86c3104a20ac50987e918161a4c31f86550da514ae21889830862172c2958405188a2d94324452b930e14ac4ab443189c60e363618a5f10610a46672838d08620a444c1889d16162632218c8d5110a2c2c46b42918522228c44c88970b96138c3218d5e85230a444c4897f1922297c41f4291961627cc49d804f05210e36672899511b2226c4c580f9161a0ae64fa81108523138c5858da312d21cac5e6426f8016004c0b4812785b603aa05ac29d02aa06fc0f283190022002c543824f174a02d41378ce70522175c2d885b50be60e6c00b8b7f07c20b7c2588a9d024e048c0b4429182aa072c05a86031242246c6f58adc816b0794127829d063209e40088869180202d405dc24f053a0c6413c801100162a1c00b8951149a377a05ac24f00220a7418c827910d20a840aa800b150e2e940df81cb078e0e3405a86b5052102d615d8319049e05540e5801100162a1c14e827910d2172c30581e51802004c17c828f1bbe0ae449080b5017637ac6ed8add06be246c2958431148d0e362e5860b0cb237ac2bc4291852216c42eb838d0b76182c490891b15ba1fa441588090d86194426b8c048f9f172c5278bf48f930fa40b247bd883203e423346f59396284c57a8c0d07222e02342c6b70d6a18ea2f2cb470dad0a46148863a8a57126c5db43b1930231ac44d85b514f6175c4ad405f80be1bd4387434184f209cc30181cb0ca208d420089d082ab093c14e83190a5609e4301801100162a1c15d83410dc60ec42f28155174a0c7c4cf897710f624ac4578a57134e02640d586a30cfa2f046d7876f106e0b4436b86d502f618a433687010f9e241c0bd89771296135c25c81690f4a038427388a101f214521d8c011049e05541d88319170e00440058a87049e19ac4a883410dc61a1214ec01100162a1c18c8085053a2542371c211168117960aa88de8683093c008800b150e0c641a0895105ee021409b85e50d2e1b8c18c801100162a1c1a08951010a093c17b81370d2e2e1c3358685919a038434246e390d2232234bc01116860ad4541469384f209cc30181cb0af11a160aa82e08bcb093c18c8341170e00440058a8712a219ac0aa85e5076223322f2c15501c2161610e82e086830a741a083190022002c543824f174a055429582730396237c4cf89a31bd63502295c011049e05541d8c86912550d0614e831900222d0c15a80b9051e2b941a041838c16267a0aac3190576093c0c184a702aa19ac17f86970cde0be44d781b9053a00442c281871b2209e429583b10f92002c5438ba503960c7c1a28685151606942f246858d2e060c00882bb049e0c6425381550cd60be4337829d0f9226bc0dc858505fe061c6c882790a560ec41a2800b150e2e9418f87bc8a57175c37185b087630ec412782bb0632060c25381550cd60be414e80110b0a26bc0e5866f0f92002c5438ba5063e14ac545833500d2179664c88d711b623744428d410e1a1f92295c01100162a1c15d85850306129c0aa866b049e0c6417c82ff030e0a745d2866f0f9226bc0e583b10d260c7c2958a810d0a236446b88db11c223742f28a151a811a160c184a70022002c54382bb0b0a0554335824f06320be417f8187053a2e9433787c9135e072c4f283b10d2614ac5408de700960c7c3428db314ae135c034883b1bc226344c782071a0936ce6f381cb19b220ec6f0898f0d46) (ReplayFast.packedGroup 6 0x5604a8014929302544a4494d812a253248fc09515fd21a604a886890b7025442d4017812a005a05cc0950171048604a812090c3025453b45ad812a295a04bc095012d041e54c82d91692148c0838aaa8a471ad465c410795320b6465c8a9905b21a04083892886f3247c1cc4107812a2d24374869b0d3a2a6416c8a8b01762d941818107078e021449285230fee07ac0c083791236249c24685ad124213fc6de45ad8cae194c271857a8a47025432b86530cee0af4659842d0cea1b94521846d0aba031c1cd8927174a35d21bcc61b151d060603383791aad041e04a8a8b01762d94181810d0cae194c33b8925176e1fdc04181eb10c22f1c290813f08561354521846d09ae13dc083839b1242148c0c0891b091216b40af857b006635ca5dbc0950cae194c33b82bd196604ec21686e505fe19d4521846d04a6207c2ae80c7073613544938ba59ada246c26b8921091a15ea430c6330ac6094c43085b097031a044944b658d06248a5a4ca9905b22d1e33e892c953319f408682df15321bac5a04a478d6a0aec5234b41861e23ea54cca99162f0c1c428414782be05a426481469533043416f83030cfa19dc54c86690d6a1adc35c8311177a1a0446189a5012a021407d869b06920d2c58b827304f22bdc30d81f6962f092c466863b0b612a6608682df0686043416f86eb15312b060ed860b0af12a661818b871582043416f867d0cee0c443408683118626944c98cb30f860f1c34e869b0dde0d241a58af70496233431d85b10cde19c417d8a0d153211c257bc08504e62dfc572c03102d12b0608682df06862b0256ec42515d92b06375809506062e1c33e865711c2220418886811186269465987c301062b045de813f05ee0bec1258671120605940af84f709ea00c40198989133631c43dd876b161a26842e8858e9583025433e8b8719661f0c041888104a621a413981f1138a2682555c30f11c92a5e30d8a96953b03941c18458952f07c4547c3850b252a2e18888aa950f138c2448b7c950711440198452950327042bb43ff87fe31c2527c4890916256a514c5d90bae233a3b2c7650581285e1838c8c942b271449349f590621dac57049d188ae16440f481f113a2360c3fe49e9892226a24f2c5890b160d7c0e583af15ee0b024e8c3110f9d271632a81db0b96182c4e282c4935f27c4162497d8b9615e2098c657091604c421e4979931e1ccc4c24975934626444b08ac5133d25c6253896f86f611623bac50b0ee925ae1c9848501f2317a4b3c3931b4d065e2058196923f00143c7409592f2247c16c809492ab15442de8576926710142e184e30d4634ea469c4e31661225607c894090c308e41394095812a234a3dcc39308c5025604a89788be3184427786ca87fb184c36243ef861a278a04ac3ef12ea087434d809487df247c375897d0d460fbc1fdcccf15850fbe4aa8805123e1bac4be862b0d46081c34085c50f7225bc499886106560cb41f782d3193e1dc42ab8839181a14241f88a8f0c9e184431f43ef923e1bac4be87b912de0fec1fe80ef05b622541f780f90be1255648f86eb12fa18ac35182070d021ee44b783fb07fa2724509883b05a63244077896b08de127c1f78894928b196c60647b98dde247a31bcd8b0f3d15ee1b2860b08760ffe3dc86c287df0cac33e83ef00b6255424d84a712d6259c07c8a9687df19f423c821d10c20fec1f783ff135e03e428589d112ea1a1c31b80950bae25c46ee895503b625140fe81ff0b72044c2a787290e5607ec3f38465181615e46c9857b07aa2caa4e8c0f908f2081c3b649af8cfa11e4499886107f60fbc1fe896b196e126c4b3895517b229ec0ec81cd12e218dc4ba862b040e1db458782ab03322fba4a8c11313ea2c324a2c2d3145208c2466c1c1042d215e5038aaa8c6f174431b47cf832a2c8a3e4c1eb005a09f2311c0ef08ed02561fd809507fe1a1c2d786230aca085a34bc1db046118de1fd83ff0d0e2d2219fc6cd067d17c6237896a868303c4169429f8d1e2c5a14ec56103ce285a137c5d7172d02ee05a80ba824705e408840bb81760f1c0aa83190022002c543824f053a2e9415d801304de21a44578b4304f209cc5bf860307c2072c31b8123063e295c0d580bd02d203ac03483411bce0a7c4ce82c510761d8214fcb0d0ec21d9c4e489c1158615fc4c2836512bd048e1278319053a00444348273037202ec13c83e116fe05540058013053e216c48180bd02d2048c075434191b623745fe8d1284df02ec18c8011049e0a7413783410be202e43e781e50d2e09ec09b87c88f9f09bc46445f1968623221a0c26f0632093c14e82f7026e0d02137c3190022002c543824f053a2e942f883190022002c543824f053a2e9413782790c0608746f38927125232646898551040e1a0418f87e5170e272c35a85a10c5624b2137c3190022002c543824f053a2e94150826f170e1ad44938929125a182c3e7426f863e326205dc3190022002c543824f053a2e944a8831f04de09e443488cd193209bc12783190022002c543801710ae04dc05d48cd849e0c64008800b150e005c42b8137053a09bc13c886906831a5c464426f86320a74127801100162a1c00b8857026e1a5c4a8831f174a0aec13788db119221a445780fb04e6238446e81cb068109be18c829d049e00440058a87002e)))) (q (q (q (ReplayFast.packedGroup 6 0x18945d282748263157424a8a1d08e2148436f86e10a4619d40988a4d049a2d961c38b4783e21642126c24d01b60d62526c1b314a62eb2126c12908aa01cc2c380ad04f904c62ae85b114ea04c40e18217049a16724f4c653061e2c22098ca75149a167207dc077151e228406b86831322261c24a83ed1476237c32989e914e2267c0c18103023232342e58131060e0c3c18887e910a223e4460882b01f61b0c3fe84d718092b1e5ea8a8f81ae01dc3758a8e94c7298c0984a8f85b62a3a06bc0d7125528563c983a693a3037c61e49c383de079c3fe45238c3618645d640d781ae01dc226ca3b1115035e5c08c71168e035c464891b0b9e1134493813113862762226c8c91236173c2268b650d9a194c33b85d11b9e10142918b7912420e4427184870d8e27445f088310f2e1dac56382290581148e32989b109ae13a439980e11155035e638891b168e148c2268b650d9a373c46485cf080a285465c8a8b155602d424f86770ba21574641839119ca2484271848713a21e5c1d3835f0b1e16240f8861b0c321fdc5e38103085a0af406c80d693a3195c329882d0f6e27443614ce5884a038433a8455057a0e1c3fb4ccf801a005400b87c6992b206c6964c7197022d1c2268b650cee32546388a15119132561cd85d7093e16d42d9866f0dc211b2638c5d7073623b42ae8901038606e461b858f06ee005a635c5d119912ff606f80d90ff91f3e22d84e3130e0fb424a87ce97df24642ce406980d2025a4e8c43b0c0627425b6cc950d892a3e33e88a28f9f135c274845301c2230232ac0d90fed1136445807797fa1f3c03b410781ba360203bc107185a041c54789871332122403b84e3153d01de5fe810717de2a3c4c389990912113403b86570ca60c0c32a84e318e20c1c18788c10f761ed442888f90ed620ac19a86e319660acc16287fd0396020c5b64a8f820e2a3c6164bb5932219fc4d14a8f97fa2fbc635810700ee2ed40838183151d31ae0838077176a157403b85d5020e2a3c30186130b1607b447c4bf19a1611525dac87d06060c44183830f1182214447c86b5066a1b8c65982b30ffa03940f5808304e6094c1258903193205a2596c13f0bd12b062ce858e956710942488dd880ef041c03b88de8cab195c32a49d186be29d203bc07717fa1f3e3768bee8cab13b41888b328bd300540068017003116761c3838108c30f3c227c015002e0d5a143c015002e00343ee41318caa2b0203bc1070cfa043432b89a7133201dc2198489089a0a1c4b084b500b6138c63881310f6e1ed407787970fae10145da853707221184282846f1321113632b86b510a2138c1838b32850f041c5fe8657050e29ac162876913a631c2143c489020e195c2718c7116661eec3da8303061e1dac41588f9058a072c33e8107134e194c6448b9310a2230419a8b8719661b0c3fe860306fe164c2e98c2c80ef041c4cc898718d6333c4b0805b091a109433e89a70ca610142e7828700ee19a435a86b10d6621445d683070f9e2c2446088f909fe2742143c9610b9e1014246805b0caa267c53581830bd215e43f787ed0fd21d443cc880904622ed432481fd0722167431285b3134501de083899917fa261c6358ccf12c219f44d3810d00ee0a1c61642e98702186c2c94287820e016c2468b2d080a194c2e78b0911f21f3c460855d050e135c27f84f7089a1b1c5d688310c321dac5598590850f19dc212855d0cea1654083805b091a2cb420286530b9e2c2447c87cf1182116c33e89a7089e27445d6852109aa34b40958851091a016c32982c316461d843b4819903261de43cc82e905ce2ed41438a7893a3041c1c0861b13a1113e2ae831b020e19f44d38619149a27441268251070e113c3fe800f01a6240c0b14b2d891a016c33b8bff0e561e4c5da839117e2287203bc30306220c1c18788c110a223e419a815519661ff41c380e503e2020c596803709fe13dc03b8bad0c32279a667c107130e10942488107138a27a64f4837b06220c1c18784551182214447c80e501ba05543fe4c9989ee13fc5d64a9d89fe2a72635c1070d0626424e2c9c5133d317e29582c0985b1a044d14c0586fa1162600c0170f392a8e072845693d310cc3298aa3134619fc4c883ed13d2135c4d84aa38ca6174c2ae8ab91522072c3018aa297fb041c4954bef820e2f5633e89a687ff138c1ff4bcd808a01242394bb78aba07b42c74ba58c06323a5a9c35f075d2b6656c86eb1b9d2d260dc821695ff122c6bf40d7827a035a54cc4251b0e11ca52bcb5316d623124f2c66f08921642083ca570dd6041c4f289270c162a3a4f2ca570dd627943408929020e2a1c547c9d71ba12a1e30186131ac22fa251bc2bd0031242e485846c8a2f14fc25c851693cb295c375810713ca19f432b86531b9e2a1c49049e594ae1bac08388c90586295c37581070ca619f464689271b9e1a6c34e876913761e6441586c50d8e180c26b8a771236016c24684050b9e0ebc4f2835f146d29de1bd8d231b89295e33e8af30cfa24b433e868313261a044d288e1020e043432b86530d361bbc4cd8c8d197a26844c4855d1846352c4b1839100b6123420285cf158e27943c98603139e374205dc42513d1025604a80ba816b025405a40fb812a03ea107c095041d055604a8154948702546164903812a240a006c0950019) (ReplayFast.packedGroup 6 0x3e415c4df18a4623e2260c6a709ba130260fc6a3183d376635b8dd89b6b1adc6da49f39aea021456343e787ce27ca678ccf10b15337e66f8ae09bdf02543ee4ded801e001c4054de5859e0b441058209161d377e07c84831bbd378e25385dd1bc51186541845106ea11826f1c37b07760ed405b806f0052009c64e4c8b991622d26f0c6a315f1377e3ba8b049bb317e417f4dd79172363c45f4dd1857a0d626e7c6b90b3936f62ab859e8e3b145438e87ca9b67369c46e85cf12bd369e2e185c5119d364e3448a1c982f19f460b4b3980ee2ce2634cc6908a5364607281689b0f135c3b24d8581ba039400c4aa383ee00d45514a9d942627243578a9d152531a62288a8301ba0d5a54cc4930d122a625bcc6a300ee1d844da8a1318d22de267ec50519f919de06d8676983b0dec2f08a61183a32726c1c83f0eee2f726c0cd7f13de1ff26bfc38701c611626bcc62b0b86167a6b9c03506ad35b633586b70d7216742284d61895e1bca6afc0dd01ca202a6aec4ff09ee2b1a52ec6130d950106020803f0b450bb609d82ed01d600c452e456982761f720e3c5ff038e15a26abc00d002e30ba0b6c16d05a1341e5fe8d069a0b272410182ce82e727240b982d08983106c2604b798cfa2de2133c3c504cd300e2ee8d04940f19f450345c18d02170258ac5db16292de63478b789667300c599462f8c5218ba2f2c0770bc9099e04582669a0b0c6468247a38d061e8a16ac67905a903ee18880fa97830cac5e049458cf22512503c325140d278618789e09a8f0c4469e4cad8cfe3612547c0951959250603b89408b8317045474b15893a2c5244ac683112906062ed818099b7171c66d493980ee24e23dcc67f0f71051e020814699ef12a467b4ac786322b1a53bc5dd14ed2ede2ea8bb6836715840d94d3b80ee0b425eec077059d294e3438bdc919b0f9c529429385262332683c16901061ff2682c593185a0ddc5634ce78b162e5430d8619001933962fa8568980300540068c00998f1ae46594ca580b608ca563cac70d6e0052646c38f076d1ee620c847d0f7131c6309862b192d305e4e48a131536305c36a49f3805e0e2231bc48909b22f2431b40a58912138c55687d5033202944f94c55843a0b7a623c0c701d5231e4638114988310744094b3981f22ce261ec36b088530de2af858a87a70f4c1eb857e985b17742c9858b06fe31025aec35f03962d724f0c9e10c2e366a531c66b0d721adc5314c1d81c628c25eec5d90aca2f72602c1e5042208fa537c9e113aa29ba4f8cca51a0506de0db820c86df0dbc65a89f10885300e1fb83f50db12f7610885b497ab0abc6d047eb8c16172c36187eb1209208606d882097770af433a4ba58a1612045f145e59392284c2f282d09733246415e87f6953b331c36b415582aa0c64339866b084e10a41ad82f9153a094c0064b838d4630720a2c2f9028a0bfa5c0c5dd15212df64a48452928b18ac4a24b798ede20dc16882cf0daa03bc0fe862517052ce63ba82d096672ee468086d4828b061c0a24a078d5e2a6c50386d6939b0af44e64ae7873a2882563c2bd027636d400a4aad936a0b1254fc41d16652a3e1038b9893a301944e840a5814a14fa540c6671af129ce1af854f0b11298e2ce845694a700bc1c54a218d0e1744510465581be1952080c6a318a62ee2000c001020129362da85af03722b9a523c7b70cb22a02510c55d190616d400581b9173927a66e58caa93a30dfc0f889d0938b11ec4c349459396284c2d08659181923b64a284649043038c3fb478d80da1b7e1bd85e1077519de07187fc8caf155c289465391e22f9c475452582f21192126c13704990a4606f80d90031096e1ad8820849b067c0af42498a1a11a2034c04300d107063c68746828f0fcc5ee41318ba2341a08fc7d30a6d03ee3518a2081af1a8c5c940c198aa030205acc03134d02c61c38aac80ef2a3c6168a8f01ae2b1c376899900ee22843298a3b11be03ec27180b1133e060c2e58a6281632a3c32980d7158e03ec5c988c100ee228434189911476237c1a5834306920d1c3768999016211e424e811f024a258420285cf13d223e409880b50ffa07c4041825a816b21f452981e9016a14940c781390a462b345d64131951e194c5c988c109c604c44288307153d04c635a8cb2820b0e2404283e302d102c6547865301ae2b1c07d8b93118210cc03b88a10d06264451d88df06960d0c1a483470dda266443e8131020a040c08c811d0162258420285cf13d223e405a87fd03e2020c0af8169028e00dc09f83e30a0102d605a814700fe025c31a8215049102c61cd85d312022b141dd88ed14e60ef40dc81c106ee311c05882730c4104c6547865301ae2b1c07d8b93118201dc4508683132228ec46f834b06860d241a386ed133204c44b084050b9e27a447c824d03e2020c06f825b84fa057c0b484c90a450936547899912c2121c271843300ee228432b8653049a03645be87fd060e02d4428424d825201cc04680ad1672057c5a684c90a460a4412d824f05ea32cc3fe41318ba62eea07dca8f00ee228451d88df138a2a3c06b8ac700ee228451d88df0dda266407d8961080a173c4f488f90d0626444c3849507da0d2c1a18349068e21f432986770aba04c4081811908aa0e1c1ab8a4703d2293442886b30a4230dc18386e7038a)) (q (ReplayFast.packedGroup 6 0x21c44d28e4d8622275c45a4e4b81ca03746f74e49812a0c6c43c8d5d09fe13dc3ee828701061d122b4c09502c636442b44c8b8622322a71ece3d1251391e6ae81629c8b01fc04180850b5a1f747178cb29c87240c2c0824b02a209e271fce3f13453906212849508a538fe16d89289b3b038c1648a31137616244158d9c9c7b0b644d14e3b8cd60be271cc6a709b61b0a0ebc2a903ad34161958d04944b00a405e43fd8d5e2892184c30907f938de4b9894710ee1bac25584a7134a227c67f895e9bfb109c2258dfc9c6b1bbc4944e338fd22d3a6c8c0831b2138c618c858102c938be35c86b7050d38b630d86191c56003432087dc9c57083c61f4dfd8cde10a46fe835a969f182c2e4857695a3184c4968ab58d460c3c36288310ed6278a1bac4ff06ea33624dbc31f1a75195665c8aab012a195418c89b693db1ae45e349b7812a05a40b1808302761fda3a3c55d15a106de215846d156a14843794087899e26da00ec0f900ee1ec43dd89c903f61dac3858b0505a62d3c16281130222048c1448a0b003a02844f6808707261d1c0db4e2980ee1abc4094e27885a040c2394e2589d236a2084c0c70211388e3398df4889f0df41ba844e9c430b5c46f43cf983a17843c68ab703ce0d62110c3cf002e003400a835706b611420dbc221036d23b633d81fb142623b270fc62d040a169270ec0591c330aac1194e17864a2a7262dc6af18b5385630d8619178d384e0ea822e99f70e4c67d4e098d52204a08ac05703320452537c30f14dd32962e38ca49b9f0b744454dcd9c1222aa6e1c0c905f535562858419102e35543df40fb832a03ea5a8c6b71b9d2bf657e86c2942b2d4450a4dbd85560a945114da98c260c4c3654c4f812a221a5fdc50b08d12d860ea820716c22af25b9c095010a01fc04185ad04b6208c194cd99129905de19482e702ee1b5a55fc6271b79234e2d68b848e8b094c43482788b030c64481824b1b8514ae24488d284af177c5b941f991ca2fb45fd41f584ae0be20dfc92b03ea249c0fc8031037e036c07087f703d20c720dfc1bf05bd07d60fc81cb0b0206fc46485cb125a07d43a28dcc83eb07e40df856b03ea0c0c0e583190a560b223a2c8ab037e07e44648303039613a46d48b0c8b030c0c164823d937620ac6f041bf847a24ac2c081e503ce07e418181cb059226ec4158abf00ee07e42c081e505ba222c18181cb05921d9c4e087690e621d844e488e503ce249c0da821d10aa2474627892914a606fc1cd892301f22c14241811302220b4c144812301421d1410641bf8b02004c01881f905ba039c18181cb03720b243b389c103ce249c48d85c9037d2afe55f89268b0300c43fb80dd115607e418181cb059226ec415892b063a07b4493860b1bc23884365430d861e36ea0fcc581123607e418685dd12550c360fc830d03ce06f40dd85610026160448d8a910c06384c0e5892b1b8a19ac213881911fa387c0a24e138b02246c0fc830d0ac22a4430181cb09ae385c36ecd9b05910c3636e88e503f200c40f987f701ba22ac1868e2312551b760fc803103da07a43fb80db05bd190630d8619002907e601886410fee07e406e86dd115519060e589270c8228ec445821d0b02246c03b8855123a06d40f288e512560b143b087690ece26ec4e48731138220ac627892914a60e6c49180f9160a0b4c144820d0e8e2afc2418111024606640434abf95b22aac6f046dd8c82249c2c0891b0062072c70e81e505921fdc3b489bb018e033406d87311056222c49584a70dba24a4538892319aa378456c46dd85921d9c4e08d408c831b7449345c18b82190455f46dd9192072c70f85cb1c25160649581cb0dba385c16487670e0a388c4648e150b0222aa70ac0310396038406e888b0fee2f3c0f48bec8b03072c16489bb10561da4398803109be160449284e915a61b2c445861301b63854472458183960b244dd882b1a561d9c3828761142601dc0188855123a245c25186e9125a2a9c3518b6f0c260f5c26b88e503d21fdc06680db0196114444585811c322f3c33a82ab054a19046b68a230daa0ca447e4e2383960b244dd882b006207b40f388e50fee184c06e8aa70d9622ac710c92d09d2373236ec1cb124e1b742e48e131c3f038416f452b9972182c2954e139516384a36ec9270b920e8c01881cb05ba08f411b82c50ece27040df80e71c3e004c70e81f8837f00c40e580dd0fee07940df81bd11ca183c627857f12520d7c52986870b620e7421284931a0619d427d86dd0de5387e2e48e129c3b00c40f287f701ba2a2a70dc0c9019636d270cc6870d1224a449180f91c19385e0188a8b1556037470ac1e90fed384e3058c5e9c23124c6814e0f88ca118c07f81469c1b27244f5c20713d5382e36986d905063402704c0dd0fed2b7624a8adc82f705ec69d4d8d81f236326a4c4f71a91277e18c8083006e277c1298272986f186461b4e078c163592702c3e90c41380e4c084931315380627f84f70bd137fe3cf86a71a7d0ae615c82c29227078c4894dfd841e1642057c167015e058a697cd2f0af137ee0e582c49bf31b0c32c897c80c7018c0f580369bef100432440f3987608cc10280f287b305341ec86c8987b26544ad8a7b11b113862708c3c99bf1aa466f4df5879e00546ab488f87c2223a091c16f024537ce161847f0573) (ReplayFast.packedGroup 6 0x172414f88790d0e21c4425805b02261cbc3d486490c4a16cc2dc884f8cde3372421c7f900460a7e6c7829e8ff321f402480470d0e31aa34fc0390022001c00780190b361a7c43a83650b92180c2e6865b18d91a7e0088007001e00642cd848d0072186c42784e3061e2cc22e6c365090e138c2bd8a470875166e4218011000e003c3fc87f6853f21c44254039807222fc42540398022001c00787f710fa1bac1e383c510fa02440248047002218ec2e6859b118e21e434385b90bae1744337885f10ea1fe46f6829f179a21b424286ef00710a7e34f887c8073004443c87f91bda1734440867d011e21644318039000e003c00c8529080a0a7c43680f90a16377c196860b19fe2ec46be48c7918e1fe442148c7910221f42d088750bba217c34f887d1b1e21b43448881040e012442c88630022001c022800f143a11bc40a8505091625143a48ca51c3a0a9468a459b81220f1c31d85cd11020f1443e808f0092011c00880450b66008c2cd885f0ff237b46c785a110da21d434488c70dde0482463c87d1b1e21b4344805b011e01240088007008a003c23c8499003214a420284770cde348c2c5835f03960ebc5e2820c8ff30b6c43e459b81220f1c31d8049008e16cc01188810b3621d42d0c20717361fcc3f38aa88b3702441e3863b0092011c2d98023040e220431585cd0cfa21f40218011000e003c1bb858907720eec2a7840d08f2126c25885a1003221b46f687fb0ff21fd438587770f5620e42cd45cd8092011c2dd85c50b6621e22e3c5bb10fa012402385c70b9a21e443a8687199122fe0088007001e1fdc438c2d910f90a7e0248047008a0a7a106c05b171d07061cb81c104191f760cc88c68b370e8c07c850b1bbe2fec232832b065a196c1698c910b36189443c8147189236b42ed884a8a7f066429f44c9861e0b0a011c02313450c263548308814b0c3c3098aa68047008c71a8996804727d44948023014a135c4d186eb134a0a1e4eb8b6e80470294494830310f20c44183830f117e244447b8095128e13241f48023130a13dc6ae82870bf21864434899d04e635cc4d18e4b014a135c43c86eb1c6e269422a842502aa263c18f830b89062ce2011c0a509920fa4301892906060c1c4888311117e043426b852d08662da45a689a30c3a1bac18589a50d461b0c2188c6d1056072c1af80230bba0d0c2c786711b311326052892906060c1c488830f11ee0c4445f89470a5a21e4724898513461bac18588710fba38bc28084c90b02057c43b834305f521de33888e900662d1a3eec0a512520c3c47b8311117e0c1c4888e49130a268c181887707c6095c46e897312be1f74334859103962f623eec09506861a6c6598a970fb925ce04a85dd06862a5c2c487dd0cd232ca44fc40b05561942306c82f0fda37e22b4c9d3162102964d180a512521bac306830306220c1c18788bf122223dc2b48985128e227c4384947812a21e4722489f812a21e46ba81690fba0d3448181f11b4115a604a88790ad22dcc1a2834d120635d412587dd04e607c40f58d73154620d471d460d934624a437589a50d4638fc44f8973014a251c43b852b130a25e439983a11c7a2374306899d1bc62c244af891100b632245708b2309ce136c3b081990326284c5dc8c908c1b182c3064b099c7e227c4b989a312521bac4d280a50a5625e428580fb117e0c5c10e89850e660e8435188791bc6257c6d98405161223dc2b48b73069a390c6a486190c360a1a536c4e314d925ce4b989f59c7e227a4b9c9a3014a122424189788c1b15ac46e8de70c1a317a36ec6ff0dba288a2b4c3190ad11e36254878c814b02944d146dd9226302a356c14f0b010c2e4c2848912e621dc00e8b8a814b0c2c05282dd130a27d427186ad190e2442356c8dd13ea26142718b530d5a23dc30981d50db92d4e4c288bf16a62e4a4fac307061e0c4448889f511ed2d4e35189a50dd624a24fac8bf0d5b036406f8dee86f30c3c074c6131a6902961858985128e21dc44f848912521bac4d286a309c63554052895f004620ac3eb880918a61b0c63b8be30c0e18bc16c8a5111ba0a94676402392be227c4948489128e21dc4dd87950f6a110c1628bc900462d4c0e68379176502961858985113e03a449486eb09c6322448888710a560c3c47b8303134a1a8c244807712e6251c43b82d9068623745e089f503962ab405284310faa20dc30886070d5a1e1469449f590f227d415e8d990c82300a4fac09510f21f74616802d006638b409f8e3090e326943518929133a182c218860d16a50c2e4388911060e0c2c71f889f090612344c7895f017627d2185c87112220c1c1854b5385b22372185c30b12be268c43889110d522b844dd882b0d8a2be43018a7713390c2e4388911061627d64ce88278d5227d457c430b880a268c43889111c7e227c18588bf01ca03743ee83a30d520b0c3b489bb0f3220ac36283090c0623dc14e81e911ba36cc61f805b16a50c2e44f819509d20c2c4138ae890e321c447b830f0c260b0c4d189bb125220ac55386eb134921c64d18e4b117e393c43880e709d20c4425587dd057621e45ff87d51ca626740f48dfd0ac235b44d4867512be2e7c5d280a29ca7182c728c9d70d95393e72588bf01c600cc44f81950622268c708898f09060ae2438c9291c9622fc06482bd062a))) (q (q (ReplayFast.packedGroup 6 0x640fb8b7b1b3204ec65985e90cd202142c483e302c91be6479831504fa2b340418a3706510c9e4cc832714d2226a193c981165a266c35482ed11b225b449f886f14e6256c527805b00ee0c1c5c98c8917fe2c8c26e88370e820c9c0ce82ab0df129ce4c08b2d13361aa417688d912da24fc03b8307142e32241618995133213ac26e87610ed226ec2ee87791426274c4158177137234ac30187850f9629cc28a83fc94e710645228a731c511be62e782c30ec2272403b8c610ece1c143b487310ef22f3c0ec805b0916044c61d823301e21be462b4b2d8d9a2c6e56c8998865323cc04a808300fe00640908328856b23cc0af874516590abe15a82af012d2c5631e839b1a152c2609d8e4684cf23cc18c8095146e006409d8d5d015f02bc133816295fb18942da4a718bc22b22488c5db122121a61f183df077d1e361bd806d10d21e340f381ef0742173421280db08a923ce47989990c260c3c5388abd137620ac57acaa715b129c60ea8a7095cf15841ae4a7194e22362222c37b193a111422b42ed924a0b644cc42919176048403f809503560c5c0b48931052236141764ac58b8e1dfc132813712612ae618884ed0d9526e618389b8858f1c0c1634ab18c7215945008144955f0e6c7134aa389221a2a54ec0e301d90f3e25483ce951b1fcc57a4a8782420bea53ac2a91c2528de15d8a3694e30b644924a6985b6249252dc03101cd1f6657487d9176528d602b8b1a94630c4445a41278016004c09341458026093c04a814481f7142c07d48d3884a18f433a407b906a01ec469487795620b0a003c00710ed1ab600386ac9437001c72149df800e36724d9c0071bf924c60038e308e8b001c3a248d3800e234a2c0c0070b01247e0038b72889f001c227490b800e385a481c0071ae50f3e00383ce91d3001c6ab487d800e31a243ac007153921a60038c1c90c3001c6014155800e055242dc0071859096e003825a909f001c64a4823800e240a40ec0071995206e0038c2e9017001c474477f800e247a34cc0070efd187e003882286af001c1ab435d800e0d721e4c007079117360038a5a8797001c1e5435b800e0d6a2e3c00710d10f0e00383c28b5b001c42d4595800e24c205cc00701710e26003881a84cf001c4304121800e16b2076c0071461025e00380968123001c0728387006a00ac30f891f13bd023e1dc85d10b1d022610885b28093001c18c83df07d2020c09b8153123e2bdc13e89b304960bd41798267012d011e28787410a71011625384548087124423640398926008e485847280232c44364400f89c617241b2860b0b9a196c32e8afc800f003c003801110fa008c16c87f6804721d443e80890092010c0088007001e023c011879d094e00e42eb881c8073001c008800f0fee21f416d80070022003c3d782070072023c43e80230f3a01143f08875003201244058de301f2120c07687c68073001c008800f10fa1f0c37587f68047023c04880070022003c3d785c7074601143f0887d10ea006401c8049008e10143fb86eb0f8619f43518be70a1618e401185950716182c68c84d7143218942d9884f0b69011643e8049008a124c6c940918022001c0078875003221f4024804508f212046c987e0811f001c008800f0f5e00e4048808f011228d4534879d07121fdc43a887d011e01240088007008a003c37587c30d32202c50d87e1093e1a240904a1b8d460044003800f10ea0064271848708322f9c2bd85948d330044003800f10fa1bac3e186a310ea0064271867d080a121c0478049008a31ec6aa87c70b2a1f843158689145e0484282869908ee348c3018a1b1a3d29a60448091011e28d40088007001e21d400c887d0fee1bac3e18a69093612c43f08d55101529a601c88750112105443e80490086001c40e85dd191921d643e86ef1acd1fe61548b608b2b21d4011c7f90045071e2ca81c68e8f1d1c0114a538b2a375a526cc170045291e5bc8022945335dc0114a218b2a33924facc0500452696529802293472934011499d95ce008a098c1310045265e5108022931f16545da4985950e008a4bccbb7004525ce58a802292bf28a401141818302008a137c26f00450ec61d88022928f16546f34929951a008a371c6e3004524465aa802292032e7401148f78b2a342246ecbbf0045231e5cb8022917f2f94011488194ea008a43cc901004521c65fc802290db320c01148639742008a42fcbe9004521665f080229097308c011458d8b1a008a421caaf0045203655c80228d3f29a4011468f958a008a345ca710045085610a80228427084c01145ab8b56008a108c21100450e6e1cd80228b5316a401146358c6a008a319c633004515962b280228ba3174401146878d16008a31ec68f004518e634380228bab175401145d98bb2008a2edc5db0045175e2eb80228ba7174c01145e78b2a203210cc595043116e62ca86388437165410d45b58b72008a2d9c5b3004516c62d880228b5f16d401145a78b5e008a2cdc5a70045158e2ca863c8abb158c01143b98aba008a1d0c59507410e7e2ca839e853f16542f340398022001c00787f700721bbc43e403980720f841f2887d0092010c14f885f076e1a641dc429f9ace0044003800f003210142cd887d01120244047869f146a00e41f483e51c2221b407c848d0c060124023884310ea) (ReplayFast.packedGroup 6 0x265400e8a0b0246264c4b688790c5a171438f4b898912138c21889af162115a624484e303b6182c306856908612dee187852a83bb07745e54b7983c2317a5bac5d116e70ee42d842d380ee0b4a401c0551c311a5e34b880305a52da605189a696ab17845304b5381be03643e14b4d8cde21b211ac49908d90136155804d04692ce6091871a965b06b404b4b2b82420be2591c54f0b6918761e283cd0c392c6e31e839b16b12c3e1dc80f295cb01ac11f44b18962175c1df4add86220ae2557c4ad09320e72057c6b9027e02ba414c6b70d7220a253bc1bb120529ce1bd84fb19b129a6267852894c7109c27989a88f572f3c5e28bb28e23028c33a44698556266a021c63d084a010a210c3710f0e1e7a030c71100c101461c984050f321eac68d846708d20144210850d0df61bfa527c07705861d844e48c6117ae2c146f986d106420286050819c949b106423e843c87e70fcc6ff46dd87e61b7200ec3f3003918161f98604946f0fcc6de4a3587e6382a4dec3f3137924fe1f9893e8c6f0fcc31b4a2b87e63402511c3f316e915d61f985748eb70fcc3ad4a1787e633fa508c3f31af927c61f98d28938f0fcc69f499b87e6271a060c3f3018126661f98b2a8e370fcc38d471f87e61c7a191c3f3064506761f9819c932b0fcc621498b87e630824c0c3f3186525ee1f98a2289e30fcc27843c187e60f0237ec3f30df91e161f987848f4b0fcc3d2470187e61c02336c3f30cd91c5e1f987168e0f0fcc383497787e62ea23cfc3f30f3d1bfe1f986fe8ef70fcc3bd496d87e62c3a4b4c009002607ca073c14901cd0fbe15481d519c60fba4b2c07f0241134e3c983ae89a3134426986748f9b0fcc3e687cb0f161e141ca8abe8997130c265845092b710944f849538ba60ee454840438736010a0fbc67d03ed24fe3408de490eb19f443a49258d06383a306c60b0c1905de357817682df1aa450b416d82de05b248fc67d1a091dd603b8cde82e719f40b9467b8cf61dd23c6c4a90f1924762468a34921b171470f48f38b9e3872468c67b17f504562468114917719e46bc46f3893a2aba378c67d18b50ff633e83fc8a5b14b4379454d8a5a1bc225ac52d0969140e29685028a0314b428044b38a5a12ca20ac52d0829104629684108a5314b429445278a5a149a00cc54d0031068e0d180188a33146400c44f589ea0062279c4f3003106c60d88018891f123c00c4497892e00622a4c5490031152e2a58018881f103c00c45458a8a00622a1c5430031147628e80188a37146c00c451f8a3e00622a0c541003113e627c801889fb13f400c440d881a006227dc4fb003106b60d680188a8f151c00c44a5894a0062257c4af00311bbe37780188ddb1bb400c449989320062251c4a3003106be0d780188dd31ba400c44a189420062457c093011616b2449c3e919a10fde31e839b0b5d0fce1f9897687eb07b43a343f39176224c45788d1123e0fd41fb83f300ee23cc00c892512ca2474375897b1ae220f43cc87ab1766254c49f89690906243249fc39b1a9524964798925003112b62568018924b1224479801909c6247462586eb0fa625ec5098c1e923f247448f897700ee23441fa83f707e6081c375897b1ae21714508491f85b225da486c0f908d123ce4bb86ef123923660688bee91770b6c48e48af85b2247244dc30f1541144e09f8d58864f109406580d10d1635a2176c5a7117e17cc44042b5812a055443e42918bb2169a133c1231a4907de36a86d30656144a079c325149903b61bd84a901d9006649282b505da23cc079830306220c1c45d890d012a3614133889b158a0a440488a3703ee006419385e9161102465628d910342208c50d8091049620d471d8456913723cc0798307121a0c4445d80950606249415a82ed1c0213dc6ae82530d6e00642e3808304f209cc2f980351136266c19a88af05ee199c09b86eb0dce0b8456e8526913703cc183890d062222ec492830309ae0bb446c8267132a21be30586a3120d099e15a88f304ce38046ae82530c321d0640e85c704e903ce17688d90c8e26540798b1a8c8f182c2e581db18bd03ce4928bff0f7e1d2c3c9899905b6226c32382c3137620ac69580f3154d0ea670d83a88c8f135c14343a9903a30da133c2b511e602546c28315123e298c0b4826703e217a2079c2b50c0629dc492895b07520e7c17688d90b9e184403b896d127e21bc086805b130207640e6898b090a0e4c595874108ce191c20480f293170ad4219898b1c0610943448d0b0e65260617688d9124a0ea4106c5cf04191d062428d1a87530bb446c85cf0c060ee442f86390ba2072c44082db06be226c02d8bcf0462191c0fe83a9072216ba15ac2b516351be618a85c704e517a618a81a110461dfc6d0432984c6171a193c8f3062a021419442b593320c9c48688f31302249418a86a3172622ec04a869b06860d2c1a482b50bd228dc00c8d9902762da44a68085126117a6193890d11e60c5437c808304e6094c12585e907d22da430e8d9914560e222f4c8f301060c540b48931004e04dc09f8097171217a237cc8f3064e243404a826b04e20bdc09d813f00322da457242b5930224941a4834b0686266434e869b0d462e4c45d82db11360c9c48688f3062a0bb437c8741010600c40f8802902d20ad44348c3c8e8323cc04a82ed146e)) (q (ReplayFast.packedGroup 6 0x123c48541a383462cb2426c1e71099183e2538460805b00b4075457f8b92183c2bf48f5891a2282477c45711de11622bfc1e10afd23c635780f291df109425941f58d6e0aec0fa417f83260cb40bf48eb89d22bea345cb1507361a2c31e8b591639062626781890a4d1a2e31e868a91cf0ee44068a910396180c6dd48e5884a123c229470f8942298a383ccab124905fe07a81730a1e05fa2cac6330dcd0eb60c48a688493158415d8674845328342ca405d880a192414283ad11fe08a402e870f0e0e03fc12448e382f21dea462c6a50d4e1e7a3adc64b0eb61922053c0a71899145636986d5065a1452453c1cb15ad1a2e21284910d151d6e055875a9113156c4094871891e340a42cc0bb09ae3222108c5db042121362b08b548d170e6c345885913f1087e2298a5908b210a453b82f8828f222447c88e50dd6051c47d8e4d114d051e4388077111223e4473884d0dd623ec351869b0d3a1a4416c88c51782051c477848909c6253c2b488f111ea25944e58653072211d442588eb080a2f643ec81cd03b2087c0cc896c88eb171423a465394261eb47068cfd1819051e47c82d9118a1a441a183470d3a1a6c37588fb10e204343298147122a279c3d688e302de23d248ac8710d462f0444488f911ce0e441cd88eb091a10145d9879b0ed61c2c12a88bf039a2f444b6821f16d522fe5d98a5f0f35051e47c86eb11f621c444488f1090603e40a387ad07220e74468880d0f8a072c52f414791f21bac47d887111120c2c19680f909061a8c4628bc111ea182c2e58bb1122a051c4688de90f891eb61dc85a7117e268c2f9885e8ca723144388889021a23e463785a110a223d43d683a11bc6194a3d6c871021a23e421289e7073e2acc1bd80bb1baa2bb427b89490f5a36e41ac49e7884a00e46858b7c92cb138c3b087b1104a0b146db8b5d185521660c685288e5f2f446498c76843f016c2e7807702261db43978207043e174442c494f891200745c5491590e2173c02d821d1112101424688e711ea295c6d7874b0f2608c41d7836912ee254247bc5d11101222647c86ef11c9221e00e8afe90ff1a943138b6c90e3221c47c82db11c9108e20c847b0a1621c2061c0c301f2108a430c48f1439213e28c84d481f7120c07d47c394fa0c223a2c55d0c011c7e3b4876713a6270460a4703873a16d2367c60b0d950f7633b8986816f11641ee808b016e04a44f78e41021511162f084448bdf10a41ad42118aca08441fb459783fa16ec31285970c7a2dca2e3c0e300ca04a229ccd8b0dfd02a60548a230a710e3e509838f072e32443c486ab0f090e3e3678813071e171a2f4c8891106313c6af45c78bde0e5c3c5879e8b5b1ec4589459982c600b40b245138196370a0f7c1ef14e102a60548538882307f41658cf30b650ece1dc858a871f284c0fd850b0cba118c32c8599192102a6054853681430444050811285df1bf45d742eb8c2e2de2024c30706222d0448a8049118509560ec82c481230af45438141012d01d638189d8809301d403d809500920f1c1e68ac70f86094c04186f9062a07ac47087450c3226840148903006217cc2fa85c70122262427d89a704aa16b45a480bd0822129c02283b102aa2aa418f8d4e84ab1adc12a867304d31a7422a409180ea01241e383cd0866140437789a680f7054c2c04075812a01241e383cd158e1f0c12980830df207ac47083150e8a18644d08903006201ec5478989034e06bc2b488a280930c540248ac500ea1ab40488bbd0d7204fc498807f010603364058a86812302540428165027604dc3e1803115ee009c13e824b07c202f404b40758092025418a8a8f034e16040d7882302a2228c09d83310bd21f0c0f881eb1342238404885691311012618a80490b0201d41f48bbd098a130c066884f12ca057a066c07507d22ef427a86031622262426b809505c6056c5a988a3134e122430e8da317121dbc395874b0faa072c63b86f9049618ec5978b890146122403b894f10fe087438f81d914162654149896301ea25dc3bd8ca516e901d602485811622262404a831500ea279c0908acd05ee0acc13288e102be269c5a988a3019a2ef435c851309ea001c2b489a0819b0c544f38121159a0acc47082a109ae0f1427e84890ad214ac4d08b0b10be21846d185c512c6201c5a5407580921604588898909ae025418a81cb065209a418f8b6902420ccc4d3807f04f2057c17582ef00621f0c06c80cd018e228c16287610ed227244e98b0513260e3c5de84fd07be14a405e83b312c601d456d81ed13410e3e26b84f5098611c423b849b11ee258c56d89a107721c42134c049062a0bdc134838e809304fc0248bbc871f0c541948a1b1622057c594803107c60e3c5c78bbc8093025409d80490f852ca604a815f0062269c3e182d90d3632cc6698b2896170c0c30182a106520acc47089a70c16268442f85c5040e2c2c5b14b8f8d72001c2894b1189fe13dc5de4b0b925a072c4f3812106922b3604a8acd04fa09d404182530f86331c5de471f874615a44d08b7b11f6370448a852b0622230c04a848909c601dc051894f10fe368c3b787f30e562f445c481cb039a076438f83ff16161b0c6368417083a264c415882f06be001424d8caf0f6a023c3c7819313160e54486471f8cb22c440ec81cd0746087403b894f10fe) (ReplayFast.packedGroup 6 0x1da44dd8a130e62274c41585b3052e1224612811318b22f4416580f1133604046ee899d0b2e14ac1b680488203122461284d907462a3c080836c8b6718e42dd898313121ba41dc8b7507ee1a8c3128c9112fd0db603b84d90b660db459945b380ee10fc32d86d4852f03e423f8112844b27140668069044a1bbc14b85cf12c50a5e11282970b9e24ba14bc225138a033410385b3092637741a18347052e088c3518c8b113605ac0a3852310a20ad404a894906b207c41c3808e8b67089406682070c7216ec0fe839d0b5e0ee46ee4225938a033410386ef06860d1c14b839b0b66271447480690446264c02480f909060b043b48731044916ce11186a31136051c10380cd138a0d0c1a3829707360e4437784a711d2088c64585b310a22abc45c809502aa0ad44a48358955f03e424188d10f8a1c2c11245b399162fac49d8522852f03344e286ef040e18e403482230b7607f410e85b30f5a16bc33486710aba18ec14b82f90756172c4d0894314e7322c29149c591d2043462a48e9840e01a42dd88e9138a2abc2e585cf124e24b4445891b14e62a2c4734acd8b96249a557c9c500d214b24e2c0cd11d2081c31c8069044607f416d88a3111a172c2e786ef113a22445ba895306f6129c2f986a31916226c29185e9108e0dd2474c9c5040e033403481fd043a172c2e78aaf0dde23a416d889c91d318e45ba862505b624741c888971122212c4748898955f173c2e589c50cfa081c034822303fe08744458927122e248448d884b12462b442968419028e1a8c5c988ab13a22a4416087650ec226ec27584dd102620ac69583c10ab52a460d48cb90caa025427a84fd158e1fda4e2c0cd00d23652474c4190d46142c23d8a049113106407c8b0508fe2e9a066c0cd1103172c4cf4599812a041c6c88b090ff9148e59e83159912136c3a040cd80d2269c111820703fe07f410e856b0a461a8c2e7897512c2226c4d385bb028e0334428856b12960c1c59e88e71376261c41584191a562202066c9a70d4624ac2cc8c8b11820b8404a813f0b020c5435c8bfd13a203340af45998e1e261c2cc8b931181166618a86b9035e13d409f81650b32033603f80cc8e8326ec41587610ef227243518325060e2c644dc8a9309ce0302291c069134e1a8c3a08223040e173c4b089530a46226c0a347418e8215ac03489a7040e07f44c384e30b9e25d46ad8419138a31fa3a0c56b00d2269c111820703fe07f444489870b9e25d44b0841911d22eb42f5856b1256252c351889b1726051c4608523063622044288253158e1d02440c6a30cfa322459e84eb09ba22043b048e9934e10341bb86a31726230427e889b028e148c61c489b8c26226c55e488980d2081c4d385bb0b9e25844a98523028e0c3c4734881878222223b1c42713511ba62e7895683d307a40a343759b5625bc3398429084e0fa4474406995220dd4375806887e3173c4484225844e044a082c0090026005448081f30c36021418d888107c62fdc082416b8b9e22c2034c2070b761a1c0fe83b90b6218d431986250b5e08941118203007e08742e7891b0d1e248c3b18bc706ee218c3018e1507c2051c48b8aab157a1d9c4dd87a910562abc1df86e905be01a43268e391a5605ac1f84aaf894e374c557892119de222a3b1c3c50d660ee436686e90ec6023c47b86030c4207a40f887f7085e1c44405881907552b164ea89b88ec70d7c1bd892108f6106427189af0875005e00b800d002a0d621bac2070b761a1c0fe8a91077216c4319856b044624ac2e7897512c21d8c45086ed06ea16ec2d6841908f6138c4d7843c9567184c1878d9b15792a966428b3c8b5b0f141dc89871466254c53084270c4236ac0f483dc86eb081c2dd868703fa2a441dc85b11256173c4b0876311421bb42b589750c6618942d782250446080c01f8bad06ee2acc2d6898712a60dd41f488c112de13a418889de8b5b25841e8868312960e44219841908f6138c2d68aa509c611ec5624ab392c20f444508683072211e451984e315662b162058ac50c06218a562c64d1b46201a37dc6fb11892ace45089611466138c20c84a908f2252c2d68aa599561a9430386c310561ed458945ad930e271420c8c1303f616b23b1c92b0dda07f4548856b040e173c4ba80f9044e088c241876302252a462e5899f0dd6249a547c99313421a3c4b14a2b8d12248a476cdc719a9214e3408852902f2e8c67647dd86160cac19680f90a1618ac23d881711da280c39487d3107230a43ee8a2b192129f61548c7083db07b40a349e5884e38544f246d987860f2428045258a1a14921c7c50b142607ec64888fb0db2196c1c7846294ef139c6284559884a2a8c58a8a0d14b2331417d42018ab2080455240f381e620923eccb47028d18be271848d17661f643c987950326273c3eb880918a61b0c5f186070c5e142451b8cec85db0ee41764a718be6169a534c689092610945f8491d8c7217443d647c189c61b0a2bdc3650d46182c2bd86c30cba38cc415467f8f823432028c3930f32247433f8d5101f20824105805094c7182c5a54a5f862a051a0eec2cb100607744b64a5785b614b20aac1551ba9279e339866b085610b417c8b871036094c54b800c922b11ec21d48f9884a23e2485c6fb01fe1bfa25fc48f13f112ee25f84bb0a6d23ee2848cf891f3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x258c2c0891d07222ecc2dbc9fb0f3516064d38801131221bc5778963080a228c024848d00b6087414789a10b6e0e7c53484d397fe0d7c269428f8092191a0d1c4fb012a0c642c0887d0bde03940418adb08b2068c01a828e91070c6c0b5487194ae269a400c80115e121be56c89a69003269c56c80490a5518c60cc88ff022d0bf640086ff0c620bf2422c37f12e50f3e1bd83cf01b610a4661406d893a18f4036480389f605aa3e8c65b0e0f2a8416146f38d52226a2acc2a90c261562163c31109da0b1a329c48112cd18be4da8da4835f06bc0b545b793260e74594891c8ab3173c5a5416b82d62302145c28b0c960a041418bdc8287297c61f824f05762d4459582b704e905062f78cc281030af417c82fb0496050c0a080970f1a0abc040827c875b2ac42f7438f884a2a8a036c5db00da084437985cc8407080c38342d58c561a8c03b82071c1a27ac64f82d50e92201441287710aae0cb44798ced14ee20e431f8a3482d705ac16d88aa82d705ac37588aa82d72cfc45288ab02d60e3c529839f0ab20eb437745599162220c59f88a5117a2a6453d88b6875b2cfc452816b118622ac63788a911060e3c458848d14a61a246c7805b073e081c03b88450ab222dc5ec876d03aa03bc52f869d066711cc23786730cd610ac1d682fb066614a22acc6890926109453489f9143a008c685845316a2130c46c438f967e2294461816b040e171403b8883115a1a8c2d08bc1117a17741c7869d0d22156445b8de3072211d43fd876b0eee1d4412a82c513d6200c2cbc1cd12d915664618b3f114a168445e86a300ee122458e89651396194c135c39108e905ae0b588b7110609ac45888c3167e22941c78b1d0ad20e6c48e88bc871f1bbc455426b918622ac59f88a5115a211453d88bd123a0e44351862f0ddd05ae4618883167e229413588b102d60e3c45e85b7167e229402d88ad108a182c2ac8aad0e962f3c11882ab10de135c2cb8deb1209165e02d88ad06be0da44388977117212144a845598d462f04305805b080a12346d78a170e56201c26d84e718b22e321c7c8b100ee230c4558b3f114a22b448e86ef072212345d987910f36272448f876b0e1622fc12a81cd14162f444b6426b8c72230c4558b3f0bae0d0c1a3838f117a1eb4473880d12a62ddc18781e903e2186418e826b06b21f440a182f6871f2cfc45288ab0d462f0437784a7074601dc44188ad108a172c0ed86470c162ddc5a384d709b6139c2ac88b90b2e120c1858bb1065a2ee4459838f0fca302a5a3cb3f10de229259fc2d911551cb6246872d022d0e2615e813b138a057c03f808502420e245d6499b812a2ff459f899a968b0aac6554b438b92233a29ec1e90a792d06188852a96671f143b584c8965b13b41888cbb08852ca66d888e0963b355445c4b138bde2eea588c84911ae253c4424887890a10644434add89062b72585c20710a5159e2b382510c012c266338c18959317745644afd8c1634c257dcae91926311257bc7330926140c1f1845494a722c45298882851f0a54147827295db207c3fb40af89ae13b445580af13e5083e107858a828f0f941f48450805700ac0a3407b80f6051a548ca91028d16662cc814693cb27940a3415582aa051a4f3c9e7028d2ac65b2814693e727cc0a342b5856a051a1d4c3a9028d25a65588146828b05140a342af855e051a194c329028d097612e896887eb0fd40a3497992f2051a2c6c58d028d26ce4d9814693eb27d40a346e38dc6051a003c007028d286e50d814695b736440a34ad784ba3812498c931028d2b1e6ac814684af095c0a34aaf9c36051a555ce15028d07e612e81f88c8319040a346ad8d5a051a031c063028d2a5e5ea8146951f35740a349d1986e051a4e2cdb5028d26a667381469337341c0a3494d93a2051a4a4cac7028d23a612e8aaa85d30ba40a34095812a051a3e4c7c9028d208e54b8146841f083c0a346938d26051a40fcb87028d06ce0d98146903b20740a347ff84ba2fb23d0c81f028d1e364a681468eff1dfc0a346998d32051a39bcb7f028d1be65a181468c4309745a243898712051a03fc07f028d01f603e814684db09b40a3426384c6051a132c265028d0ac6158814684a7094c0a3425184a2051a30dc25d0c4109c613881468c3318640a3426b84d6051a041c083028d093e127814685670acc0a341f384ba07ca12cc25d04b109ee13d814684ef09dc0a3427984f2051a042c085028d02060408146863b186c0a3427584ea051a13ec27d028d07ae0f5814683cb07940a341f183e2051a15bc2b7028d0c6e18d814686330c640a342a784ba0c7202ac055054d1b563b089c905a51ab62b387368d5719243c2897b0ffe23fc68d86308ccf1254333424b8496051a333c4251a0627bc541835685170a2c1468bdc82f705f40bd46618bc21e32139c273028d16ce35587a08093012449645818b02051a2cbc88301f222e22c0c4fb056900ae039802b19362d92076c66f19ee03b229ece2b028d145e28b853c86db27245098a9b0daa07f457e4285894226a2113c2d911ad089633086670cc618e4469899084471944142864880f7025403d81ab10461604356824b0276054437c8903106a115c3358b2a8203377424d898c80d308944e288e9019a01a41138223040e080c0fe803f043a1bbc16285cb0ec2) (ReplayFast.packedGroup 6 0x209429b86450f8108ae03b85c5009216ec10e8069020e212c37784890d4622945c98d6f02d637044b28851139202545ee831f02aa0ddc1bf835719661ae44a44155877223dc2c78603039610c2083c06901f211fc49c822b0ed901162e28044816332640b54045808a1e7405881070e1e2202083c0450f3a01242e5899f12a622946f840b5894216ec00c84f309f22eb42e5899f101a254c0dc85f30b6102c6024804501621e742dd85cb133e0dec406895305da072c3018391073602d44c881070cd617dc0aa88a104e21ae440c885084e3120c28586031be20c3c3e88b3308c505564a98433095216b40a38bac820f0124022879d0b96267c2dd80b112a6180c0aa8ab51be103ee0de810701f505564a9880d07720f141e684270c3619d40f8880b162e239a07dc0cb14b502c6022879d0b8a01a4058888080f705ac18d894b14d6148c2cc807b10a102c6024880d12a6072c30180b10e1e0c346f840b1925601244a9880d044a142c30181cb061a322c6f88271140e05ac42884f7027e24c2022c79d043a01cc02284130c72378c4a340458f3a01cc024821d0b8a172c05886ef0686055407d88a5008903ee44e898d0d4622a407d415580e6129c212868a81f7129c07d8beb02d6214415a809502aa2a3c3e3404586f6378c1dc880d12a607a40f8831d0c3217bc1ac80171b8a011406584c7140102c649389530a5a1c3c0588aaa8f3b18043ce86ef1167173c48d479d8092377445886010c720ee435185bb043a173c48d891d073a0d1c1a1869d084a22a445988b710a21e740b58af719160ea40e58ac08f3b0ad404a8a8f09fe1e7460088b98c322ac245bc4251166214435c867510160e1c0f8858e916710943ec46018b9e25822cccc8b02d6252c291831b0b322142149c2930c0122c610e8da6915b13dc0b5436d8cca19bc357836c8a330c3c4f142298a3208a426a47d995c21f643b0487589f22aea3ecc32510e909161bf87d883530c640d4899a82170b941738245025e042a455c0f912fd147628e89fe811328a4044863d073922a60ea889a914b0754451c6a3113515663b387a90ab121f62ac891a90e3249c66d891a8eab0abc0f582728d23076c586860b0ece26ec4e0882b12fa19643e0456383d62a5a27dc425092236aa25fc37b0e1e14f2126c4e30d95042e1e0875480e7295c03940b195a22322039c4bf009202c4039860b0d4612bc03b82dd05b623245c985cb0b42191c0b58303197206a454880830caa002406f824d09ae13d427e86c30fd62f1c412883106ca15744e4875112361a5c2eb806503fa04a41fb810a897f01245378072895706a40b5407380e60b6c6b040f3808e02a2039c07305b6249c02480b10a5a1a8c2ee869105ba23245c98ad102d62534548813103ee23f418c80f283ef31bc58740f3812a03cc3fb86b70d7203645e384fd13e504c63b082c281e706a404a87f701b204ec15e816305fe13d4255407394ae02c402486a3086607dc31c82db124e174416e8131077223241ce8ad1172605ac0d480f3155626a425f88f703d207c4046890300e6040c06c812881e706a41dc86a3078a10ac28c84f519e21954696860311fa03cc55344bf8772174431c8aab135233c45a483c70c762dd20fbca5703ee0b6c49341f7873e02c402484bf03ee11f416d8a2b12460b744648ad111921a8c27d44bf85b6246a0fbc049073e02c42b182db122e215451584bf072618ac5ed81f68ac70b6c16e804901622324568856289f72e4c637816b09f623f20fbc4190c5619e435181f68ac70b744648855122e18ac33c86a3172631bc0b588fd09f6248c20c839317b607de23a87f30fea273c392883918a6155c0fb44fb812a0c640d481b71c4e2aac3fb80df03e2020c13d8169095713f43d04369919e2f9c46b418b8e9626d44f140e1819e0bfc17b818b194502c605884ab06d102c60248a5705b6248405884fb01c206a44f7865508a611645258cc514b20d7c43889271afe167416e85ef11922b44555881d0d5a159c42f829b0ac521c63058de110561fa425f85cb120902c654580b1124e191c25f466782fa1d6a058c0b1097f0b74464426b8c06184c0f68a6681630124545821d016223f413585d111ce24741ce8a89148e0b0a135c049016223f43518a8907f502c60248ad1043a2a2c0b586a30c5e1dbc3f9883704d618e42e883b9123a239c1ce80b10a8214644728667037e083a058c425016211c45af811906b211545a8824884d73034282826b00ee27ac22f847484d701dc515892304d612fa0d1ccb903462a2a437c30f03aa1d92400c91b17ce28aa1b4c2db12410176202848107262fcc1af83690f5a1b2c5838825105620b40fd87950fd21ea402e8d128f5b135c2748459051f03840b54049934e2bcc024828f0b76269c05188e10b9601a42e785c51342258c3d6839b1326200440681cb05821d844e482d301f23652400c28f134e23842e789630b8a172c4d080a30b761eb41cd899313122b640248cef10e2228a147c9a70d3a0a3a2c0c6111b2d0a3e4d3892d165e269c400898910de2bbc02488a30146087414789a10b02378c1c8887d040e0e8421280bb09ae0b0c3b089bb10a620ac687487d809201dc425880d12a6264c0e58603090603e41608761137607ec4158d628b0321bc4d38aef051e268410e80491146)) (q (ReplayFast.packedGroup 6 0x18ce1c98a451a6e22ea2f3cad908ef0b74445852b0c42177c181830f062232e44e88477026e04fc1578aab178e021413e447785ba0c0c65c864512460c3c2f3891b080a110c1cf888b0c66138c24486210bbe01dc33c862b0d4628bc11485050cd219bc338847712ca0bec07789c9136d19e665c847505ba0c0c322892306220c3c22185e7073e222c31984890c42177c4b289c9045219bc33882ff05f60a5418f833d012e34ec157807f01de09f423b8521155508a6219858f0b162e544d4835f07ce180c01982288bcf0b7444586210886177c2958303061e0c4465c852d0caa179c33882bd057607bc3fb45e788ea0bfc17d82950bce0cf404b82af15c9195609d813f1556216a322c88b10aa253a319c0a31aaa28aa310c1ed0c2623a40e588a30c41110e4c28443039607b445188e90c430b244dd882b049a2b62221c3b9088607bc31c85df0766023c1f286210736126c347821104de084c3fb85f3085a2f1c2e3852108d918861af82dd11162154491801d1489110e6e78443039607b4451862115b1110e2ef898508660ecc047890106be0f9c01982290c662aaa114c91b09162cb4086864505861da44dd89d31056110c6db843f148a2a9c26b84171246145424c82288c8b122c1818cb9027e059c0af84d709ea06442218a1f15d118ee19287c2846b028c08282348c6b0e6c674839107361ef449146338c26188456c88e910ed1886474852a8a07037c06c87f680bb043402e42a784461aaa0a4c149054d05ae0a4850282bf057c0b5416582ca05aa0b0c16102d5059e0b3816a82c7058c0b541ad835a05aa27ec4fd02d513d627a816a833f067c0b541a1834205aa03fc07f02d5056e0ad816a8107020c0b5415782ae05aa06fc0df02d50396072816a829f053c0b5415d82ba05aa0d5c1ab02d506960d2816a834f069c0b54317862e05aa06cc0d902d5037606e816a810b02140b544ff89fe05aa09fc13f02d5054e0a9816a82b305640b54139827205aa09bc13702d505460a8816a827b04f40b5413b827605aa2a6c6cd0a9914b6366852c8c031b3435d45298d9a14a22e3c6cd0c75012637380488b5b1bb402445958c66012219dc33b00910cf619e804886730ce40244337866e0122290c5210091149e31a8048866b0cd402445238dca012228fc6eb0091146e34380488a2b1acc02444ef8d620122272c68d009111d635a804883ef124450440a18d5e07da01dc03b014102be15e80ae88c719f447c44118cfa1452166c2cd0821111e5488a8a843f331410f44218c0e21fa1f0c3550fc5068e47481a287bb171453e43d98d0622221ebc2bb12d10c9e004832680731a2401c401d88fe00721e7c65515150116272804487132004051414383d2050a199c34f08410ca62e48a62840319e4100420f83d2083a18dc68113f90c6633c847480c3007c03042eb861e0baa0b9c32d02e50aa635c89cc82d31adc0b441458576051212ec4a90b8d018e03e8062845b157c45c41bb8c722dd20a6c0ed079d04060f68b0081f713bc1ec40cd82022c6205ac51b009102ce337844b0b2101160ca814c80630b5c28c88de8053011430085c506f60ee43438953101a00a41e684270d6619d4018845709ae2b5c0f88c8910162142018c1bd08660f7407d40298c0217144068953008a1a1c1dc837b0b7608746f88029037216c4319861b15ae0f8401884a1077e25bc05986e1016900c630085c512a637c402285bb07721a1c4068029037216c4319861b07c22b5c2b585cf12ea06ec0de821d04ba0aa40e5860306f600c440c88510d6a092422383bf00960c3c16487670e0a033411640319be20c3c219831b12de19ac51988a10de624ac4288335063100a630085c512a637c440685bb043a07cc014803106520dec25083bf0a9225ba194c21d0c0217144a9880d039637c40f98031063619ac33984fb04ba0dec219832914661eb4559432983961bcc4288991061e01142e28687114224ac19a832906661b9c3108319998222bc18c43338a4e0624049825906010ca63438595031234e218dcdf106f6115c26b8ab2863323b40b5430d807a00fc169422b81160abc03e81eb04f906a618c816a82d3094c3a24107997e1b12082c51f009104064dc83d709e1025621384a509e6114a039c4e309ae13b40d4816a80d305a40b5404580d2220408286ef00d201142e5898300e60554082821d128e18e46ee85bb020e2634080839b068e0d0c6e08b7b168221440b58095066621b450686690ce22b1a083c069008a172c4c1807302aa01dc08341558b962272082cacd00d301a4115807311661bbc1f8804500d208ac37488b1077201242dd821d0d4637045bd8b410a560554428816b06060d7c04a8c6d0c06217c678890306520f141e38a1b020908ae3008069808a01242dd85c50456261c33e80691142041c1dc83a30ad626444ba88c705360c32034c22b00d201144c3892b08c605ac0d38049114a0c6c4a684f710a202544cd8bfd07121ff227bca9b060e24f2231c0d7009110c652f82f8861b18ec2f9821d16920eca176cac515c10ad66448850845701cc1158c5484e3218c5e3422b8b8a0874377884b04560114039889712fe120c024821d123a22ac034839105a63204468422b843a171442586ef0c7201cc1dc80490456226427186a30b7611ec28584230fa6) (ReplayFast.packedGroup 6 0x1dc48b885508320e4c23e8ad90c561a8c5e08bdb140a314c32b8724849b028401188c9073e246c03b876f0fe620dc4f580ef020a248c1c9831915b1041624c846f0a0a349c0824229937e368c4538aac82cf0e4c2e287f302cd08162438393080a17142718a1506c201dc20c8d1702622ffc4e581678f262afc48689e88237122c02d8c6515a903562e28ca50842193c102840912f502d601188c90142171405a80cf8ffe2d8205ac023119202d447e80a118de370456c40b580ca249c2ee80a10046232405a8167057a13b408d82a91556033c2c486b704a60d7c33a841701aa110418087b1063e20ea0b3c0b500ca249c14b85dd0142008c13887f70d72202c12781e90392046c26883010532086208dc0d7014502d60328927052e17740d480b504e21ae409f880b05fe093c3fb40b58352019449385dd0142008c46482bd0276271406782a90d7210bc0518a2b10ca0bfc18f82951586215c05a40cf95562b3c5e340a180ca249c1dc80a1060623a465c8311019e093415e82bb055d033e0118065124e174431c80a1062232e44748303077210cc4ce80cf05521ae409f842b04921fdc0f88083011e08a4019888b02ce057c24f84c3023611c2067c43300ca249c011899d08b6246c06785d101420c4465c88e906060ee446488551556083c4d488f719e2072c1f3890307c62f6409d888b0a06059a126c3b90ba218e412682710d7204fc17f824f055f1fdc14bc1f1159109c6555820f048a1fda126c3b9055204ec55589c504e1033e03289270866008c05085d1062223a41dc82df019e02f425581f1079e13d44d441ad82762712050c065124e174405081cb0766180c0d6887715b106b603289270ba202840e583b30c06275c12640af88322452050c1ad059226ec415876100ca249c2e886390046232414b8ad9087a2a9c5b788a50142180c47e88f710be06a40f489030a0602ba14bc2c9137620ac3b489d300ca249c31c83b909c6093453686c71566180c47e86a10cb623dc42f835f03d2240c21d82bd08f619d4216892283cb05143fb406580ca008c34888c880cb079444580231192076c2e58ad90d46182c16384ab052e02f41e784d70a921b0c3f5882b06be0d943f4891b17ea0194258429780460a3632388c8819f175c25584af00460c0c47480bd0016019406f808310da04a40af839b019d079608681ad80460b7a025c96d1a76048c01d40238046249c305804b1236215401189271476222c443892306ca172424581e51456245c38f82c5196a074c0d687e50fda1e644e98aff186a105c32d80050dee1e3c24c8ad90bca1bd44c083990db506b601189271476222c025891b0b920d94245871f058a074c65a8855110e07945158077122e30543d887bb0f6e272438587970f522b6421e81ad05161b6c4b68d3b04770cb401d41e58096246c011800f124d06b61c883650b7e15dc2ec83990a9e1e242d786f703fa0d02025c2dd0046249c305804b09c606b403b891710aa222c244894f1912368c1b789230ede1fcc39587d518ee079411d82cf1a7607f4077869e8477138c30584891b461f5463b88070e561dbc5c481d306de322403b81230e360a0c146828b051219342b9834108061bec63641e58b7a154449f89ab167106b60258023124e01dc48b885509c6182c35186c305ba2094418882b105a20bc44589c914261dac3da87e90f521f6c24482c5008e136463b8c6d09c22f242b9818185161b7205ec8e9088d02d627a84d50a3a0cfc05a404b8bc6008c4938181052e10f4025813b017a07940f587f6817b04dc157813f027606a411d8443028a1fdc0418563012e06b420780bc888704fc0d486b705ea2f1c04282728477019c035823b0fee1a640a282bb0cd2072221ec0d715b10a5e0f088a315b1060647e81810a9e154431c8ad915c223c43b0418191fa32e430581618fa21dd2025c4ad05ba222c2f18023124e01dc42a81611246106423f801d087e10f41af81810aa20e841dd804b052e1b4439486bf102506060b0892308320b744458855095a007423f843d09ae10fc1af81a90bc601dc31c86e315b21a8c0c0844307760ed4033840d0a96150c3fb8163126a2abc5e3444381f211fc1c8863507b21f14195832d0e1600ea0c0c66f0ce619ac17d831f11ba0e441ec4161835212b416e85e30046249c03b868915b2058437184430ce610b4215835b138a06045e3444387362c542a2846c82c3182c35185bd0aa218ac0b086f50fca201441285770c921b0c1af8401086e0ed439283911519058633984170cd60bec392831f106e2f7a011c8550bbe110c31082dd111611dc0b08311197223a40118655095a179c49186450cde10ac555858a8c8b27443198377178e13d435c884e8c67163c2c98669155613d442745e780ee116c20c847f003a0e8421f8b5b13b60d7c35f881307761ca402582968047058423b82dd0c42110c2ef839f12360c0c4748cb90622222c42a82290a9e198c33785e712461264685802308da04ec2a2c5410a8a058a2f3c48b00ee106400e80f90726293435f865e82c3275c22185e70c5618842ef80770d462dbc55384d709da180c309826b0b26162c4e8854f0cd219bc0b0885b06ee2f1c09e82c3141e13520b0c35f08ee0b7444584430866246c1cf83e70c66248c24c847308da342c506854502c1))) (q (q (ReplayFast.packedGroup 6 0x1a740048921122e1e7c12189c91026105c0618a8308a634ec06e831f15d9090e3b087e5196a0ccc2bb40618c161b0c53b8e39137216f417585510c92102c299853504861ca43f2857700c2045a121c5bd0c96154403b89c913960a2c67582ad04121d743a982430f0903de2de805d05d60874305855110aa1a8c07b81078c56209441689cb14261ea44d58c0d0cce2f7a07bc00912421a74553852d0345018e6e6845280bb23242d088c90c162fd43f4882b1372182c5fa87e5139215ac42a8a8515c6238c4f540138c1616f42b5869d0012248448d801311922fd43f4882b101226e432381a31a3e2d2c42a887111c62a12009c91b0c1615442de80770d3a0024490891710aa018c009828101ca35ac20b8425020e248c35186a50d4e0e4c56c8405090201743f88bf3111618b41b180f701f20fe44bd42818c1615442de80770d3a00244908855050235ac20b8425020e248c3518ad91c0e017444542818012248407182808027018c48d860b0aa215ac34e80091242004c3fb85ef038e35a406d82818502222c11acd6515b1004e03182350c1615442b580770d3a00244908013052e0a6408384171ad20b740734299846a018c14b891b0d462b64703844c852f182c2a885bd00ee1f4408386a10d5223f4175829583520a52031c235123615ac34e800912420c0c0d18311197223a4296838908ea018c0e38295849e051409f82fe838f1a7400489210fee17bc06e8d6880c7101430585510b7a15ac34e80091242002c072808303d62a5c0e3867514021094491839309022fcc1af845900c613fc04b8bc7026e27120e3c1c7144209ea11ac69d0012248433982350606068c1888cb911d214b415d82bd0fee2a0c04188ad09fe1e843aa833d026e0bda11ac6731236182c2a885bd0d3a00244908d6b01960a0456c82350d5223f415d87f701ca038c703888a846b1544305807704690a0603b86a3046b1f44083418d83fa36220c4c485166d05866708810823f03946e640f781ee047a095c62d0f221e544e588090b4a0a04327411f8326143433f411d83120122082ca1303f601dc07c850b09060414232862518b9044e212814712b504160fd89c901f2142c18582cd05a502f62538425162a1cca05ac19515f502a60ca8adc814311cc032c18d0a5100de0048921094e0dec2ee8023006e2e0453081bf08b2115426283e902d500de0048921094e008c27485dd06f6326c0df85930622180c72840238bba0024490837b094e1c3c01183b5074202ec27d84f9037e2f1c2af858e80470024490870f0bba0dec253840d178e157c53081bf0a921162004c03715b2035c01188c90142041448d8037016a01944938ad902261a8c31584ad0bba15842e280a9074200241ae837f03e2020c1dd83b510b6009c20085490a96180c68e80688013008c46480a1006e02d456c862b0a9e171400482df017a2ffc3f9831a8153008c05482df001200dc082891b016a198c56c84ad0046232405085c516be02f42828131040e2512054c0231192028401b8ad90152044e47483dc8153041448d8065124e02d42b0835d06fe00dc2ee855f0cde153c41181f1178e216c3198603027e23f465c8160806f008c16f8113020a246c03289270152248c296849b004602d433185dd0ac2157c338866f0cd2153c46480a10b8a140c10388530e9204c453a8303197200dc23885210a462f1c17d882302761fda01bc561020604741ae837f03e2020c01b4113820a246c05489230936008c05a86630cde153c46480a10b8a0c4458581308153351c42a80a9129e222a054c1130f6a1f5c3d889cb139211ec27180b50a9e008c46480a10b8a01dc42a810d040e27ac4d585a301fe117c054411388f63482082c3a30142008c4648077122e2154089888b0256138c2438405023e248c08289bf1499047e050839f016a19bc331854f004623242e2849f08da14141038853023d04ae050839f016a19bc331854f004623242578295124608d423980ef193d044e05083a3073e02d433786630046232403b805b0916044c56c862b0d4604aa089c48b00b6171448b885509c61014295872d0326044c32d86a50d4e1af463e8da306c2201c51b8b4a82271014271848b00ee245c42a82970a0a044c4df89cf155a368c3038a770c6d044e245805b07460e7c48b88550e560414089862312450a5e27185371a321f543088607049b26fc31b8aac8257363c491849908e611b40778505022635343694105890e1efc3c987b90ca60d840b340b5816a246c01188c9014201dc48b8855020a04ac114c405090e138c10389330c561a8c5e086110c0e28bc528863f102e23ca095c0231192028442a8065124e081c08280b51236121c202822913d62b0c0bc84e302561d2c40388f3180e322438d422989c61dbc095c22917fd041656c80231192028405a839f052a248c14b8499145609344da8519139e081c48d85c500ca249c03b891710aa18ac35183fb09ee2f041968c5317fe0c7c47e83030636155c14c80ef020a11cc237883f107a19cc33585050ea20bec479812b098225ea14cc3fb063e0cb4315820700ee245c42a89eb1c1a1dc43a4883911e61b4c60d8505096e11b45408aab0cd610b440f82f90fee1e840f883850b210a5e03b87fb0fea1ddc41c89eb01de041214ac24d139e246c05080231192) (ReplayFast.packedGroup 6 0x2ce03c888b03ca275c00489210026249c2af85df01461a7455b802303ca1b2c4dc84d711fa1ccc2298971124617bc48d81e7031a1e02051c6030c2607b42c5407985ba23242e280cf0026249c1e681e50d3a00244908aab00f2090c00489210d3a008c66284d70026249c0e5881d154a0af447e4079845a157c03c81cb03d220742f789ef1b0e1c4203cc22d13a201e42f78695123101e635685670536086201bc4f31495008e05188c90026249c01b80231236170c1cf8079096e05d403b80091242245c42a80b3051e0464103862f01921dbc3f9874b07262b0c4f588f3157e24340bc897a8167028c4648013124e00dc011891b00f212dc0f28175122e215444582c30ec21d9c4dd8a130e0a1ea44158d2b15b21a8c3158c0d17be05f451b80d48147079400989270bbe0b0c4dd882b0166028c1358aa681670024490803705ba1a74009892703ca0b0c3b0888b0046246c2e1839f00f2109c6858ad9124618ac4b540378012248403c842703ca1a7448b8855006e246c1cf83890b8602cc16e888b1a161234161892300a21da201bc013124e1a740048921006e22b43b140b38012248405988210412047a059c3a307120e7c20288c90012248403c8427037e07940ba8013124e01dc34e891710aa158406280b306be132c2c88451196e180c26b89230d8a12044e781671a3102ce03c80091242109c1d18389073e23242e281e50d3a02cc14781b70292248c41587950ca502ce20288c902c2222a03cc009124206fc0f28013124e01e42af80b3051e0374072888b0fee038c091835f06f6112c48d8389018a170c202818b02c223220c5c1e50026249c14e86030e0d0586246805b0b6e0eba091c88b1602163c29e88c90bba21f40ea87ff02c2246a071c009124202cc07280dd0fee0a3c4458013124e01e42af81bf03ca008c48d80e3160214f4464818b03f1038e004892101660374147835f0896004c49380231236170c1cf888b03ca0024490885500720b0c49187610ed20e4c2428d510e621e6415c870d0db6048c105819c8167004c49380790abe002449081bf01c60e1c22580b304871a6c4e84149855a0794009892709d20e2406286c681930024490892314562182059c2ad1236004c493855f001224840df81490166222c07383ef0196032446485df0b1617dc6ec87110c7623f2059c2ad1236170c16e80b281c70ab448d85c30026249c2c88b01155602ce06788c880f3002449081bf0026249c34e8bc70b3a01e4156891b01c62aac059859104ae21d454e820989d2232405a888a81c701e4156891b001224840df82090486038c44542ad802600dc49342438c26079400989270d3a002449083ef1aca232443a866f16010826309807903ca004c493869d0012248410485ef0fee21d406d888b006e359448d4209801224840df8013124e1584580858f119216ec0674079801224840df8013124e1a7414780dd01ca13fc44587f71a0615840d983a11602378c464891b00f21d3c0fc41e58026249c0048921062232e4474820901ba03943fb81b303c908264748cb906220c0c00989270d3a0024490824305020a645e3859d09fe11620bac013124e1a74004892107a208240ba8303062232e4474824305022f1c14cc22d0d6e05142f78b98850322b452542438cca36ac22983891005082610488e902e908261e88009124205d41888cb901ba03943fb81e585760a5435b89ec82eb275c0aec6110b022bd207bc00912420c4465c80dd16a2202c14a87f680bb10a402e40c58d421aa412488fc813f27546d240798d3a0024490845908a206fc072866f160226cc46481d511d20b2202ec81d13c9004e34e8009124216f42a8860b002601742f182eb01ee2b6403c8831105620b43b587e90f5236946a0857703960d7c04f83d1080601ac32883a1054210946818455115a056c0ae8bc70d2617e413e409f8c1615442de807910561fa42bb835f0d3a004c004892110621dac65a8da5104a0e8c03b891706e21e1c16188c5060632e440981e5082e13fc228407981ee004c02e85e300121a7456c82dd11160e8c30585510b7a01dc48b8855137238e4140865b0d4a0a643168243139207ec4e58079052e168c104809f1a8215dc0f18332813f1e9439d87ef13821dac6d28cb5137a03c40628d3b02ea04ca03cc91700121a74009805d0bc60b7444580f715b2182c4dc8e3905020a6431688fd0b7a0bac10e855107a2139c201858106060c440f2835f0aee1fbc3f687e90ed60f6c4048cb50ca2027c03c82ad0e261d7a0f2c0f708ea004c02e85e30012248434e8ad90b7a0bac03583a1084a340c22a88ad01ba03940f2424385021a940048921002601742f1860b137223f407b869d15b238e42de82eb074615443b087e5100a090c6d28d410aee0f4420181a903960d7c32882a100d60e842128d0308aa22b40ad87a104e50a6635283a30c1615442de8299100a2e4412142998746182c2a885bd00ee27240fd89cb1356167c1c8829707a2100c32488070fce15dc1af806b87760ed40358414852f1a9432d8077118a1e943c5877d072a120c5828525065d0a0607b80091242004c02e860b137223f423a869d15b238e42de82dd05d6222c10e83a30aa201dc48b8a770d861b1426b84e906060a043138061100a201c40987e7082e3442140c60b00ee)) (q (ReplayFast.packedGroup 6 0x13fc2028481178e17ac031822d00ba249c47e860b0b921aa458c8b071a32323c415882d0c86143428386250f2a1fa43d482a706c601d202ec06300122484011869d08aa109c22c84ff178e19cc0d4805d1389018e004892100461a7422a842708b213fc5e38803006e10941ce892309ae326c017891b002618e430986cb105a20bc3d487db10fa2e94464859505210176011800912421a7422c8159026e115421384ff178e00bc11682530eaa0a34493402f806e246c01180130c721a7400489210606068c1888cb911d200bc423845908aa326c14083d709ae13fc33984250bde2f1c3d082ff05f2248c1ce822d0106061c49387551192076c30687db174a165403185b4805f32e418883030046004c34e8009124200bc07280dd08a21fdc27f88ad02ae36e45e340378046004c34e8009124200dc02e830303460c4465c88e90a5a13fc45687a108ea2f1c1eb855d0b2a0ec4031811f08a9018e23a86730bde0bfc17c8083030e1d54031405d806e135c00489210026175c01186390d3a01744238455193610a42138079124e254c04782710c060dd42f986cb076220c411b876b13c6232203cc0091242008c34e805d08aa10944918417006e135c00983a30c16191c36588c9104a20c416e89c903f61dac4458b051b4a03e4160880305a6074c4d682890381017601b84d7001224840098023037e023c02e40378012248400983a300461a7448b845908a2340c0df84171246023c493860b005e191c46482dd11160b0c07c8761137625044e481fb10560b4c6f0815d13721b2c362828915b2136c03c402f8cd60c0c1888cb911d20f5c07285ee8047004c34e80091242008c017844f06fa00dc52580b306060c4465c88e901ba1ae41eb87f6816700244908023005e113c01b837b124e182c25b80130746245c32387d111920b7444580bd0586248c3b089bb01f227240fd882b05a634ec6f0815d13721b141448ad900f30a5c4d6403780122484017837b124e182c011844f09ae01e2017c0230012248401789270c1600dc26b83e3178e01e64568311013e1b2a01bc0230d3a0024490803700660e0c5258bc6806f246c01789270c1623341af80130d3a0024490838b07ca00dc05980790aca29fc0e38821013e222c6f0823481671a74004892106060c4465c88e9038e093c14a827b037e328203cc91b124e172400986390012248401c88fd0c8e232417586e30bde071c33a809f1bc211d201cc91b124e172430580130c7201dc42a803911920b742ec888b05d626e4412882d013e27243d481c718c20a2c51486250eb500e60ed8a95120900de01789270c161a740048921198a032c3fb82bb11fa32e43548aa115c100be01180130c721a74004892107720e1c1c0859d005e292c01b86030c3603dc16189bb10562a9c4dc851511fa202c500402f80460024490859d002618e41dc838709ae131c500880b00f1008e0098639001224841e6855d004600bc1c3837b0072112433a80b3060632e447482988167135c00980b30b2a17cc3b281cb10bd02ce26b80130ba2157431c85b103861fdc15e8079991223f201cc0130ba2157431c8009124200dc2f985a70b620e7446987330196070c3fb40378026174431c869d0012248442f81bf08a61ccc2f7839d1086268a017c0130aba0f1c1af869d00122484493860b005e135c01b803912360e2c4ad88cd0b9200d403c86250b2a17f42f98c971bc20a8441582770fd215fa03cc39d002618e403a85a70fde17643b589d9119100e601784d7006e249c00986390d3a002449085d706fa191c4648079105637842ca8ad9145213a401c407993760b0a03ac60b002618e448d839d0b92169c48285d91191018e19d8216805f00bc01b805d9ca6249a01bc023078e004c34e800912420c0c1888cb911d20f5c129803706fa00e62f78062806f0e2c65388cd01ca00d4339806904e602e417c402f924e0d7c01180130aba18e434e80091242112433a80370606068c65c88e907ae0af412989030fee0df4017891b04e617241508329100e1f9c4e78afc806f002449080130aba18e41af8023089219d4493860b006e0aec15e89030fee0df4017891b0b92017446480390a5a378404f880280bb076c03a4039802616542ae863905ba17644458ad90b62381c4f0823904a606a41394037924e182c009855d11fa1aa43648825106227243b580370b2a249c00986390d3a002449082c103b6232416e85d91452222c2d882bf03fa0c9c5d582d2806f1aa40098639006d008e35086b70bee13bc65c8023124e275c57c40378fd623242ec88f08047004c34e80091242217c0e581bf0eca135c52c40138d3a002449081e50046004c01c86b714b213bc47e84d70c562dbc4128a130de1004e0118013124e1a740048921006e116422a8c9b09ae109c5e384f909fe0fa41568589123616ec2ef840511920de40d983ac806f008c0ba8013124e01dc34e80091242245c42a835f06f6167448d839f14960a0401b85c309ae130c2028cb712460e4c32984810f221e5409589cb0fae2afc0cb8cab0a6d00e600989270012248403c888b01662324062805d06f6246c1cf80391b1e248a02ec02303ca004c493869d0012248422c845509ae297402e403980f2004c493869d00122484344842508e624640688038818b20c43b581e50585) (ReplayFast.packedGroup 6 0xc08f84750026220c15982d900420bec03c82f9027604fc03f82530ffa2eb4447822a8043004c00182b3023e220c15e87fd010607ac13e82730c3a094c17980211759062e28f88de82c300dc183882682bb0cd4070c2ed10a1032632484c30191033e4e787e71a5d031600980c50a3e2282062c1a9002604ac01b82db018a13a418889d9137620ac36740c58006004c09580371106069c0b78851023e036406784d709c601a406281b3130d033e01b887b0006004c44181a70c1604ac0b780cf0a36214419a84750b96076c30687db01c205742bc8659120d05764b084050b9621ec03b87e50fd22724404818b0c920aac312815d0a760122070c60b120e21ec305816f019e146c428811f01b211d42e581db00ee19644be87e50fde27243a88691130e28cc07181610d2e22b40fe878d175a1ff4129855d0b2a097402485b508d60382067c1db040e2b8c0678bdd11c60b4a0dbc883056e1dfc15881370122059c0af41b38106187a0d4c013034b061c5208884831b146c2ae85950b61035606a8096819f15443b787730fce1c143d385c112f900861f4816480230684067400380060c3c32380368007063401b81e1002604ac16b82d9157a252c45087690ece26ec30b830f13a61d644e0882b002210cc17586c5137218543048e390cb21e942be87570b920ccc001802104c2097c151824683470c844bd419f864624fa0c9c71b05a1063646f851f002500464c3848909c600420c5c32912c1061e16b8a3e82fb11d409d867505f60bfc19d85ff04b105d615e81ac82db067c09c816281b3037c06c87fc82cf020c3fe416183520a3c66280c482bb0a2c0b68a2282af16540b440c582ae03120acc66f084a1c0a0abc1a500f1007643d8991003a261a0a3c147194d052616b88a0825716b4009412785b6004a064c625009101e60d480c900f2025a091c08502c9047e23a80f6818b032403c80c500d1046e01b8ddd168500de01b81231c9a055a074c65910a503562938048806f055c01b80d501d2249a06ac8a511b502360d4815f05f60fac041880b0a01018e0d4813f026e140404b824b0e6d00de01b890f02ae048c4a1831515c100de493834b02ae048c2a68063011a04ac01b408d80c6249c44182bb049e0a5433586b90d6e333c04284ff02ca04dc3bf82790d3a051a01bc063124e220c071808d029200dc0b181f5027e333a046c9271106018c07188ad199e1adc1298145011a1e3421882f70ce604dc0ac877f04e6240c134408d8686249a031c12302ae260c27189271106267c16d889d191221440318345069a06ac0d0809704960bdc0a8827302ba09e2031c8731306048c16d889d129e2634344808d09121a8c4a182d90d361a7446d8bc10132047c19686ff02361e2c4ae839502c20c641cd80631a16049c5a6406382460e6c0b3806301a9059e1cd8b1b16ae140204cc4890e5d0236091898305b6227424486a31106250c4398099011a022c15b82d90d361a7446d894f1782263408f832d0dfe1e2c03e8127042e046c4ae839519ea1a7c18c81618ff61fcc3b589bf155a09540e6898a82371a8c5e0894f091201dc114805b023629e45e1407d80fe01a40af813f0276140439b807d02c1047e3518bc1129e1224271807702ce047c1fd811b148e09541628995039a1dbc4df898a82cf064c2878a2c8237122408d4161849e1b620aec60303962e2208dc05b02362f6459a853882af249c28f899e82930354095c0dd01ca1f1a01bc883024204ac1788036804704dc01140d58352058c034813b01a904ae03f803700d204fc09d80e5028a1f1a091c99f0dde249a08fc0770e521cac4e489b504aa265208cc5f50be6231a07bc2bb052903be09f803702ca048413682f681d30b644cf401d803a2d6a071c4ff010a01a206ac0830f8d034609d815e819f06ac04b40c988ea0cf4064407988ea0cec03c40c9835204dc17d40c580fe025a05cc99f0b922582059c51b0b2a13bc14985b480fb01f41f483df144a09f203cc24b05f101b6422806c80bb2d5c02e407586720cdc04b40658a2a13bc5d640638016292202ec3b5199a0ef201cc38f00ca010a01bc07f02c900be28280ef1251008e0b2826505ed004e4958009801224840098023005e00e40df808f124e0a3401b80230d3a0024490805d09ae340c1ce892308a219bc01780130c720b742ec888b0b5e03e416181fd0da9017601180130012248401c81bf011e249c305802f1ca100e601780371236008c009869d0012248448b8855108e116422a84d70ce610942138923073a01742f789a5119222cc0318405090201e407484ff0a7a0a545e3892711fa17ac30586a900722c1c68c8363054a2d12031c0370026002449080230d3a1154212839d00ba17bc4d288c9084e116464d802f09f22f1c0318647124d018e31c806280bb00dc004892100461a7422a8425073a109c64d8459002618e402e807909f22f1c03a800912421a74011805d08b2135c017809f813e1b3a03cc0091242008c34e8455084a248c213845909ae00bc01b891b0026245c42a816b080a12041e883e911ee249c30585c91c0e1b2c445882b105a20bc16e87e90f521f6c4648223032e14dc0ed8c0b195501d649380638ba229c447b405d80122484011869d08aa1094491842708b2135c64d802f006e246c48b88551006)))) (q (q (q (ReplayFast.packedGroup 6 0x225c45088990bd2124c212873308aa135c1af87ea8087062c007803b000600dc0ed8a7310a2220c021847900e6225c2f4834b03c6135c0254073800600ec02cc2db0a99010e01d8003006e076c539850b0d4601dc2e580430c162f042028d191432136c27386290f0a01640d4897b130220fc07f87771605016601b85cb00760aac44f805910221d445924043806e062c428800300ee220c007803b0d462f040398897114222442f484a70696010c0f1407380061a8c0c58077001e00ec01b82db130e01ec021cdaf09ae1f5441b80f2801f00ec01b80430ad200dc021805d03b600ec27180030d4601cc0aa800f0c161fac44887c1019e0d7c412882b100e1fa4554897d0c72175c2a784231132126c137839b0c4a37dc1da4073824e017601d854d0005010e2198047007700ec00980430dde261a021c01300860b6c0c58043014e017453580730095029e001885100ba29ac01b8307047a2cf202eca3d0087004c37780428097000c35180370c160e32011c88300461dfa021c94b1142000c35180a7006e060c02185cb161a1d843b487671376272439889c10f5220ac13f8905039e1b0c21c804a808700ec0c58003014e03840c1867d10f62284351803711be010c05c801d0d862094509805d0aa216f4083405d892e062c001803b0026220c1598177035e176c1cd80ab022e152402e40b98086062c05380030026220c07088df056605dc0c1867d11421a8c0d7803709ae045c05c847908fe10e421a8991028a1f944aa818b0006176c58a863d0cde19cc335842d02321f2440d4145800600dc50988130aa202aa05cc18b014e000c0098883035e038426b8117008622840c1867d12961a8c01b80b90e521d843d887e5100a0b1465a81450ae6291421f8991082e125c2de8b14828b074c60a804b086e15b42f640b98316029c0018013110606bc07084d7022e13ac26e8043074619f44a586a3006e272c50980b90aa218ac40985bd08321f3420840b9942607ec4e480430746062c05380030026220c07088df056605dc450867d12961a8c01b80ab1322106407c819308ce204c169832b0aaa0702055c497073618f4685866f0ce619ac21681bf0066206a021c003014e038445082e3030621ec4a586a3006e258405c8365091607942bd871f09ba13ac1628cb500861ec43f28c14808700dc0e980030cfa010c2a98c6318821fa440480aa808726f402181730e3103860c180e0822f01a40b18085010604ec09f8bad04221ff206bc1750ff9029e06b800280970a2c02588ff014e045a097c13702c902ae01b81d30006244c37b89bd0c0a18a42d98c090c9202ac4c0403b8076004a087c6b7041100ee097818b006e00ec25281b10432200c441828f03c605bc428404d8cd6109c0a2403b843206bc0c58883100600ec25083a3042e0c1c42881e3009a17a2027c5ef0c1d01360978003006e182c2e581db00ee1a8c2198b0d1b5e2f043b087690ece26ec3b7872b0e9620dc5c189c110560c346058ddb12fa073c361865d07a613c425e84b916760cb40ee871513ee0134027819d021d00ee0978217060e214410c821d0316056401d85e882b306bc441880303c6128c170403b806e000c09785a10d462f04305880303b601dc6ee8433161a1d843b48767137627245098b830e621c144e0882b1816376c0e786c306be0f4c27884b916761b4c19681dd0c4a0b4c01d81fd08f22c7c0ac845084330c4410bc0370c8e04ba096ca1313920c14357807708660c9454d84630de22c1409681fd073a18941128b2284231adc0a24147831611440a388cd04f507e607e890a825f04bc0fc88c883c7296407b81e2841319ac35c846083f304bc37788de83d70acc52f817700f2078e034845902c6020c09d8356825f004c0c582b3025e0c0c1888307100606bc42882d902cf05dc03c816300d204ec0b3407981ba01e20bbc0f70df21ae435b8085175904be001803713ae3782096c7791426204c0bb82e70dae04b4097871c83032d64050c0a108d9011e0018037147a1a8c02388cb10922354442860b0f82122403b8825106220b45c48c6d07fe284c38587a903c6074c2b9836b083610741338631137a29942d982831811011e00982d9008d027e2468405006e172403b860b00061a8c0c585510c56347c0838a19100a20443618e390a1e272c409870b0a6226ac04f404780061a8c51e8037130e2284271867d0912182c3e08825105e284c3ed8047130e228430587c1105e1f6c63b848909c620ac3da8bc9105a1ea43f48825139221ec4a584e109b2060424481eb18da36dc2b889ae83d715cc2b78b8883cb20fc41b876b137e1f9c2ba8c1483c3025c0e3c24b05ed070e1a580ee837f176c24b839b042224441dd842d00ce0d6a0d9c2d9002506a633e89811675064e23f8419000600dc5828cb107b21e8c3b78511072e154c4df8789184e1e120c5c00314de00da08cc8c702320fdc14d85c682670b6446a402f8736284c4e4832507fa2a4c1b6802e80871bf44de873902661c6201cc0390222010a0b0c98713220fb42488b14822322b42678162813f045c088805701f203c433687208007000c0958037062213a404f415d82a20bda062c96d032501e607287fc80070314001821d021a004c28f82e0804336bc4034003802600dc305815d02c221441a580130316) (ReplayFast.packedGroup 6 0x76c0f181070566000c12d82131aca0194213888301ae19d44fa81c500e202b413940f383e207a40f6851b03b6268c1ac816f010e051c27785950526063206bc5ef0a2a22b414083c9096604f429084d4814f07c40f485ef03da076c021823503a6115c05c8105134622b400b409580e6115442381051c4500de0e782810966109444181db0a2a22b429088d308ae135413780f301a604e41ab877f038a09d2005c0130016029c01b403983c6076c0ee80ff0be602dc30d4037806e22947104037894a00dc1888039039607a43b284d702b100e618886a31476237c5e080390cee36940da876113761de44158aa71a5617c4301814310a20c940854039894a076c04a826504260974039814701ae135c644885114be084401c82bd0ff9035e0ed8159198a296412881c90b52159a01bc4a5051e200c0df8036814f002c05381cb1916228c539828f034e220c0f481f110a2035c02340a78146393414781a705ae220c053830710a2011c12986b7020a03dc0c4c1b704e9029e43b828f034e220c05388df01c6073c4b081db0866180c303825d04ee11e4240828107da26441128bad01421f3c0c48cd719121ff43c0885084ef275c44181a7051e21ec3518b6f138e135c3e78599022e26446c5885101fa0c9433d8a92814f076c0b48213008e12dc0538850842703fc0b481468313036c24a863d02062d7c14081290a52022c015412d8396228a005c00b01470c3c309887680430c5c09f81648017002c0f682e0801722840ed81cf12c2002c1888da50ec21da44dd8731105628c45b78aa7025a135c301885104be09740a188df0ffa016c15e818900422642005c1cf012e0b8400581e3056605a4051409785c2073c0ed81e3020e025c3fe40a383c602244fa86c10b8d025e06e824703c605a40a382b303b6041c44188ad027a058c0d081ab00e2025c109823e8007028c001427195ce000a036c06d000508b61168002848b0914001426f9b7e000a080c101000500a601480028287050c001414d829a000a007c00f07c109ae27d800284d312fc001402b8056000a0f8c1f1000507b60f6800281db03b40014267903a000a132cdf1000509862c6800284bf0fd4001425d9562000a12dc2e90005083e107800283d307a4001425986ea000a12bc8f70005092e1428002849336ac001424792f2000a121c9c3000508f612480028473279c0014237909a000a11ac953000508ae42c80028453259400142278e1e000a111cb550005087e222800284330ecc00141bb8376000a10bc3a9000507be0f780028413198400141e79126000a0f2c9970005078e2ea800283bb1d1c00141db8772000a003c0070005074e2e98002839f203400141c190f2000a0dfc96f000506c6347800283532404001419d90be000a0c9c5d10005062e4ef8002811f023c001418390c6000a0b9cb51000505be320800282d32744001415d99e2000a0adcde3000505666c0800282ab26a400141538dbe000a0a7cb950005051e2ce8002817702ec0014145801e25d208dc8230005046653080028227003c2ad410f9232000a083cab70005041630c800281ff163c00140f38b06000a070c1e70005033e1bf8002817b003c1b940b9863a000a05bc381000502ae2c38002813f0e1c00140878b12000a03dc58b000501ce2c8800280c3164c001405d8abe000a026c3770005010e1bd800280831784001403b8bba000a01cc00307722ac40a1816916a217bc2cd8674806f06c4252828f1106200c0b189ef03c6021c05b80188043000c1dc848f1ada234a007c56b0007000c0078e4d0075003e009802112960b6c01b8077111a000c01d800f126e0d541a7835306a22e0c351860b0fca209439286c30aee2d3c3df84d70b7a24bc4d680bd127500be01789908043010c0108077007200dc2a885bd009a0c346548040809b000c31580370b7a182c2a8803b0d46003c0c5809f020e1b0c03088051022272c509870b17362f7c60682cb0a5e2b7a023c11701c622b45d64039808e008403b80370c16017401c82ed075500e6021803b0006062c4418039032206840d5877f0242025c12582f7029e05440a9813b04e61ccc10f8479094e01cc42488d70a160c2c07c832d009901ce3718072809b00ec0018037119e046c50b84051a1a28443ef870b022900e6021810d031600e407280dd00f6013405588d70dc61f82055c18b1106124c05e8e11119a044c1ab8165049e04dc3bf8278809b062c441803b00060b6434d869d0f5e04141eb804d049e1d840878dfb028d01ee01b860b00061a8c0c5888309ae13fc456815b0d8620c43b582c503960d2416c827304a6304201cc0370c16010c01d80030d46062c441807b09ae1b0c41289c9061a285c4af8105044e062c441803b000600e44ee40a78e822b82039c56304b5012e44181a103561dfc09080970496057413c40218076000c01b860b0b96008444f81db0d462f0402584db09ce2c3400186a30ec201cc4e4830c80f7062c0f1816300d2129c09d8083119a096c0268456808f003c01d8003006e219c02386a30c16076c2e580211782227c02584db09ce2c34039c03b000600dc3b08767142627044f88c0b0f09012e01b81db0095010e02181a480b301fc0904043808621ec16d88408087000c01b81db007629cc021805900061a8c0c5800f006e)) (q (ReplayFast.packedGroup 6 0xc4c38a5f1726070c12f408782ea099a03dc1ff039a08ba036c00303b601b2011c2b70242008a03ac63d11e1019618b84f50385003e007892a80c303fc03d835f0c0631d2019cc730d85003e01988df0006261c271800f00730754559400f8066003c17088df0006261c27180390622351c5c98c89166226443508851090e0cd452f8961103e070201cc0770006261c271894b10f600e44b084870b9e00dc4288307154a04c45ff8a9f13921f544038d8b15962c2417e86ff0c0e227a01bc1a7110611d419a811f01b206dc08b8037011900e6001898709c6074c15a81a7023e0364032400f8066237c001898709c60184437803311be000c4c386a31726138c43d8c8910a200e44b08075001e021c4c8400f880a173c24386a300ee138c20c850b1ab6190c39f8c791a32345c3a687b506ce181c1d28bc91876003a043c08703d207c406c87fd085a04ec15e8aea810f18f40d3800303b6021c06c812501ee0aec12781c90cd61ae42d580a0810f220c08b805904ca1404042827b04fa057c17a824f036d01d60d3800303b6019406f80d900db07a40a740659106045c02c804d0a0207a40f8808501a20f0a02cc8830d7204fc046805902bd018e27182868073237c001898709c6322442886a31726076c1d181d30072264420c847b0a16356c5e087b514062494057840b06be3464301808680c300cc170403983b6074c0e088c7036203dc10a8684806700e4019404d83ce1402019c003130e138c02680330622351c598852b1322121c450806d12c1013610e8003130e0c3c29581a48067000c4c384e31106146c0ed8c8910a20cd412f86e304ca04fc12382a905ee1ff413680330696057a01cc003130e00e4187852b029100e63518003130e138c12f86030d8620ac16b87b5114212246db835f048d00de03e8062806b02e40c14031809a0182015cae11211001600181ed05660014130400b8356068409081e0800b0f9c13e40038006049c002800b02550016002802b10a20c24418876b125600c4001402b800a0c3c005803512560cd401b802b12c100d623a851b03b6078c08380350072165407085ef0cea202c15e81470786186c043403583b6169c001814d020e28a4053839c805711d428d800303b6010c254823503a6073c3d681cb1346062c1cd824904b219cc04440058016001400580b51256214428d800303b600d404f80b7051e069c441807501c609940328a4304ba165405985670bde0e741ac8675092a040c069812902be02b401540b789d2322203ac88300e902d6005851b016a027c4b084050026146c05a88df005211d400181db066a297c40f8677016e099412e8b130ff902de52f851b03b602dc03a862f100d01d600181a7051e146c28a88ad02da0444034807f00ea035205bc47514be0cd440f8427055219d41e4825d04de180c06440b583b6078c08381ed048e1b8c10982a906ad029e6e888d2813f146c00181db0952074c0e780f3134607a40f8842706b2036c124403585ae000a005c94b0015000e00180090a3e000c05380350c061a8c18786c5104a02d404f8850816b18e40c981db11e1027e0c9800903b602d41a3834303ea2e1415e88a30796072c04f80fe816b186c05b812d011d00d605380030c72064c0ed8235033a095c01a81b303e6268c0dc81bd073a06ec34e842511a605cc2fd86010b8e131c2668a4b012633d423840a78006064c31c800903b6029c05c810505b2030c05a81730d72023c00b89a28187029c4288603015502d605a82d90c72064c0ed8a5f07ae21b41ac82a9002d02d604f81f1011d02ae31c819303b626e44788824814f064c31c80090dde076c11a819d04ba097c12b81cb03d2268c48185ef073a1a7405388d302e621446458aa501ba34ca053c0cb057a3314428809789ae2a92044c4750b2a047469c4071813e03944774055857a05f2001c94b0006002c002c5ad1255000e495800b1142000c0e58005058a1d843b48767137607ec3988705105601c402a8e2500f1015618781cb10f606d407081b911be00dc0148055028a075c53a85811a56120c4cc820280e3072c450843303da07a446f807915a60c44476816112c1001600281cb1142146c0ed807112c200dc12184290de6226c42886a1177501c655e876103f6272428d81db03a609ac4c880f905a607f42d783911b3e226a002c1cb114207b446f800506223724476896104d62642002c1f103d2072c28d80a701ae099407980ab11de135c27f8aa5175a055c42840038016073c4b08003000a00de46f85590a3100160e7896111ea21ec28d807703b610cc0f1810703ba03fc05b80650072186c20280890b4e17ac1e585ef073a02fc087845b057a214437986a9061207440ef882b105e003c002873f0fb612ec3914003839e258447a88a1000600dc188830700f2047c4284037880a21ec03b843305861d843b489bb13921cc43ed882b11d6350c2c08d2b00f21e141e083f3036a047c08988511c123184061811505a634ec14487168007000c188830710a2047c04b4003839e2584450800311be00dc27480b4806f22840e789610006237c02d8029080a23d40ed803704ca134c03940379142073c4b0805b0052101447a851b03b6145421388ad006e19d422b821904de202c1af860310a20ebc63989b88007073c4b088a10a36) (ReplayFast.packedGroup 6 0x2b0c0cb817901fa005c152877b0dfe362c55240178006081c03d8c3100be08ca006c00316de142c4a2882480030014003801711be000c00689870622252c274845b021a0e8c16189d70ec227244f58ac302f20c4455c86c709be1c2435283d50f3e1e1c39380010179005e16b8006801b000c24e820911be000c1888029084a13a410389d7058628c4363876109ca03a2003c005000e22840548990800f000c00284e90746001c188887b129622844c38195197a0b0c2448b2d17fe2c9c32d841d08361da44dd8b210ede007c39e882b01ea011407d814b017a026c3c187870e6a067c09a4007800a13a4170854d000e0c4c4eb8da8800f000c272804104d602ec00281ed0062088c0b4816b0cd214840fb8cf50686024c2dc8048800b001416d80050dde001428f8003000e001400683a1002e000c18786a30c56184c36288251426324444c8b7b12fd005e01d8043094e056c0a9806b046e019c1e283c709fe013a006c003061e0d1c16c8343001a0f744428b7b11a900360218e1104d608ac0ad84ff115a039406e8851002e07d41ac400786960d0c030803510a208740268003000a00ac441803b000e0e84011800d16ae14045b38671005e202a006c0050056220c01d802d042e008400680eb0f1a04ec091402180421ae4289402d80fa058c034813b027e020c138820f00de1732003c0050056220c01d86890472018c0038059005a11c426185010a5221a408d808b00dd00b601d805c800f220c17b824f047200b4238800708e5018e5068137027e14a423840079106018c10b8007002e14a4042812e800f220c07784cf099a001c17d406382c601a409d808306b1013634e80048047220c3bf8023026e016417b810904c6063c261804c80c3000c002802b05b223544428dc110a21224351888300762c4411486890936284c1a18c0d047214142388a0d005a016402ec0c719ea03ac04580cf004e046c20a83be80b3220c0af8059010a1402016c16502c6020c623402b8076010c253802b02b600c4035402b8006010c01d83a10826384413584ff115a039406e802b041e0d62002c005005a16b4025c00300960c3c1ee818680970b5c46f800311061a8c0d7803507f6214418f803909fa13d45d682650f1a1adc0fa825304ce03640c44039910601d40e18264806b31bc00140339aa6000a016c005005a0c3c30982c3137620ac55385ac805b161400188df0b5a00cc31588510de2003e4198ae0800b0014007802d09c600e40c3402d800604344c381a500521fe2007c005005a261c2a68037001d00b60d38883008612a414780ed0492211c6a280e3050219cc2148df504ce0252002c02d001e0012016c005006a2dec4504021827e0c5c010802d02c500d601982e080170c5c0054033862e010415981ed006205dc0b48bad0d7204fc0198331038d00ce001804104362b9411f809100ce1ff2002c005130d00c60f68041017200c2002c00505c100ae334867100ba37d2004c4570cca115c41a866f0cd6109c2f7825d045a02e46fa4005800a08dc03c802b0012017426b822303962aca015c23700f202c4004c043043e115c2148242800b08dc02081ed0232096c0b486630cd219c46fa88ad00f2087a001c005001200143778003002b0c446d289bb105622d428f4003800a002400a80030ddd005616d800480070014004851f000601941878062800700d4002800300120b640f283910056012c44283f11122138c3518487080a3224428801503e2023c0ce835f0c0600cc1d3404b800a00243518dc110a200540f8808f1af6067200ac883000a064c00a806d017202141e18257009604ec1f181648057000c01a800500120b640f283911106064c0ed8957112e235435185cf080a123402d8bb30f221e6c0bf876b0056095403f81f1033a055403084d7038501fe0018957000a2ecc3cd875100b6173c49b8193035201b40e5881504621eac05f8468806b00d4032807f16f62294442407f83660012032c0050012000c4528132806b0014004819303b600d4017888300ca00546e083aa802b00140c981db002a0af415d835706b2021a00ac0050c72076c03f81ad0552005203fc0050326076c03f86b70d72083c00b8357010f0404436407f800a18e407b881a80cb076c0028193005e00d4001893700ca0eac0558a730c06072c0ce4065800a18e400181db105203dc40a82bd035a0aa46fa402f819e07c407f400f9b822142006c11b001900164958005001e16b2002c6a30006261c4a58005005e2144183832502622e4c64489c90ef22b8426e8064805f00bc46f86a31256000c4c3800f114a2e4c52f8265035e0b8403a84fd175a094c35b821101b206dc043827480eb297c08b802301b2093c0f48274805f1a8c0018987129612dc0178851060e0c940988b93191227243bc8ae100cb13ac54989bb01822952017c8df0d4624ac0018987001e1ae44528b9314be01940d784f5004204fc0b1807f000e2a1a002c0050d4600bc309830f0e0d00be132825e800b078c351892b005e02240028851060e28e419281db11420b0c44a876100ea2642044c003130e003c5c984f4800b0f341e281e30006076c002861b02b90016001898714be00145c981c2805f1a8c33e892b0006261c43d800f01460b5c4508b9309ea022442883070586293c01787608113))) (q (q (ReplayFast.packedGroup 5 0x3e4242820b195a107c3948761104a369405282b3110600344c3823b07b100364a584331006059c42883071a560332003c0051296116c0058007001e2144051834300060c5c0028001073e003427e84f50a82151c5d6878d150211bc35b82530309003e0078032801b220c0f682b302ee045c01082650f9209f43fe80850f19001e4a5845b001600042478425000e1f64428400b80061a8c6d283110ec226ec4e48a13105630340bd8008800f000c00089610b86200c00381ea8013137c69585f105dd001e001862b0d46184c1878007154e100441280191426303a002c0050a9a00240008961030e000c202887b040e18bc3b7874b100e27ac56188f3180e05e405b871a8013000c00089610b86061c3fc80030002061c10e829f12c2252c43d800b10a20c1c0068205130e0a3c24083070b6e000c10385c319f60e4c00884051a36194c6e5805306be00240fc401180060c843168bd2801306d40e6809700110036183899113ae1f3c58c400b9106069c01b833500720a3c27f88ad008e1e341338168800b00044b088f511421014005800505c1002e31787d511d50016001800112c223d445085c3129621ec2a68005001a01444c884e50016214418489d50991003618780108017000c18b847505c622845bd89870c260c3c000896111ea10142e18077129621ec3ed805107da08f402a87fd003601c426b8ab30d962c1c29b8ae90016074441282a302e227240624005800225842a681ed0566220c0028851001a0c1c008c7690585003600186a9060e23d445084050b8601dc4a5887b0fb601445708761137627243bc882b18c226e42c08d2b1a86180c3c282750f96090428b82e50332068a002c003110622842a68001073e0cd423a800d000a099409f81c310ca135c45684c5011a12d4685801c801b220c40f82b303da09f4040808304e20d5c039400b880e14fa003c613061e323a002c1ed0022002c0a88a9680030004377801f0002001c00286a3062200345c98986801b000c0218209044e03b446f83dd04d2099433b82450281001e00085ad000a001c006800509da261a006c0010b5a000c00683a10002005400286a3002e000c25082270086092c0df842901ce009c1db840d044208b418983dc802b005400fc0010b59005600080050d46005400bc4d716e10056250824b037e19bc21480e703de237a006c001000a16b405d84d7000f0c441434001800a00540018007000a00044c789910622003469e8986801b000c71080290622252c43d84e9021a0e8c103800d0006081c18884e90c5e005c3b787f313d611742d186591361005e00184e90c5e1dbc3a587d513d6) (ReplayFast.packedGroup 4 0x1d0c4028807101e26fc4e787db179228c4513800b1b16066c0298367013a0092004c001000e000c24680050b86101431580770d46003c16c800900b600343d984e3126628bc3038011007a00fc3b64011800618ac31f824d100e33b2006c003001e1a8c24685c3126e219c16a8bc101e2003439487490ec22f4410682550b2d002600186a3091a101431580771092232c46a84e3126628bc303850f0a121e140048a51183626041058d828013066402b872c8003001c000889100060004497885d12ae1f7400280770d460b64467820701322f041fd832d0e021bfc3c7839506321fec3f98777155a0d046c5400780060004002839f000e1a8c0048be70b86226449d886b091a0b641b483fb17820b5419680f1001e0034394874917a214e4106400d8006081c31589cb001a155c18d400f80061a8c53b8611105a1ea468f400d8006251403b800b0c7e07645b1400b800618ac4e58a13040223ec4de4009800618ac00280011122256407c8c91107e1ddc4f589dc800f1a2421284930302342c2294005800a16b40028007000618ac0258077000225844a586a30622061c31783fb0fe620dc19683190da60e4c4eb8008800f0b84450800112c2252c0028007032206bc1888d8d0015001e001800112c200142e1862b1142001c4c883931aa2)) (q (ReplayFast.packedGroup 1 0xb6c00086ef0009000600180010b8610143158007000a01dc004888d1082225c351800f090e138c49982d9145e181c442850f0a1218fc3c2879f19da) (ReplayFast.packedGroup 0 0x4c002851f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  intro h10 h26 h27 h32 h56 h58 h60 h62 h92 h122 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,(R u1 Z5 1),(R u1 Z5 1)⟩,Z921,Z2011,Z2748⟩,⟨⟨Z289,Z3938,Z289,Z289⟩,(R u7 Z1135 7),Z2228,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z515,Z4052,Z515,Z515⟩,Z1499,(R Z2376 u126 126),Z3328⟩,⟨⟨(R u71 Z736 71),Z4133,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1755,Z2577,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,Z973,(R u57 Z2080 57),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨(R u7 Z339 7),(R Z3957 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1182,Z2260,Z3105⟩,⟨⟨Z583,(R Z4070 u32 32),Z583,Z583⟩,(R u27 Z1564 27),Z2420,Z3401⟩,⟨⟨Z787,Z4157,Z787,Z787⟩,Z1817,Z2616,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3895,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1023,(R (R Z2142 u10 10) u58 58),(R u56 Z2863 56)⟩,⟨⟨(R u1 Z398 1),(R Z3977 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),Z2299,(R u62 Z3178 62)⟩,⟨⟨Z637,Z4090,Z637,Z637⟩,(R u92 Z1638 92),(R u128 Z2464 128),Z3469⟩,⟨(R u65 Z849 65),(R u37 (R Z1888 u5 5) 37),Z2651,Z3719⟩⟩,⟨⟨⟨Z164,Z3918,Z164,Z164⟩,Z1102,Z2190,(R u121 Z2935 121)⟩,⟨⟨Z479,Z3998,Z479,Z479⟩,(R u92 (R (R Z1444 u90 90) u91 91) 92),Z2340,(R u128 Z3245 128)⟩,⟨⟨Z700,(R Z4111 u60 60),Z700,Z700⟩,Z1723,(R u121 Z2523 121),Z3563⟩,⟨(R u26 Z882 26),(R u101 Z1934 101),Z2689,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z932 27),(R u56 Z2030 56),(R u62 Z2758 62)⟩,⟨⟨(R u71 Z319 71),Z3944,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1146 7),Z2236,(R u121 Z3028 121)⟩,⟨⟨(R Z543 u91 91),Z4056,(R Z543 u91 91),(R Z543 u91 91)⟩,(R u62 Z1509 62),Z2385,Z3337⟩,⟨⟨(R u71 Z746 71),Z4139,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1760,(R Z2588 u122 122),Z3644⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,Z982,(R u121 Z2100 121),(R u56 Z2808 56)⟩,⟨⟨(R u7 Z343 7),Z3964,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u56 Z1195 56),Z2264,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z594,(R Z4074 u32 32),Z594,Z594⟩,Z1569,Z2432,Z3432⟩,⟨Z797,Z1841,Z2627,Z3699⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3899,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1050,Z2148,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z3984 u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58),(R u101 Z2311 101),(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨Z652,Z4094,Z652,Z652⟩,(R u128 (R u92 Z1650 92) 128),(R u128 Z2475 128),Z3508⟩,⟨Z859,(R u101 Z1898 101),(R u56 Z2659 56),Z3746⟩⟩,⟨⟨⟨Z185,Z3922,Z185,Z185⟩,Z1108,Z2195,(R u121 Z2939 121)⟩,⟨⟨(R Z489 u90 90),Z4004,(R Z489 u90 90),(R Z489 u90 90)⟩,(R Z1472 u25 25),(R u62 Z2345 62),(R u128 Z3296 128)⟩,⟨⟨Z704,Z4116,Z704,Z704⟩,Z1728,Z2537,Z3569⟩,⟨Z897,(R u101 Z1939 101),(R Z2699 u120 120),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R u65 Z26 65),(R u65 Z26 65)⟩,Z947,(R Z2058 u120 120),(R u62 (R u56 Z2767 56) 62)⟩,⟨⟨(R u71 Z328 71),Z3948,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1165 71),Z2251,(R u128 (R u92 Z3085 92) 128)⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4060,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,(R u62 (R u26 Z1519 26) 62),Z2394,Z3352⟩,⟨⟨Z758,(R Z4144 u60 60),Z758,Z758⟩,Z1765,(R Z2592 u122 122),Z3652⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z994 u28 28),Z2112,Z2832⟩,⟨⟨(R u71 Z364 71),Z3968,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1210,Z2269,(R u121 Z3142 121)⟩,⟨⟨(R Z621 u5 5),Z4080,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1581,Z2439,Z3437⟩,⟨Z803,Z1850,Z2642,Z3707⟩⟩,⟨⟨⟨Z156,Z3907,Z156,Z156⟩,Z1056,(R Z2164 u122 122),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u65 Z427 65),Z3988,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R u27 (R Z1364 u25 25) 27) u28 28),(R u101 Z2320 101),Z3231⟩,⟨⟨Z680,Z4102,Z680,Z680⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3515⟩,⟨(R u26 Z869 26),Z1905,Z2675,Z3756⟩⟩,⟨⟨⟨Z189,Z3926,Z189,Z189⟩,Z1121,Z2219,(R u121 Z2943 121)⟩,⟨⟨(R u27 Z496 27),Z4009,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1489,Z2351,(R u128 (R (R Z3311 u120 120) u126 126) 128)⟩,⟨⟨(R u7 Z714 7),Z4121,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1734,Z2554,Z3575⟩,⟨Z909,(R u37 (R u7 Z1962 7) 37),Z2722,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3840,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z968 u91 91),(R u57 Z2067 57),Z2786⟩,⟨⟨Z334,Z3952,Z334,Z334⟩,(R u71 Z1172 71),Z2255,(R u128 Z3095 128)⟩,⟨⟨(R u92 Z575 92),(R Z4066 u32 32),(R u92 Z575 92),(R u92 Z575 92)⟩,Z1534,Z2409,Z3385⟩,⟨⟨Z776,(R Z4150 u60 60),Z776,Z776⟩,Z1791,Z2606,Z3658⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,(R u92 Z1001 92),Z2128,(R Z2855 u120 120)⟩,⟨⟨(R u71 Z368 71),Z3972,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1233 u120 120),(R u37 Z2278 37),(R u121 Z3150 121)⟩,⟨⟨Z629,Z4086,Z629,Z629⟩,Z1589,(R Z2458 u64 64),Z3446⟩,⟨(R u65 Z840 65),Z1867,Z2646,Z3713⟩⟩,⟨⟨⟨Z160,Z3913,Z160,Z160⟩,(R Z1072 u69 69),(R Z2169 u122 122),(R u57 Z2923 57)⟩,⟨⟨Z467,Z3992,Z467,Z467⟩,(R u92 Z1438 92),Z2330,(R Z3235 u64 64)⟩,⟨⟨Z687,Z4106,Z687,Z687⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2503 57),Z3531⟩,⟨(R u26 Z878 26),(R u37 Z1915 37),Z2682,Z3761⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3930,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1126,Z2223,(R u57 Z3010 57)⟩,⟨⟨(R u27 Z503 27),(R Z4014 u60 60),(R u27 Z503 27),(R u27 Z503 27)⟩,Z1495,Z2366,Z3321⟩,⟨⟨(R u7 Z722 7),(R Z4127 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1751,(R Z2563 u58 58),Z3589⟩,⟨(R Z915 u90 90),(R u101 (R u71 Z1988 71) 101),(R u101 Z2736 101),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u27 Z922 27),(R u56 Z2025 56),Z2753⟩,⟨⟨Z290,Z3939,Z290,Z290⟩,(R u7 Z1137 7),Z2230,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z523,Z4053,Z523,Z523⟩,Z1500,(R Z2379 u126 126),Z3333⟩,⟨⟨(R u71 Z739 71),Z4134,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1756,Z2579,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,Z974,Z2086,(R (R Z2805 u120 120) u126 126)⟩,⟨⟨(R u7 Z340 7),Z3959,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u56 Z1186 56),Z2261,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u92 Z586 92),(R Z4071 u32 32),(R u92 Z586 92),(R u92 Z586 92)⟩,(R u27 Z1565 27),Z2424,Z3407⟩,⟨⟨Z788,(R Z4159 u60 60),Z788,Z788⟩,Z1818,Z2618,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3896,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1044 u5 5),(R (R Z2143 u10 10) u58 58),(R u56 Z2869 56)⟩,⟨⟨(R u1 Z402 1),Z3979,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R (R u26 (R (R Z1311 u10 10) u25 25) 26) u28 28) u58 58),(R u101 Z2304 101),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨Z644,Z4091,Z644,Z644⟩,(R u128 (R u92 Z1639 92) 128),(R u128 Z2469 128),Z3470⟩,⟨(R u65 Z851 65),(R u101 Z1890 101),(R u56 Z2653 56),Z3722⟩⟩,⟨⟨⟨Z179,Z3919,Z179,Z179⟩,Z1103,Z2191,(R u121 Z2936 121)⟩,⟨⟨Z481,Z4001,Z481,Z481⟩,Z1447,(R u62 Z2341 62),(R u128 Z3246 128)⟩,⟨⟨Z701,Z4113,Z701,Z701⟩,Z1724,(R u121 Z2525 121),Z3564⟩,⟨(R u26 Z884 26),(R u101 Z1936 101),Z2693,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z935 27),(R u56 Z2031 56),(R u62 (R u56 Z2764 56) 62)⟩,⟨⟨(R u71 Z320 71),(R Z3945 u32 32),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1148 7),Z2238,(R u121 Z3036 121)⟩,⟨⟨(R Z545 u91 91),Z4057,(R Z545 u91 91),(R Z545 u91 91)⟩,(R u62 Z1510 62),Z2388,Z3339⟩,⟨⟨(R u71 Z748 71),Z4140,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1761,(R Z2589 u122 122),Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,Z986,(R u121 Z2102 121),(R u56 Z2811 56)⟩,⟨⟨(R u7 Z344 7),(R Z3965 u32 32),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u56 Z1201 56),Z2265,(R u57 Z3116 57)⟩,⟨⟨Z599,(R (R Z4076 u32 32) u60 60),Z599,Z599⟩,(R u27 Z1571 27),Z2434,Z3433⟩,⟨Z798,Z1842,Z2630,Z3701⟩⟩,⟨⟨⟨Z141,Z3900,Z141,Z141⟩,Z1051,Z2152,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u65 Z421 65),Z3985,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u27 Z1358 27),(R u101 Z2313 101),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨(R Z675 u10 10),(R Z4097 u60 60),(R Z675 u10 10),(R Z675 u10 10)⟩,(R u128 (R u92 Z1651 92) 128),(R u128 Z2481 128),Z3509⟩,⟨Z864,(R u101 Z1899 101),(R u56 Z2660 56),Z3752⟩⟩,⟨⟨⟨Z186,Z3923,Z186,Z186⟩,Z1109,Z2214,(R u121 Z2940 121)⟩,⟨⟨(R Z490 u90 90),Z4005,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1484,(R u62 Z2346 62),(R u128 Z3297 128)⟩,⟨⟨Z705,Z4117,Z705,Z705⟩,Z1729,Z2541,Z3570⟩,⟨Z902,(R u101 Z1940 101),Z2700,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,Z950,(R Z2060 u120 120),(R u62 (R u56 Z2768 56) 62)⟩,⟨⟨(R u71 Z330 71),Z3949,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1167 71),Z2252,Z3086⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R Z4062 u60 60),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,(R u62 Z1520 62),Z2401,Z3378⟩,⟨⟨Z765,Z4146,Z765,Z765⟩,Z1773,(R Z2593 u122 122),Z3653⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z995 u28 28),Z2117,Z2843⟩,⟨⟨(R u71 Z365 71),Z3969,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1219,Z2274,(R u121 Z3143 121)⟩,⟨⟨(R Z623 u5 5),Z4082,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1582,Z2446,Z3439⟩,⟨Z809,Z1853,Z2643,Z3708⟩⟩,⟨⟨⟨Z157,Z3908,Z157,Z157⟩,Z1058,(R Z2166 u122 122),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z430 65),Z3989,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R u27 (R Z1365 u25 25) 27) u28 28),(R u101 Z2322 101),(R Z3232 u64 64)⟩,⟨⟨Z682,Z4103,Z682,Z682⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2493 57),Z3519⟩,⟨(R u26 Z873 26),(R u37 Z1910 37),Z2676,Z3758⟩⟩,⟨⟨⟨Z190,Z3927,Z190,Z190⟩,Z1123,Z2220,(R u121 Z2944 121)⟩,⟨⟨Z497,Z4010,Z497,Z497⟩,Z1490,Z2356,(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩,⟨⟨(R u7 Z716 7),Z4122,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1735,Z2557,Z3577⟩,⟨(R Z911 u90 90),(R u37 (R u7 Z1971 7) 37),(R u101 Z2729 101),Z3786⟩⟩⟩,⟨⟨⟨⟨Z35,Z3841,Z35,Z35⟩,(R Z969 u91 91),(R u57 Z2070 57),Z2798⟩,⟨⟨(R u7 Z335 7),Z3953,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1174 71),Z2257,(R u128 (R u92 Z3096 92) 128)⟩,⟨⟨(R u92 Z578 92),(R Z4067 u32 32),(R u92 Z578 92),(R u92 Z578 92)⟩,Z1540,Z2411,Z3386⟩,⟨⟨(R Z779 u32 32),Z4152,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1799,Z2613,Z3660⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u92 Z1004 92),(R Z2138 u58 58),(R Z2856 u120 120)⟩,⟨⟨(R u71 Z370 71),Z3973,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1279 121),(R u37 Z2281 37),(R Z3155 u126 126)⟩,⟨⟨Z631,Z4087,Z631,Z631⟩,Z1594,(R Z2459 u64 64),Z3449⟩,⟨(R u65 Z843 65),Z1868,Z2647,Z3715⟩⟩,⟨⟨⟨Z161,Z3914,Z161,Z161⟩,(R Z1075 u69 69),Z2170,(R u57 Z2924 57)⟩,⟨⟨Z470,Z3993,Z470,Z470⟩,(R u92 Z1439 92),(R u62 Z2332 62),(R Z3236 u64 64)⟩,⟨⟨Z696,Z4107,Z696,Z696⟩,(R u101 (R u65 Z1703 65) 101),Z2511,Z3545⟩,⟨(R u26 Z879 26),Z1931,Z2683,Z3762⟩⟩,⟨⟨⟨Z284,(R Z3933 u60 60),Z284,Z284⟩,Z1127,Z2224,(R u57 Z3011 57)⟩,⟨⟨(R u27 Z505 27),Z4016,(R u27 Z505 27),(R u27 Z505 27)⟩,Z1496,Z2368,Z3322⟩,⟨⟨(R u7 Z723 7),Z4130,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1752,(R Z2565 u58 58),Z3610⟩,⟨(R Z916 u90 90),(R u101 (R u71 Z1997 71) 101),(R u101 Z2740 101),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3826,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z924,(R u56 Z2028 56),(R u56 Z2754 56)⟩,⟨⟨Z293,Z3940,Z293,Z293⟩,(R u7 Z1139 7),Z2232,(R u121 Z3026 121)⟩,⟨⟨Z526,Z4054,Z526,Z526⟩,(R u26 Z1506 26),Z2382,Z3335⟩,⟨⟨(R u71 Z742 71),Z4135,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1757,Z2580,Z3633⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3873,(R Z61 u10 10),(R Z61 u10 10)⟩,Z977,(R u121 Z2093 121),Z2806⟩,⟨⟨(R u7 Z341 7),Z3960,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u56 Z1189 56),Z2262,(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R u92 Z588 92),(R Z4072 u32 32),(R u92 Z588 92),(R u92 Z588 92)⟩,(R u27 Z1566 27),Z2427,Z3408⟩,⟨⟨Z795,Z4161,Z795,Z795⟩,Z1822,Z2619,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3897,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1046 u5 5),Z2145,(R u56 Z2871 56)⟩,⟨⟨(R (R Z410 u10 10) u25 25),Z3980,(R (R Z410 u10 10) u25 25),(R (R Z410 u10 10) u25 25)⟩,(R (R (R u26 (R (R Z1312 u10 10) u25 25) 26) u28 28) u58 58),(R u101 Z2307 101),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨(R Z647 u69 69),Z4092,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u128 Z1642 128),(R u128 Z2471 128),Z3501⟩,⟨(R u65 Z854 65),(R u101 Z1891 101),(R u56 Z2654 56),Z3724⟩⟩,⟨⟨⟨Z182,Z3920,Z182,Z182⟩,Z1105,Z2193,(R u121 Z2937 121)⟩,⟨⟨Z484,(R Z4002 u32 32),Z484,Z484⟩,(R Z1469 u25 25),Z2342,(R u128 Z3247 128)⟩,⟨⟨Z702,Z4114,Z702,Z702⟩,Z1726,(R u121 Z2529 121),Z3566⟩,⟨Z891,(R u101 Z1937 101),(R Z2696 u120 120),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,Z940,Z2048,(R u56 Z2765 56)⟩,⟨⟨(R u71 Z321 71),Z3946,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1149 7),Z2241,(R u121 Z3037 121)⟩,⟨⟨Z546,Z4058,Z546,Z546⟩,(R u26 Z1517 26),Z2389,Z3341⟩,⟨⟨(R u71 Z749 71),Z4141,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1762,Z2590,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z991 u28 28),(R u121 Z2106 121),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z361 71),Z3966,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1203 u32 32),Z2266,(R u57 Z3117 57)⟩,⟨⟨Z605,(R Z4078 u32 32),Z605,Z605⟩,(R u27 Z1572 27),Z2435,Z3434⟩,⟨Z799,Z1843,Z2632,Z3703⟩⟩,⟨⟨⟨Z153,Z3901,Z153,Z153⟩,Z1053,Z2154,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u65 Z422 65),Z3986,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u27 Z1359 27),(R u101 Z2316 101),Z3211⟩,⟨⟨(R Z678 u10 10),(R Z4098 u60 60),(R Z678 u10 10),(R Z678 u10 10)⟩,(R u128 Z1652 128),Z2483,Z3510⟩,⟨(R u26 Z866 26),(R u101 Z1901 101),Z2663,Z3753⟩⟩,⟨⟨⟨Z187,Z3924,Z187,Z187⟩,Z1112,Z2217,(R u121 Z2941 121)⟩,⟨⟨(R Z492 u90 90),Z4007,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1487,(R u62 Z2348 62),(R u128 Z3300 128)⟩,⟨⟨(R u7 Z710 7),Z4118,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1730,Z2551,Z3572⟩,⟨Z903,Z1957,(R u37 Z2710 37),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,Z956,(R Z2061 u120 120),(R u62 Z2770 62)⟩,⟨⟨(R u71 Z332 71),Z3950,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1169 71),Z2253,(R u92 Z3087 92)⟩,⟨⟨(R Z571 u28 28),Z4064,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1528,Z2404,Z3382⟩,⟨⟨Z771,Z4147,Z771,Z771⟩,Z1787,Z2594,Z3654⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z996 u28 28),Z2118,Z2850⟩,⟨⟨(R u71 Z366 71),Z3970,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1220,Z2275,(R u121 Z3144 121)⟩,⟨⟨(R Z625 u5 5),Z4084,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1583,Z2450,Z3441⟩,⟨Z811,Z1865,Z2644,Z3710⟩⟩,⟨⟨⟨Z158,(R Z3909 u32 32),Z158,Z158⟩,Z1064,(R Z2167 u122 122),(R u57 Z2920 57)⟩,⟨⟨(R u65 Z431 65),Z3990,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R u27 Z1366 27) u28 28),Z2325,(R Z3233 u64 64)⟩,⟨⟨Z683,Z4104,Z683,Z683⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2497 57),Z3524⟩,⟨(R u26 Z875 26),(R u37 Z1911 37),Z2677,Z3759⟩⟩,⟨⟨⟨Z191,Z3928,Z191,Z191⟩,Z1124,Z2221,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u27 Z499 27),Z4011,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1493,Z2359,Z3317⟩,⟨⟨(R u7 Z719 7),Z4123,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1749,Z2560,Z3578⟩,⟨(R Z912 u90 90),(R u37 (R u7 Z1973 7) 37),(R u101 Z2732 101),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,(R u57 Z2074 57),(R (R Z2800 u120 120) u126 126)⟩,⟨⟨(R u7 Z336 7),Z3954,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1175 71),Z2258,(R u128 (R u92 Z3097 92) 128)⟩,⟨⟨(R u92 Z580 92),(R Z4068 u32 32),(R u92 Z580 92),(R u92 Z580 92)⟩,(R (R Z1552 u90 90) u126 126),Z2412,Z3388⟩,⟨⟨(R Z782 u32 32),Z4153,(R Z782 u32 32),(R Z782 u32 32)⟩,Z1813,Z2614,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u92 Z1011 92),(R (R Z2140 u10 10) u58 58),(R Z2857 u120 120)⟩,⟨⟨Z386,Z3974,Z386,Z386⟩,(R u121 Z1280 121),(R u37 Z2285 37),(R u62 Z3167 62)⟩,⟨⟨Z632,Z4088,Z632,Z632⟩,Z1595,(R Z2460 u64 64),Z3456⟩,⟨(R u65 Z845 65),Z1869,(R u56 Z2648 56),Z3716⟩⟩,⟨⟨⟨Z162,Z3915,Z162,Z162⟩,Z1076,Z2179,(R u57 Z2926 57)⟩,⟨⟨Z473,Z3994,Z473,Z473⟩,(R u92 Z1440 92),(R u62 Z2335 62),(R u128 Z3239 128)⟩,⟨⟨Z697,Z4108,Z697,Z697⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121),Z3546⟩,⟨Z880,(R u101 Z1932 101),Z2687,Z3763⟩⟩,⟨⟨⟨Z285,(R Z3934 u60 60),Z285,Z285⟩,Z1128,Z2225,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u27 Z509 27),(R Z4050 u32 32),(R u27 Z509 27),(R u27 Z509 27)⟩,Z1497,Z2370,Z3324⟩,⟨⟨(R u7 Z725 7),Z4131,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1753,(R Z2566 u58 58),Z3612⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),(R u101 Z2742 101),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z926 27),Z2029,(R u62 (R u56 Z2755 56) 62)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3941,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1143 7),Z2234,(R u121 Z3027 121)⟩,⟨⟨(R Z540 u91 91),Z4055,(R Z540 u91 91),(R Z540 u91 91)⟩,(R u62 (R u26 Z1507 26) 62),Z2383,Z3336⟩,⟨⟨(R u71 Z745 71),(R Z4137 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1758,Z2583,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,Z980,(R u121 Z2096 121),(R u56 Z2807 56)⟩,⟨⟨(R u7 Z342 7),Z3961,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1194,Z2263,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u92 Z589 92),(R Z4073 u32 32),(R u92 Z589 92),(R u92 Z589 92)⟩,Z1568,Z2430,Z3425⟩,⟨⟨Z796,(R Z4166 u60 60),Z796,Z796⟩,Z1839,Z2625,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3898,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1049 u5 5),Z2147,(R u56 Z2875 56)⟩,⟨⟨(R u65 Z415 65),Z3983,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R u26 (R (R Z1313 u10 10) u25 25) 26) u58 58),(R u101 Z2310 101),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨⟨(R Z651 u69 69),Z4093,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u128 (R u92 Z1645 92) 128),(R u128 Z2473 128),Z3505⟩,⟨(R u65 Z856 65),(R u101 Z1892 101),Z2657,Z3739⟩⟩,⟨⟨⟨Z183,Z3921,Z183,Z183⟩,Z1107,Z2194,(R u121 Z2938 121)⟩,⟨⟨(R Z487 u90 90),Z4003,(R Z487 u90 90),(R Z487 u90 90)⟩,(R Z1470 u25 25),(R u62 Z2343 62),Z3263⟩,⟨⟨Z703,Z4115,Z703,Z703⟩,Z1727,(R u121 Z2532 121),Z3568⟩,⟨Z894,(R u101 Z1938 101),(R Z2698 u120 120),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,Z944,Z2055,(R u56 Z2766 56)⟩,⟨⟨(R u71 Z327 71),Z3947,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1163 71),Z2250,(R u121 Z3039 121)⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4059,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,(R u62 (R u26 Z1518 26) 62),Z2392,Z3351⟩,⟨⟨Z754,Z4142,Z754,Z754⟩,Z1763,(R Z2591 u122 122),Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z992 u28 28),(R u121 Z2109 121),(R u56 Z2815 56)⟩,⟨⟨(R u71 Z362 71),Z3967,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1209,Z2268,(R u57 Z3118 57)⟩,⟨⟨Z609,Z4079,Z609,Z609⟩,(R Z1577 u32 32),Z2436,Z3436⟩,⟨Z800,Z1844,Z2641,Z3706⟩⟩,⟨⟨⟨Z155,Z3902,Z155,Z155⟩,Z1054,Z2158,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u65 Z424 65),Z3987,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R u27 (R Z1363 u25 25) 27) u28 28),(R u101 Z2317 101),Z3226⟩,⟨⟨Z679,Z4101,Z679,Z679⟩,(R u37 (R u1 Z1666 1) 37),Z2488,Z3512⟩,⟨Z868,(R u101 (R Z1904 u69 69) 101),(R u56 Z2666 56),Z3754⟩⟩,⟨⟨⟨Z188,Z3925,Z188,Z188⟩,Z1115,Z2218,(R u121 Z2942 121)⟩,⟨⟨Z493,Z4008,Z493,Z493⟩,Z1488,(R u62 Z2349 62),(R u128 Z3309 128)⟩,⟨⟨(R u7 Z713 7),Z4119,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1732,Z2553,Z3574⟩,⟨Z906,Z1958,(R u37 Z2712 37),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z964 u91 91),Z2064,(R u62 Z2771 62)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3951,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1171 71),Z2254,(R u92 Z3088 92)⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z4065 u32 32),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,Z1529,Z2408,Z3384⟩,⟨⟨Z773,Z4148,Z773,Z773⟩,Z1788,Z2601,Z3656⟩⟩,⟨⟨⟨Z87,Z3882,Z87,Z87⟩,(R u92 Z998 92),Z2122,(R Z2853 u120 120)⟩,⟨⟨(R u71 Z367 71),Z3971,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1222,Z2276,(R u121 Z3149 121)⟩,⟨⟨Z628,Z4085,Z628,Z628⟩,Z1588,(R Z2456 u64 64),Z3445⟩,⟨(R u1 Z814 1),Z1866,Z2645,Z3712⟩⟩,⟨⟨⟨Z159,(R Z3910 u32 32),Z159,Z159⟩,Z1067,(R Z2168 u122 122),(R u57 Z2921 57)⟩,⟨⟨Z436,Z3991,Z436,Z436⟩,(R u92 Z1437 92),Z2329,(R Z3234 u64 64)⟩,⟨⟨Z685,Z4105,Z685,Z685⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2499 57),Z3525⟩,⟨Z876,(R u37 Z1913 37),Z2681,Z3760⟩⟩,⟨⟨⟨Z192,Z3929,Z192,Z192⟩,Z1125,Z2222,Z2999⟩,⟨⟨Z500,Z4012,Z500,Z500⟩,Z1494,Z2362,Z3319⟩,⟨⟨(R u7 Z720 7),(R Z4126 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1750,(R Z2562 u58 58),Z3579⟩,⟨(R Z914 u90 90),(R u37 (R u7 Z1974 7) 37),(R u101 Z2734 101),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,Z971,(R u57 Z2076 57),(R (R Z2801 u120 120) u126 126)⟩,⟨⟨(R u7 Z337 7),Z3955,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1177,Z2259,(R u92 Z3098 92)⟩,⟨⟨(R u92 Z582 92),(R Z4069 u32 32),(R u92 Z582 92),(R u92 Z582 92)⟩,Z1553,Z2414,Z3390⟩,⟨⟨Z785,(R Z4155 u60 60),Z785,Z785⟩,Z1814,Z2615,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1019,(R (R Z2141 u10 10) u58 58),(R u56 Z2862 56)⟩,⟨⟨Z387,Z3975,Z387,Z387⟩,(R (R Z1282 u90 90) u91 91),(R u37 Z2287 37),(R u62 Z3168 62)⟩,⟨⟨Z635,Z4089,Z635,Z635⟩,(R Z1604 u91 91),(R Z2461 u64 64),Z3467⟩,⟨(R u65 Z847 65),Z1870,Z2650,Z3718⟩⟩,⟨⟨⟨Z163,Z3916,Z163,Z163⟩,Z1101,Z2188,(R (R u57 (R Z2929 u25 25) 57) u58 58)⟩,⟨⟨Z477,(R Z3996 u60 60),Z477,Z477⟩,(R u92 (R (R Z1441 u90 90) u91 91) 92),(R u62 Z2339 62),(R u128 Z3240 128)⟩,⟨⟨Z699,Z4109,Z699,Z699⟩,Z1712,(R u121 Z2519 121),Z3550⟩,⟨(R u26 Z881 26),(R u101 Z1933 101),Z2688,Z3764⟩⟩,⟨⟨⟨Z287,Z3937,Z287,Z287⟩,Z1129,Z2227,(R u57 Z3013 57)⟩,⟨⟨(R u27 Z512 27),Z4051,(R u27 Z512 27),(R u27 Z512 27)⟩,Z1498,Z2373,Z3327⟩,⟨⟨Z728,Z4132,Z728,Z728⟩,Z1754,(R Z2567 u58 58),Z3613⟩,⟨(R u27 Z919 27),(R u101 (R u71 Z2000 71) 101),(R u101 Z2745 101),Z3820⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
