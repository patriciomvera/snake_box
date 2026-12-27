import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2468409 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178861) (lf 155653) (lf 155653)) (lf 125905692598437) (lf 11953832472922519257092) (lf 7047274597)) (node (node (lf 1695889) (lf 126454038577176) (lf 1695889) (lf 1695889)) (lf 15771984035) (lf 647239) (lf 62129856897071)) (node (node (lf 100615582834835) (lf 138550545711156) (lf 100615582834835) (lf 100615582834835)) (lf 1482805) (lf 53332287348809) (lf 17114833147)) (node (node (lf 12819112095) (lf 16912449615) (lf 12819112095) (lf 12819112095)) (lf 68723839311925) (lf 53332622901328) (lf 3178773))) (node (node (node (lf 4630683653) (lf 1278087) (lf 4630683653) (lf 4630683653)) (lf 88859811120685952352403462) (lf 8486466157489704943750) (lf 7584161833)) (node (node (lf 10805715081) (lf 15302099044) (lf 10805715081) (lf 10805715081)) (lf 4228259887) (lf 101553310987325458780586000) (lf 508967238281003056)) (node (node (lf 48929945346057) (lf 13087801408) (lf 48929945346057) (lf 48929945346057)) (lf 34638307680279) (lf 15101272217) (lf 140754468946156)) (node (node (lf 53330676293649) (lf 15301738596) (lf 53330676293649) (lf 53330676293649)) (lf 12953575583) (lf 15504023779) (lf 3227943))) (node (node (node (lf 40134925950981) (lf 13422878792) (lf 40134925950981) (lf 40134925950981)) (lf 22542605918217) (lf 8560262138234951729288) (lf 15906726115)) (node (node (lf 12013723795) (lf 125355600674856) (lf 12013723795) (lf 12013723795)) (lf 62126769446959) (lf 14698569875) (lf 2023603)) (node (node (lf 7969822190145161576596) (lf 1695939) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 135802505322647) (lf 1794205) (lf 9445881521099733975230)) (node (lf 123708011454617) (lf 35738356260913) (lf 130307766132933) (lf 3211583))) (node (node (node (lf 1155085) (lf 17046683655) (lf 1155085) (lf 1155085)) (lf 6789194545579406164104) (lf 1794243) (lf 13429788191944845590604)) (node (node (lf 12147957909) (lf 15436447846) (lf 12147957909) (lf 12147957909)) (lf 864788446912512144) (lf 52232641372183) (lf 7986798679)) (node (node (lf 10805813403) (lf 117661166649416) (lf 10805813403) (lf 10805813403)) (lf 101716973658265) (lf 53332690001951) (lf 3252619)) (node (lf 55528088969251) (lf 1153027620231119008) (lf 4353927054535982596166) (lf 3195211)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342701) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1026919682631049378) (lf 125907840344261) (lf 62129454243913)) (node (node (lf 1695919) (lf 11275567144) (lf 1695919) (lf 1695919)) (lf 95119232770189) (lf 1695943) (lf 110620845065368920025317422)) (node (node (lf 118209782161559) (lf 13087719478) (lf 118209782161559) (lf 118209782161559)) (lf 32988906012692) (lf 48934106505241) (lf 17114816731)) (node (node (lf 14966579355) (lf 123159664394326) (lf 14966579355) (lf 14966579355)) (lf 35738356211759) (lf 53332220182560) (lf 3211543))) (node (node (node (lf 73735) (lf 1409159) (lf 73735) (lf 73735)) (lf 100617059377319) (lf 44535120437257) (lf 128108608659625)) (node (node (lf 14027071633) (lf 17046929534) (lf 14027071633) (lf 14027071633)) (lf 7449600047) (lf 1008921229322191048) (lf 974947)) (node (node (lf 396334361072549896) (lf 117660629778496) (lf 396334361072549896) (lf 396334361072549896)) (lf 531458844581576726) (lf 1794139) (lf 69826438225983)) (node (node (lf 88521357631641) (lf 138553901154406) (lf 88521357631641) (lf 88521357631641)) (lf 140200686117047) (lf 15504007331) (lf 3260715))) (node (node (node (lf 40134926082057) (lf 1695879) (lf 40134926082057) (lf 40134926082057)) (lf 468400752277372964) (lf 745549) (lf 15772442795)) (node (node (lf 29138736029715) (lf 139649252048936) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446929) (lf 14161584277) (lf 1859795)) (node (node (lf 155033153003538) (lf 15301640259) (lf 155033153003538) (lf 155033153003538)) (lf 9076653869361651925142) (lf 1843357) (lf 141304359002337)) (node (lf 2617548835) (lf 35738289143856) (lf 1062977070778040516) (lf 3326271))) (node (node (node (lf 112160656195725) (lf 11543969816) (lf 112160656195725) (lf 112160656195725)) (lf 8560118009301034123400) (lf 1679437) (lf 139104127590605)) (node (node (lf 30238247673875) (lf 100067638165556) (lf 30238247673875) (lf 30238247673875)) (lf 3557187603) (lf 4353854988144777674774) (lf 17114783959)) (node (node (lf 1302559) (lf 13422690376) (lf 1302559) (lf 1302559)) (lf 833265998702641304) (lf 105785658223678075989245982) (lf 3326211)) (node (lf 55528088969221) (lf 1597507) (lf 135805726957799) (lf 3342667)))) (node (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (lf 30239724216359) (lf 1630279) (lf 57731273269289)) (node (node (lf 3288473609) (lf 12886179904) (lf 3288473609) (lf 3288473609)) (lf 792728653582860428) (lf 53331750395977) (lf 140203773452463)) (node (node (lf 6715326495144419672198) (lf 117659958689846) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101716973740181) (lf 6510288921) (lf 2072701)) (node (node (lf 8191210140627843104918) (lf 138552827412566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956063) (lf 9445746397715736690848) (lf 3195163))) (node (node (node (lf 1122439) (lf 12214919222) (lf 1122439) (lf 1122439)) (lf 127005875298467) (lf 3837319128084159971336) (lf 128108541313192)) (node (node (lf 5570207763) (lf 105564391079976) (lf 5570207763) (lf 5570207763)) (lf 12819226795) (lf 5839151123) (lf 1007667)) (node (node (lf 88520954929289) (lf 12885819456) (lf 88520954929289) (lf 88520954929289)) (lf 105015777091735) (lf 1794259) (lf 572024230268092478)) (node (node (lf 123708011454623) (lf 139654889193596) (lf 123708011454623) (lf 123708011454623)) (lf 12819292319) (lf 59930162520133) (lf 3309873))) (node (node (node (lf 92919001391241) (lf 15033491552) (lf 92919001391241) (lf 92919001391241)) (lf 97318121824421) (lf 745539) (lf 68727060930667)) (node (node (lf 86321931657363) (lf 1409091) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526761) (lf 1613973) (lf 2023543)) (node (node (lf 10537361555) (lf 917571) (lf 10537361555) (lf 10537361555)) (lf 106115288719541) (lf 2072733) (lf 141304291885280)) (node (lf 11476967587) (lf 106115691389105) (lf 1062977070777794724) (lf 3227973))) (node (node (node (lf 385041) (lf 10201096216) (lf 385041) (lf 385041)) (lf 96218878664867) (lf 1712333) (lf 1135037413930598604)) (node (node (lf 47832447000599) (lf 109963242962996) (lf 47832447000599) (lf 47832447000599)) (lf 1482931) (lf 122609976533143) (lf 16577650871)) (node (node (lf 2080595991) (lf 14362992726) (lf 2080595991) (lf 2080595991)) (lf 16845889691) (lf 140202833862815) (lf 3227913)) (node (lf 10773348927598900822020) (lf 811075) (lf 9076870068535266394310) (lf 3227987)))) (node (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (lf 56628540137507) (lf 98531217821735768159698950) (lf 7047258185)) (node (node (lf 5436219409) (lf 1278031) (lf 5436219409) (lf 5436219409)) (lf 1062944631225090188) (lf 62128917192777) (lf 62129856946257)) (node (node (lf 1253401) (lf 12214730806) (lf 1253401) (lf 1253401)) (lf 828761849185206420) (lf 14564384921) (lf 8389607484)) (node (node (lf 53330676293663) (lf 15033303136) (lf 53330676293663) (lf 53330676293663)) (lf 11732696719620923834398) (lf 6778806307) (lf 3195173))) (node (node (node (lf 1122313) (lf 1597447) (lf 1122313) (lf 1122313)) (lf 8486322024707362447494) (lf 128107132035269) (lf 8255283307)) (node (node (lf 10134659219) (lf 11274936360) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 1794259) (lf 549504032302579762)) (node (node (lf 119309428007063) (lf 13423370312) (lf 119309428007063) (lf 119309428007063)) (lf 105015642841255) (lf 14698569883) (lf 140204578824415)) (node (lf 106113677893777) (lf 140200551833775) (lf 468429893160960036) (lf 3244349))) (node (node (node (lf 756688309946753158) (lf 917511) (lf 756688309946753158) (lf 756688309946753158)) (lf 128105521160359) (lf 1794253) (lf 68727060930637)) (node (node (lf 10537312403) (lf 1695916) (lf 10537312403) (lf 10537312403)) (lf 97318390276241) (lf 48934106488855) (lf 974903)) (node (node (lf 14698111123) (lf 17046683715) (lf 14698111123) (lf 14698111123)) (lf 106115288719513) (lf 53332690034775) (lf 3162371)) (node (lf 15235113123) (lf 141300197695665) (lf 61029808365639) (lf 3227975))) (node (node (node (lf 9961593105864873607174) (lf 13892780056) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204227498147) (lf 1941709) (lf 1957999)) (node (node (lf 84022336846697872777953286) (lf 123157382692916) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282388643) (lf 9076770979996205891734) (lf 8389615723)) (node (node (lf 6375858207) (lf 15302516836) (lf 6375858207) (lf 6375858207)) (lf 137451705614490) (lf 8265145767599913156766) (lf 3244303)) (node (lf 99517413499043) (lf 1859779) (lf 9076870068535266164902) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3195245) (lf 548869) (lf 548869)) (lf 125906229469349) (lf 11953940559313576148996) (lf 57731273498697)) (node (node (lf 1302663) (lf 10201464856) (lf 1302663) (lf 1302663)) (lf 1053937981860438178) (lf 778319) (lf 69826572574767)) (node (node (lf 118207768879251) (lf 139650057355316) (lf 118207768879251) (lf 118207768879251)) (lf 33538661834789) (lf 6510288983) (lf 16980599019)) (node (node (lf 14966595743) (lf 16913129596) (lf 14966595743) (lf 14966595743)) (lf 173727132655668) (lf 53332622901280) (lf 3195157))) (node (node (node (lf 4630814725) (lf 11274616839) (lf 4630814725) (lf 4630814725)) (lf 96218610196643) (lf 1646665) (lf 62129453998121)) (node (node (lf 11879456905) (lf 15436316774) (lf 11879456905) (lf 11879456905)) (lf 7449485359) (lf 101553901283135817486237712) (lf 508967238012370992)) (node (node (lf 18143619751945) (lf 109964048269376) (lf 18143619751945) (lf 18143619751945)) (lf 34638307581975) (lf 14564270233) (lf 2089087)) (node (node (lf 10625612834976808763408) (lf 138553766936676) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 17114341567) (lf 15772459235) (lf 3309863))) (node (node (node (lf 22541666230281) (lf 647175) (lf 22541666230281) (lf 22541666230281)) (lf 57727112241189) (lf 8560262142083443769480) (lf 15906726059)) (node (node (lf 12013756563) (lf 126455112319016) (lf 12013756563) (lf 12013756563)) (lf 35737416572945) (lf 1777875) (lf 2056419)) (node (node (lf 7969822186296669536392) (lf 14362001475) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 135801968320663) (lf 16980336797) (lf 9445881521099197104318)) (node (lf 123708011454609) (lf 35738356260897) (lf 130307766132901) (lf 3244351))) (node (node (node (lf 95118293082253) (lf 17046757502) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034123428) (lf 1925315) (lf 139104127639781)) (node (node (lf 12147990677) (lf 1409136) (lf 12147990677) (lf 12147990677)) (lf 1466419) (lf 4353854988144777773126) (lf 7986798647)) (node (node (lf 86322065875085) (lf 123158724870216) (lf 86322065875085) (lf 86322065875085)) (lf 106115288604825) (lf 69825498701855) (lf 3260675)) (node (lf 55528894275619) (lf 1153027620231053472) (lf 4353927054535982596134) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 15369576645) (lf 62129454243881)) (node (node (lf 927837191354318982) (lf 1409180) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739125925) (lf 1827023) (lf 110621361578709332567638062)) (node (node (lf 100615985488019) (lf 109963377180726) (lf 100615985488019) (lf 100615985488019)) (lf 29140413874196) (lf 5973401625) (lf 2089211)) (node (node (lf 12819095703) (lf 125358687682646) (lf 12819095703) (lf 12819095703)) (lf 35738356211743) (lf 15101321377) (lf 3227927))) (node (node (node (lf 188423) (lf 12080021511) (lf 188423) (lf 188423)) (lf 127005338443943) (lf 3837319128084159971396) (lf 128108608430249)) (node (node (lf 7674638256168252833928) (lf 11544100904) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819243183) (lf 1008921229322190992) (lf 974899)) (node (node (lf 396334361072533512) (lf 123158187999296) (lf 396334361072533512) (lf 396334361072533512)) (lf 531454995955236886) (lf 8255168603) (lf 572024230805094494)) (node (node (lf 106113677910173) (lf 139653412798566) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117039) (lf 15772442787) (lf 3178801))) (node (node (node (lf 79790579942186610048679940) (lf 14362001415) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 468396903785332744) (lf 876621) (lf 9224444023324234498218)) (node (node (lf 29138736029701) (lf 12081004596) (lf 29138736029701) (lf 29138736029701)) (lf 11215908654132681310224) (lf 1777861) (lf 1859763)) (node (node (lf 155037179559963) (lf 15302418532) (lf 155037179559963) (lf 155037179559963)) (lf 9076626847213796245654) (lf 16980385949) (lf 141304359002305)) (node (lf 6644097059) (lf 35738289143840) (lf 1062977070778040484) (lf 3350935))) (node (node (node (lf 112161729937549) (lf 98966247473176) (lf 112161729937549) (lf 112161729937549)) (lf 8560118009301034107016) (lf 5436448837) (lf 139104127590573)) (node (node (lf 47830433718291) (lf 105565196386356) (lf 47830433718291) (lf 47830433718291)) (lf 3691405347) (lf 135804653084887) (lf 17114783927)) (node (node (lf 2214846487) (lf 138551887888456) (lf 2214846487) (lf 2214846487)) (lf 864792845495894168) (lf 123710025195735) (lf 3350935)) (node (lf 55528894275589) (lf 565315) (lf 131407277777095) (lf 3178833)))) (node (node (node (node (lf 1597603) (lf 3342703) (lf 1597603) (lf 1597603)) (lf 56628003282983) (lf 56630687899719) (lf 7584161893)) (node (node (lf 5435957257) (lf 1278019) (lf 5435957257) (lf 5435957257)) (lf 1062946280693907620) (lf 62127843418185) (lf 1076488969238724782)) (node (node (lf 7895918115861830975622) (lf 123157516910646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101716973625493) (lf 5973286937) (lf 68727732019261)) (node (node (lf 1318945) (lf 139652339056726) (lf 1318945) (lf 1318945)) (lf 69823216672815) (lf 1859683) (lf 3244315))) (node (node (node (lf 1237127) (lf 12885426183) (lf 1237127) (lf 1237127)) (lf 127005875364007) (lf 3837319128084159954952) (lf 128108407095464)) (node (node (lf 3422740499) (lf 11274838056) (lf 3422740499) (lf 3422740499)) (lf 16040452267) (lf 6107586579) (lf 811091)) (node (node (lf 119307817394327) (lf 138551351017536) (lf 119307817394327) (lf 119307817394327)) (lf 135802505339063) (lf 2056411) (lf 572022031244836926)) (node (lf 88521223381137) (lf 17114325175) (lf 59930162274341) (lf 3326257))) (node (node (node (lf 110511187435657) (lf 15301640199) (lf 110511187435657) (lf 110511187435657)) (lf 92919941079177) (lf 876635) (lf 68726792478821)) (node (node (lf 99516071190675) (lf 1597612) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783085) (lf 118761350267028) (lf 1040503)) (node (node (lf 14698127515) (lf 1597552) (lf 14698127515) (lf 14698127515)) (lf 101717107974313) (lf 16980222109) (lf 141304291885248)) (node (lf 12013838499) (lf 141300197744825) (lf 1892455) (lf 3293509))) (node (node (node (lf 647185) (lf 13087473688) (lf 647185) (lf 647185)) (lf 11745468587) (lf 1679557) (lf 1135037413930598572)) (node (node (lf 30238650327059) (lf 12080242740) (lf 30238650327059) (lf 30238650327059)) (lf 12148170915) (lf 9076798002144061571270) (lf 1144050110474928310)) (node (node (lf 6375596059) (lf 15033172047) (lf 6375596059) (lf 6375596059)) (lf 16845725851) (lf 140202699612375) (lf 3326217)) (node (lf 95119098552483) (lf 1614019) (lf 9076870068535266394278) (lf 3277139)))) (node (node (node (node (lf 4630585349) (lf 10200743943) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 127008023060679) (lf 7047258153)) (node (node (lf 2951695242168969035784) (lf 1695900) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1062946280693858444) (lf 53331750363153) (lf 62129856946225)) (node (node (lf 18143619768341) (lf 138550679928886) (lf 18143619768341) (lf 18143619768341)) (lf 99517749035156) (lf 123709622509721) (lf 68727664902204)) (node (node (lf 35736342700049) (lf 138553498501216) (lf 35736342700049) (lf 35736342700049)) (lf 11732696719070564040734) (lf 7181492323) (lf 3227941))) (node (node (node (lf 22541129293829) (lf 1105987) (lf 22541129293829) (lf 22541129293829)) (lf 8486322024707295297670) (lf 8560262142083443769540) (lf 7449960547)) (node (node (lf 10403094675) (lf 13892911144) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 1728659) (lf 2056439)) (node (node (lf 119309428072601) (lf 647235) (lf 119309428072601) (lf 119309428072601)) (lf 100617327796375) (lf 16846119067) (lf 140204578693311)) (node (lf 123708011454621) (lf 140200551833759) (lf 486445941139210276) (lf 3277117))) (node (node (node (lf 900803498022609030) (lf 1106032) (lf 900803498022609030) (lf 900803498022609030)) (lf 97318121808009) (lf 1925325) (lf 68726792429645)) (node (node (lf 12147925139) (lf 14362706006) (lf 12147925139) (lf 12147925139)) (lf 106114751766673) (lf 52232641470535) (lf 8523800679)) (node (node (lf 981871590655615122) (lf 17047249022) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107875993) (lf 69825498701915) (lf 3187075)) (node (lf 8338730055520019054755) (lf 141300197630113) (lf 61029808365607) (lf 3293511))) (node (node (node (lf 1187975) (lf 117657945423896) (lf 1187975) (lf 1187975)) (lf 15772000427) (lf 1679501) (lf 62129856929895)) (node (node (lf 84023517438318590189256710) (lf 125356405981236) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282388627) (lf 9076798002144061472918) (lf 8389615707)) (node (node (lf 3468267126628559306774) (lf 15436734566) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 137451705548954) (lf 9371954918371161129118) (lf 3260687)) (node (lf 125905692565667) (lf 1613893) (lf 9076870067985174806694) (lf 3195235))))) (node (node (node (node (node (lf 286739) (lf 3244397) (lf 286739) (lf 286739)) (lf 125906229502117) (lf 11953940561512599404548) (lf 57731273498665)) (node (node (lf 1433759) (lf 138548666662936) (lf 1433759) (lf 1433759)) (lf 97318390292645) (lf 909391) (lf 69826438324327)) (node (node (lf 100615985504407) (lf 105565330604086) (lf 100615985504407) (lf 100615985504407)) (lf 33538661720085) (lf 53332287348761) (lf 2072827)) (node (node (lf 10671579287) (lf 17046683727) (lf 10671579287) (lf 10671579287)) (lf 173731159212093) (lf 53332622835744) (lf 3227925))) (node (node (node (lf 2508919334607006007301) (lf 11275395112) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 100616656707747) (lf 40136939708425) (lf 7047028777)) (node (node (lf 14026940553) (lf 1278064) (lf 14026940553) (lf 14026940553)) (lf 4228243495) (lf 114912724066449) (lf 508966138500743216)) (node (node (lf 396334361072549908) (lf 12885549120) (lf 396334361072549908) (lf 396334361072549908)) (lf 279253416822489110) (lf 123709622395033) (lf 69827243663455)) (node (node (lf 10625756950164884619280) (lf 139653278580836) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 106115691372719) (lf 15369789603) (lf 3326247))) (node (node (node (lf 40133852274697) (lf 1695751) (lf 40133852274697) (lf 40133852274697)) (lf 26940786663433) (lf 647245) (lf 16846282987)) (node (node (lf 7748434236364146507923) (lf 11275206696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446953) (lf 1728709) (lf 2056403)) (node (node (lf 7969822190145161576584) (lf 14362894422) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 7010591510958326464662) (lf 1843405) (lf 9445881518900173848766)) (node (lf 8265006124671624773776) (lf 35738356162593) (lf 128108474179749) (lf 3277119))) (node (node (node (lf 112711552868493) (lf 10470227992) (lf 112711552868493) (lf 112711552868493)) (lf 8560081976655523119240) (lf 1925339) (lf 130307900350637)) (node (node (lf 810733705035423890) (lf 16912842876) (lf 810733705035423890) (lf 810733705035423890)) (lf 3691421747) (lf 4353854988144777773078) (lf 7986667575)) (node (node (lf 10537361557) (lf 125357748158536) (lf 10537361557) (lf 10537361557)) (lf 864792845495992488) (lf 69825364451415) (lf 3285391)) (node (lf 29139809902597) (lf 9445602264933327044768) (lf 4353900032388126785574) (lf 3260747)))) (node (node (node (node (lf 1335431) (lf 3244399) (lf 1335431) (lf 1335431)) (lf 30239321546787) (lf 15369609413) (lf 7047274569)) (node (node (lf 1187857) (lf 12080873524) (lf 1187857) (lf 1187857)) (lf 130304007577765) (lf 1958095) (lf 110621361574202983892762670)) (node (node (lf 118209782145171) (lf 12214460470) (lf 118209782145171) (lf 118209782145171)) (lf 32988905898004) (lf 6510288969) (lf 2056427)) (node (node (lf 14966579351) (lf 126458199326806) (lf 14966579351) (lf 14966579351)) (lf 69823350956087) (lf 17248821465) (lf 3277079))) (node (node (node (lf 319495) (lf 12080701492) (lf 319495) (lf 319495)) (lf 127005875314855) (lf 3246987285079943315464) (lf 128108474212521)) (node (node (lf 1204243) (lf 98967321215016) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 1728595) (lf 1007715)) (node (node (lf 84122774184073) (lf 125357211287616) (lf 84122774184073) (lf 84122774184073)) (lf 531458844581478422) (lf 549490837693284378) (lf 572024230805094462)) (node (node (lf 106113677910169) (lf 16912449648) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117023) (lf 8634112179769926238370) (lf 3211569))) (node (node (node (lf 79791760533807327459983364) (lf 14362402902) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 468400752277372936) (lf 745551) (lf 1941613)) (node (node (lf 1243006692703223812) (lf 12215222326) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 11216124826914795094032) (lf 1777813) (lf 1728691)) (node (node (lf 87421711769747) (lf 15435874371) (lf 87421711769747) (lf 87421711769747)) (lf 9076653869361651826838) (lf 2072781) (lf 141304358772929)) (node (lf 3615787041520735256611) (lf 35738289045536) (lf 1044961022799544484) (lf 3178821))) (node (node (node (lf 112161730035853) (lf 100065759117336) (lf 112161730035853) (lf 112161730035853)) (lf 163830319898658) (lf 7315529805) (lf 130307497500845)) (node (node (lf 30238650343447) (lf 12080144436) (lf 30238650343447) (lf 30238650343447)) (lf 3691405331) (lf 122610110881943) (lf 16577781975)) (node (node (lf 4228128799) (lf 139651399532616) (lf 4228128799) (lf 4228128799)) (lf 864792845361676440) (lf 140202833862875) (lf 3178761)) (node (lf 10773132748219717271556) (lf 581699) (lf 128108608413863) (lf 3211601)))) (node (node (node (node (lf 106663500726406) (lf 3252619) (lf 106663500726406) (lf 106663500726406)) (lf 56628540153895) (lf 98530627489893313900199942) (lf 62129454227529)) (node (node (lf 3288604689) (lf 1597596) (lf 3288604689) (lf 3288604689)) (lf 8707655931444491223180) (lf 62128917192781) (lf 1144045712696787118)) (node (node (lf 7896026205551489900678) (lf 125356540198966) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101167217918116) (lf 15101272279) (lf 8389607532)) (node (node (lf 35736342749209) (lf 125359358771296) (lf 35736342749209) (lf 35736342749209)) (lf 69823216672799) (lf 6913040483) (lf 3178785))) (node (node (node (lf 1368199) (lf 12886007872) (lf 1368199) (lf 1368199)) (lf 6715398561535624495238) (lf 110514274869385) (lf 1925227)) (node (node (lf 5570224147) (lf 13087604776) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 12470404365078690807826) (lf 811059)) (node (node (lf 101715094462601) (lf 139650862661696) (lf 101715094462601) (lf 101715094462601)) (lf 135802102669479) (lf 1794203) (lf 141304358985951)) (node (lf 106113677893785) (lf 17114325167) (lf 486445941139456068) (lf 3178813))) (node (node (node (lf 110512261177481) (lf 15301927012) (lf 110512261177481) (lf 110512261177481)) (lf 101716705222823) (lf 12175328519692063703106) (lf 68727060930661)) (node (node (lf 10268876947) (lf 13423181896) (lf 10268876947) (lf 10268876947)) (lf 106114751783081) (lf 1761367) (lf 974951)) (node (node (lf 10671579283) (lf 16912449603) (lf 10671579283) (lf 10671579283)) (lf 101717107974297) (lf 1135030266031079580) (lf 141304291655872)) (node (lf 15235063971) (lf 141300197744817) (lf 61029942616135) (lf 3342661))) (node (node (node (lf 647199) (lf 109961363914776) (lf 647199) (lf 647199)) (lf 129204361732267) (lf 15906480325) (lf 1135037413930401964)) (node (node (lf 47832446984211) (lf 13893009460) (lf 47832446984211) (lf 47832446984211)) (lf 12148170899) (lf 8191327264458147414166) (lf 2056315)) (node (node (lf 4228112407) (lf 15034081376) (lf 4228112407) (lf 4228112407)) (lf 104465551409306) (lf 140202699612319) (lf 3162383)) (node (lf 99517145063587) (lf 1630403) (lf 8781695141208057757862) (lf 3342675)))) (node (node (node (node (lf 1409392645) (lf 10201653272) (lf 1409392645) (lf 1409392645)) (lf 88858040197222780681601030) (lf 7896134315035445444742) (lf 57731139051561)) (node (node (lf 9731940489) (lf 14362574934) (lf 9731940489) (lf 9731940489)) (lf 1433647) (lf 62127843385361) (lf 62129722499121)) (node (node (lf 13745439023113) (lf 139650191573046) (lf 13745439023113) (lf 13745439023113)) (lf 101167217803412) (lf 119311441666201) (lf 8389492796)) (node (node (lf 53328528744465) (lf 139653010145376) (lf 53328528744465) (lf 53328528744465)) (lf 12953575607) (lf 6913024035) (lf 3309861))) (node (node (node (lf 22541666164741) (lf 1597575) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 7969930299079227113608) (lf 4501501009324950700074)) (node (node (lf 12013707411) (lf 117659019165736) (lf 12013707411) (lf 12013707411)) (lf 35737416622121) (lf 14698602707) (lf 2023651)) (node (node (lf 6789122479188201341064) (lf 1695811) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015642742935) (lf 1843419) (lf 9445881521099734106334)) (node (lf 106113677861009) (lf 9371810785588483047582) (lf 128108474425509) (lf 3309885))) (node (node (node (lf 900812294115631238) (lf 16912449543) (lf 900812294115631238) (lf 900812294115631238)) (lf 128104984289445) (lf 1794255) (lf 13429734148749317144652)) (node (node (lf 99516339658901) (lf 15033794656) (lf 99516339658901) (lf 99516339658901)) (lf 106114751733905) (lf 52232641470487) (lf 8523800663)) (node (node (lf 88521223397525) (lf 13422420040) (lf 88521223397525) (lf 88521223397525)) (lf 106115288703145) (lf 53332690034719) (lf 3195139)) (node (lf 1351717) (lf 869299194036617376) (lf 56631493189671) (lf 3342663))) (node (node (node (lf 1302673) (lf 123155503644696) (lf 1302673) (lf 1302673)) (lf 11745452195) (lf 1695823) (lf 69826572574827)) (node (node (lf 84023517546408279781031942) (lf 126455917625396) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1466531) (lf 9076798001593970114710) (lf 8523833451)) (node (node (lf 10805829787) (lf 917583) (lf 10805829787) (lf 10805829787)) (lf 137450900242586) (lf 1843297) (lf 3293455)) (node (lf 125906229436579) (lf 55530505183301) (lf 1908841) (lf 3309923))))) (node (node (node (node (node (lf 548883) (lf 3309933) (lf 548883) (lf 548883)) (lf 1026915284316102818) (lf 13758963909) (lf 7584161895)) (node (node (lf 1695903) (lf 139648178307096) (lf 1695903) (lf 1695903)) (lf 130304007577771) (lf 1712335) (lf 69826438291503)) (node (node (lf 118208171548823) (lf 12214362166) (lf 118208171548823) (lf 118208171548823)) (lf 32988906012708) (lf 5973401673) (lf 17114816747)) (node (node (lf 12819095707) (lf 17047347326) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 436900846807679008) (lf 3277077))) (node (node (node (lf 1105927) (lf 1409031) (lf 1105927) (lf 1105927)) (lf 127004935774371) (lf 44535120453641) (lf 128108608659657)) (node (node (lf 11879587985) (lf 16912711804) (lf 11879587985) (lf 11879587985)) (lf 7449468967) (lf 123709085524113) (lf 1007735)) (node (node (lf 396330512580509704) (lf 13893107776) (lf 396330512580509704) (lf 396330512580509704)) (lf 531458844581576742) (lf 1008925627905540248) (lf 69827243663423)) (node (node (lf 10625756967207516225552) (lf 15435956326) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 106115691372703) (lf 15772475619) (lf 3195179))) (node (node (node (lf 40134926016521) (lf 1105999) (lf 40134926016521) (lf 40134926016521)) (lf 26940786647049) (lf 630851) (lf 16040943787)) (node (node (lf 1220629) (lf 138549740404776) (lf 1220629) (lf 1220629)) (lf 62125695639569) (lf 1728661) (lf 2056371)) (node (node (lf 7969822190145161560200) (lf 15033983072) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9076653869361651925158) (lf 2072801) (lf 9408965512754617893054)) (node (lf 1335331) (lf 35738221944865) (lf 130307497435301) (lf 3309887))) (node (node (node (lf 112711552966797) (lf 92369177608216) (lf 112711552966797) (lf 112711552966797)) (lf 8560118005452542083208) (lf 1053962173398220994) (lf 139104127639725)) (node (node (lf 1237015) (lf 17047060606) (lf 1237015) (lf 1237015)) (lf 3557187619) (lf 4353827965996922093590) (lf 17114783975)) (node (node (lf 720662262378037388) (lf 126457259802696) (lf 720662262378037388) (lf 720662262378037388)) (lf 864792845495992472) (lf 69825364418591) (lf 3293443)) (node (lf 55528894308389) (lf 1153027619828400288) (lf 4353927054535982366758) (lf 3293515)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (lf 56627600613411) (lf 1026932878649893058) (lf 7047274537)) (node (node (lf 2214731785) (lf 12215091254) (lf 2214731785) (lf 2214731785)) (lf 130303739076749) (lf 1712209) (lf 140203773485287)) (node (node (lf 118209782210711) (lf 13893025846) (lf 118209782210711) (lf 118209782210711)) (lf 101716973740197) (lf 53332287234073) (lf 2056411)) (node (node (lf 14966841503) (lf 14362214486) (lf 14966841503) (lf 14966841503)) (lf 69823350956079) (lf 17248821457) (lf 3326231))) (node (node (node (lf 581639) (lf 12214255623) (lf 581639) (lf 581639)) (lf 100617059360931) (lf 3837319124235667931144) (lf 128108541542600)) (node (node (lf 1543675923) (lf 100066832859176) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 6107619411) (lf 1007699)) (node (node (lf 101715094462613) (lf 126456722931776) (lf 101715094462613) (lf 101715094462613)) (lf 101717107957927) (lf 1827035) (lf 572024230804963390)) (node (node (lf 123705863954585) (lf 17046683760) (lf 123705863954585) (lf 123705863954585)) (lf 12819292335) (lf 1876069) (lf 3244337))) (node (node (node (lf 79791760605864921497911300) (lf 15033171975) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 468400752277356552) (lf 876623) (lf 62129722712165)) (node (node (lf 1243022085866012676) (lf 12886310976) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 11216124835161333678096) (lf 14564237461) (lf 1126035161941164210)) (node (node (lf 10671595675) (lf 15436636262) (lf 10671595675) (lf 10671595675)) (lf 9076653868811560468630) (lf 1679517) (lf 141304224555201)) (node (lf 11208532131) (lf 35738154827808) (lf 1062975421309026468) (lf 3195205))) (node (node (node (lf 253969) (lf 105563317338136) (lf 253969) (lf 253969)) (lf 163834346455083) (lf 7315497029) (lf 139104127393965)) (node (node (lf 47830836387863) (lf 13087703092) (lf 47830836387863) (lf 47830836387863)) (lf 12282405043) (lf 135804250415255) (lf 16577781943)) (node (node (lf 6375612447) (lf 14362001487) (lf 6375612447) (lf 6375612447)) (lf 12819194011) (lf 140202833862871) (lf 3211529)) (node (lf 10773348921001831055364) (lf 680003) (lf 131407143526567) (lf 3342673)))) (node (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (lf 30239724199971) (lf 98531217785703672605851654) (lf 62129454227497)) (node (node (lf 5436088337) (lf 13423050824) (lf 5436088337) (lf 5436088337)) (lf 1062946280693907596) (lf 53331750395921) (lf 1144045712428351662)) (node (node (lf 7896026205551422750854) (lf 126456051843126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101167217918100) (lf 14564384969) (lf 68727664902204)) (node (node (lf 53328528793625) (lf 126458870415456) (lf 53328528793625) (lf 53328528793625)) (lf 11732417495893667069982) (lf 7181475939) (lf 3178789))) (node (node (node (lf 1630343) (lf 548871) (lf 1630343) (lf 1630343)) (lf 8486285992611741450374) (lf 128107668906183) (lf 7449976939)) (node (node (lf 3025491222364862709779) (lf 109962437656616) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040452263) (lf 1761491) (lf 679987)) (node (node (lf 119307280507017) (lf 13422362691) (lf 119307280507017) (lf 119307280507017)) (lf 135802102669463) (lf 14967070875) (lf 141304358887647)) (node (lf 123705863938201) (lf 17114325151) (lf 486445941139456036) (lf 3195197))) (node (node (node (lf 110512261243017) (lf 15436144742) (lf 110512261243017) (lf 110512261243017)) (lf 97318121824393) (lf 1695949) (lf 62129722662989)) (node (node (lf 99516339626131) (lf 1409103) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766697) (lf 52232775720983) (lf 974935)) (node (node (lf 14698143899) (lf 16913031292) (lf 14698143899) (lf 14698143899)) (lf 106115288719529) (lf 1826911) (lf 141304157438144)) (node (lf 11476983971) (lf 141300197744801) (lf 57731273252903) (lf 3211591))) (node (node (node (lf 647215) (lf 10201194520) (lf 647215) (lf 647215)) (lf 11611234467) (lf 13758931085) (lf 1135037413527748780)) (node (node (lf 47832447049751) (lf 117659824472116) (lf 47832447049751) (lf 47832447049751)) (lf 1499315) (lf 9076798002144061571222) (lf 8523849851)) (node (node (lf 6375596055) (lf 15301640271) (lf 6375596055) (lf 6375596055)) (lf 137451705614506) (lf 140202699579551) (lf 3211535)) (node (lf 125905424130211) (lf 1728707) (lf 9076843046387410583718) (lf 3277151)))) (node (node (node (node (lf 2483200005) (lf 1277959) (lf 2483200005) (lf 2483200005)) (lf 88859811084653856798556166) (lf 8486430125394151096454) (lf 7584161865)) (node (node (lf 11879456909) (lf 15033663584) (lf 11879456909) (lf 11879456909)) (lf 3288719399) (lf 62128917192721) (lf 508967238281003088)) (node (node (lf 18143619768329) (lf 12885450816) (lf 18143619768329) (lf 18143619768329)) (lf 1499191) (lf 15101272265) (lf 17249050861)) (node (node (lf 53330676293657) (lf 126459138850916) (lf 53330676293657) (lf 53330676293657)) (lf 12953575599) (lf 106993846205060452603936802) (lf 3211559))) (node (node (node (lf 40133852209157) (lf 13422362631) (lf 40133852209157) (lf 40133852209157)) (lf 26940786663461) (lf 8560226109437932765320) (lf 16040960235)) (node (node (lf 10403111059) (lf 123156577386536) (lf 10403111059) (lf 10403111059)) (lf 62125695688745) (lf 14430134419) (lf 2023635)) (node (node (lf 7969714099905612644488) (lf 1597519) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 135802505322663) (lf 2072795) (lf 9445881521099734106302)) (node (lf 123705863905425) (lf 1581121) (lf 130307497681093) (lf 3326269))) (node (node (node (lf 900812294652502150) (lf 16912539772) (lf 900812294652502150) (lf 900812294652502150)) (lf 128105521225897) (lf 1925327) (lf 13429788193594314408012)) (node (node (lf 10537345173) (lf 15302230116) (lf 10537345173) (lf 10537345173)) (lf 797232803100295312) (lf 47834326425623) (lf 8523800631)) (node (node (lf 88521223397517) (lf 13893173320) (lf 88521223397517) (lf 88521223397517)) (lf 106115288703129) (lf 69825498701911) (lf 3227907)) (node (lf 29139809902627) (lf 1153027620231119024) (lf 61029808136231) (lf 3162443))) (node (node (node (lf 1433745) (lf 125354526933016) (lf 1433745) (lf 1433745)) (lf 15772016811) (lf 663631) (lf 69826572574823)) (node (node (lf 87421443301523) (lf 12080513076) (lf 87421443301523) (lf 87421443301523)) (lf 1466515) (lf 1777753) (lf 8523833435)) (node (node (lf 10805829783) (lf 1695856) (lf 10805829783) (lf 10805829783)) (lf 1126004372394033306) (lf 53332689952801) (lf 3326223)) (node (lf 99517413531813) (lf 55530236715013) (lf 62129454243941) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p2468409 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e4e3ad87cc9723039c01c813e971f189c2e44b8d857e0b1c5c5c399157b2af403c477b901e1dea5c4c4e10bc90dee1b483dc86eb0dec3638374970f07744e84af58da62bd25c2c1e711bd2e0e17289de970314cc5bfc53506f12df636b86d912212dee172832696f3018c0b34b77870e2d0c43183a096eb0e8c1f14b7383ce2aaa5b8c2e513b92dbe2d085ca96db079c1854b6b820613da5b4c64d0ba12d9e10085a10b9929a61a48347020a29a25b2c18b011514c6298852f09e52bb63698aec96c7039c2724b618d9a13da1d2c3a7074a022a4f8c9f10c4a183446149f193e222da5afc8250c4a2102517c2dd145d2d761dc83bb01152d6e08481448e8b014405547438e8a1aec3a14b5989321a925abca97060d2d562d085f096a71bdc38c4b5181ce13da5a7c0e70aae13da5a6c64705052d2e0f9827705212d2613b81da968f2a5c1844b45895e15642714b438dee1cba5a0c8170eb200223e8c8150fa12cfe14f86a0967b03c40934771902a1dc259dc6e70b521b3a51dc35714752ce627c84fb097a15ea59bc2d707bd2cd61ae831c96670e0449a47e98fd21152598c1e70c2e093a597c2e506552cb61c083069657126c218418186960d2415a818096530bc418d4b278e1a2b12592c4d30d9a0c6a591c6c90bf52c8618c86cd09a52c7e02b8440963b166c2ce89ce962700e45894b1b81da03a43b04b1983ce274258bc49908652c562ab84fc9627082c1264a11844a2842588c0f10dca0ca2587c4130bc92c3616d82d30115271e16589c700f12c2e2878af88eef1ddc03c4b0988262c1e2ca85e0960b038418b4b0381c60c5a580c0790fd6205c3ba4aff845a0d1a57ec20306ba0c5257dc20506352be624c858895ef04341a54af58db224723f1c7e308a92bce01c824e95e30e1c1a34aef809204aa576c6d513552bae098826095d31b5436c89ab123a04245264ae7844a0d1a3f2c40d0b9d1d9622a87650fc92b9610585e495c708542f24ae18092144c0934adf8d5a16da56ec27b05312b6e3118ad9893210c256bc5a10dda106c31385f693bf1b8c4ef4ad5805600b41954ad38dba2b4637b8a78959f16dc3568716959b181410a824895970ddc1ba870f159306140ad4ac7842a18441254ac585ee0e741bc4ac381762b0629a815a957f01e41cd8abd8ef6203c3e24abb8caa1c5a55cc0a701151e0600480cd0eb2205c3c04ab78b42102c31385cc956b0e8c39f4ab3820a022a558c38d07911f7e05382ad01151d6e3ad87df08a92abe084841b09f12ab633f855f0e612aae2ca85b6955320643ae4aa7884218ac20e4aa586f214dc3a34aa38dee22a2550c6f70e2d2a7e31f869505720acc1bb4a9d8122023c1e64a9b831214dc2bd4733885e024c21547318e661a9c3984a998d561ac43974a978d621c6254aca8701162a4e0a783b106f12a1e1398a869523102c2e44a8f8cfe1a7a506c74b14192a360a88a1a951716942e54a898fc21152543c3af06ed2a16101831895071bac1a44a8183fe27d24e5c3b5139529fe2b786e90e8129f613b837c94f71c1438589b094970bdc0a783b114950e861cf83a094f3157c3974a77919a29ac4674a7587660d22539c229075e0d12538c52301be04fa4e9c89f114e22a4445874913a529be1d583ad011529b613481cf04d529ae1ce834894d308a40454a6787022212532c2770525298e1c088e494c30e1c1bc4a5f83ee099a52ec4b70dd213e252dc1f90635296633585ca94af1b5436b88c3083622f252ac1f90629294e116826694a31c2c1bf4a4f89760bfc0624a4d88361bb427c49d38e02274a525c34914931aec1bc4a4788161732522c22505f20d2a521c3a90dd61cfa520c3a707b928fe2ca86010b7128f600a83f307ea11021d0c3a1011528ee1148a3394660e9451cc6c1069928de11282f9068928d615581818302022a519c3a5068928c616a822904d128be16a808a945b07d418a4a2b87460de2514c1c1027d287636485a5143a134a3c8c8190f21289e06d8a1a944b0bd4511c0d3062d28863358720943f148c06a81428f4f20643d34a1d81aa005250dc4bb01891ea640787a894330d7c1b088b0942f06240ad4a158d0219ec509c07908aa1ddc40c87e094230d1c1a5818b0225283e25b83fb09a5274e390866713a528363808720941712dc27c4a0985ea036c18b4a078e0a1b3a502c185017e0442501c55f0b0528062ab872a93ff193439049fd842a178a4fdc50b12c127e625b84f293ef080c4fac2f1062927ce0ee826a93e3183c4b349ef807204a24f6c079009e1dd440b876c93d7038c18d49e98dc6178c35a832a93cf193438e49e58c9a1c523bfc7dd0ed701e43b5877e93c70e0438c49e183ae08ea38dc64d0e35277e10a832693831b8c4e049dd83ce0c1a4edc19f0795276606e831693af200432f44c189821b3a103c00f040d1d8600480790eba20643bb475f80121d843af49d585ca0c224e9c53f0a9a119a4e8c2e50615273e00484550ebe20543f149cd86c60f9a4e5c3b70115272603c82cd138f1dd440b87aa938b06ec1f149c383a20a0c231c4630029270610a85e30d6a0c9a4dfc6e501e2141427349bd84361a042f149bb81ee15841c589b989ca1adc19449b7936e140c2868960936f26242838962936b140c288887a936726cc4cf8607134126ce3098601134d) (ReplayFast.packedGroup 6 0x30960c280bf022d308e16086511425308634785a70c95307e1f487f90ec1307617b827703e608940ed86bd06960d1c08283af0116014416c82609837035408080ff027a29cc028808a98330e741ac8c1707ba0b4c58681051829305e16b836307b9305617b834506921aec377837704ee08da609c277177e004a608c2ff175a0042607c9750a2221e2606c2ff1702153c0a880110e1a0de2601cc0312e9302e40e850b1041302644385111339301e4698511103921f64da89890a1621f2602c99d0a06264a601c50312e13006443851312d927ee60089fb10e93006283851310f52ffe288850d10e92ff627a84f70dda107a5fdc5a30d9d294617b83b314a1118617f82fd08c12fe60a9870f15892fde17382e90ebd055e387815715892fd6387894b06f12fce17b83b317cf1c2c1bb4ae98e1628aa568c2d305b62a22524c6c114911de62ad855f0fd21d943bc87690b321ae2553c8c10caa231207fc2ff097603fc0aa80c495130e84045814f06e9253e29a870f129e278617e837c93a71b14269495b828e04f428c811692af22240f388a092a70b94194494f8e1e11844a582ff06f917d62fa86bd0bf1252e0ac8460928f0e1c1d18ad1130d251613982770ff6022a4a0cb410ebe1e5c3f1865b03dd24fe00888949273226c4e949098a1a2be2477c51d15d1005642d801491a72144484487390be23ba40ec81d10e522d641888d2912b20d445a4839905a2252410c84d1071206642b8818902f208440b481590aa2052407c863101d200e41288028fff20a43ff47fd90821ff2490c489154d119e42484668ff3211c3fc47cb804e1f2a1fac03707e90fa641d83e8907b00d44f044218912108220ec4890839107e244841e8ff721243fd44198902106220bc481082d1056240841488330fb420c441787da105a20ac3ed0829119e41e84668027004c23340118022119a00ac953002924264a3801491df255c00a487390e60052469c909002922d64908014912b23bc00a4839928a005240cc94f0029205e44a8014902b252c00a480f92b60052401c8b500291ffe46980148ffb24e400a47fb928200523fcc93f00291f2e41c801488c3118400a43f587ea00521f4c3e900290fde1fb801487e70fcc00a43f987f200523b4c7cb0ed11f263e587c88f7f1f2c3df47b38f961eca3d2c7cb0f491e3e3e5878e8ee71f2c3b944558ff2115203cc7f900f100263fc80088fa71fe43e947db8ff21f6a3b1c80f0ec512d640a84b48f4320543d0479b902a1e6a3c5c8150f151e1640a87848fb320543ec47e790321f9a3fac81915111d7640c875c8fe7206440147cf90321f3a3dbc8190f6d1e0e40c87828eeb205c3ba459f8ffa167a3f8c7ff0b3d1f9e3fd859e896b1fc425a477d8fea12d23bcc7f3096911563f3845480f31df403c47758eea01e23b3c77900f100263b380088ec71d8c00447698ed200225c6c2c5171929a61ad8a68963700ac58d4a9585ee2a524e9c89513a526ee37289ba8fc312143f04b1d87e22c7254fc48d153d2ba63698ae8954b1c3c5524a1d87f228724f6c02913d926f637189bc95bb199c56e4aab8c022aaa553c3f5154d2a1e17b8a8694e70bdc5394a5b85e6296a518c357146108860168220843b00b410e40f9805603e210fc02d043d12d61f784b48b3f0fc42cf468b890a1a2a251c47f09451a2624286888d1b12143464569890615a2202c3eb080910061f5840088070fac201404f8052013a026c0290099012e014804a883300bc20c4417805e105a20ac02f0829128623f84a081fb00ac07e40fb805603ea52ac3b317cd1f7e24687de89570bcc52a405d8062017202cc03100b1016e018805a890f121c25544a9890e12a2089c0330225045e0198116822300cc0884115806604524f0c2af13c108e601a8238846f00d411b4693891a1a4a11ac035046908ee01a823a8af7122c2bd440f87e6103a34ac48d0d291a5e24686968b5b0fe42d64579891615e2210c3f5084110761fa841c883f0fd420f405f8062017a5a6c2b316992b0e0b28ac29537122c54d4a05806628125f8c67f17df16542f14bed89fa25c25f5c6a70e312fa6376841b0be12c7e20d8b1e8ef71dec03c4aa980122aa43c44be78dd62f96385874697c70ba417381e50ebd2f8639686a1057e1cac3508179058e2af655e839697bf03c41954bdd8d7a173a3aec75d00112f6e04c89c697b319fc3964bd7842a092a5eac3f10d712f4e30d862113412f4634f86a50cfa0b1c5094bcf84f20a4a5e6c16f0b0128d62ab8746814f029c51a4bcb8b4a076a5e4c6b50b6d2f1e08683488eb300240f78759102e1e5a5e2c5b70d6a0c2a5e1c2d901152f0613b8376977f1c341bb480b84f2076a3f0c4550d121f8440c880a970f031c5c34a7785ee233c1ac831f0de2042453b4bbd8de2043c1a44bbb8d8e1d025dcc5330a5e1d025dbc47908f60a5a5dac033006a218c375834e97671b1c1a34bb185ee00cc01a8344975f0bdc5d6c70d04f60dda5d5c6f70e292ea60f389a0974f1c3431f86430e7e1b041bb4ba587461d0a5cacb9506512e8e2b3856514252e862ab8580973b2e7403c4b9f8cf217ea0d1c07903462e763ba88170f292e6e347873e97331d345ba45918916121c2c844fb842a19fc2f344f589ea1afc27d479990321e625cbc6ed083613ea5cac0e70281)) (q (ReplayFast.packedGroup 6 0x37360f1875e859b079c1664dcb837206ac0454bbb8122024c35249cd836a27323efc3a90dd60f841ef8bbb0fbd372600d84049b3b367438b4dc78126023c2c34dc599e6138a6e1c41309c5308e17283068f570e241c587750f561c6438e86fb18460b326e0c2e5162136fe1648c238cb2308a6dec197025136ee20984e89b7306740944db7842208343b04db58482049a6d9c6e301e214242098dae9b6334543bb4daf865636b635b84e68c7b18f40944dab9a2a0caa6d4c38d0dbe2dea6d1c2e51b460f226d3c6bf09a5369637d87189b470c9c11f83069b430f241e78d37071206845094d9f858606841e74d9d8d5a16d26cdc7770ece1d745fb80c906112f265e4830696e719545b94bbb82fe060c5dd4d999af616d26cbc1e70b7536561628d938c2e36460f382489b1f0e3c1c88a129b07182c6c14d8b8ca2362a6c6c2c11846284c6c5c6f90e2d3626341867d14252f8e1868be30611361e24c8609151d361610585e69b071a043514d81815e03e26bfc609082610c23c5c78b01f135f62ff86db0cfe2c1a5f8c5ff17e134fe07082051a7d2c2636e867f161135ee35687149af3012417286e3042a2b1c19581e503be2c6a6bbc0210f0135d62af8561157d35ce356871897772eec1a44d7185f21bbc118834e9adf12642c34d6d89f213cc0c680b9022135ae5ec86ad0bc135a61e6873114f20664341867d0dfe30fc2c0418f89ea13e459c86cd031e2ef26b3c4130bcd358e37e8d6298fb193c63e4d658cfe2f6439886fd1899358e37f8a129ac30ff42154d5f81ce13d26aec6b30bc1356e2d386ce9ab31bfc3954c3f893e30fa6abc0f10a0a2c4435b84e498cb079c6324d5589ca1abc53c4d53882213a26a8c4130bc1353e3b487d49a9b126431186a29a97067c1e64d498d5e3412644cc890709351e10a8bde9a8b0e345ec4d138826344a6a1c2c5189135060fd84629a7f0c6459082f505e60fca69ec5a10bed34ee1018b349a73148c2694d37871634d60cc83ca9a670cac193876302ea1e3407d4d318eba34be3eb84149a530abc6944d2d83d60c2a5e0c2fd178134ae17f815106f1349e36f8d269a53075c1414d2785ca0e341944a6b85ee29aa692c20b15e1348e20a87d90fc51dfe2f185e104261dfc20a4d218182045a68fc47313a53476358872c95670d641d28347069208cc5594d1b895e12c44e74d198502076a68bc2f905f60fca075c0ef01d61d8268ac2eb05da1d72689c6111a261ad44ef4d138dc62b8a688c0e11651343e20585cd1a1b1b242694d0b842a0932684c6f71a0f0e3436f872e9a0b1b742af872a9a070adc11a4d01862e0c7417a82f3040a1ffa67fc10d097e293267ec0d7063533ee31d86b8942b1a94350849f092a285267cc16b02ee160a67bc2a70546092267ac1f1049533ce35985e4998f2d046634cf18fc616643af4c71903e224c509463d86460932136c59718e219f415f826d0c7933be15e838f07911ec63bb80790eba1ec41678cbe99db02d435c48078cba11544034ceb812a04aa674c2c319cf066c1e74ce5832e03b40944ce3809210ba670c67d0e59337e1ee8bbd16192a0e1d48a8299bb01242184cdb8cb21c5266cc35105de325418a820503fa1ffc06b888a99af11fc241858099ab04741254cd385ea22d2668cad5105d333e23f84850d3d07862cc81e0999b168431385ca99971eac1674cc9864e30bc1944cc78f2e07c2662c19b0ecd330e2d285ce998300f40f4824e997f093c0e4824c997b0a9c1264cbb83ba093a65cc2ef06a20ea41a34b018d421a941538b01094132de33c864a996b260c009801110e532ce1fd85ce996319bc657c97f0026004400a4c8d991a238a656c2bb07c532ae1628ca9833e0f3a653c6d911d1329616288ce99470e541c9877683c307842db4ca185de0d4418a4c9f82ea0492648c0431921327612480190499326e06b881c993301241254c97805600a40944c9585de0d4418b455d8aba160a649c31b063a0bbc1b54c91833604aa647c47f090a1a8a346c8110d19323633589a099170fdc1fc86ce991300243de4c8788fe120c2c34c85857e012424c824d054e1a8a641c03d0046093a04dc19d01352aa655480fc990305b40b7872e834f2e740d34c7f890a120c3954bd587de2f5204dc043058e127c04d4c7b917631ea63ec6570fc531ee0098011100531e63ee841898ef19fc36d872a98eb193c2cb85b698e71a8c2bf873098e319f432786a0971f10245c74b9397261002637c3e707c20e9c5864c6d81ce0d3a49fc927127d31ae2fd897a98d300ac014812698c3318427c4c67871e0e443b34c658b2a18142db4c4591ea3112631c90f0026004445a4c61821e15ec2794c5f840a0c5262ec5f10bee0adc34a4c5b87f616e2156c2ad0d25316624d84911899315e1fd8c55882210aa53cc6dd14f12f6636d8bd898a71d9c3ec841698a31b8c10a8605189f16542f24c4d8ab6158c5094c4b808606740954c498092188c1274b23964613f2623c043058e093a622c013002220e249fc013127d310e03c88110d11310617a80d7062d30fe24a8a12987b004400987fe98771b242794c39858a0f3261bc04915b530d60098011102d30ce024850f15b530be1088c2e9863155c3a04c2f841a2c6a616c4810efe1062615c07d05bd30a6373868f0be1309e4ca861b117d) (ReplayFast.packedGroup 6 0x3b4e38a86ad0dee16dc4d24ed1916222bc1c08c229d9f0e045504ecd926a37ec4814ecb9182231c4628e1b11852dce49788eb16e624b2760c933135a0b147604ec983f63ad414c4ec39d863b1476388c7058a26b2763c3810e393b1647f82c511593b0e7608ebb11f623a44568acd11f93b06463891b13462b344d447e583f619b43f24ebf917e0b144cc4eb99d720f324f0c277001a29f44f08ebd8a9e004a75ac6651d693aee1c083c89d73067c1e48a6710d50a3e13b800d14fa0bf4033806300260e844e585ab13c21c340c38a95077a37cc15c828f0c953ade0fc89ea9d6b19b40094eb385563aca2ffc5ff1d6a267c30589a09d6b181430b89a68bff230446285ff11853ace56883bc9d630594269461d8c3a185c31189648c3b268430e89689d5f19542dd4ead88f21c82755c4850eee01e43ae8811193a0b143454b2b808e2caa754c2f1062d29f60a9870f08c229f2753c2c7057e313234cc6990d0616242c0819d18993a9637f855b0e561a642c04e9b8f760e0a669cc411d4a334c18b8e9b11992f9e1d18be69d4b0c5417988b49d470a044f04cd385e6334a750c72f05521caa1cfc39f04fe0dda74fc04912153a76361874093c31c344f04e998a9e3a6274dc0d703f222d274cc54118c53a5e13982909d2b1c3c0a98378977f190c5df4e938062282423182f3062d2d9601883e707c20aac0518b6496d712fc5b54e9183ce2502747c19f0b0503f63bd878d01f93a364d2838d12293a2e35883069d13196c38e4e8783ca077c3af4b9d973a0692742c66d0b9d3a0e0fc88729d032a644ef4b4985fa16a40f98b489cff0b943718215065539f668f8df49cf72a4420585231a1939e630986a29cef0d8c028813c8ef32f543bc4b01805a2c0273ac0431b7139c60228e709837002c60d4d2387da348a60ec00d18392abe3788aae97eb002c5fa4d198b563462739c035006e17d233bc489091a17d2339c67308b619da3bcc4830ef135a62af8d6897c331fc5f04d8d859236325e8cccf17a11eae1e087aa9603323c5804a15991e28526eccc871bb136c60148db09ce3143c5954e4187d6390262cc48318b138fe36e8e3e9aeb120c6ba4d89890a362261fc47f187d26e637289b89b6f00b46db4d578dca355a075c02b01d52e8e2418ba2990b188c6424c1b86b6306a60fc7cb183d31362418c4c9abb1b846ae4d238906348a0c2c35703092dce3058b729bc70fac6f14d1b87de346a638c89918e131863788c60983b0d6c60e4c1385fa304a0c0ce2103012abe28e8aae9bff18a46ff4a11801a28426c1c2bf1b052c262ff8b08979f19945e74bf58e1e2fd2703c6eb1c0d346617e8d1899fb0bd467e4b8f8b422e3a616c02f18592bde3788af69c8f1bc47234c9b81ba326a658c667196130863838c209853169c6144c3d91b230f207fc0d501fd37d63868df49cdf11dc0344921806e2482210c0370841107e01b841e979f07ec5e742b18d761af415882b90c9539b60eb82369b63010c01e8db09cd7064c0a04e6984f60df2733c0170f01029605280589ccb102c2694e638cce1c82730c4990c1210aa72fc3ff03d616e272ec9870026004440744ed89e213b421e4e1f873e0df40e8828297eb056417f800f08ca2fd470f837c9cb718242098d5d9aba139a72cc6bd0b95395e11686ef1a793956335829a9ca70e7417b83469ca31bc45934d238abe156c6914e4f8c5a1722726c0d9107134f63148d3c883b00dc20e4e4b85ee08a41d783469c932c9c1a44df98c1219fc6fc4c4f8c06313a508c00f1421391e25f810d09f9391624d81a10b112c3e3018595161d390e24d84329c830ff41ff89ce9c7f157c53c86af09c538f61a5818b068d38ee442886b070221ba71cc6f70e5538de38583b30e7d38d617d81129c6707d41fb4e3182a2293a717c4d308e6103a710c033006a0d2a528cb2714a1381e11483b9068d284617c8a1095cf0be45734cf399e6139a593c0bf1c0d061617b839d06920d1c11482251c420b5c16e808b1512061459382829c5b19fc6824e2b8db60e3c343872c9c531bdc5ec4a2d85e628b2713c655154138965a687469c47205406b88a09c43372c1ee4e1f85620a0a70ec39d07bd386e32a8e169c33158c3974e178b2a17fc2db4e158d361c52709c6551755384636d8bf09c1f0bd444a4e0d891a122c39e4e0b8b2a17fc2f14e09833e37da703c185022510de2f984370bf53816065803f025515b62b687090e81380e17c82310695380617c83f484cf098c051826697870aac5e14af785f62bda6ffc5a103ee0fd42fb4dfd85e20de261ac89b186937ee1c08a39858a0f221a2ca39068937e620986dd0abe1784356872a957305f455c45f98dda18ac20d85f89bef0124287812a9beb1c143878cb49be70ac415a81da94470bd41af8a2281cb00440724db59b6a0caa6f8c1e705d203241854def8df2194c38b4cf1893216022cbc59719e137b633f85e2869b0d8c16e82d5074a022c082834c9bd7040450f4de982121bc428c8a0a9bcf195438e4de18dce37826f2c55b0b012ace3778ab29bc72d043e684009bc31a441d5873e94a70d6c5294ddf86b604140a24ddd828e05fc0a14ddb8b7216dc23784009bb30a842c48583013205e43b34dd78f421d9a6eac56f0dd213ca6e9c2a3053e178a6e8c6b513b9373e18386b50b71))) (q (q (ReplayFast.packedGroup 6 0x122422f84570c9a19c4350867f12f63b8c62e820b0c4e3b841264f1185e23c9c0a88f1113d53cde15d829111b13cd64a288d89e67022422f81d11daa0a0a798c849010e02044a24f2f91b23b541494e1f85e21174043845f06be288c4ec89f502b63b5470f83789e5b0bc47954287850e0dda795c35f16093ca60448ccd0c4e07ec11a867697e308545f84f2788be117422b8c349ca30d1c72883449e0b0d640da83dc9baf054461a42219bae08824c1c98308ba117c22b8f049e4b12dc07084d29e471abc63b4f2183fa3c7e25d83f68b330bc458141cd8b32073278ec4890112123436582fd046a17ea78dc1d704693c665798b1112e13c5e07384e89e2b152461a4be5891612345f24f1382020d2a788ced511b13c3e1778ef09e1b25141be4f0b8d5a178a784c7050e413c1e0fd87fa9e0b154461a4f03928a0a4a779c2ef1de53c0602687710ecd3aee244848b0a2a3aea77fce4712e13bf60ee8b289df708145944ef98912122c246851b09ea039c192820b042a25ec3768c3b987617ea77bcb53130d3bd676187189d570aec7554ef381c23bc61aa83169ddf06843b5428985120df2776c21506493bae14281f91d920dd2774c2f106aa2762773c35d141228b43fd4ee583fe2cd2635c6bb0d861224246820b042a31aa771c489091a1b0c35d85fa9dc301244af4edf8132162226fc4df0bc93b7672f87809db714644fc4af38912122c24689df064e0ca44bd820b01ce2bca76cc1970b053b5e0718c949dab07e43fd4ed386b21bc4768c10914d53b366bd85b6980719345d5459189fe142c601887903821642765c1e704953b260a887fa9d87122c24686f714aa261a75ec381124e0d5c70e4ebb8de227e2759c2f10112021c1be83750e160ef4733c3531501385e057832a97cb0e1c5f24d918e460ef265bca55121d31ce178831b01b61fea5d2c48b091a2e925e1c2ed01d20caa5a7cbab130d2c8e22e845f08ae0e0447a89eb18692c0617889ea95e71bb45914ad186ba28b2553ce3d1c96022a53ec381168d0cb606e831c864b0cb4355832493c30aec1e4412f8dde08c46b8812f068d123e36e88f688531ad4354832685572d3c397428f8eaa1c82146c75d0fda1282079c00d14fa09dc1478ec905fa071c75b8551055616a47608aa717860e1c6c881db03ba0a3414b864d091e21744c089551202268c4d6861b13c226c43698ba91b2e1ad43568dd106161cb40108683085224cc1c2839d07421ee43dd891b011a1d7c3bd80f312a510a639782c5079a364c12786a5012e3204214846b0afe2c024f0c61b12aa21745f38bf31266246c16286d913a20f344a9824f015e046c733448f801a29f413b828f1d920aac7608aa705fa3adc1468bc30b5236440ed81dd052e19345e9848f13c21c8c76949e191fe2f4c1c389af13c22fcc4988ecb1231123e0068a7d04ee0a3c76482ab1d822a9c17e8eb7051a2f0c2d48d9103b6077414b864d17a60e1c5688bab12062f9c4e588eb058a1a941e6848f03262bcc0554ad184ee0a3c14682970c9a2eac1558ec1051e2a9c00682fd04ee29f47648bc30b5236440ed81dd051a0a5c3268bd3070e071c4f08ad117e6272c0468e171bf620cc492891f120a1b6417289d112a6365c057802119921e02568cdfb126927865f38ed2851b0bf413b82ab0b5236440ed8bc31d820a3c5538eb7001a29f476482bb15a20a344f083870a9e31cc610801298e731cc7598cb71bf623ea759cebb11fd32de32a8bab1d76240a639c935125a384c49849e1801a2f0c14789e106e20bf413b82ab0b5236440ed828d15a20aec1c38ec1154e154453e8ec9134624cc4d6861b1d662fcc4d883cd0a92153c4cd8013196e31ca759c277001a2f0c4f08187055629f417e85a91b22076c1468eb318423af26c8cbc3070e0aac760828f154e154417e8eb7001a29f413b8ec90416073c118829105320aec568864d1b2224044d18d93135936467618d91125a2454765c3810db2368a6c8c61b1b213b0e47486d9064e1ac438a4c1387022412147c00d14fa019c1478c129d83089c5a44aa7801a29f413b8ec90aa20bf475b88ad118e2a9c17e8eb7115a1544463800d14fa09dc76488c1052e0a4432681dd118a184c7698be717e63b42553c2bb15a222c455383811542232438583771d570e1c1e442ab85562f0e0068a7d0a9e304a5d4c2970522193434bc1dd0b6d17fe2a4875085570a3c00689e1030e0aac5e18b4a85570bf475b828f0aa227840c3800d14fa09dc76481c70bfe1a5c0ee829105760aac568808b011a2dcc1c38ba9115a231c75d88b097530e1c5d4882b11da23ec48088eb11fa38a436a859512060f341d988e913be27044de821505da19ec196816b1d552ea60f38e1713452dce4628ba911fd1a5e17e8eb7051e15440068a7d04ee3b241c38b730c9a0a5c15d8ad10d2e26b447f8ebb12611a5e0068a7d04ee0a3c76482fd1d6e193414b8ad1070e1a5c47d89a31182385e6fd892c8d2f003453e8277051e0bf475b89e106e2193414b82ab053207541c38655118e24044d48b8312362fcc34b864b1d792dce2a88ed7070e3b2c1d98b731182231470b88c296e73b047618b7312613b0676088c69d973b2c76a8ecd13422aac4d34ecd9d9a23f46fd892e9d9b38a47664ed78bfe15445f38ed31dab26b44d18e171351) (ReplayFast.packedGroup 6 0x279c34c476195620f245f289868d332124043808108ae0a6c149894519fa01a234bc239117519d64bf8489091a17f43038b5512f517fe4bc8de712fd0dce11c88bb045a19da1b7c2e106de0dcc4bc458d80b609821b9c2ef047222ec1a9820306290dbe7618abb12fd0b8647a8ef712fe12342458a55121e0b8416082c9047224f4422847d06de308c4ea87ab003e24f4422847d0796254c5bd80af02d60dc60e4876086df12342458a550db2243a170c3bf0e22117422f848b08ae12341e483870e863c543ab423992fe021c11e862113060dbc170890f06e2249c162823911ea0d941c08dfb079e27545588193018e261c1b98be510f21b9c374897b022e08542ff813c84732364044837105c20dbc11c80871e620bc41ba837d0e160ef21b8c8d906de0dc447a8ed50b1a09dc639458d86e223d417882e1121e08e4244848b06ea0df41c386c50d7631ac18a832506be039c43c84fd01e225c21b8c2e1121e0b944c186d906de08e44248489010e020424688d906e216341c383a313be0c9c5798953130e25ec4b886f70e5e137435c8593041617ec3608f0c8b1b260c4bf82e1121e1b6411c8621047a1224245837914921b3478e830312f6261c10a867f0dee0cac39585e701ce13845f6437185c2243c172897f0db208e4310823d09120224245848d0d861b1435d86f518d61c2c1958b7b130e039c1c384fd06ea25c478d85fb12f619fc63b84e10bcd0b86170892711b22124040808706de0e7411c894506e90b861708ef513050b86040823d12fe02241df82e1058a0dc41b7898308ba117c22b8381186a1c2c46c88f51dd23b5443c8f311dc20a4a1b8c36f0472260c1b889270cea0e0446c88f505e2163233ac67511ea25fc1b88927058a08e41e483871bf919d64bf8371124e260c11c82f714c237ea2c6cf3106f90dc611c8ac486df1a5c33a82ff06de08e450d80e706e2040448782e512a60cac1c38c6b06f10dc634b845f08ba115c4c1858d0cea0bfc11c8a1b01ce25fc1c0892715d2261c5d586510cb21bdc61a836f015a24f442288790a9225d46078e751d4a1a64396872b02f23a9c1b8469788be117422b80d9186919d647a80db08ba117c22b8c3511ea0bd44c1897f0c4219d44bc86550e2a1ab434b89ea8ceb0bd45a7458d93061634493823905fe2ba477b458d930625fc16283c9070e08e417f83790dea1c6222ac6590e390dc64bf8621127a211423e87e314263a1c152824886df122424586d9121e1b5c77f423984723c9a181c48b091a1c2c1d1874684730dc44bf898306de23d422a890f05ca08e41c38dfb15e6249c4b889470a9225d211cc36f11ea1154487898312fe05441818711047a122c2468239124e1f1c1b282c507020f3c4c389d5032619d43a180c7028216343ab423991b2054411c870b17821fea2ffc039049908e64c38303036a260c3888239057617fc1f1423993061bdc38a836f11ea115448782e506e2260c4bf81510c4208f449e8849108a122423e8089010e0204245864d0caa25e478389450ff6071c17e8bc10b4a076c36286bb18d608e41958c9d049a0c9c66680e712be13f40238971194603d43ae445586de23d40a8848b091a29544c387c7073a11523e3c98312fe08f44248089010e020449382e11d9e193432a897911b23c1c7814455891a122c52a898705ee260c761831f06e225fc0a883030e22188411e893d108a11f40448081077e06d41ac83e107ba1d4415d82df0afa3054084897118ba25ec33f8bd918ee2f8435181790aca196432884550eb61f1c3f5839700e20a946b384a098bb1bbc1a382310ff519d64c183030e22122c2468a550e16243c61286e91c1a1d1c1c383a31df21d5a1b8c48b091a1b4c36c8cb7130d0dbe18180dd047a0224040836f06e206d41af83dd063a3bac16f437192fe249c1628c5c86df260c18180dd08be115c17881510e220dc41b7831b1c3e3b5433a823d011202041708f2e98bb0c0c06e82f102a225fc310831b1dd20774799890f049231ac1bb4b4f95f623623b1c7630f0e033a181c98310f23c4447a8303169e0dce385837286073c4447a898310f2351c1818c5d06e6261a6a3c97f11b219544bc845d08be115c6eb8f0698bb260c37b872312fe236478888f5060631744bd8d4717b20e1c5e04d4788ba117c22b8ec9186931764c1897f11b219544bc864d10f218844c386d3047a24f423e8c5d0dde2f743768f29121e0fec4b889fb12be03c40248127025210cc06580c9012e0b9478c83951b6e0caa62ec98312fe19544bc85a10ba6194432c8621130e1bdc369893d108a122422f848d0bf63174105862712be144c024824d058e0afc34d869d0e5a1cac2188179174630b21b9c48b091a295448786d905ca3c641c387470dd21b9c4b88d4712f50c0e46c887912fe188422b870b130e1b4c1b983710dea1b1c3618f1111ea08f4422845d08be0c0c15d82c51e6e0a4c493864d186a05440af87fb07ba076c1b4831f04622f8433f897a8607260c4bf86210e160dcc36386c301023b8414c83030caa25e42e78e6f02a21fec0ed820b049a0124205895e8607260c4bf862108ae1c2c4c386d30dea24f423e845d08be1c5c350867f0d0630d44bd81511dc61fec10581c7046209241268c9d121e0c0c0218b1b06553b864c1897f0c42261c35d86c30e22)) (q (ReplayFast.packedGroup 6 0x1b4c0cf871b0db21b5c36885a1118612dc5ae8beb18221b3c38384889833004c3fe4c13985a10ba608c91b05f22e9617d887296bb0e0447a8a7b18191c6e36c86d70daa102c38d89a9121e263425b851709a6031c5a3471b8b5e1b4431385a115222d7438d83cf058a19da5aec5a10c4e2a4455b838114c623d40fd866d0cca29ec5ae471b8d4e189c2d0871b15210cee5f2833b174a303e2a88890981b0bdc3674ba5974a2fb62a888a4974b067c5c2c5511212225a52bc6250c4225a2461c19f12c2263c1628c49079e0c14704433b86e6046418086d1067622c445f86d50dae295c288819f118622f425b851709f213cc0738573170a23045d2861311890cee36a833b17b71544451433b8db20dcc5bb8517096e046418086d1083629344fc80e70ae62e145e9833b17b62f962a8889e86771c0436889050a9a24fc34785a70bf60cec3674bdb8a22067c5d2c4b70d520494063855109a622844ab8c5a970b106c28b84b70816189c269854d0aa230a40724b778dae2db62a8889c86e70464180836d0da6232436983730a8e26c43fd8bea86e71b4c49a898512b2218408c86ab133a30240cf837316da25b402481291c0a22a42a887fb079e0c1c67483cb057a077c0ba8d9a96db1b4c36b851713250dce3698935133a067c08c8c090dae264c57a86d106e625b4024812901ce063c2088c33135d0dce36986d713262bb420d8af50da212dc1b94b65806600dc27c47df8fbe290a5aec2f707661faa5aac54b11512d3e0ba8128967307745534b3384162c8e1c38344846b073c11a4b0d8a9a24fa579c1e712ae15444d14ab9970a22aa559cc311add2ac636484c50b9d2a9e32685ca953726b454ac2c5079d016e02d8aa69513016c5b24a2f80b628ba540c05b1d6903ce02d80f294df016c55c434d80b60d32072c05b01c9061602d8184831f016c0c74a6980b6372a530c05b156527de02d8cde939b016c637401180b600424e5c05b1819261e02d8c109307016c60d497f80b62c324bdc05b183925e602d8a888027016c009497580b630621d2c05b0749029e02d80a692e3016c5ae495f80b6272a4a3c05b14dd251602d8b769283016c534418180b6060249ec05b1671249e02d8a948743016c1d0408b80b6022a487c9a9070224ba47acc131235236638582fd167522ee0f386550b6d226e54d84f690f312dc758484994c6233a422c8a7070222423fdcb3313611fae02d8b810022119c64547c780b6304464547bf8aa2117c13d888a8f63078c4a047619cea04a40cb87b08d331aac5b646178c2e16da02cc0a100b11a5e232853f091119de64689ac8ceb246c2ffc551111d123635383811575122e4c5866b11b51226453847d8a9e150465a445f8aa214fc2a68c3488bb1aa46ed445785ee0d2a1b9c9f90a5e31821b7c4131cc10c0e1648ce685c3024c3514287834208e616483ce82c730fc2c041118f7e0e1202dc05b1305021e0da8c1681030d5c729405b80b6261c0888163124e0c0c3608be70e160e8c6958849010e020479a41ed8192032c3b4411182221c4422e84570aa9044602d898702c6249c3a6805b130e058c5d2892680b71c8c388805b03da1d42044c2f118bd016e37b897f02c6249c34b8239127a211423e828712e20b844bc85ff11ea016c1b1835710f2243c04484ff0a2a145c4ba895f0932187c1b9897b0cfe2a3c63b8bd90d46196432885630ab60e4c4e387e3008a06743e884331c0a1012044c90f05ca12dc3698489091613d427980e7140a0ca41c38a4880b70a1c4b882e112f21bdc4bf8163124e1a5c33a805b0dda25ec5ec8387091a0f7a02dc5ff11ea243c17284b70da6058c493869709120224043808108be122c4fc84fd0a32145c0738a050222003c02d832906560dbc1c3820b06ea098416b82828ceb0a1c4b882e112f21bdc4bf8163124e122424586f11d7619d44fc89750a2e257c24c837312f619fc5ec86a3070e0aec1ef45ff82c6249c34b859186ba27da170c163124e1a5c1708ee711e90b864bf86f702c6249c34b82e1121e2aec75e848d85ae2362170c97f0c2619541438971096e1b4c37b8163124e1a5c11c884508fa236444d82d7139a0b844bd867f0b2a2f6434f86a1137a0e545ed42e185ca0c7c244808709161bb427e80e7140a04444a9832b01820e1c1058ee306f10a1e36986f712fe058c493869705c20a1c4bd837312f23b9c55d88f511b2226c16b89cd1d7a21e448780f112a60e1c1f189c50326280c4ba43738da6058c4938697091212342d086290be20dcc33b86c10d76243c10582270ff62bf447a8b7b11360e1c695436f8d2e080446c42e189aa058c2c88926850f25fc33f86f71a0a25d40f6c54911350026004879d03d9058e0b182870bfd058e143845f08ae1c4433883bf070223d446c889b0d2e07fc1788849010e020467e831b128a3acc0b18298850f1a5c3b086c1050e0e0447a820316450a1e46c87c70d2e0b841b0887906de243c1018761050e1a6432687ea850f1aec36082bb04be0f2472c8387050d1fae35d871715421ac44c386e912e22c441c38bc118e51f1e34b8a8105c11d8634b8761121e0dbc1c088f51cce23623b0c3bf0d2e212404380810ec20e0447a88d91136080c1788afb1502035c4a287fb1d6616940b181db04aa0a423b0c69705c2080c3b082bb11b2) (ReplayFast.packedGroup 6 0x221c38288ef12da12644ff86a491df1b4c36b899310c62bd44778cff07ed1d4e3aa85470ea536562698bb908192e6e3838b9a9a8f13c43a34cfd8e1215cc3a34ce78e1634aa66fc0d507e932160de81ad011531ce029814694b3080452c4c6d80222072635c141028e041c028808a98c30e2416083c898bf00440098814984f09ec6104c1d8a821032604c3810d560c1a5d9ce2112e2250252fc22514bd2df65fd840c96ab0e1c33c85570e85299e0298a669673014c0454a678366051a2fcc2c51a99152e533886e8677239c0d9892681031b4419d85f90a961b5436c80810e9a2ce44c689170ade0ea41ab87410e861b1c3838bb296731b64368833b0a9602042fc874d02322d542b78b39119a223c1d182d713892d563a686d116aa2df2040c54b06761b4457a808115d92ece703869296ab08b41d4835716720d141a385711c692ce611683a906ae2ecc3a0492197d6246a3efc5fb124217ca2a5c7df0a962fac62f85f894ff1a3c2d385fa8fbf151c2fc454b8fbe152c36c88f48a971f7c2fc86d90a96223a3efc5f90fbe152442247df8bf20cec36981190e222d54385874918e629fa38dc74b0e021f7a2fcc71b0daa0cec2fc86d9122e1b44451818586ae061401a8e52934f198c2e7498d8daa1b5c4c6471b8db217e44d3833b0e361ce639c888e92731a9c355830716721c5a39cc8cd0e160e8c7608d2b11691c6e19d86d1010308b404045f9934e0cec36886d50dae1b6449c8739125e24a448284b70bf2248c38d892d1256186436c89050e221b4449887570caa126434f86791c6d2e163838bfa8e7331bc49c45f9845a12dc28b8cff083618ac2fc8b6509e617dc39c86cb0b52322a49cc9391677303c4994a7f8dae1b5453f4af98a9a1aa253dcc09134218644b449398da629ec49c899a94f7269c57c8b3b033e144436c86750da629ec559cbed135929ee3688b850eae25ac53d83b31565306e2a888a098230ecc17b834e9813187c309896496e708b422e8d3c96770cec59d841b0c5630a45aec45f09112cee36a8bdb13512be636b86d5134e0cec08c8a7f8da22df44c68991045a1c041d982f714fe0de2579c229011529fe593834e934f0cec3688af515da08b404089a70da631bc49a49a78da626c4369899d0232302449a819f0dae264c5768af518c225b457c89ae933f12fc36749678e1e103222ec2fb1c010cee369845d0676222446486d9115e0ea44558baf17f2153c63d456d8da2304222ec99f0e160cec22e899f12ce15142b649678e9a259a4cfc45d0da615244544967874629fa2b6c74d0dae1b543688b7d131a0ea4521856d0d1e22ee008801310411d863828a2111cd1aa6008801311a518761f985cc88bb351c385896715e611744ca8c271176266222ec96715e61b5422e899f0c3622ec4d3445d95e6259c6a386d916762d7422e89190a220cec1df83010da20ea430e89a116e621644be895112d21a6402480cb0192093c125820b053e31b43b0445d896e144418086a90da2108c28b841b149a27e45e989a116e6039c2ab8699019639d422e85b70f9e196c3f684a3894616025aec6d7131d2cee579851112ce351c31088bb167633f44b24b3b8db2188445d89150dae262c25b851719fe205417c8b3a92cf351c4b386d90dae1b54368889d1146306c44749679a8e1b6436b86d50da2307436a896716ba269a206c40d08ce30de008801307e52d7636c86d70da216844c784b70d9e0bdc48c496795e614442d786d90dae1b5419d8b5d122e263425b8cfd12ce102c28b8eb115892d7657985110b5e351c36c81190b422d7461b8cfd121530de28886210b5e1b5c36a86d118d6032c60886a712c2012424c8c37086610643eb87cf19cd31ae6358c1112c131ae6428cdf186d2d762d086d716ba2adc3138b7d152231ac46d4af39a8e3654579833b0db2246c1d48c5b98b62392579c551114a188419d86a915e622842db864d141936566a386d90dae1b5419d86d11b2a372c48d89a9183626426e5c33b0e961b6436a854d0a7e228c61a888f0d1e290a6cac6d90dae1b5408c86d10aa2266c48d89a913220ea45ae896b135a1264244868f0e8e14445d04d4786761b4c57a88a911ce03cc1ce89cb101d33f602486250dae1b543538499190a30dc21984190fae1f3c66f80cb19cf1014237871499bf312c6fb8197185931b617b8c6c91771aa445d4ccd8aa222a2630c4b70a2e106c29f8c60996f16943674c8d881a19b42e84c6b85162fca19dcc6b067622c42a38c6f118d31ae19d8c6b191929d617b8a74991b15244484c73876629fa635cc6b18df0e045f54c6b98d60cec2a389ac98d71b6436a86ab058a18846478c6b070237ec1e7830919d20c1c0b6812303be093401682a5044131ae19d857d0da6317c49cc5511271317e2a488a686e7082c6ca433b8d4e0cec1b988b113c6231a38dc5a118190dce19d86a90e360dcc499892d03ce186c2db865512610dce38d833b0d560dcc4cd89950702277254dc6ab13ba268a1b9c37318be1a9c4f1819f1535317e36c8c5d8702298c47a83b318b72ebc244471b8db21b5c36a833b06e61b4438d8c1d932e244c60d89888e371b6436b86d506e61b4438d892f1252241460dc5a1182312dc606c70b18192d7620586270a2e106c461c441014a10ea38dc6d50e3626a44878bea8e37)))) (q (q (q (ReplayFast.packedGroup 6 0x1e0234cc55f045a1bbc53c872b070e19e41a386cb0fbd0d2e377822d0696107469e835b09fe046417b8457068e04dc1c38a7b07922b5c15d826103ba0c1c18686b10d6a0b9c1748a791096258476e898a86970d6c11686ef00ae18ac529826903ba0aec18383c905c62bc2160c4ff06b608b437785d309aa042428e8af70d320d2c49c838705c60f241e5830903260684063813d0072005416087fc931b052c1ad822d0dde2634473845716920404407498d8a4615444c6499586b608b4377810908ad1f6e35b84b106120c1c0f281df0f01052e3ed85231246146427f892b126a24a42af8cf1126102de0a580b68fb713fc4ff88f90a461f6c44f88bf0232265475f83ce932b267467789630c4a213c4b9855113361bdc7678c810c9a2e741618047012e093c21981dd03ce0fec4ca85a10b9d1f6e3778381155e266a3d1c7db0f4527fe29189fe96ef0e4469a40f99b0203e40598308965b12046294ad787da38fc4a149ff93fe2b5c446884515da22a257acb53118d2bb65a988a695af1bbc557c2f70e0a2a6e29f854d0986123c3678467002600441fc4a8d89fe225c4448893103e226428c8625113a157c72285810b0612441e38199078629e471f87311ac6109c65e49ff8aa213fc4ff89031202146447b855f14ef2b4c531cb5314670f0c2c149ff8aa20bdc37789ff13621fec2a7854109861c6472e86f51ab527fe17b86ef131a153c2a084c316a637d46ad8cb4931b13fc1c0851912d626442af8cf1135924e63778e029243298c4654917915a0e04463489b8eaa2882440c663051d1f1e0cc85828583187c24c82c113fd1d861c38d548e770bdc0808a8c8e731bbc11983af069d15ae17d84bf021a226c06245538a82153c622448f8e06356a1b9c0db19150cee040848f1205020619d898d0daa1b6448b80811102042457686d106e60d6c53a437386761b544c686d9122e0204440810915da1b4c36888a30e160ecc17b8c11176a2384079892700fe08da19dc6d90ad60cec1b988af0e72154a2c5c1510189154e36c856b0aa623d4490456b8e760cec04087c7045a162c1d48357068a04242b5458b8f8e1cec2c581090ec21a622c5c5530102152c2a980810b151f1e39d855306e602043688867118e31bc45883591da1154e2a986d90bfd1d861d9833a8d570fd46f4455386760ecc355873b02120dcc19d86990e02222445582f7175e0de40a9855318f51d2628e87608e771aac19d83b30dae0dcc45e835b0da21a64573810110411aae19d83b301020cec1b986ab10cd1cd629f854d09191aae43288691d82339c40e43738d560dcc19d86d9111e23341d180f319ce22d2355c6ab0dae0dcc19d83a906b22ec439a86d11da11cd644e88db036a25d2355c08106760dcc36c886d0ad70ea4432886917f22ebc2a7848d802631b21b9c6ab0ad60dcc355856b0db2020439a85a1091a1aaa1b9c51901020dca39ac51910d91aae36b8749125119d63838709002515ae19d86d90d561cd433a892d03ce15ac1838905108a21241d980f319ce22522b5c6750ad60cec38086d712521b6448281090da212dc5b284f70ae615341d982f714ee2f043e346758e6a0cec36c867518ba1a9c38c8a9a8ceb1c4449c87350db219d45f686d1067615ac08482c50aa2228439d8d9292731cd436b898b03ce1b5c3558b77165a26423b0caaf19fe2b5c01a823107ed088601682208ea706cc09f473b8416304239ac56b06761b6436b86d10e7624a439a89048e771d4c2d0856b06761b6436887610db21b4419d873512421b64368833b0bfe1cd625b85a1021237a427b845d0d9e1c1c39a873b1b2a35c466f4761896e1c2c1c086cf05ee19d23a9c6d70e931d245bb8beb13211d261c08b6d13210dce43f80810db221b411e830106da21bc19d86d107660bdc1a38373110517b63a48a208ad708f4180836d0ad5162e5f588848adb19942e7456b81021b6443686d710f60cec36883b305ee29d41a3810d04622072246c56d06771b5c36980810da22bd4443899302121d4c3698af50102221c43186d7132604242b5848d0a320cea246c359190a08cc519433b8da60204443856b06761b4c36b899315ea042436884b70b1613da19dc6d3126a15ac4318081110e2bd42f689a5135e12344d888a90e0a0cea2f6c6d30ad6064c4d787550da624d454a87610ff515ae2b586d30102221c36b899315ea0424368835914d515ae36989af0da61b5c4c98081110e146436989350102221c36b899315ea0424368856b0bda1d4e464835b045a2bdc1a582f9101d17b636989a5058a17b22b5c56b070e1b4c04088870dae264c57a81090da21d4c46488ef86b608b44778d3c8ea71b4c49a87530ec21fec51c48ef88ba0d2a2b5c6d30102221c36b899315ea042434c88c90a3215aa34cc35b045a0d122b5c6d3126a0b142b589a50bdb1b4c04088870dae264c57a81090d32031c09f8039166115ae57a86d30102221c36b8993021235c449a86d10ea623bc4ce8761136230240ee88e70b42042425b8de909ee15ac49c85ed08ba0d3a49ccc8d0b96199472e47618da61d82477c7530c421b4c49a82c50102221c36b899315ea042436a86ab11de1fec4d8893912da143424c8309152a031c0cc81a1027e37ec6a68039055227fe616843092731684313893891df188416286d30102) (ReplayFast.packedGroup 6 0xb0409b855105ee028444e855f0e0a222c543835501ce04043b0875286ab24f460a40a18de204240a1814101420602160c355058223ac44d80df01aa22541c88933181f21145a9439185f21c141c888ce9727157c272489b8582226c531c9330dee20cc49285d3026e04644488a6316ef24a4586c55f0a061e2a531c1090296233a44dc2c106aa060e47588b1026e174c0c189290a06157c38282f7119e226c53c838706f22ebc29a8b0c9137247c49286b10d5e1bf437f84e30826226c49681e718ca28fc185802108de2e4a0c1c109030510d62378de283071bc450584b7083e13dc269852f086a15ec0c1813e85830d541608a6301be2232531c35505822ddc073810911ee157c28184e50d5e29e46078a631201303e1aa855111192dde1aa82c1115a183c17b813716ee240460788f70abe140c6378b52981f174c3788a0b096e104420f84f70aae2d0c1c3834f041617942ca8e6511f52dde1aa82c105ee04dc3828b7711ee140c2a88e0d11952dde378856b141612dc367803709ee134c297854d07e616ac62242c18582222416083550aa22bd2565c0990b0d0b0616080c701be2b0c4228cef16ee0c241868893103e226417382e903ca1d746cf877695871c1406f82f71116035440b839184ee2f041be83b115850b0608c839101ce0424080833105822b2c4228893103e22742af85030fb61392565c2f70ea71efc56542c186aa15443a982c088fb140c5a98990858311f4160475392422ebc3a94391981e0e4471ac84515d90e4660781370c1e0e444458e0d1c3f140c44e4e0d8e0a2a1c09b889d127a2f6e5d7845e927b157c2e9838707622ed459c8583032604fa1c8c5d30de22f6c1d8893d08220e444524c0f826e0d542a882370a0638042e9814b1c1908de2e981371c1a052c11b847d975e1d4c5a9847c8ea70e04244423798ba046442f885d0ea6303a0a5c0f305ee1bc40a58e1f069e08dc0eb4e1f8de20ec43a980371279383649082c097b71c140ebc2f703ad08de11b86c50e1e02142bd84f68ea70ec41d7808b16721d4a5b0c1cf1915258e297857a872319fc37885e10bce1ab41058bd90e560e1c2ab8b61069d052e08486f1083e24f403e81a900ba04fa09bc96302960e4428c89931c0e13fc4d5852312da104c306886306b6039c0808105026e139c35985e504162f6a703c8a910c6292a701c4b1015e139a6c9cb1d0f0207242f24bdb901e239c4cbc1f304c20b4416c808a931308a4130496397b6052c4cb83911b26039c0848523131213fc4b1860d0826357433f89989b97037c44f4d939b26227a6ddc75d0f3e08726c9c8511495337e06888d297b72f6c1c8835b19bd2f6e5ed8d930abe14644944d9397b6052c49784ff1b26039c08489290a4636ec4914d9397b6052c497839106b613fc28c89290a46248c30684131667138c35786b30e5e2ccc2f24a4b86b6037c6c08a7314960ec40454bdb829613fc5ed85231b96039c0848d93121f243c47e88f11b7623da487c90f1c02139427486af0826278c4b54e0198ba26426e5cbdb0722052c27f85191352364e2af8af39322317447b49a995e6364c47e8c5d1351364e4468dcb108a22746c980c706121ac435b84e308261c644b54af386b6037c6c08a7314960e1c1d8808b1686217a525c35b1b02292c5794bdb82962f6c07381090a4613fc2a88ddb0abe22726edc89d16f213a25edc52317b615442af8dd78a3222725edc14b17b60e442a8851909fe372c2668d929b9736544c14d9386b6364c1c38a37102d364e1ad8d93027a36560c985829b270d6c539803100a2022c1d88a370ffa20842098e3e9b0301440d9813c9aab392c0454af397622bcc1a24d358d5a1c942f14cdf85de2c1265ec3551e1e034c46984ab11b90e46779839098db0bdc1bb834714f70abc736439194f60e4449a892b12661bdc419892509fe046428c89290abe1e2e75085830b02320404b81a2872329ec1c888f913360e045a9899c872329ec0a584ff063e0464636882b11e6240c47e88ad1202183c28c88f70abe2b4c1c8852311e2104c2718b2b09d212c43c58c6698df28cc5a14c6d94f631b44648af5922e2bd2636ca7b09fe052c18f81190a3231b44308959130a1fec4d589930c1e1f6c291896d0826138c2738b2b0ac203e43c6877b057a084c1e482a90bcd31b628c84ff18da212c2af8b4898db29ec28c84ff0296148c636890f9352243c5a94c6d8232303c62ec38116a5314e6e3824e981f30244c8896b0abe104c71f84e314661f6a604c3ed07de250c2af84e294f729ec6074beb8352059a53dca7b17c92a360478b9c94f72a3466641d783ae29ea546c5511112154428c814b0a46227444684ff0abe2d2408c88a31126225c2098a8d0fb6138a5dace3f16f3228c5b1c413112d2d26015802f09d12ce60188b3895e30b146b44aaf801605445bc808a83af0d3c0eb837694f70d3c1bb82af046d27fe0fe8894932b034c44a414b9de6052a160cb5311c9052e27f814b06b60b0449a892b0a322636494855f045a1bbc1a542c18582227c160814b01be08b439d88dd1692234a160c14b05820d6c11686ef1116115c5a48101102d0b060a582c112060d6c11686ef09fe265447b855f06971a643578b6308ad0b060a5898d0582037c116873b11ce2d2440742c196ee0b041a547df815e)) (q (ReplayFast.packedGroup 6 0x54406281670d8a0a222c5cd0715321cc437e8cd1090a310a262c6b90e4e178a1a0c1511a561b1406241818bbe1cc207cc60f071a03e209bc1fd100504be4ff831a81f308544ef8eed138210a42f282ed153200ac242868707da158c07d87890f1a34543bd82c3193902a625f858a814302a445480a9126a04dc07c83411206218c09780a10dde060408088e71d82203a050c0df0682240c1ad8863135602844c98c05098a25b402b8a67124e051c6ee808b032608a41e782bb04c2239c0f9880e898b256443081190c1a104c70380e709ce1adc35984b106120c1c2f2814b803e07243c040f99de602a448180a9119203e445480a910c204bc0a58423098a269430d81e71ba20c1c18685b90b6e0b9c17480210869131606f86271cf61544326871d1361052e054812f12b2218408c896d0c4a052c4d281e71ba20c1c1868e5f08870b9c174878082971bbc2d0812f0aa226c454b871d0e320c1c32686f503ba0bdc2e784c50d9d04be66687fa81f302a446481371356052c602899301f200e4221896d025e22a2221c0a9133a183c209842f0862124445480a9133a2d1443089850c1e256408c855113621fec3ed8b47152e139c05780211b260c1a07cc0a9115203e4097c0a910c226ac4738959026e04642a887fb025e26940f38a3f03530c1c18682e705d235da097c0df10c6102c26984bb025d052e454810911ce037c0a540f9815226744d5860f12da107c2868de91326104c59588a901520c7c4ce8861130a218c4ac81370232037c2a887fb0fb6138c273856101ce03e409f878d035206cc3bd829d011504be07983f6815304dc09780a906830bbc1ad866f0682110a337c0570062038418c81f504063c7c717444381c2050c18c803303ea38cc1f984d28697178c3568c768683034c0808142815302a447c83410687266c62e892a868302a43aa88dd1e1219bc333853f0d51060e79184e4815304bc1ad81370152060c4c6893311d6303c49786f7025e04dc05089290abe29da050c6f10141060e054812f06b604dc0c186ef14c61aac1a586ef06b6037c0c080e7020a0d044db8a671aa90d0634c8af2830702a4097813703060d0470f889d0abe0d0c02b89a901ce243a1a1c89d0abe2234422835b0886039c27286b70612031c6ca8146868304bc09b8a1f0d7e037c2698541068200c402b8e2f081a292c080834307e607dc68c434181be0d6c0a18147068205845244a1f825e0d6c09b8a630302041450f80511aa9287e0c0810501be0d6c0a381b31aa9060606f835b028236040c086cd1a2e134a0c1c12f06b604dc37881090306291420f8057143e0fd24c6c6ab1252140c4c64a7798ee24c2054c55114ee02a234cc55f09ca1abc34c4a53845a1bbc3148dff14a529de09b812f0d560d2e44e85030abe04dc097835b0dde1aac116834a8d5708b4377835b0212060c57b8a76846f104457240a186b602840688a9281531aac2a8812f026e02a4451855f0a060d6c30082370826225c59980e709ca1abc63b88a49667015c221c35b1b2a0512054c551088602a2557c05715591aae2a880a90de2108409781370d56015c4508aad881618b422046ab8de226dc451835b0886157c44b8b790c1a08da221c6f11139063e0188142815304bc0548aad0886228c1ad889d05ee063c4524443825e0d6c084844300ae1aaa556c12f0886015c1ad8a63026e037c5338ddd1aa9110e097835b026e107c0c18551155902a6097835b14c604dc2a88aaf16661084450805706b618b452f8443088228f468b8101028a02a40c04b3380ae0d6c561c1090d5729140848a1f0d552abe097835b026e107c0c18aad913a0d6c17b855f136e376c0738349070e2ed2549c35b0212060c53bca4507e9298e019803508ad249e08080d102851d863068413046d154e6fc87fc846f3c5c599418f8cfe382c6928aac830704240c7412f825e32f4097892b11f2060c62e899a830704bc428889f05ee1c1454988dd150e03cc4938cdf046d04be09781830aa622423a9c17509c915ae29f857a8aa724bc4198925026e04642a889330dee2ddc06f873b0dde042450584b709ee155c39783871ae20fd2097c55301c2154c09780df114e3174446412f8aa6060c06f88a30dde035406f82f7102e04bc2d483b1140e12e40ad856a8aa73c3c0c18553111a38d4451888b0dde0bdc3b084b9097615ac0ad83b117b515ae38287bf06f9154e2b585510ea62404569838711962ebc2a947538e761d4a2b5c1830ad6228c446889d1c6a1bbc17b8a33896e1d86247845e8ad7060c09b876111fa23dc377856b0aa224045a98921127b03cc41c47618aa2380409b86f10ad61d4e3a98b530ec1226e6e885b88ec31174472475392420e0422ec0f310e50d560a78bea8307060c4958dcb05ee0d5477888f886ab0bdc428889f11ba03cc62e899b0e0a249c5438a93046f06cc55788d2830708dc0c180df11210b064228b4681431bc4084818f08ba02820c1c2c105ee0c5c11b8a63030608de11b80df01c21d4c561823785820bdc1aa8237062e2bd211bc2f7062e08dc3a9ce35111908de09b82f7014208dc2818af2846f04dc17b80a115e6157c11b8a77120108de09b82f701422bcc2af8b491812046411b80e709ca1abc3ed8a3314f10e462a8888886ab0b0417b813701420d542818b6c86ab) (ReplayFast.packedGroup 6 0x222445580f301ae200a4ccc2f50ffd0a0e324828292b33454664493d885a10cc3068418926b0d4c754492b83ea20723f7cefb10d1128e3b58c4d0fde128a48ec2a50bc523e63b987ee91eb371c0944861841600e413248138cce09ec14947fb8b46172a09dc75d0ede013a07cc6ff0ab61cba050c0f90142240c0708ea91152239c079880f09760544527813909a611cc2a08a331cb9028607c89350142247409d89b10ff626744c2895910c22d1c69b8c230e321bd44738343070e22a40798d2b101d0d0e00f8953015e0d0a22ec40b08ba2ada2c5c40b164a117679084d286e3011c6db434387920f2c5bd8095053e0dc209dcccd01f303e409d858b027611741a1458b91f20d840708a6311b911f633f8d6a88bb04ec5f2428f85ea034c18c414b8b46269a09dc0f90276052c1b0892a8277052c475813b12661bdc419892502322c3449489330dee281c44840698cce09ec56e829305b201a209dc13b029703e4489828f0142052c4cc88f50232117423e881288bb0e042c585031321052e147893d01420a3c47a845d02320b941848b5313fe21740a5445d8702211422e8848933326dc474458b8702162c4c848bf85e22c12147c55111160a3c22f4813871a0b9456a830915ae052e6d48d27184602bc0a5458b8abe0e341728ad515ae36a445f8813137638fc39881a1078e177c1538d690b150ad615a8376865b07fc19649738c022c1a497c1c9043d244e1b08a25145a244c40b47c78ac61f1a495ca2d144a2252489c2f106c2276245fc48509061cc2427c2d11d2d03e605080f9122624ac4e188f9125e266c45f89990dee0e34427897302320b143108b430e5a0f340b78683173a2a7465d8d1094c7296c50488d2938703e449588bf0142244c4978b97133524be07c8be48bff140430884131b890aae2af850119e109fe1558952825f16ac2ff40f981f204bc448413b8a7e153449f828f119d04be05080f91066249409d81190aa224cc37b8b771266037c4588835120a298c475854f0a8224fc097838701520bc4386831b06ee09ec13f89c2825f12dc06f8b430aae02a45798af7025e24bc53b8e2e94c724cc37b8a0792661c6442480a901e622524ffc9550dee2f524d4c7050d9a12e425d87bf124f0ddc5ed837c910316a42ffc2fd140d03e60508a67135217fc4ff8927136e0e3408c80f914c6264456586f71101298e1c6855f0a06341c35886f715ae0c9c56a898114c52b2e46d8d1103f220842a78541117628ce3868b88936f24044db88f6924f246c48888e901c2223c569838705e20c6c46681f9139622d22ffc5ff0721204e281855f071a341c35886af0dfa1bfc19389bb09c61cc42c382a70bbe125e61f86890fc2204c24b876a910329e444e45ff814217fc1c689a914ce046407c89270512220407082f1063607742a8889d11422264449855f0a0629e430d873115e21ab437e86ff15f12206382888108bd249e1c6882b11da23cc47b855f0a06249a4d4ca67135222b444480a905e2200c75b88aa935328cc533813b01422bd408c80f9071a12dc49e80e109a611cc4d48555114614bc53b888b1df638ba4d4cacb023203e425b80e1071a02a41788e2f16ca293420d89a896cb206475b88e0927b22344808b53124202a449e4af59062223c4668e9901e602a42314a6781422bd45b289ff023223d41c680f9172e255442e89811322157c2818a6696cb0e4457a85ff071a154440f8899112622742818af1114917fe05085fe81f30e3435580f895eb02841808a3315ea23d45cb88a711ca1176054845c9467154444480a10276154444784b709aa046407c88a30dda28cc5b2845f05fa0bfc231434b8cfe0d2a5edc18702b52ed617f84c0972f0e344d547df841a1f7a5c4c2ff02a239a40084b79987e1a8a5b6c2150c1e179c4f484111abd2bde10a860f1dda10a457b4b51842a2fba599cd1d064d29960fc8a6495f316dc2dc8cf708de1f82579c6c115e52bde07384f508221792579c2e30d9a2d441944ae5993a0132565c0dd01520bc477d831b152707f43ff4a7788362e5c4d4c0e70dda0c94194820b0d622a6439685570cf230ea054c0d1015104ee09d89a9113d292e29f8af8851f1c0c333828e935304ec4d48890943f085458749a98a46146409d80a109fe223c444881f1132224c44e8897071a157c689892795e226ec54c8a1f064d1e2e0cc8eee851300ac01683248277028406f8289122622fc495838d0aa2266c4d588dd11f226a409d813901be344407982f1124d0a2628c84ff02320a2449288331252157c2a889330dee1e2a144c5190142154414489ff915e22f446389b78abe3422144c519136e27fc144855f071a13fc56b86ab169226ec5698a991302292c193428981be146446d82f1160604ec09c82f1165203cc144882093ff037c28c891112362b4c1788387160604e41a088cd01e622d24dbc9b713fe157c53b8d09120129de4ff851909fe0e341728ad50abe341c37b8ad70d562604533cda914c726ec525caf1143f08442c581a10b0527fe1c68519132226ac47b49b791d223d648d88f516a526ae1c08da29353310418b82f311a502a617f81030151263606e8ea8924f0a24469490f8bee17c4464c1cf1a051f6e04b8b9c8d5708543078e811dda10a45c446a985e2281a34cc66b1e1119be04a8aca8513))) (q (q (ReplayFast.packedGroup 6 0x36c25aac0f108ee35745aa84e89dbb02ec1bc49678e1a259a76ac7b707053b4616382bf1425269e37c89a69d9f1c2c1bb82b30e7d3b2638686ce999b3334079886897df157c27446a9896e1aa22a5c54b10d621a45f788648a9721942a5855116a622122a5c3bf0a953b0e7288a488a9715442a54e0d8dd638323edc6a10d4a1a043ed4ebf96022192684c67b1a112a16177835315092fbe5f78cc510393af6336866500213aee34d8acc9d173a2c38b4eb78e1a249a75ac2a517153ace27284e301ee2cb2758c67f0c1608544f44e998e561cc41508d629d07036c59447f7844a265a2b4c19f0a22160c0bc8c87192e1dec3e287f70ece1e143b887d90eee16242b486d71d320e041cd80f1024a04a474180171a2a033c19584b1137e109c20b8215009d3a663bd87c50e3a1c6423686f914260e6c0788e829d2f1b9c74b418f8066063a74bc6330bed39ee46f8a3f11c12d860fe83f687770bbc375854f077612dc2a0870b1cf637121ddc2ef13d6038c3758ed70e163a6404183bb1d2e06240c68a1b16c20d3a74cced70dd615042a4857907663a5e2a48e969cf739ec3674e978e8215443ab4e81956e07f41fa417f82fe044a73dc64917e5356e3838d5a9c77073c0e9834690f3146443c4e1f82ee254a0dfc1bf190a0282618c6d7082618342f24a8b85de0d441a3487d83ce093a141c16d169d07d60fa83bf1cf61d5a0fac8e5119a39ec08c81f5050621f449042838506209c46888d711ba38ec4ed487d9116038c5808a8b02a2339c70f8a4e8507046443e882711ae236c46e80f1033e3a020face7b0dd207d4490828318622372141c51111b907d625b86e90e160bc444586cf160207d4545815119ce0df41da82829863235c468882713b632a41c387ab0cde1c2c6184e8387da0fbc2734e8182520f3c1e5809107120e2c4e44e7b8a92222a658cf090a7e32c273bca0914ed307660e84d28ff719943fd461d84020fe430e4e6d8d8e1d1a5e3c2fb178d39a620685ce9cc3155c2744b15962a35ba72dc541195d25361f683eb126e39844a64e3f9b4a1f8a3acc1c90eb138ee65482870f5537360f58dcc9c6f2bd44074e339502173a004c2ed0011388e0ff8e33001600343ff4e219962238a70fc3b70229185e356861688ef1b9423b4e0d87660d1a18aca770629097e12f836a9c170ddc5df8d289c0f127c2c44e018d46161c6edc67914692ee639f8bb91b973ab4390863f1b890ace32382b30d2537162338011188136f6681831c993f05b464f4acf92de2b3a50bc537142d36b60e88b4c9abf3aa46af831a9b531bec35c4acf9286212c509426f8caa2b3a0e6c26f0399368e53b899a98ff31fc37b89809b2b165c2dc42238446076a2d8c6b90b621c526c9c1f5063534d63868d349aef1c3473440d781ae0d024e1c0f311991fbe1df8e3b0fde270c43248fd91fa106c47b4d71800a087a6b5c00b1039226e0f3889a9ad30c9c194821b04322c6a282c5051405357e0ff836a9aaf157c6ab4d55919a03cc57a88b49187102c4614d358c860df2692c529081934763868bfa9a271c3c3674d098b361782304c6090c1622da23bc0f108ed341e25d8e2e9a073a0c4724cfd941221ca23bcdad162111d625784e4881f0ffc217429588ee103c23a829499bf102c3168a1d148d0dc60208370999b036440e4cc58a9e150457a4cbd80ae38ba65dc0db1039326e017802d0bc9076632481d90b5931be0ff8b2898871b7c68e8b109883004c6454a25944a30ea599c16b19021ac419441738d060844599417182e605c454c832894b318a452c4c3b945a205a1a1c30506852db63718b6c976314145d848ef8dde23ba02dc2f700b52d463718b5097671bac5d94b1f8c562c7a251ccd709452b7636b8adc84ff020413f4497890a125a355c6dd0d5517fe37085fe976303bc6de49f7976227da3edc47f0fb50d2e36d834a80d3116c034447d8db611f22cbc3f10b2d016e710805a98331b8472d432d86c20cb2353c6a71a692d463028b50943f1b9450f4997801a265a1a0c2ff06812ece1ad8bb2963f147458f4bf18db62fc2597c081165d042e17d810a965b00bc596473b81b21cea587c6e1161d2dce3608b72981b1bac6064b678c522d9a608c1bd1ced1f962d287e492a702044a94b7b81022dea068c0dd01a1276637889d89497151c525473985ee1ce2607c6e919f930163758c1094eb1bac53a4b9b8dce2e6a53fc6e714fd19de2d7867697df0bcc75b447788ee103a5f5c2af1e352f96358830894b3168452c4bdb85d20c225eac029005a208c1628b978c4209325c4c6a10d4611b42504b779a2a0ca25b7c0e7027d2d963148b6e951b00a4546480190021982260c70f105a20e423084c094cf19b43328c44832b06545334b258f420872586c01118312c1e0ca8cc49337266c5944aff87d60fc42da4af98e1e34aa57bc04904992bd65c4870d0021053647181f90029042e085814d01892bce028814681a3034441c4af18dee1cb256ec5fb0822139a196c8a1065a237a56bc3ed07e2178209bc203026d2b2e3778afe94ef29dc545c1ff03ea1ffa53bc8ab03f2200a533c19b0eed298e0fe8a8a9467246c1a988c681fb00ac07e4a079142237c0798e229387270c43449d9897e043427b49c381e6326a4dbc0490c4a093a4d3c6530e2926761088db09337) (ReplayFast.packedGroup 6 0x108c274856b0bae085410c882511ea04ec60f8019024e04a4065801f004216e200cc7c1036e005c00c801b024a27442dcc5b9033e20b442a8d3b106904ee41d8027193e0a0c00b813a91eb067447a456b854a108c0db800d0016234c01b80351076211c42b84170dce1f743ec87a510b615ac412821f1a7a072442a861318fa16da2b5c7d90fba0a943e0883b108e009c73a820d0ece1da401e828288cf108c3e080f10abe355c5f784e507260e5435b86af065634142ef867910ae2cb47398e750c56209221bc7c101e200d436186bb0dea1c2c4318d050abe2fbc33c84e5086e1adc40c818f8bbe0caa05bc18f016e1c343878d1f08cd063e006800b031e13d60718816831f031c3e086d9036e00340c78d6b0016234c4238027105a0b9427a87230ad621340788f151b820cac0938125054a023c76cc19f171515ae3748ed889eb00340c78d6b0016234c04180370066218c772884d12c613d205bc083006e00cc05b856a9db300dc0198a0a816f1f0436c81b7001a063c6b5800b11a620ec423802701e202dc0cf89bb0a0a049409485830b12005c2ac80931db20c945bb83cd053e1dda76cc7c1071215a479b885e816f00340c78d6b0f8203c436c81b70016234c41a8edf105a0b946e0832b054a3b9479e8819043202dc2588aad02f23b62556c83b108e009c5c58399033a1f0c0928129002e1d7a05bc7c101e20b941958215104a08646e082a5006e00c44df84e5082615842ac8841016e2ab442a8f41819634b279ecf3d10693cfe0ce85889e7b003400588d3031e35ac76f882d1dca203c01b80351e7329fc79c84671e77153c40b4f39801a002c797c541102d3b963e086d9036e370407882e506560a9441d80270abe2fbc1ca858109ca1abc2578d050bbe125c33e885a9dbf00340c78d6b0f8203c436c81b70016234c41d80271dbe218c2af8d5717de0e541c9858109ca0bc41c386b70d5e12bc1bc88170656341429a854f0bbe119c31a84969dbf00340c78d6b0f8203c436c800b006e00d476f885f102e153c2a0846714fe206470a82e3065608544128ee50ffd385601b803514fe20643e086d9062e0c6c1ae81dd104a0854307832b049227a43588e1510b53b7e29f8a0d0a9a119c333882890a300340058816906303b40cb8124831f020c03d8031006620c4070818f027e0d7c0e2854f0a820584414846705e235da418c7c1105a0b94006800b10620c2440b80310066037c428813e906300c400680330016031c09f8831102e21460da85511de920c6006800b102e1f040db80310066031c09f8193031e003400588d3063e20ec4238027036a22541b283cf079608f42a8885f1dbe1eaa0dbc083006e0034019800b09fe06dc46985030ad7213450584f50dd2258a0dbc56b10be13fc3e086d9006e0034019800b036e302c50584f50d821aec374855710c62d0c1c385491e5d06de005800d006200cc27f883101c206da418c56b09fe1f04018800d0066002c41682e510623bd418480c7036f04fc0db8816906313fc018800d0066002c0e0813f01be205a2b5c54709fe020c01b800d0066002c4698503109a282c27a86e90ad51f0641887c110a200cc01a8c05010600dc50584b70a2a258c27e485180160bdc041885110be1c1479c8ac10a7e15346e28d7710513ce6428855110bd21460198035180a218c006800b05ee0d3c37b884d070e29e479988508f8320c40198035180a218c17b800d00161f041ce8333112a3cdc42f800d0016205c62e8b0310593cde006800b1e6b154440b4f338a92205a3e0c831001a002c17b88170ffe2ebc74a87918a9e119a05bc033006a0034005880f180a20c441d802707321f0c3e0875f0f22032407480b69e630d8c77c83e105ba0e82797ca1706f12d6e02b810916b628ec6424b938a062e4a589c35907ba0aec4bf8105027a2c4c1a24f298e0a25d45438c84974f0e8c5d34f27873a0bdc1bb48e1893e228e16386a49033228c40c88e09e471d9c7918a12826732140998a3a955f148c5574f239b9a31d25adc51d16b53c861f383e105b60e8240cc0f3198a206278fc3631df13c7667282e5010239d4093832b019603246db4d759aea160a78dc2bd1425289e17a8a269e331bec38a4173872605ca78bc2f117cd28ae178815314553c560768125193e05bc4dc4dab882e2cb43eb82111b553a7635e8e9c9e230a7c6164e3387ce0f841d38a2e899312e42648e3295032a046614e338d9212ec71983f6951b0f24124824f02da0a945464f0d833e1412004c6010b2a1b6455585b5004600246b44b558daa18342098b549e0f067402185890132093a77fc6250dae085420985ff18622d142f385610d6a16742cd842906560aa407a8efe95eb233c2a7854115e92f6e0648bda95eb03cc57a88949587015c1ad86f115853c0e15f82c70ef512fe25f810309f13bfe5958a130eee12443ae804108613be61f383df037a0e8200ec01d015e1d7a07dc32b064e05d407d4ef78d9a371261bc407186d3bd641a882d0702217a778ccdf155e07dc1fa492f848224ba0c1c6dd03053bbe34082130bcd3bae0238ee9858e0932773c66d0cca24fa6dcc0451b713b8e078850b0db2186c0f38b190192032c195820d042a1d743eb841709ce1acc2db84350b7128d651a84e895ef184457b4ee1842a3bb45a8832b0552)) (q (ReplayFast.packedGroup 6 0xc7c01b80351076211c01381c5104a0d9477f885714fe00cc1c08b5c80671f04172803100660c24063813d03262a5442d41c5801a002c46981b70f8204ec41686d9016e006428c884d112a26ec17285231082046441d8847004e08f479b885f1dea0c241838343003e0e240e283cf03421ddc3b387830f42033400280af1c060cac209821e838b08f43e0883b108e009c3d582c910b504ee00c808300f600c401980e102760bac1b0813d131a0712175c7c10db204ec006800b11a606dc00c80a1016e14644268523108200dc01a883b108e009c4128eff1e72215a0cac5410f2104ee7968018826f0d7c7544019801a002c3e0803700660064426813b05c60b944168137101e1ba438584b709fa1b3c2b98817032a3c5c3248790832b1f0409d82e5105a003400588d31ad622540cf85dc826f1f0409d82e5105a0bb417586b10032213436c81b7001a35ac05b800b11a60654750872f072a0c8447a8c1f0ada005c01088170a2e2c044208467026e304a2b6c127007e145c42041958f8204ec172882d0032213436c81b7001a35ac05b800b11a600dc01985570ac612dc28b84fd10821bb440c860d0f9e20a40cf8835102e2c040ca81dd0ad920a63e082ed05d61ac4006800b024a04ac190803f008a1cb43438c1e8f9f006442680b70a2e210401b8557006612dc27e86ed103200343e0813b05ca20b46b587cf001a002c0108817026e2c023e7c7c105da0bac172883b004e1d8a09dc13b001a35ac00c884d016e145c420800b11a62c2c42d47a3857626da2eec019109a02dc0db800d0016234c25b87c1063e00dc01984cd0b06155c27e86c11abe20a209bc46703ba1f04005856b147e04da2b6c8250ad701245eb44678016189430c8137826e215221bc1dd1601060602489b7158e3c44125413b801a35ac233811f030220b409d800d1ad6002c469819f106a205c00c819516be20944208b0103ba26dc125829f086d13ae10285a30ad906063e086d9036e00346b584670236274408f800b11a6205c0cf8835033a064c00c884d016e00dc41d8847006612dc28b884109d613f437686e91032218c3068181070e0e4c6bc85dd104906060ce87c11076211c5bd8d69004610cc217857f030113ae00c884d016e145c42087c10db206dc0068d6b08ce046c4e881dd023e03a400588d3102e067c41a8197033a064c01a803109d615ac5bd87a3104a1f3c13282d710511f3e3e08b7b039220ec42380270bfa1f3c42a8d2d1ad21da43ee841915b2216a3e7c5fd0f8200dc01a883b108e34f440c8d69004610cc24c885a8f471f0441d884703ca30ba2b5c0b70032213427585170f8200344e881dd106a002c4698387064615ac1508393101e15442b9885f0ffe1e8c5f386cb0f9e21544b1882516be09324b1c037006a00c441d802705ae34f41498265103219342fe885b1e3228523e7c7c113a2077401b8035006216bc58c882505ae0f8c13287370bf618ba3d1c27b0f2115ae041856b12c5119e005800d11a635ac40b819f106a065c0ce819300321f0436c81b706520cac1c382a50276210421b882d08ce20942b585dd801a002c2a887ff05ae1d441f1456b908e009c3918b8a88cf1f0441d884700923c7221bc841001600344698817033e20d40cb819d0f8206544128215185a30cc42d413b8032213428b80b680331f0436c81b7001a35ac05b800b11a6211c01384d501e2149c2338019018e3c540928817033a067c071882d05ca370475a832a8033003400587c10db206dc4698d6b016e13542938467101e108c078883b108e10dc09d89bf09ca158400c8129033a067c41a88170aa2217c2b588251e3a20b42dc82e31c2a28ac3c845b981e21b64588832b054a0854596456b8016003440b819f106a06742b087c101e21b642ee85b90ad60caa2dcc7c105ca16e22eec7c11b8216e6416819586ba166200cc00d0016234c3e086d9036e35ac07880b709aa149c09d84e50ab215844df8467101e108c0ca8b11064a1ad417582ed133a20942ee87a30b72006469d8c1e8f47105c3d1821e8bbb108c3e082a70436215c20b86e70fae1f643e785dd10b526763e0883b108e26720cac00d0016234c3e086d9036e35ac07880b709aa149c09d84e50ab215842ab89bf086e119c40784231076009c1c3819510ae105c37387d70fb21d1c3e7867910b617744128e75007a36aa2eec423006e00d441d88470c5634f42fb88550b26184c63e80190b6a1a7c2358400832b003400588d30f821b640db8d6b01e202dc26a8527027613942b084671076211c01385b90bba21547708595104a00645ee832b13d20bac1768d150552307c55681950bad2f762118847054a355a2eec00d1ad61f0436c81b701e202dc26a85270016234c233813b137e16e427285610aae10dc211884717ba0a942ee8215104a00646abc9ed1a7706742eb4bdd88160e1c006800b101e1f0446986d91076211c19589e905ca0bac1768679055220b43a38743155a36c409b8bdd077e1c7c3ab45b98c0e216a09dc7c10db206dc006800b11a6119c21180f10d6e12c4588832b027615842dc819d0252175e04985888b730a943e081b71076211c01387750eda15ac0928129002e36dc027456b908e0a940138ed882771f0436c81b70d6e2c44078832b054a12bc25886b3001a002c4698467101e) (q (ReplayFast.packedGroup 6 0x321e307848508fe0b14351499d890212142f048078a22067c6438c9707020f3c38e87190b12267437d846d0d3a201a41dc667107534b624885889a2f327c70c4cff8a9e397266fcb53115132e604a87af160e0b3a212c425147d2b1e0708efa942b102c2918a14884b2b1c2128c50846f1bc405c80bd069e08dc27c4c8b83ce2d5e1c08b568c0b079c3028a3f13a2008454d46178caa185c38a4c858caa079c7454027858e009a16cc2d905a2022a575ca6f04522bac51d4c818be6106c6b64c6d85ee0ecc375894c97cb2f9438b4c6b86b6310200cc2e50102308c1848019065131060808a7491bb0bec78948d38702267244fc89f11ba03cc66288d2986f09ec332829898531c441dd81f4984f17d41188cb896070d745814c218462076a579c1bd15e5251e0de89468d2306f43484c1f85ee3832345c2a90d1529ee205805714f62abc0fb8083145612dc06a84d2983316941fc49399272036c22e4c13883612fa605c5170c4d29861ab87051c3a0e7456283e105aa2982603c051028925061d289409553148c5544bfd94de051259fc3930d062cfc5bd4be98b5217a417c86ce97bb2b0c01b8de897af2fcc0ec8c0c973f0e841bc4b9b8fda2e225ccc0e712a52e3e1b183d5145e2dce082834496b719fc30384131b0a11f2591c3dd06f2053c51748638bd2394a1a1c35b10c5006600c834295370854172808106562e0c0ba8acd1d960a840488f0084fb2b6454d81ad12fd088e17e827d04451d1616e87448c87190c5ad8b2296cf11e43384b65801e09dc079892693e327c44524b5b8c862d6c4e14b6184c6098402a807a96bf12dc2f986ce96b711947108b238c9a26b45d589ae9387153429f8cae8c8724c44e188a50c8611e472d400b801638ca58fc00b1e612c4e0058b5a9617002c5894add80163ca2099c00b02652b660058f209597002c78f44c9801613220dfc00b037d2ade0058b60955b002c61b4aa980163bc254dc00b1df11876005861c94ff002c6204a7b8016337a22ec00b08b9162e005858a8e37002c38d4a6f80163212534c00b18d50dce0058372945f002c5174a61801629ba1a6c00b069929660058d3e94a7002c5344a4d8016345a525c00b1a811a460058690947b002c64549cd801627324a5c00b12951186005846092ff002c4bf43f380160fca1fcc00b07f128ae0058a3c88c7002c23143f780160fda4a7c00b129d25e60058978943b002c5fe4975801625d21d2c00b0749029e00580a692e3002c4b8495f8016257a4a3c00b128d250600589408743002c1d04a1580162872045c00b011527c607988e293872f9c4ddc2ff05fa00524d9c1bb173126364e1888e92c700ac554495b8ac632042c147b18a2e13ca050c00b077e13d440e86d30e460284231895a89eb174c4b1883909ea26cc4c687b0936704647998c0692c7258c1c0898d168e031c3d84963870204644b18b53101d26766f78bdb152e1c6438e83071e821bec0f18e9092c7002c1fb83f509fe258c60347b180163cd4439880f07ee0fe43fc87cb07d20fcc60688b5133a20e41c08b4718462f6c38c871d0196077437c86fb0c9a173c40a8b710f61267600583f907ee303408c82f1077e357c3ff498d9e6a21cc4c68c5d107126360058873131a20841fb87f90f960fa41f98f3311a6067c40b80e309a6145c5d587c70b0616243fe87ff0ab611b424d82f113d63bec0ee8a77102a26dc4d38f1a931b205c2a48f0d11a5258e6ea8c0a92b715f452545d38016118c5ae447d8826183433f8c1901ce2c8c23e42ad8ba60ab20ecc5d303b10ace2e982b290332d9440c494d8ba63b3a4a2ce97103124e67408818921f356c40c48ef8ba639ea46cc5d31299220656e881890c72b2c40c485f9cae206242dca591031117622e881890af220440c48558ba631b2428ca9b10312136529881883af174c0eb4847921e206239cc7391031210649c8818891f123c40c47498e92206241ecb73103120ee6138818906b2e6c40c482d94fe2062414cb671031209658f88188f9f23bc40c47c18ba629ea3c8c8d910311bce76088188ddf34f440c46ed9bfe2062373cde110311a4e5f488188d23298440c468f99fe2062324cb8f103118c661088188c5f30a440c462b8ba627c2314cab71031189e5268818846708cc40c422b84562062113c227103108c611888188837106c40c45fb8d2220622fbc68f103116a62d48818845b08b440c45eb8bd620622fac6e7103117ce37688188be318a440c45ef8c5620622f4c6ef1031177631388188b5b174c41e45a78ba61a4a11dc5d3047516862fd88188adb17d440c44678be62062210c5f71031107e2f8881885d7174c4d941c58bd220620dbc5ef103106562e985ac8277169c40c40b78b422062041c5d3084101ee2e9862e806f174c20f40358ba618c2019c5d30de500c61f183e105ae0da2013c49d0d4500660b583ca8017002c2a48850801b0924048824a8017003400580191e6a217a00cc0330f821b640db80b70032146442685231082003400588d3063e020c03d8037006a00c441d8847004e205c3ff80df036a256c1b188251dfe215c09d819514fe1c342d3827b10c625141bb86f70e561b045cf413b806e00d4006800b0abe203c53f8194806700643e086d9014200340058895036e04ec41680b70a322134291884111a6) (ReplayFast.packedGroup 6 0x210a685c4ab1ab5070e1618d0a83630d5c3a7800b038606c451783de9667049459981269acb207c44980f11e2a0494093808f034e36241c9872c9ac7193432a85cf1141356e504881699a723a4669888e90c70d5c11688629aaf023c4024d5188b6239a4cfc2f5133d353e0f280cb13a133fe68a8b77064e03a4106875c98230bfc5cf815501152e1e1b1805112a62dec073820b18222e1c130445b88b622a261bc27b0cca168c61b82930b9e0b6c737445b81e633fc22d84651c6d35060218ee897230b947658b910655275e3ad89d699ff150467f4d3d873a2b147828e509a7718b45234d1b8d3233763aa884299af28bc16e814f173d333e0118021061901d61b08074909b34dc6cf8485057a0e241e4403b858e00ec12742399b9a272411c84848f9f1f3c080884c999318346a84cb987420dda509c08d1425328e283855f0ec1070e1d281c30015323e2b784f2990f106c319445988b211943384c7f8be6106c2984c7d842a183c07889e898cf06c40e1808a837706ec1f14c2f8dd215bc3a0426580aa0992615c1070af530a629b857a861f080c187831315f6077461488cf1a8622aa614c61f0a1e126410181fd061e0c4c57d81dd06a223343ff88d1115602b40248c49186633941258433058e060446480f10042049a3d8c5f3096e1ec2609c40117df1f4429c4b9d81c2296a5c6c2790cce0a4a5c5ca3f0be900fe20984991afe139c274803f096215843af848496ab19e420f4b33811e069a039c0731c7d2c760398cb88c0b01cc302401980e60062469c07311a52a6e0398a9a951b01cc546400980e6002258dc0731e452c1e0398efe844301cc1104af380e63c0a567c07318f92afe0398ed0957b01cc74c49cf80e6273a53dc0731b29284e0398a7a93db01cc6c7437180e60dc24e4c073160d271e03989c892b301cc4ac40fd80e603f24c0c0731ac5165e03985968f1701cc3c5497d80e62af20d1c073034525de0398b9c92bb01cc4e3494180e6390249cc0731b1923ce0398d64919301cc6db489980e6366a43bc0731b411eae03987aa904b01cc68d480580e62e2a075c07301d51dfe039877e834f01cc0d347f580e633223f4c07318cd1f8e0398ca28ef701cc509475b80e61d6a3b2c0730ec91dde03987f48eeb01cc3f4476b80e61daa3b3c0730ef51d26039877680f301cc03c45ed80e61dd229dc073185d14e603987e2890b01cc3b3448380e636fa240c073171911fe0398b1c889f01cc58d444d80e62afa222c07313d9110630f88b688771aec3638940851f021461540a1927e004400980a080ef14e429d86ce80eb080c147407380e625dc21d897c80e71104479848312ba102c2f686290bba02dc44c844f089a111403b807500e611fc2818511159e21dc2a38693104a1d244644441888211fc44c844f089a111403b807500e613fc2818511159e3c9443b447f99ae2262220c899090211fc1fd840b12ba1434215840b12ba187c4be443b95e62604242847f100902962ee851f1272102c314845d088210ec10180e101492c4e2ee80b71521201632a88048f63106c3d848998a922262579c44f089a111403b807500e615446384aeb8da61caa53dc6e31ad11d8636d8760945308f461449c58db62d6a372c6e51d6526ce2848b5483eb08f40fa499d82da2cca308c6e11a7515ae308856a82e71b7c0b94985805a36ea0b8c6df02e125e61b18aea92df148c53d493b8dc2370a492c60b1ddd235e3118eea8dbb1b745f7489f8a1e36e23a8c36315e5147628e8c128e8b06f43a241bf86b22c4a005c357001501fe03f81be8afb15f43a845558afa1552293c57d0a4d1d562be87548eaf15f43ab44878afa121a254c57d095115ee2be857a8af315f42bc41c38386227a0d7c1af113d06c60d8889e8a7b14f444f41c18382227a28ac515113d146e28d889e8a4b149444f458f8b1e227a253c4a7113d15c62b8889e8adf15bc44f45458a8a227a2a4c549113d1486290889e8e9b1d3444f41bb8376227a3a7c74f113d147e28f889e9173021403e8978900b184c34f45478be6106c210448392fa187c402889f090622e42f68ccf0c9a235c48689770caa151c4c0490d84022062421c547113d120e211848108fe18944d9887712de10c421580390082020449d84451086120c24089c5130a335c44f8521121a151c27184e913021adc25880e7124a079c0ef899c924b0c1c1858381018e28a449249c5890611fc0408c7f0a8e160444f496f810211fc24089b310ee189421184ff0a1a141c44f890d130a151c63f490d92de12dc2b78a1d01ce04244868953070e25f464782bb058a24940e0874d07c526ce3128cdc933b353c20247f981e213a22f6c5ed113e1fe44ae88058a1a335a3fccd3d130a26742ca89770b261214240847f0102102c4be86070bce1a7c3268e4f0b9e22e410a88d7121a07ec3fc84bb181917b64be8d3d130a26742ca89770b3a1ab435a848508fe181c4d98925190e1a7c46b88050702260438585ec900b113c22283070612007c0f7879b100a1c6433049b38c0e34f44c2848508fe1d344d9890d07521a8c15d89c5113126ce3038481010212142f38d3d130a085446b88b905ae26cc44c4d3f93aa0c1c00f81ee9a7b26743568483090a0204395499d810225f4303899c990f321c4be4cdd8a26337269dc5071b85)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bb2201c88d10ca2cbc44988c9008604a404a824f0c422292121c327111a009c4328491103e03c42858d2712a60e541c98b3301962cbc44981dd039207b418287d51132100c5b88043042a090c45081290c52210c04b8897114e10cc37b842d8e2e11bc2024403804e21940788327111a2cbc0e4881f12a60e5444983930922142c6938b3301960c1444c81dd018e22242018129008a12c444b44038db21244013886501e2142c193888d12a62cbc1ca8393103e349c59980c701960c1444981c903da1f54064875d0f3e087c2018889113207740918097085a2d8c258c51f092e228442188a71c4e229224bc62d1a1d10b6274842d0e52225c6ae851f0bfa180468788a08807125c27484e70e521acc6ae8cc90c02100a24bc413080211bc55083719086229a193c02710ca03c4178850b063e0c9c1df838d08ee310c19285df1116357c68580db06d61bcc27a4327804e219419388a70a16124436c8bab114a03c444886f705e2195432c83711142031c57e81271aca22240218049095e15940b98eb10dc90dc632a88a11df6222a013c327114e1bdc013888d11261b641b88891071a2d0c39682f11116159445f836111121aac0708d1115f60774450861b19ee269c38a86170cb61f821b8c0271e5a2232013c81f112612440138889064e0dc444888451ad10dc60e0888b05ae305c1c38b8707410c9e2488842804f125c172889309221b6429085b111ea137c05b88970a0e189442188a70dee1cb4013872b072a1ae425684b109b613745978371111610bc1fd84d30a8a14f406a8bab186a22945258d62804f0c9c10686ad092216c424b88f509be225c2d7881f0db21cb445286250f06009c3f147838fce19445d54327892216c424b88f509be225c31282e50232207c44986d9064e2cbc1ca839301ea229446b87e3090a1e0c74389d10496010406648f58db2183c10a85e70bc627a435684e10e55125e24b867f1149125e24884970b611b7637e8cfa8b6322845b88b19018e1b740e0861b047a255c1728119103e224c36c85211722083442188a70dee23d40108781016216c247aceaf11491b7642188448bab0b6c16986bb1782304440b45b9816e15b420f82351cb1125e24888430922137c44b88a5114e1bdc248888b092e07742a2853d0e3230d461b8844892f05cc312850702321b644e88bab0cfa207c44986590d360924127820d008e01045d184970f01137e05b85dd1522193442184c59756229a24bc4b101ea1392248c18f0a06157c24b838d072a0e4c36c80d7063e0b94668811908eb23146b6441788ea105c68287d70dfa1dda23ac7270d72060c2ea418f81ae140c0c784970db2157c18f82e519a223141c98395071a157c6b6418f8db2140c06b855f031e38e418f82e519a200cc4ff849708ea16e2190cccd10c9063e06b831f05ca1b642818cd10066125c1c983950abe221407888f5165e139427480790d5e204468285b90bbe122415586350d11035e0c784910066125c1ca838d0abe140c19080d7117e137c07884c50db9137e2cc886481af157c24b838d072a00cc0c7849106420e4c1c3850309aa1b646048b491c7216e426286dd01ce18ec1af88651d7e035c57a84df10fd2bd60fe881c8c772bd444844c58db2157c2818e39092e124446284c48bab18ec20b87d90a7116e62af80f111ea131427443218a061b6449988a705e21664581835f118e221407888f509d20c842dc44c58abe0c841c98395165a060c2ea85df098930ee11e831585e2282418a4b45941230ea248c0330abe140c2488b451bf2187c24c8d050d4635ac6584b458db238e44d6449180660aac4a8885908ea26b20c7c033120223b4415818f11e21bdc6828475892e0e4c1ca838d0abe140c36c8bab0b0623142c086370346124407884750ef50b5616a8a6e831f23b441580331202108c0c788fb092e0e4c1ca855f0a06137e4d38bab118a195432d84a2831f16bc21180331202063c05b85dd18062a420c7c03312021bdc24b855f0a06135436c808309be3614078832109d2063c68244df892e157c28186d909bd00ce281849700661b645a28393072a157c5a484d51812160446280791022270c31a86891a0a1abc4c084910dc92d1624b85030abe1b641ca839300662d1205ec0bd1db9363650c886f06ba219a6a9c20b0646354c2b64d498abe140c2c04ccb816e172a5a2cb45093e16025a2c55f1692135460482ab165a1b945a28d4902c719f40b14cb18a06157c24b83930d5e0aac3724c538c6e1a22462c581012e160a308c55f0a0635ac62945d98bda332a019c4970abe140c36c803301e20c8427284e906561abc2ef8d048067125c2af85030db200cc26fc2150c1e060c26283218d6e0c8427244c5898a0caa0c1c55f0d66060c27144c589be13120c1c6ad0bb23412019c31f092e0e341c3855f0a0600cc0c1860706460d2a019c8c50e46135401980830abe140c65889bb11062abc4b489c30c2212b468e4cb18e4600cc65889bb1b1a220a658c7551962233a6c6c70506c60ddc1bc81d9184a1b3c26384c31cd6160a6c2c86b115a23c455788fa9533015c2918146892f157c28184d50db20a2460489b914f21cc454c80f70d5e1bfc37e832709c60a9c2ef84969af319e42b64497892e16026b6c1a30b0535ae2af866e9ad30e3400c4d5b9c8a) (ReplayFast.packedGroup 6 0xd361d880e30a820bc40ee858b0872239c2a8854911ca23bc1fd84d3096e045c1a644398676236c50788ee8763150408a88e70676236c28b84b70836189c4fc818d0af6152219fc8cd06a23a3c467433b8aa2152456988e4822b038c2a082f10e160cfc08a855111ca0e9c22e81170e7e36b41bb4117877616641db83a312be233c08b833b10d10e9e1dd85990a820bc428f8523069a21a41d188cf067728a41b5411585e2150419f83bb0b320cec28f8523069a0f4c08a820306d50d36385837906ee053c0e885791c490cee17880e30a820cfc22e833a867f12dc19ec54f121e30f219dc70b05e204541bc8377029e07445a687470b62152208ac3bb0b32038c1e983b712be045c1b58115047a38c453b411786c2014c0d98207022e29c219cc60b09f50b7606488c885a306342bd42ad8dee38b214ac6550c4637c40f08d9718ea3c644a0425d94121ffa0f9c1f311c9096e6ed858083e7232c4908c84816b02d407884b4835f294453a414587ba0f7c2be8c6682671454505412d8276192a085c109067a04c2068c35b03e6035441c812d01a2041408540d1825a07cc06a883901a214841ad8145035e042a096c1f301aa20e417c81c7026623ec476810909aa0d6c18f823d0072015c028812d11e22ecc420833b1206165430184130a0e1d842b28c4f0bc210bc343868507fa08743d2877483e70344290835b04b601440f9808b020a06bc0a041f384b6015c06885210266232c0f98839097632f20f9c08505b208a417c81f304e2076c14a8d0c84b70344290835b0286377408082ac826723fc099810909aa0d6c26e841d11e2217c28389c48267240c099822518d620e2099c35b12061bac46e813310710346084825b1206157c28186d701a2039c27286af1a0a1cbc17b8387068619fc47f425b81a204041ad86eb04ba034412d88ca855b042c41c425d92e22b9c41c425b820a04041ad80510fee20e2085c7f7119503461ad825b146e0d14114835b111a0344726808b107212ec085425b86b629d4084825d045a1b8419c822904b60974112883884bb0ebc1ad825d10720bec46e86d10dd6096e06a8a1b030e096a12ec10906b6291442086d10dd6240c1d8808b00a201fc0a28523194623c212dc08b00fe260a084c25b06b61bc4084845717ba08b2068c88d01a236020dfc70b07660bdc1bb8379142e06fa12dc89d11b61cec079882084af0a9c4c242538762022a098c6d502620d6c1298c4112d9094e17d80d50202286c1ad8723130601fc0aa8a73011509461688988837f0acc52a413385f23832098c7fd12f62352036c13300da096c1ad82530262095a0dec6d509d101b603681bd02660d6c0e78a6d145e0e9c5b941bd837e14840de87e110c62f7409984631042097416e8251055a005421d8b8f1486154a12ec1bd037e14845188a6f06b609a41058a410fc2218c5ee88211e5e118c3fe835b0af20cf407387b50dca0ea43758a830b4e39b20dfc1bd0fc2218c5ee8a3114de0d6c1a68ddf01ce28bc53682690ffa2084105833c837b1f845188a6f06b6148c6ef8a2b145e29b2036c863026609743f381bf0106148c036843d067e121c1ce81bd09610cfe43181bf0106148c21e81c1094e0e942c7833e869b0d6c3e7406d86b637ac099825d07e6293421c840703a207cc03681bd08760e941bb406d86b62a6406f806d0e8a0d32243c471090d1f9e43181330fc21f9c03d82010ffd1f9e099886303ee01ea3f0c10101aa1ed23e7ca3b17f91ed61ad8a3b14de04f2129c13306b6094c02883a5068913a6303867f1e162f62099c13309d2002a2a9c553101d1e0e2af834a89d30b544bc433f86b60f946ef8a2e867b141c209860d0daa33ca12bc051069904ce099833f045229bc1ad833d028a014412b834d874a0f7219ec33f045229bc1ad8105067a28bc1ee433f86b62e3c1308051074a13a2099c52102660d34431835b0a460cfc51782dd171e04145d9822504ae1b9409e433f82660d341ad83dd074a0ea4028857d04c2089419e833f027a1c1406a8a3c8dcb00dc6f486e48ddf263c4c98e1113151b9606a88210ffa328c40745b18a5e15e21a6c35b069a16c4130897906720f722d8c2f905f60b5c3ff434d8d8216c412b834c8b6301441d2835b09d325e41ee44b186b60f72201cab30962246447189e30dee26bc1d98402892f145425b86e9191d039628f853d1a76125c2d1854501c9137e237846d0855137602b8ac3155e020c3e744db89760fda193c8e3114a03cc19344b191c6254442c8bed135a0e046b48019135e0e1c201c8a501e6339c00a4327998a0052121c4d301aa0052013c02710ca03c428584db02521244193888d1a4e254c1ca881f07262ccc06480cb0486100c44482e5060e031c597820b070e224c26a87230db2229425884df088a121426e84230ebe228420e81c7043217c4377856d0d821aec54f8377121a2d3226fc0910126011435188970cf21ca433f85ef1aa5137624285ed0ebe1ed40e585b70caa0e1226dc491004e2194078850b064e22346938953072a207c1c98b330192032c121840311120b9418380c7165e082c44986d90246069c04a8097114a12c435286a30cf21ca433f863709ca354c25785ef0be2225c450843307fa1954088c1110ee912c630986070c3e228444b840b0a3e18a42698da70976)) (q (ReplayFast.packedGroup 6 0x69446a8221090a2f8c44580c70816154429184d311ca279c5584221952a068411141a5919e01fc51c8ca50c4202c412682a5197e2a540b6831f104e222c0d2822112ee143456d85df0bf106960d085488163233c168808100fe28e454a816d194a18840f988d1104e023c12b8cef0fd217b403c87710f0a2f8c3ca8017024606945fb80cd009a001405885f916b218dc33f87270b3e1ae212bc07f05a2233c54a808f147205b46528621063e2344413844d054a0aa41248c9d03be095c5ed8cab00921d745cd425785a2233c03f8ca50c4228e454a808f02da0c7c413844d05521a8432682a50492077c0ee8c9d03e6237c468886904ae2354026876f0eba0ba418480c70a46102c68685ce84af01fc4678a39152a023c0b6831f104e113415485f9044507ce0f982d100fe186c0f388d1104e0cec129c1a9113507ce168807f119e186c0f388d1104e07cc19d889b19d210d41838ccf0a2601244db82e717ee0af458e8899169e0f2a0f9c8cf00fe0b44180833703e501fe03f810b866e239203fc10b11be01fc43488cf05a2234441388d284471524445410b82160b4419b88e510922d4a085c8e70e160ecc37582f704462e1408583771a52301405f8378821722ac473807f02161ffa111c8ab00fe239c08584bb0ffd042e00785a503ee089468c8c0d1a76088c60284b7083a044c42f818d0b4e295203fc07f041622ac08484d504ae237c133808305a20204471860704a6239c33f834b0bce1384557810a84a722ac03f822506b631043ff407f9156095c46f826702120d6c17b8e0d11ce01fc31688d511c6141c23e407f84ae237c455835b04d21af403f8253020a040404587ff03ee088a129ca7304a60d1203fc8ab06b6095c46f82f71c1a0b44040805100fe297c4c187fe84d30d6c46e805b00a2297c3ff426786b617a42f8822d11ba016c376826684af22ac1ad82f7119e095c46a805706a60e3c11685ef06863aac134438f86a622ac12b88d500ae0d6c46782d1063e209c30083bb11ce123c4718e110cfe10d40ee81e304c20aec1e783c91cf2025c1c78b250fd110d61838dcf17920b9c1748ccf0869123e1058e1111c50eee455835b0dd631041d98ae70ffd0d4e19d82d084af0b4412b833b90920cde2a8888a84af0b4404088ab0212141c30c835b05ee0c7c468882706761ad435b82e705d2397c3af82570bd208b419b84571c1a077407388e7179213944718565159d095e587825719910cee168808111560424283831f11a20c24183801f03ba078c19b8595161e104c6648e0304ad0cde455835b05ee233c2f4822d0686016c1c3805113c20982168c8cb05a20d3445542d185a2235419d8869066e2394467835311960eec4458b0103ba26dc1e08b52887b232c4458b011a562a4a1ddc88b06e7045c580435391ce0eec46543378e0a0b4446a88cb05de233c19b835311563bcc43484b508790d4e25b84bb0d7e0bbc1a98e23063203845088372866f233c46583bb11ce0cdc37888db1de612c443443379196137446582ef0d9e046419b84e909ce2a142d28bfb091e2a4c5fa84a689d3038c44544e791960bbc27381d50635139e0ec811911960bbc0ca84650aa23adc49a8207192513767798868896b07746a188e289633c3442144a78a9a30f2168c8cb06760b441a688ab10d20bbc1dd884311c61c1465288cf0eaa352c3908ead070e14fc5df8c3c87770eec445448f8e0a0dcc649448791960bbc21e445d8766075a21ec9eb111510ee3438213071e38ac35387308873169469d434d86a628b412e42d19116233c472833b10d2232c17783bb13d6239c0ee811716a60f0c2a482d10a0a236a168c0e3096e145c16884d30b160fec477433f91be379c471433b9de6232a19bc5e90a9a14fc61e82f7091d0b462f985170a820ad620d862705a227e208bc0e30b320bc42a08117056a0cdc0fe87ff0976054452781390a92153c2938c3d09de347219bc2b509fe045c46a854105e2077446f8337096e146428a88690676239c1a685f3067e0ec609d8ec8869b1b4c4688827147e2aac1fe855111ca1bdc5a1872d0ca6256c2ad86870ef6316479f433b90d212dc178870b0dd20cf436781d903aa3c5c1be88cf02a213d219bc11711aa237c15a84ff0b320bc446d83370676239c1dd88cd067a287c20988ab08ee0d84434433d8a8217d419e433f8a9e30f219bc117083a236c46f82b511aa077436484ad0d7e12ec53b823511ce0ec430c84ff0dae209c56986f716861484396856510d219e4024824b041616842ca8a3f08261a1410786b909ce02cc4a04235897629dc71186c50d92107446d88df11aa0bc41dd88cd143e08d215ac2b5022e1664071854105e2080c0fe88ab0ffe12ec0a884d3183a293c69a89cb0b8a259c5be80e7066e0ac41be88cd0c8e3bb42f9841d0b710ad608b88d505e2038c0ee88df1c5e1b2436284bb096e388c53b841d0676239c1dd88cd084a08d64a28beb056a08d208bc0e303ba0cfc08b858b1b4e237c1fd88ef171617cc19d88e6822f0cfc2cc8523069a239c3758117040607f41b587ff0746339a08bc51711b6148c434833f069a239c37588cd01e217d42a888e51dda045c6738a76869b145c19dc33b11b50cfe2cc834d09fe147c291851710d2236c21c818f0abe0cfa21cc51711ce0e9c1d8c55111c9) (ReplayFast.packedGroup 6 0x1b6430689d501920b94183801f022e2c5c08e80490eb20caa19ec51718fe0cee2f98220859319fc0e7423596a6042a0bfc75d02fd074625b85f304fd045e32a86131b39045644582c911be0cdc03f88cd077e0cec1c3838d11ce1c2c19f8921078234ac1788b010b320de41bb81dd14ee045c0e88acd07e617d419e8879022a08d219fc33711ca0b2419f433b80fe233419b888b11a2209c1b988cb1242006216fc2df11950b26164822285bf10f41c38372859301fc466833711ca234441382c91a6e1c7438c86390df6238c241865910ed0b2619b892111162c045498373070e272a14ac08d0592068424f895f1c0108264de821b071210a2103ccf903eb0e2c19441cd85ca2cbc5bd81750e9212143d3875d1b9a07320eacae5172d074e1e383c50031050607681710ac605ea08bc07f119e21a40fa836a813f014c04f88cb015212b4051409f83ba031c180809f11b6145c25b84d307f6102c10488ef03aa074c5af409f80fe233443488e501e237041c38b2f0416238c2a08d2b0a92153c0c78c3d11ce027c45581dd022e04d446f86551d9904d60fb87fe822f184c30388df0bea1bb2054c8cb01c62c040ee81170b160e1c46f85511396239453b861711c5028e03f88cd00a6232c28f851711b6063c473855111ca2c041d3870b087a07742fa820711c501ae11e8053052a21a2029c06b06be232c1b188ab0962037c0da8119077e01fc46685510a9215042a788e5187a014c09f80e7013e236c08380a305a2235473f841b11aa22ac03f80a9105a18bc5f585dd0ce618c2054c8d500fe2334413857b13f2369c2f9840b0c0a237a051c0e7013e236c03f88cd12a62cbc1058211042a17cc38680a313f220b42bd40a38be60e1c03f88cd0c6a23444138411083613c446a86251656028c4738bab072a137c6268474814717dc3a3409f80fe233436c85030922239c3838953165e0e1c1058215105a17dc2fa84111469014e2a78541187a1524035813500a6236c281835511aa107425a40538a9e150461e80a900a63a8c3ff4053896e01ac09a854f0a8230f42a484b1013e014c50e87ff091e0bf419d409f8e1a053c045839f05fa1ffa035c06b0aa206d406f84b10282041c073814700fe23342a485410a9e30f404f8953165e2a24386838704160f7451780a3115615f416f82150dd217ec6a3882c80d706d406f84b10282039c0a3807f184a15042a78c3d00d6027e74988ca80d701fc4668953070e059c1ee854f013e01aa258c1b509fe148c290851911aa10742a0854f187a12d403f88cd11b61244473870709620e8c1ee88e30576335c24c861f0d461b0412d44b586c612c646d870d115601fc46688d1104e124458388e7074617d441685f717d61d1c45c857886ab037c0da854f14e2014c0358541187a0e841a083550e1a1ffc59c82fd073d04f65cc813c895b0e1c08b44a78696155c5b6448f831230a223ec19f032e067430c85af0e22209c23e8295047a238c32a849916b2121e34f82a312b911f60cf88cf1116065c0ce807f119a209c46582f116022c0c0ee81171156044c1088749100a1edc1c18b5288cb065c2ae429591be239441388ab15720a5447143bb925e0e5e3d08484871f169417e86ce86ff01fc46681dd15262744465435385e626621a6c4610d9d0cee1408be685f319342e085bf16aa1a7a176c5f5083d0b462868222856b151429e8c3c855f26cc46d41338dd204ca147c24902ea1202134c017003e092a12ec2ed1c2d069635081a50d3d08fe3c482c7047e1d2407d80f70655073e36c860f13f905fe3f187f48227189464c40b19e4e0bdc1ed8a53055e34f203fc0b1119601fc13481cf15161bc41a8834502260bbc5048b0502fe0f72103ce1b11bd073e05888cb00fe0d4465081cf04b9044e15a807f0162232c14782d105f2081c64a826900fe02c4465835101c2097471d81cf0de2044c1a242f98162121a168c0b1119601fc1a88a091526328215ac0b1069a232a058c0b104d30e7403f40b18162238a110c4b70a2e0ad20c2c46f08da10ca058c18511ce0cdc47280b11c26237a058c18511ce020403f833711ca1bdc1df831f11a2209c11082f7016217a43788e290cfe31dc46d81791a0a159412b86590ca21dd43bb87c90fda0e5c03882a50542179c2098b8884af2f84350869f0542069604c895c8163088404088e70162095c33f81a50416382c2f385e30b261b3c25b88db082623542058e4f0f820dda0d2c07f01620d1c1a78359111609a425b81a517f6153c3f5426980fe2c9c562425780fe02dc3678b5f095a12ec46d826906b221a42858257069e039c59381131102021434a864706fd095e25d825684d302dc36784bb068e095e11887fe844301fc3108607115617a41168357107a0d1a0d2c2f9196d02c6387870d016230f20c2c1a50dd6061403f41a581621bac03f83a90e160bdc0f988e5034a30f45fc888a83e71d2c5dc41a58e160bdc375807f034a2fec55c88df11c6185c45541a588ca0bdc37583a9096e06943238a430e8e1d342bc807d03122e7a0d2c2f717cd06160c2888a8163153c445407f91c60b4419d82d1119e01fc652862111a2209c54a8a3902da02c4126824f197e0a940f281a519d222620d2c2d100fe233c65286210162093c0ee8a39049a0a9454a816d03e6237c468882710d2))) (q (q (ReplayFast.packedGroup 6 0x3e404f804b0e4a1602025c69f0d462b3c3ec8771083210ac21883ff0122012a04fc86d0dbe167c07c850d0932184c01988710e5e1cb42b1867d0d06189c2158433083230b404f8bba8c4f167c43686df0e5e03e4433881b10e20ff41ff87770f3e189c43582e516f635c43bc462786ba2b445048cbb12562cd2311ce630e6917ee2a5886e8bc317ec437839d0bc1182e24c8de50ef51816616876b1ac21dd2132c1dd04c9180e3268b588bf7152c44383b30bc301145d78734874b0e941ef45df81022d6a2e2c667008916fe2d38aa48b73193427485ce85030a0449345b38eaa3c222d8ce670089167e2a48864895712ac02245999a3601122c7c045064231ba2aec85b0089096613b8bc117960ccc12c836a85471a94151869e8aa71b544b944b58c1619fc24c849f092a06ec295834b0e621cac10986ad0d5e1bf44c085e10eee12d4697452b8c1619fc24c849f092a157c2b1877f0b36313469189248a0b152445044fb870235a20bdc4311b9210aa023c419185a1f5c02381850eed05c62b1839519f205c44ce817a89e31684643846689df194455f8b7889d3081402244e783f6011223cce650d9a12ec25c847914fd1396009801107e9138e2d483f884030804022424f807a093a26fce9f115d137630f8b5887cb07043a683e4896b15843a944b182de05ac4dc44af975a0112256c4d307f63662253c2a1022a1a842ee8b68882f157c68281bb0e621ac4357841709c5127632b864f0c421b4c24c8049086616cc4db869b1d4e0b1c6b7873102da2af224dcea51e31120e37b86d30d061cb415086a288fb12643bb877b0fae106439984310122006c19c82b488b71514622443d975e011221cc5110a92223221bcea1118a1d221d3c59d041e37b21c8c9cd00890dfe3858ab4867f085437189fd13d21674227403f882639c43708db301e2086410d803e867319545ac433792b21d22187ce4d11190bae4628ea109450b7e3ec848483b3327c4be41b19cc6117a0bec74b06c6011416b8b37128e0f9a0adc2d70089027e3ec8ace80ef1c1403b817d008901de022806d06ae0e7417b8705158a3944105871b10c60bac0d88f2703b201dc3778baf08b61e0c4e1407786ae0e7417b8705158a298404f86f1177a2f1c03b815a82fb0b5c1008e5508f628841ab82f7073a2b1404f881317020f740be801102b50b4660d89a2856b0fac5f78404844712bc35c852b1275087628a89f883ef145443d41cb821237a445e41bb8ab635620d0c19903421d220c7c391118d0456154891c82170a9410e40d794960112058c66b008902a60fb84388147221c0c7887a813f0d5c058839d05ee2c8a03fc8e901ae23da035c49d0d49011619b804480a71d3c0dd404591160454467807f119a1b6441388e500a621a405182e5044601142d7806b070e0e8c1d08b1116f60ca4473808d01d203b437b8b430e5a156c153876b0efa1ae436e85db03961fc2035c2b511150116471809f11aa088c24c861f11ca0b4403f88cd0216028c4458115119e014c434882711be01ac32a847d16b21a7c09a82a3106204ac022895c8147222c2a4809f11aa0b4403f88cd022a233c465888b01c60c3c455805310d2012467280a3033a126c2c440a39196028c08a810b104e3b543a440a3822a233c44580e3061e22ac0298869013e235403f88cd042210dc089409f813e0c0416f88db00fe2334111849111ce045446783a71116028c054409f8672239411182df11b6140c03f88cd0922042c08a88cf104e232c44588e300a621a46e080f1165e0a9419f809f11be19541a9c135106204946ab8126826b0c14766409f80fe233416f88db022a233c19c88cb1116014c43480f10446124447383a319ce1c2c09a88ab1cfe18a404f837e826b0b7c46d807f119a088c24888e71116045446783a319ce04d421c87fe867f0b7c46d807f119a088c24888e71116045446783a319ce238c31086070c2622ac46f81350c510ce616f88db022a233c03f88cd10861244473874b0e022834756853f174e30f2187c23d06ba2cd418b82f514ed0b7e28b82de85ab2b2c16a8b1e85bf222c2a8888b056a045446788e5070e0e8c47386f7111601fc46680a903a238a447142b5856a3a542a78c3d0e1a34ac1bb82810ffd0ad617e833e855f188433f8215094d050636c8338822f065c1ca81408217045c0854235896e0d7c07085191a0238ba08bc8e3022e1bd416f4117822e232c11a88d5055e0ad4434888b01c62aec46f8d01061e0d4c4f542df846a235430f81171196222c16f8b0111be077413742b5822a3cb446742af846a235408b88cb022a233c15a884311ca1c645a986f511ce0e8c178843d022a233c3a6807f119a20d461782ae887b3cac4344235887a08d4473433b8a7e0cea21ec43d022e02a4445443d822a233c08b83a70146222a1d3c1150746233a1cfc53706e706242bc41178216045c03f88cd05ca0c24063830703ba238c38e864d0caa237c20586290b9e1744686862d0a2e148c46d88ab10d20d560788e7e822f238c11a88e7022e17d419b88e500fe2334172830703ba1c6438e86f50c9a195446f80b715621b3c3c8833f85fe1ffa08bc115119e045c029888a822f238c19b88e500fe233446a82d10e3a1954172830713aa007c32c88d11b161c6437d85390fa2101441388690446) (ReplayFast.packedGroup 6 0x1b642f38b5115ae011c08c811d01ea04cc15082c7048e1dac0a487dd1012105424c869f030a19820a4ccdb090206ec55f41339a9a1a8c20a849f0fba1dcc0ea411d83ca073c2cd859d0d661ab435a860f138208544f4817500561b642f38b5115ae011c08c8e870eba1e4c3c4811d01f6336c270847f029214b2090c249001a0a842ec411d8db20474150823e80672d44019892d0c1e27041c3821513d2039c023823d026604840068f2d11f62ae445080f301be0d0440a4133925a0a741508a6f049a00e445080df027e26842918d4d12c9048601981cf0b36183c4e0821513d205d401586d90bce2b5c02381190ed61d9c3ee87c50732068c24881bb082a34b43bd403396a200cc4d1860f13820e1c0e7859d0d5a08544f4817500560c7c1c48e8d0e16048447d82f10e320f041bc8377114201141248c9d04e6053c0f8808b0f2e02342f64121839e1ab44f1403380661c8c5a887110c1e270410a81cf0b3627a40ba802b008e04644d08481023b353412686a10d46024c23681d50cc21fcc3b7403396a2073c35686d9008e2694019872b1316155c28c8b6c80a7399401b4047808e31f4090851100a6085430786d9178627a456b81cf0bce270401580ed0b2616740fe82a105921054024856b03ba04cc1958677023a07de6598e42823b0a84076802b023a38242ec4133842a183c4f480470db22b5c63e81210a22179c5e1802b01da073c2ce89c103fa0a8416484150ad6012435680530b5e0dcc04c8b1700460cfa090c04703ee0b7c02985af042a183c36c8bc313d22b5c0e785e7138200ac07385930d5a167420883730a26048420a824b0fae07743ae8d4f08720114099840b1d0a10a2099c4ff13f612dc50e81330aae1cac6004429881614f42758cae86e7183c10a802b03fa0a840768373082a1f5c3ee875d0ed600f41348cea86e70a84076802b042a183c2b58099023a17641e28aee8133012404a809915de10cc134876916821f543cb81f1060a10b216fc2150c1e1b6456b81cf1a820b7c356851300922bdc2b582bf067e008c219869d0e2907de02381f706e6144c16f437383ee210c4aa885d0657183c02382151a82014c11e82df039e27a4211804915ee15ac2c9859b01da00d415f81dd090a011419f87d9004624f424985cd0ff634943bd42df8c1e08546a086d917862b5c0e785e713d2167401781fd082a03b415f82de83ef210c4d64053808e07dc5a8805313410b263eb87dd0eba1dac1348c4a80a7085430786d900a614445e189e915ae073c2f38d41005603c4076859d03fa0afc242833f0fb200f420a824b0932008c21940538c1e1b6402982c5042a082456b8d41193a0cfa029cb51134624b40e782150c1e1b642f3859d0d6a214c4a482150c1e1b645e1832b01e207f410a8429070e0aec02988a083ef011c10a860f0db207dc5e18ad7039e2d444f485e71a82167442980f101da07f415f8485089e1f6401e84150496144c01184330d3a35ea0fecaf7193a34c208ec11d023609a431e82a1089d07de5a889a0808f011c4358b831cfe0e1c073804510ca0c841a080f31039027e134825d0f01011e11e831f008e0dac5a8887f011302240224047842a183c36c8047110a2d4443f81cf0d5a179c208809f03fa21d4209887b03ee125c5b68a01110d07f62c9840b0b7235ea04fc047110a027c0e78b5110fe206c43882c910f62c1c43a859308160dcc2c58cbb03fa173c3268d7a86e70dcc224c2f501b60ffe57d804486e7164c6bd864d07fd0b2602388850db2183c04f81cf0d6a277c10a832b02ea166c2ce8b5109aa0b2428b88750db21ad42c9887f103621c46bd864d06e602b41ffc045040a173c40e84cf14b50dce07d87890f1a1fcc3ae8041193a0614579865c85931b643078215008e22142f38411039e1ad419580e716da155c71c8a5d110d027e5a8887f008e221427f809f0a1a26d443a84b70816399465d81cf03fa1ab44f28cc2813f13fc10a860f0db2220c4f485e709b221ec1578b6d0ade221a023c705008e027c443874b0c46011204fc67f1105011e10a80470da2183c4e085e716a221fc0e786ad0b36027c1c386c10e0a292413dc3770a6a1234051c27b0089027e02386d10b3e206c43884690cd22834443872b11060e4c69188d71899011e382859f0bc221b429f8047059219a42398a0d110e220c05183730b261b2c05b8afd013d0dce2e7899f15e90b2629f848d0a7e011c2d1859f0bc221b43318a0d0d52028a04fc2c910cd011e43f85e1013e1d2c023409f85e217843828dcb06fe011e4438883013e011a0b1caa506e61d1a04fc4230a9621bc0b185e1013d0b2e08a897c82c71784391859f10da0cec051409f90da2fc4309859f10da00cc1df88710097165433f86df1afa26f40dd84150fba1f643d98acf0d3e1a8424f82ca808f184c2cf886d0dbe0efc4388875093214340238bf10cfe16546c381bb0d4626f432786570eee1eb416580950b11011e2cf886d0dbe21d428684990c2600cc2d7881b10e2012c11e81730c66011c2b1899d0b0d011e24c809f008e112c3278bd0808f1264302849916560b1c02386a4813f112422981bb0c1619e459588d70822082c2b6404b8b3e21b428684990c2600cc40d8871013e0e541c98de50932012c3948162813f167c43686df0a1a1264309803310e2)) (q (ReplayFast.packedGroup 6 0x94402241b183620112302cd0b008917b661b80448bcf2e3402245d58baa01122f2cb9d0089178641d804484fb09f402245d996ca011216cc2d90089175e48680448b7320a402244c9899201122cfc6f30089167656e8044806300c4022459b95b201122c5cb0b0089161e77380448b0b3af402242d785ae01122b7cd5f008915b642780448a973314022452d8c3a0112292c7fb0089146e6bb80448a17323402240f381e60112275cbcf008913665d48044899f2f0402244a18fca0112249c9f70089122e4c3804488ff305c022447392fe0112225cc15008910b64bd804488532edc0224427969601121f2ca8700890f1652d804484eb09d4022427184e20112142c28500890b4e169804484f309e402243c38cca0112145c28b008909de13b804485330a640224297852e0112033c067008901960328044878319b402242938526011214dc29b008907e60fc804485b70b6c022437383820d2e4ba80448683142c092433f86ba30ea195ca6500890b861c38a1307410ae615c85a683ff07fc02242d78b56202a031c06300890a066378044835b23fc2018930810f021c0224143880623fa042c5510a7e1534421870505aa1c7c042800f05fa0a04009408586c612dc28c81ad0ea2134c04283a10656015c0a1810307e506b626a81090a32031c07080d509a222d41fa83f9107206b476d8c2b141506b61b184d502121b042f989270b5a27440ee80450b9e0b5c170408586c602140d68a68865714642bd808b010a12dc50e8103158229241fa8eda84e709cc02242e184c2098c02b807a854f0a9c1548b7a85bf05e470f403385ca020456a821500662c62164c88f0a9e15046aa42c38c5a25ba157c1dd00d301a4022429183ce28fa146c98d116909a6148804484bb265c022424787e6134a121c905021222c211fc67f005d07ee3ad880083a71bf467041cf93e200520a0cefb008904ce0228b9d144621ca090c1a3011e0254126411d87da0fc42f240f590ca03c444e4047808a25fc1f1402f8126011c000802f0a361b640e78b6d0d5a155c2b7872b135d024e0238001005e146c1578b6d0ade3542026c699008900be000804d16a207ec307821502820934162811d0126011415f82c70496048402386d915ae179c4f4802f02ea03d42428e87026623ac491892d173a2654290858a828307ec00080470232085430786d90282179c0e986a3084e075447c8b88828301340fd8001058a04cc42189328267011c00081c1009a2d440fd82c5023a0aec0908387042a183c1f183dd0e9e1d341af89b11202050473f84e1069504764c8892909161c143a787208127085430786d91acd01360fd8001008e046410a860f0db204845a881cf0bce27a435a802f02ea024c08e823f15e61e340268413131603ec0578132809b048410a860f0db227a40ba81d30bce00bc0238119000208fc15f85ed0eda1dac3ee8247057607041c3804d082a09a427089d106960f8c1ee874d06be240a11fc1d30d421a8c32c8427094223e40ea41d3858e0b82099c4270d46091c02289d10a4223dc1af8a58823b000408e85491139047636c860f042a07ec2f3802f049a0afc09089e902ea0b1c24280450576092c0ee8093039e1ab42c98ad7070e2d4400080471ace03d42708e870e5608fc08e81d3026625b211fc8fb134a04ce1af83e4823b1494205853d0b9e3af40998a668127183c10a8047023207ec09086d90bce27a40ba811d005e073c2ce86ad15ae00044948d6701ea1384395809309020932049c4810d421a8c64e865901260a3208ec02f07120b14351824d0126109c08e81d4840b2b1c02241fb931e183c02386d9042a359c5a889a1000225a4292840b0a7a285402281fd0b9e07ec26d824283fb19943368cae83e33bf451f41d391ee359c478403383ce09a454d4001839e1ab436c800109fe00cc5b685570e56085430789e90bce039c2088a0b03871ba46a8414995020112019c2150c1e27a40008503039e1ad436c8047023214342f384150fba1e3c07d80af015a04840ba802f0b262d4401984ff131624a44b0840b026623dc4e881dd0292263a099c35f01c22c8455b84d28243183c4e040338c1e270410a860f0db200cc2f3411d8ee21212019c0010a1a140c20a87dd071600bc1c4876b0c1e070c04982c30f16000428182150c1e13fc0238119026616142ab8b6d131d000610a860f0db227a456b81cf0bce270401581750b3a00cc1c4800101ea138408e83c50b05047664e824d0ebe371c24240018c1e270401981cf0b3a1ad410a89e902ea00ac36c85e716a22b5c023811900020e240ba802b042a183c36c8121023a1d9c3b5878d0fba162407d8415015e109c4ea83c10499048636c81d307863274426830904ba1d7a000c389042a00041e281a1049232743cc81f08003085408e876700f21dac3c6879d0fba162407d84150002109c67a411d8bae070a019c033039e1ad430789c1042a27a40ba802b0db2011c08c8045023a077410281fb04920484579878d03fa03ec05680af13a220e20fec17500561244240411d8066073c2ce85930c1e270410a89e902ea00ac36c85e716a22b5c0238119064e052424880f50902092464e811d198d0526307823d02660a84163876b0fba10542118499006a2a9c34f411d839e166c356860f138208544f481750056) (q (ReplayFast.packedGroup 6 0x38403886891e1e0774444888f147e023e21283fb1a72225a038cd1100d32244446806907021c7403480530cd62282034c8a710862234034888f114e014c13789a90a262f5c3aa4069914a229c03489a90a263374421809710ca144443288a700e2108c1378053114218044488209011e024c0cd8e06812f01a41378053114218044d4851319ba210c0388423023234e401983fb080e14fc4448a3f055e30d2049c89104de1b54172889d03ea014c4508893103e219407a8ee3033e3d042228128811f229c038881f04de014c45086011122224c382820905ca1b543748517052a2d742698207025e0fec2428817147e02b46e6407184de22441728897006e143424c8071113a1ba4047886517423b6a047c499033e1622038c8970a1a09bc02988a10c02224410485950daa07d45b1822306de34241fe8d5b18e101a6029826f018e01c445389a90a2633745eb888f13a207744ab806908bd01c61378053114222441c089d511260c341848def0d622aec5a9810a80a7014c06380710c9a02c4453808f111a21145f2408f80e20f041e18c350972014c44884e90d4e0bcc2d2870f011209dc1c784cf06fa076c1c383331be6061c105888f077a023c192407180a622440388093111a038435380890656097c5314093912201c44478053018e2744172830903ba0e0442284d102962d72047c0e10d4e03d426482f30b4a128433a86e90d9d01c6029889100e2023c049888d09d2038435382ef0b9e172c26484e90112259c12c86ce812722a42cc8e34811f014c063808f112101c602980c7112201c4047c5a30b4a1a9c4468a7d16b901c62638c0c80a7014c0a0888c80a70724444826f00a6211438280b10b321efc22f88a517e6168c447864b0cf2024a029c81f1126224413781c91112027c447860f0daa14ec2df88a5152a17840b6872300e212dc6068593022a1134143851500a6125a038c723103e224c448826f1112027c4478301113a01c408c836d183e1f040d74071952a05b430786d500e211346b9811480e305b46c582c500e20a1c04b808f07362a343ed86a3197e09343e187c903ca19642ed8bf7104a36a43ba45bf912207244448dfb1149117621e82f70e161bac1f2837908ba16fc05f8ac8813f183c36a89d51846085400c8e7f0712077c0f2809f19d2113a336c9d5042a027a29dc891114e1c1445286970a9a28e41c384cf0916174a0e4c891028222340e4838105810726452853b111e05044468201112209bc44985e10582362c3368865100e03945ed8d8b1126207c44b8037092e2d1c44e80cb0e322a5c38e86ad0df60c1c32c8c310392273a336c42d18d6205a313c4990a1a10ca2f0c8a90b322bb22d9c2870ef5157600280cc8a77207c4488141111a224c160838109f60064454838713ce1c2c267820102b3205c032c2ff06ee0de4139815902aa022c24582d900ca0a6a160c201114e01a45ae426f8d521acc446889116ae0b0444481dd0d6622342d988a7108a09bc4508de71149144e3138f0888af17a435f426f84de1acc44680b70be2175c2ae85250a1619344538845186a136c550871711521bd42fa834c858322440ee86b3111a08f44ab88a5058a18a444b81e51126207c160811900920db45cb8457060a032451c8a951d0e0a944e444578416144c4498ae11922039c29d888f0bd2115a160c6b3111a08f44ab826f0cda0b042cc85e108bd0b06359888d0582229a336c1e503be224c40f87810b5302b440b426f91221acc44680811126207c0e385a90b3e222417e88a50c420b14137827703b6082c1188b970492223c4ab868d0c521b2444b8845009219b2137c1dd0b3e222445286210d66223427388a104de1c144d486c917d21afa137c8a7108a09ba364c9a910ad1b16385870f115230d40138dd71a3d1afe346888e8d67224435988890d6f0a042cf86a68d6722444528605047a1acc59481dd0d52050430b88a08d670bc418980e101b61a9c1b584e304ee3082354c8a70b67210c22f85c50bc216ca353c0e101b613d465d4699896e302a348c3a30e161d34633874116ea15c4239468d8bea17cc454802711391a2e6168c33034518de16286210bf22d64153863700f21a32344c36114490b9e0ef82e7060d193e1c3839d1706223a1cac39503490a0e0178ebb1555091630086d50cfe384425a81bb042639e454782c7048a193c32b88f305061dea336c09f13a9138627089628a1f353c6f8820d0ed21f74287804916622b6c16384191762232210cc6f70922157c3368ad2839b0204288895b0d1603e42ad81bb055210dc46280790eba25f440881cd04321a22345c53917ee0204288895b0eee1de421b467786960bdc348467381f2156c336cea112f919ae32a88a48cd3197418984d28293139c0a4466786d627d40fc8a090c610ba61398292859b0b9448c41f581ee07d213ac2750115042e0f381e303d61654300808119360ba45fb875d0f5e20343cf810b07920f2c6e980950599042e345810b0bc518e6009863884f316ac13c864a8cc7198c3fe4665878a04dc44a466387ee0fcc0708d388cc306743f1465d83f2136a323c6c50bb2136a31ec3c509b518e6008863189ea2072317c0e11975189e2e2845e8c470c4c0fc84db1c5d187613b892683fb07e41f9404583fa011212cc2590089182e533804484a3) (ReplayFast.packedGroup 6 0x219407a81930681025e04b80b10d9a12e425d85d9102d02c605b8457071e1b3c04cc2ff102d025e02c800f0e1a1c3c049c545186902463a6870b0dce1a4202cc00901021b4c36a86d9111a22a44478c2700d23252007c5af0012016444b80930bda003c444815b0b22223404c83c1186a12e438780b10122025a058c059112e0264452861f0c9a126434f867909ba024c00485ed078230d478c800f111214342d783bf103e0e8c607889d083a02c42f880b705d902c624c869f054619ec1b78d7f00362eec15a895d179a34b204cc009001e22242c8888d02b6024c02c88970b5e023c2eb80910e160e8c0ac4091914a1264306850d0e220024449881f115215f437b8a8f093631dc33f84831596336c32886a3189a219429c819d01221f4470284050c4d003e04980090132023c007888d00d22ca204cc059112e189411e8093001217b42868893103e19341e088a5186a126434f86790132361c45483a308ba303c4478b071139026604980090bda0f0461a870f0972025e22b80b70699003e0498059112e0024007808f012e223c1ac834b04fa29bc1ed82e8812f0464312850d1126207c172881709b602b417f80d5017a02cc0f281df160e0854699408f998609dc17e896719720b6c149400f8126016444b8865001e023c4478097019203a4570408f90ca0124312808f0416093415d829304ee205a047c2f7102e09dc5e5400f90ca00240498059112e003c05682ff012e223c1ce8099041602c405d80b9011d026602486250a1a00241df8893103e093412581e51d0e077c3d780cb013201bc0cb82cf1ade05dc094409981321212065c2bf1149026673a866f09c22caa04bc0490c4a14342d78009077e224c40f8d4f19ca025c74381df0f86032c1268b7b165e0a841cc844f0dee0262065c215119202dc0fb4097912626dc08988c9058e2292049c059112e002444981dd040213a42738889102e223426d80ad05fe024c04b838707460e741d0864f1152223c0468b4301662dec2b188651a9e232204bc059112e0774100888909ce205c274888d0012024c17f862509b6025c05e888f06b20404535844b0d760f9205ec81f05ca229405982151cfe277c11f828e8167115c05b83b10d8a1b3a04bc059112e0774100888909ce205c274888d0012024c05686250a1a16bc449881f10ca26dc08980490576082c04b80cb0162223c1b4820d19ca0f740f688c903261f547218d2d080902c617f84db087a02c408680bf0a4e0de44b384d281630bfc26d8a4f069e252c378840d0a4e134a04bc113041626dc14f850d00120efc40f89d115c237dc625888f03b2039c0b580fd180a2b4c454409385fe002406380d5017602e44e88865111e044c1ce820b011f29241a7405980b21334063808f1626102c041809310ca144400483bf103e025c45486f712b602c40ee820109d2139c4448817111a183c625864f13a20c2c10c888f0d6a08dc44e40b1811e2c4c04988650a22102c00483bf103e173c2e885930bfa18b445288891c5208fc33f8c4b094e25f204bc0090e160e8c26780bd102d023e004864d07820f0c61a852f0a6a14cc04b4083897212ec0a4881680b3102c004805909ce052466185350c9a2eac45482fd15d10166388840b011e145c049800900b2155429785350a66020c3268097975622a41d18a4906ea1d1c14582b30c51020e041888d0892205a041cb13113a102c0048ac5111e009c04188a911122ba43658e4e80b31c44205808f0a2e2274261809300120f04238847b0c92205c04b820109d2222444682ff0c9e01644528083111e303415688a8810703d473f405989d2080404186bd0d8616f41bc8377087e2c9c142805903ae0dea04bc3c10c92102c2e7850b0d861b2c3168889012e0ffc44640978012193c14d837902aa11ca047c08f09a5024e205871100e234e4047c4b9097615540a48f3a80e3102c06a8817029209dc4a7406981b6205a029c4b90c8d002604788a700a6228433580690c0a22441808053114209bc449881f155607740388b2910ca1a9c0e38277012622a43858bf3099e223c1b5838712be08f4046800881271314047c843112201a404988a70c0a023c07086a706260c4404b836b08be179c12a82d6812f01a404988a7011e224435384c70c0a0c441898b5d0e060b5c2d583350d9d023e4488093011e21940cf851100d2229c137805311421804449881f05e226a459482810ade2f5c0ee888911522aac51f843b08de2d742c18f070c6a3132047c069114e014c450826f0d123c3c444888f13522ca40f881dd011d024e034809710ca038431e8092812f025c034889105e209bc02988a10c02224c40f81190a2202c431e831b050215bc5eb81dd111222a455586f71c56194c32d87771e0e1f1c3a440b19122067c288806900a6228413785950daa224c06386a7024a04ac0e3827701620c7c2d88889192200f40598bf3115102ce37b8d171c5603ac4b180b319d902c644880690d4e09dc0e38511033e031c095860506260464178830100a622841378893103e223c1b5823d01621c3c267837d070e061c54e82d90012193414940b1912201a435380db05e209bc30e86f50e1622a46a288a4812f01a444882f100a609bc294864701262194288819f0b06156c454870b17ae1764353856e812701a402988a104de))))) (q (q (q (ReplayFast.packedGroup 6 0x11a05dc40b1552035425d8d388173014409e40b39a6e1212058c5490011026611782711795025e0d48dce8123124c72440858a020dba03bc551001101a60ee805996020022026c56f06d612ac353404b81c60022013c0091602077430b400f877e0d8c50c88ac8013003c0048888801f012c02c888c8013003c450804d114e229401380091bcd009e0f4861680130024025881f001e2284452804d114e195430981e1004e22a444683bf11260e0c78b87b904ee16a43af404d804e01dc45440278096223400788a1114a184c0048893103e1c8c302805906a20d7c444888f10ca2fc40138173113a01344538843022e144419d88971866126424e88a31859013600788a11c262292025c009010a229c421806911521c8c0488865001e012c4ab8889114222943098893103e1444122804d113a0cf444b8633022630cc24c849d041610446bc869e809b207c449804b1112229400788a101222194288824512ae02043098611009a1abc37f8adf1726195c24e80ef1b12105a026c085009a223c53c8387012710f45ae409180120214453804d0b3a223a042c00f0096255c44488a10c2e2292026c00f11422294025895711120134042800900d221940258889001e228445289570506224c40f88a9004e2274421833b112e143c0894085914a012c444800f1142255c14184571632031c04288a9004e227425b85191c26229c421853f044238ba042c04b1112003c45088a512ae013403bc00900d31c043a581b0809b185c453404b8012012c432806d06c6223c034827d009a11fc0e08a6f0afa09cc3858be7099e0262026c38707460e841eb89530afa039c02640698012012c432806d111e05f44548027010a2272025c8a50012003c450861300963d040f586b505ca16dc447865500ee229a025c0091126012c1c383a3073a0244454888f004e0b94170889d08ae12dc28a827f0dee0dc2025c04b00d102464528009001e08f404088a10c260efc449881f070e0e8c1ce83a11152223c0468027022e074c07c82e505c22dec4a9889d01ce03a425b8c0b112e126403086570ef6085c4e74069914a002400788a106ea2924139806910861a444538e13115101a64528009001e0dd404886c700d2223c0518a49047a228430983bf1126207c2888b5d134e195478c807117563b3438e88a9060a20c40d28c3f04b5024600488a5001e2284574837911521c1470988a6810719f423e406986ea09cc0ad82f706ae01dc574814480970464004804b10c60bdc1ab80771ca2056c114814514ea02fc0df404b80960bfc17e88168097223c03486bb0d1a0ddc13980a301062d7428888a5001e2284309868d0b2a26f41728119001208f41df881f0caa012c45486e9113a03d458883531bcd012e452800f1142184c00483bf1126009c6c3804a81072294004800f02b622843098595137a08f41df881f1086319c45380830caa22a4714867f072901a608c8a05111e01a404888a9004e227425b851509ee14dc50b854509150246004874d129a0242034c88f114a002400788a10c26144403488a90e1607cc453865500e2024c41881350e39024e4528009001e2f9c051827311421c2c0f988a70caa3c6411e8613077e224c40f81a50cf2058c3a38aa50aee285c61a808b015a11a40468b1a80e30a9c350829f05422dea034c119140a223c4528009001e08f44508613077e207c3918027022e123c44e84b709fa13dc20885171afa225c24c8e7100c21954453870510a1018659f895d0d490166004835d168901362908363180d00961fd8c5505f1003e00788a70e0a002402686970a9a00941ea84cf0916205a012c0251112003c453870500122d742d1854d0d2e13ac40b84db089222343df82ff09163c9c367864f0d7d0096160800f914a025c0048059001e0e74012845d15450166034800f8012056c100806100b2003c038864d052609cc6338cdf01071d345ba4069911e025c02c800f0012222411f88a90e9a01a40384061812e0164007800900e219343898061004a01a4100815b0b222b2c149827318ce2dd401888a9070e38a2034c88f0c9a181c0048889042a00bc11f86790d3622a41bf82490e160e8c61786bd03ba133c03480350b95009603080710cb2194432680970c0e01640078711001231b41b9839d016222a4432843d111238a463b83a702f2020c012829b08e6055c04940838aae224c40f80b280c301c432c86510c9a025c3038059001e1c440048893103e1d344548e2918ee0e1c2ab81790106223c1b98865016222241d38061016707742738817015a02e444e8565157e093c4e7406180121d3445485570106223c17b8607004a0a6c14c847307b217543e08e3c804b2224004837310ca336444685571126207c03080b3015a02e444e85650eea14e455f89cf03da3a1c641803d004902e628a89d8816700240478816816308040ad8357052609cc0a2408380120c7c11f802711122274100815b0b2212dc28a829304e6319c23f80e5006e287410e8a05149101c604b860700b2003c00483bf103e01c43a688a90dee38a433f8c770d4205e41508257047e0692038c071175622a2038c0970c0e016400780090e160e8c6178c6d099e22744478069112e2d8c4d98865038211fc6bd8ae3111101a6447889d0012102c28f808309a6031c03480710062) (ReplayFast.packedGroup 6 0xe1c1c6891b05ee0d0a195c3bf0c2606b2158c46b0445091e0fe8d6882a7054c050c3bf01420dc442140a18a9a3c2429f85c5014107c61e6828083930bcc6c9415393460edc19588c7076a25ac0a981f101c23c3c48d8491039226420f8c1c91322038429e8523077e0bc445f8d1100a63c3c0ee8d030cd2246c2a2824701fe122c1fd838d0d5636442dd83b10c9a0ac20e4c0e1096e34e41fd8d1103e207246814153876a0cac46389a3110a054c05843cd899e1a9a0a9c511033e0f34501838d123614444b5895510ba264428b84b70de226b4122868f031a138c0a943cd833e30e44d643b580960cac46383b5110a0efc64981dd1a8626b21dac42301c20f342908d07076a188c59443cd81c23bcc48d849113220ef628c84b71c5d0cae11e83b906c228cc1c683bd079a0aec19382810d4e1adc1958d4508b21bd410b43bd910a067c05843b99d5228b435343b79346180430d86b7118d0ed617880e11a060c621d4c2850751091e29e852101c2004c00883f7048d0ece17682e901150d1631c893e84bb0a2c1448c5e831b1a640c687b0844b0ff43bd41db8402142c29280df1889041613b81db06f9029e112852300ae097413081051bbe029c1a243ad853210f200bc021002e08ba1d5c0d911290ea614c833486fb09dc10b810106f90e9e2848b3c874707b414c833c873719e42ab833a873313e40c6c18d06a505be33c8334824305bc090439582a2146a1c0c29910a90ce60f6833886ff0b3c0b3437b85320d0a15cc1b30115076e36181da82cf0cec15c83388013059c00441ab83560022031c063001105960b2800882bb057400441b9837200220d9c1b3001106d60da800881b3036400440dd81ba00221b9c54f001105860b08008829f053c004415f82be00220a8c15100110dc6391875486df1c8c2be43538e4615ea1a0c7230d290cf63a38d5086771cf46a843398e82354219ac73f1aa10cce3a18d50864b15c46a843138e9a3542188c5f71aa10c362ba8d5086070ed46a842f9876e3542176c3ad1aa10ba61d58d5085c30ee46a842cf8ae63542160c5771aa10ad61d18d50855f0ea46a842ad8e6e354214cc3b31aa10a563a58d50851f17d46a8428b8e123542144c7071aa10a163758d5084ff1c046a841a78d16069a13ec95b086d05c636f817083ab18840ea427185ca34fa0c0c625030109be64d877e84bf1b6c25a425b8db614aa12cc28919fd095e283876084ab0a245bb412b8dc204aa127c16d0961060e36d818284731b8466442378a2220c2117c61f0c4d023e273808e84470fac60942218c2a0ce210ec1fd147108663878bb4825b1c34096409989ce026210bc2fd0bb10076015801c80a70bc402941c98be614720d7c1fd184502ce63080b28353028c1ba418b9bde34dc0c540f3880602c40fe811513b60e1c0cf8cab035203cc1df8009043a15443ab88c70402160c484855712d63a7469d41a9822a07f40d780b1033e276c6d28ca9192e0a8420183031b1611544f6856881e700242a48217035200240fe89db070e03cc67388148353085c058819f03fa0f3c1e582a1070e01dc0d4895510ba1c8c10c838b0392100a10bc009042e06a42a4821d9aa207f40cf83cb070e0e3403b821998b6246a10bc077134631746a8420787820f0c31c41fd80ee002407983810a9621ca04fc09f0011062e7448da5031507de015802d165e20ba0fac4551b16369469b85b283e7126430f82010b72009440c41ed8e1635420ecc30d08860c1a0e4c30317b6113411c8c22825b028c09641c788d611b42dd41bf897a054a0d7c0b1035225241c0811913b6067c28883870012100c54a88b3040203cc0d785250a1614b457c8638835f18b446c85f083530efc1808ec70caa06b20cdca091029062e43b82bd0ef5061e1af84aa82fb3b5c004417997d6192a0b1cbf9001105662a1800882af07f432e84d280cf019c00441558972054e17b8d1282971bdc68240df8a820022043c8f1022a21d40a5890b02a622dc1b18009036a021c1c383a101be02e20a9c14b12160b9408a88750dee020427f8153070e277c4a98b4303a2135c4b041538012027c2578e950a9e2c320a5c11510ea3b4c4b0850306e5045628880b08203054c004409f8a920bc417f82fd10721f2c1f482f7116a040444a809f1aa213ec2e9409f85fa0bfc08a880305c60bc441c8101112a0bdc45a80150d9a1c8c04087cb07d20fcc06f8d390ba6134c3fe838109fe3914103809f0c6d040617e82ff022a200c178883905ee22d43e583e907e61b3436386c101be34e42e984d30ffa13fc28c8625104212446a883a3002a12642c0855705be15643a386790d461a7c15f8100822b0bc417f82fd10720bdc45a83f30d9a0b8c365823d01be34e42e984d30ffa13fc28c88210922354408a87cb07d20fcc1c08e451b4a1c64183871d0df2077432685cf102a3a2400c87ab10ed045644a83a3010d00060b88001022a1ca45c1411599a211d475086870d5a0454398414581021b7c474413d8102329a097c99b14ee152c004405989d20162095c41319e5042e25b85171cc9041e04082df133a35ba080c65909dd03f645b8df9117903d6612837d06ea062c69040ef822a05e40d240e581be0022071c2010c51036e2228126819706745dd812a817b077c10689d119aa2cba023c387020e)) (q (ReplayFast.packedGroup 6 0xf5408c804d01e624041ea8285016207b40298299075a1b3c1bc84cf07f2065405f8e83069e077410581b702260e8c4b58699073d01360268932819f025c31d80b107aa007408c80cf00960bf41e283d109e9033e288819f02320db4067828507aa03cc08c81ed034e0e041688299075a039c1bc812902022c9c01c80490c7223c4252840709da1ec2067c0f307aa23a40d3808d019e19540a140cf8a2203cc476861b033e07840678ecd03d2060678c8589134e0ac46cc40cf8a22067c64b861b01e601246fb812901d206040f48762812f025c433822901c23aa431e82f1019e368a114c63b0162025c463801d10ce245c114818b83da0a6417b8b7f031508a645688af06ca22cc41181b3116e1c6428682290e3a1bec37c83890716196c722877a8367061c072852303660bfc40141b3836631cc0d3418b853210f41b98c7a812f18ec04b888504a60384787818a874b0a3c1d8848884a7255442e801d120207f40f3861b04a5025e31d8097074a0ea402583c50c620f460f6829902a237f21d4c0971de60e9604b863b0cce025c0c5c2f1003a03840298b05019e179468882f103da03840ab88b5147a198c28c828f143e208204bc63b0162007404b801d19160bdc04fc29903da0eb41bc83730202311204bc09f012e21aa04fc09f036603940c381a7011a018c00481510f960fa441c88b503fa062a0d9c1b3034d0e4600e8613064d0ce6147828906220cd2192c2b507c611cc192833886fb0ad41d2437b86b207e21a3c5b105f907c60ff856f0d4e07c40f68277042e0be422c82d905250c5e0fe8de685fb012c2b7425d8cf20cf2114c1fd0031069e1a181a682730a14114813884871b5c36c824281bb037450c831c83a70a6426741a981e606b46a188f0834f0c0c04540978c3607f40f380f31ba221c440d8096833707b41d4418783da00f20b7c1ed007a054441c416183ce185a0aec38702dd056614282f705320b441a380e7041604aa07cc2f706f502e61c380b90765007600e88fb01f207f403b89a316a6037c1b98c5f075a03e40f6803d01be0dcc0ac8915003a23ec0fe894910a60e1c00c40f981f20574282807706dd03e649680f9037206ac0458473036a01dc00e83a104e60f7c1ba815102be0a5c0b08369087a10a43384161884e205207cc15d125a01dc4d1859b01f20e841e880df06e6317c03180a318060a5a0aec92d06e6097415a84cf01be05662458814826f06e40d5808b04e605841ba40f9925a0f8c06f837308e6317c0a781a881d7056c1ab83dc81a71444625876b0faa2b841178df701d610140d3846f1b0d026e320863f0d2500f617e837c803b281c1e2809b102a00f4496801d13461c140a8815907a637f204dc31705ea205200ec01d10fe026c0698815007a061c496409b803a21fc01e81371259007601e892d03360d744608bd3007a24b40cd8351122a1b640ae8387003a026c37b8af10cf226845ec853d0a8a2eac62f864d0259026e01e892d056a057200ec15d007a24b415a803d125a066c1a889150a2205741c386d906ba23044a488530dee045c57880f91342074c66d8d890a72312c73a8d410136083400e432d8dee156c175415d816200f44968391065a053c0a8847307c605741e28814874b0bc4181834308e6022c0dc83e2865b0cb401e892d03360d744608351122a2684248823f131617cc17883751bfa146c1398beb0d860d04278433383da0ccc19a81c3073d0e46388839106de0bc40f68379099e054440a43918a7a151462f82f1095d0d265cf814f01150cc636c8bde865b0bc40f6837883f30e440d581b908e60e920cdc9f503f2066a177c1b901150b861ef83e105a6319a168c28505320d2209cc2e1068d00f601e81ff00960cb418d83d510fd00f602583c5102a0efc025863d007a0bd4504804d019f054452783950272037c2698aad1c5d00f6779804b078a0bbc318863d007a037c2698e2f072a2ab201ecef310fe02c40cf851100960f141778631015a0c5c46082d10602214c20185171316054451380e7066204a40928e75007a033c3c2837903da1fa456944038a4e04340a88a1a868707b417c83da860707b4181834287ef0c4409641598e423ab42e2815918bd0f6e0a7837887b323a43fc886a81f71f5c3ee8d150f1e03ea175c95b05d501e64ad84b7141613dc2ab872b1d42231403c84a31022108c01b8c5283e307b40f84181809203a407680f10496060420788c884b303c407389550646085412c87d713221a6420c8b2b12d50f5e326829a87ab0bc407983cd85fe0bf441c43c9925203cc47b422f809208ba1dbc28f06220a240bc85a0876b0a242064093855e024a1a1c27306ed0cae30f896b0c0e1884463861301c6268a12bc2f704523b0c7254239945a33f20a9c0630742133c43982ff02a22e7a053c3e707be06e41d040a183720f7202dc153014221744aa89a3120207f40798885065635a448d83b5118e04241ad805b0686165405382570e5208e2053c35b12d6015c6f5842d10e5016e48080f3110a07f442e8955065635a448d83b5118e0d6c08486d307960f240c980951306016c2ca8dd3076e25ac21a81dd014e21ca1dbcb0904ae159c4e343b581e607f40f38252812f076472f843480b717a40fe83c9057603cc1ad822d00b6014413081dd012d0dc635a8e5e8687) (ReplayFast.packedGroup 6 0x79c6f8861703ce254403d82bb08e603b4124887d198205a448c80431191024608c811b050a0abc0f682f7158a069c0dc809082371444193865515fe048c0f581e300f607dc04083bf0576056c23986a1115e05a4153811a815f008400e832702c202ba08fc15f06e902be02680af06ae062a057c01d0042013c0268327015e048c0ee81190e220da40ad811f00c60a6c13480a316cd048e32a86130269047e00e80b1009a0efc010818702b619543098aff0e22069c17182ff1e8204d40ee81e3023e022c139856d0526019c2318670823f061c0b488b501021444038811b821206747034109889e0422076c2db05ee069a057c82306ae07da049c14f05b60604239404f8042013400e804f012623fc30d83bf015d024e0f380930c2e220a049c1e70c2e06d41df834b012502e606a8838815f19540f0861703d223b44158de70706061c3dc875f015a20e2049c91900660dcc32183f701be32ba019c1e70c3600ca027c021009a02c400e804f0126219c0ad807b856a01ec1ee4093864e19540da832701260ad40d983dd116e0aec26e4093836a024a04fc2b508fd024e23f80f907660dcc25480630e89013e026804f03da0ad40c3837301260bfc40e409384f60de203dc2b5026d013e026836300730dcc15a818701be122c4014021809a00740108039009e01ec0258a091b7901ee1a8891b135a012c31e83c510e60bd418d81dd05060e92027c02100720134463835d047100e6026829506f9008600e81f1009a008401c804f0126246a027c901110a37c430d895510ba0efc5b88d4f017a322201cc1f1009a231c01c891b050a0abc1ab8ae701d606ac0dc808b174a04e201cc01d03e224040588021110a0e444d6804f00f621744aa8499013e144404080af165e254c44f820b054a0e1c484885d032e048c5ae876b086200e463c40af8932144408d8588813f14441728f4113a208dc04f8127165e254c44f82a50775027e0f180f101d21d743eb85890832047c218407b918e25ac2f781b70275013e0f88901003a008444280b10a2202041728f41009a0e444d688c702b6255442e83bf0b2a26f40278423007e01ec4c884b7013e07740f180af060a03b444f81c911320b7c6b740af815e0674227812710c22cba04fc1c3084600dc24c85950a2202044de82e51e82274403781c90b1101be073811b1629013e2ca8511010226f41728f410346078c04f80c90eba1dbc07681c9017204a4037804e839306740cb810881db03b408d80b8813f1444057819d089e027a0d1c2e51e82308c5558a3f0cae0e1420087d30f7902e61728f410a22078c05783051c0e2262057c1251c0e113a010c04d03e2240400e81b501ca02e4463861b0042246c157858a804307c4026890101ca02e4463801d039226b40f3861b0232255442e80b113a20a0c010863312d6005c01d80af02772cbc1058b5d01ef0a3c09d831108cd02be19180af02ea09240668af30f0d00ee5bd87df12a5008607280b9118e02040f389ad0506186c4e881b506e6255442e83bf0a462e44111820b041a084411089910a0600845ae8039851e0a2409d83110b420cf42088e608043079c08c80e7015e03dc09f87810072008401d8b311b2e068c34e858884430a3c3d8841b055a0b3c2d0813b1969072600e81f11202013407280b9118e08840e4833916b9088e1c382ed05d2254c59c8b6e84430dec48d81e70c360464019c425006502e60da806d06c611fc05c891a83e301340d8c29504fe06c20e4c2b5009906de07380f10d3226420cdc0e701e21a6447b419583560bba0c0c3b303560f820a7c3df07ce06e41d940a1856a07b414283571c962b1417b814f069228bc0504109900a09543a440dd877e037207cc0e51531036e17983f2813f144411b80da812b21b407988e880af118c02ac2ff0729013603b805700aa02540798901009a08f404f8a330771027e02b8119012a0154079890107aa013418f81f080ab0154193409787aa03cc04f4055812a02c400e8057033e0f540798119009a195428886130eae0d1c0f681870686069c18182d900aa0a140cd83ad012e169c4788ecd045a17bc132405582320134058801d06ce015470d823b03ba2d8202ac6130a221954147809711e23b342f7805513e5025e24c8d6f07361a7a02bc095009a02c400e8097064e22140c0891b0212140c1ad861310ba244c072890103fa03e40ca896b086a148c02b8a9903ba377412882b8832b056448d4181910a255442e8913120207f40d789d503d6078c3c08187015a21ca04bc327012a02c4026801d012e0c5c2c7886a812f0c5c30986550302244c04b88f08303195448988ed10563c64110890903320f1c22a8938812b0254193416d81be0d1209acbc9026a2f120a1c29b0526018c2d6858c812b02c400e8933009a0254419823d028605ae32a8f190c2614446cc8ecd134e008c1118181092a06740cb84870d49050e058801d0caa184c48f88330203126415184990caa3c6430985110b1236644d3819d032e0892067c1c91c1e0c6a04ac23d10de02540ff80dc812b0c9c499875711d6195411e886f0486184c41980971246137424c89090d3e025433c80bf0336241205fc2e500e2068c0b6816b0651025e0c380e50a46136c256404d80ee025c02688b101e604bc456404d819e025c49980f31202))) (q (q (ReplayFast.packedGroup 6 0x8437b864d001200cc459802902b6241c01086d3003a0fc41f583ef147e077435c829305ca09dc0134033920e0084369801d08a2111c1f883eb000e000c41b83ef0c361ae41728a7b00d223b2014c90700421b4c1f883ef0d720b942cf802791da0a04006c04b061d002603b800d00120efc0588021003a1b4c288814d10ba05f448080290c36079c7838033048a319451f846f004e114c37f855b0cbe1fcc13e4027803a31942ca8df101620084030895b13ae1a142f18d050426083c1378485004e1d7a019c0b1003a00a430d8009029a00340be89010a2200840f38f0710ba1b4c18f83bf012200cc37f84650ce5024600e861b0162144401081c70b0235242ab89910f6225ac02483fd086500ce00e802900120534006817d1202079c1df80610066020e31a848880c30074358811113b900ce3bb80b1003a186c28880211e0e2174369895b04fa1dec2ab855f19ee264439687b1054226dc4b540298012053400681190036231a013c3711e81006e1ab839d01da03aa006c0090162008400e86d30a22006c42e891b004e24041728f410052186c0f38df1009e39d412c800c8053007400d88c702b600a42ca860102a613640518b5c8053002400d891b118e056c0138901004202c400e81170922264442e83bf02a62d740c089ad014625ac309849912120a5c0ce864d00c1009e02583c505e221cc1ca84888037009c00d8033005101e666988af06ba23a2019c823067e20aa014c3bf0012009c00d80b10a2205a200dc009077e07dc00d81371231006e00d80ef05ca008437b801d0da602c42ca86b90a2202d47a081171756269c03c865b01d22f0c259889f04361dea00dc01b003a008405882e51e82045c3698029006601e600e802101621bdc5d589a70cb60732019c0b10042001407480dd0726254a014c01d004202c41728f410dee14443698bab134e196c0e6832d019203a43bb81250cc2254a00dc01d004202c41728f41022e124437b85110da6184c32a8abb0936336c0418123060a078c00d4027877e002401380790162144442c8168804f0084004801d0162186c28881e71be207dc09189191e0e013a00dc0b10a22008400d80e9024a254c093819d004d006e00e85971bc616d2007c1ab037211cc1d0808b04e6047c14b4009801203e40bf800980ee00a41df80091036221400780ef1105003e010800910da02c4014888509220074300881b0db6051410a886b06423afc1e28c5103ba207451f8425049602b420a801b01f5002601480210db602c40da80e5001202440998491001e00cc17288c713220d8c23f8519070e2e52007c0e5036a22b400788f70a3212dc65e8146826702c40b8802080670efc0fb80ef064d0026014801d0012246c099803312010026014801d0162008407283bf028a05bc2488c51082200241af8a090cc9002607280b1004223dc28c84b702521aec0044145803a079c55580330caa2462014c0290cee03e61ce843d02ad00a603b8029012203e40fb882a81f300840148091028a03e4442886d10d60084058849110f600740c088750c321434441808380421bdc058801d0caa126424d807119b6041c041869e830302c4026802081f3008401480b101f205c60b588ae81f303940588021092205340c7899101f20ef20b5c36f05a9011e06c881c805302c4010801d0c36011c014802d105e206c76584911056212c0268234808f011c44281371105055e1b980df0919011e0c5801d0c3602c401086d3077e06d4023891b132204cc0728519096e17cc026890112d60b94286812913ba2e440b88411070a084459587670f75011e0c5801d004206040588021008e05ac27f850d02ae23c402688f682d70efc0b4c0210dee02c4369801d0e322eac4d383830cb61eec3db816b0ec901e600e80210dee186c32a8abb19b6078478c8168808f02c40108301026e011c2868087009a263a023c137036a008437b801d1756269c32d80b100421b4c4c7836f0a3217cc0e8804700f1062e00e80b10042124448d81819c262462004c03d10720f340a88b9f00c600220bfc1b5069505be474835f19a500260dc800882d7156c13e41699d36008400e87a904da1d920a9c06702a5055e070835f1446055c18e412f891604b41c3812e82c31c3410b406b858e01aa0a9cdf502a5053e06c8872829b04dc193413b84e61ce41d78b2706e904e606c88b481df007401086d30c26195437b85950cfe38a40778c76826f007432a81359756008205ac2e500421bdc00e86d30b2a1ae45d589a70cb60cb417585391a4602d42a98729065104be33c8af0825314c408dc39909e5044601086fd02210406045827306e903e61b180f881371a4c04d8547056e0d0207cc1b501f103b612b819481bb2f0c074821f113e0e5a027c6d305ca02f46a7817e809b037c0c6402787261112010c0dd003a00840278027009a013c02581ed056a37f40a8814d16510376026804f015f0c541ae812e81230efc6c68091067e219a048ce7701b9013e05880210122013c00e804d015e03b40f6816f158903b647f86130caa078411e811906d223a409e861311da20ac1df807b05760b6c2398cc10d421a940d38169093e0b8c3fa82a9021102be00e80b1009a0084027809111fe184c32a88ed10560efc080816a8123013c00e8021009a02c405783910122) (ReplayFast.packedGroup 6 0xa5c04e813e8137021c05b853d013632d408881b2813702dc02e80ef0172058443980ef05fe026a043c491132212dc2f9807912d614344d6832b0932021c06a8873020a37d40aa40878a3212dc2698c570251013e164804f016101be0e28326809f006c1b7806f036a12440c0837301be013c45d80551041013e0c084db034614642f980790236013c1fa406f85aa01ba03ec50d010d01be003813b01ca124437b8081016e0dcc06f805d0bfa07dc037898f12c222f445d8cdb0a1a05cc31a849b020e11f2037c4b70a3217cc08d84d30bd61394075812c80bb03b40938110809f035428c85f302062dac06f813f06a601f402e401b800e06fc48d885d135a2214195801b03ba068c4e888c70192311c027401b935a221409d811512d6001c195885d12360efc0db88c702e602f46a780b10922045c619801b1322104461684b70be601bc73a41c98e1e05520dfcc03000e06fc0d181c8838b295c22041bf800e06dc0df81c501d60726058830106d2071e1b7800f0b35071637b80b713ca02e20dfc0b7024e05f407641b782de0504093817d81be0442053c36f014d008606f84e4800f001c010817d0bd202dc00e80528367037405c417d800e05f401040d38bd202dc210841f046619141a040039832000a00dc01b01a506a60ed8002811f023c0014025804a000a05dc0bb0005042e08580028133026400141a38402000a0d0ca150005066e1ff800281af035c001418f89d2000a0bdc01b02f506362eb80028317142c0014045808a000a0c4c01b03f50606273800282e33994001416f8b72000a0b4c60b000505561c78002829b099c00140a98152000a0a4cb130005051e1618002828b006c13841418be2000a05bc0b7000504f62ee8002827718a400141378292000a09ac587000504ce4b38002825f161400141278a4a000a092cd1d0005048e4618002823f1fbc0014111881a000a082c4a1000503ee523800281df0f0c00140ed8b9a000a075c5c1000503a62e1800281c7006c0f740dd8782000a06dc5c7000503462e48002819f172c00140b98b9e000a057c5d1000502b62d18002814b102400140338816000a013c62d000500860038021120200cc01380028067000c475803301a222b441585e9016e06b476281550c162c4c47880b10da61bdc66d84dd0a1a17e4328849b0d061ddc0d08908812306241a94033800623ac43583d50bd202dc0198155115a081c0d68ec51626188447881a90092077412685cf0416259c5be810509b500860038677004101a612e8d4c80530b5c1a085a08043000c01080278bd202dc17b81ed03a601a436740218042000c01388f110d6218c45685e9016e0e7421e8029083a04ec1a085a10416044c0ee81550c1639a2014c1bf08b5008647f8021000617a405b839d087a23c401482ab11ed00a60df83731889008600185e9016e2c4c0aa860a800f001c010890100522212044c003016e173c1db840c8053000c07080888043000c0148021000e08140484075800613a407083610b7201d406d83188123000c2fd80908053008400380290006024614780b700a500a6010800700060504014862e80a7000c178814100a61b3c31789670e1e0522010c00710d623a40528091016202b4478828f11d607b401088ad035a1d5c2fc8679066a0cec17c83cd00060a3c05b8187098202bc2bc402191e2143411e80210359024604880b0814b02941e68003051e02dc0f682b50d9e133c03440b585160a2462240af8006039405b84b70a322d7c26980df076902b6001828f162618a429183c30c16139c14580b908f1029609e88e9012202b41e680a4815b000c27388390a7a1514305812f0021029629e8003016e182c2e78ccb081a026e00180b7011e04b44b384db038a1b3a048c003016e124447b84b70a320f345af870f12ce052405c84d280f3000c05b8b130bba026a003c00700f1022622483c510e501e602c8900803b012c08c80890121001e00e800700f102260018203019e0f5418d400780060464003823d06d60222048c00309d2012c6494007800613a408c8e83000e1adc2cf889480f3000c08c80b711d60f5403c828f03da1b3c25d84b9040e20e41fb84a1068901e608c88eb11d200cc058838d1d8a3ae2019c0030be2076a00ec01d0066016602c8002809b05040014033877e23fc0588003027a23a421c8119006601344788049045e30cc24c8ce507f6016c03084d5074e149c06380df09a60524034c4bb1071018679f8c2c80b7084415f8b96809b000c147813d11d210e44158119047a02dc31485dd0336211c73a841111fa0f6423b8daf0ac20a9440240338c4210e441586f7093605cc248811719b623dc02688f1186611f4616865100d500a6601808e803b0c9c03c801d01620a3c2888003015e22b40718020803b00740584027800614f458980a50c1500762888491003a02bc47b85f30043000c45681f311e100760018629009a22f40ff88f6803716bc001400986a2282425583e8800701dc00d8003026a002200dc0030012007432a83268013008402d8932800f22c433388ac800701dc00483eb003a2554013817d11da000c00382911165001e013806d0035000e0048955004e05f4476801d08a2111c1f58007000620dc43188b30c36079c53d402780421bdc00e8009006622cc014860115fe)) (q (ReplayFast.packedGroup 6 0x16e00386d503060b2c569404d82160dcc06f804d00a70a1417b83ad03da3712026c0070dee0e74245843d1176157c63b81ce808f001c00d8033008e2214480891b118e0b9410a83311322042c06f8137029d011e0238511136a00840ab810b02ca3a8a023c01b06d200cc023804d01be04da026c053009a0ad41b980df02ae122c2314053800e1b5402980c70272036417289d107d2200c0f281df1b6a277c625802f0552113a029c10b009a0dcc06f80530512118c26d805b0d820e5202dc04f05fe1b3a029c00718c622ec1aa8c7a809f1b0c36580ad1b8901365d5864d038d011e003803311d221ac4568215008e042c06f81370019011e474807f11ee07b403d833105a60b6c1718348804314444da80470215006e01381a301f6062c09386bd0d861b2c06f8dc480330bec06b80b8802f054c14d401583460b8c3588343034e1c5c16c806307ad004605280ae801306e40d583a10201001e03b800700220052003c0070022006c00b8009051e02dc027804d1266016c06e80ef1969005e00d8011135a246c4aa885d000e0a3c0f68053118e00844b5801712661d5c0fe801902ba17e200bc28f00a6005c463405b816e0a3c02783f7022202e40ee81af0a8a318a027c4b904320724797401b800e004400d863b03fa07b414780b7030e279c1fb84db0d9e0b8c23083070222013a029c0b70282068c0b7859f00ba08641f9401b851e002400d804d83820c4c192401b809a005e00480e506e6006c010806f077e0a3c05b82b5030e016c01d83f7002e136c06f811109a500ee0fb80810232193407788e101be318c58680bf1211005e01080090a32107427f818703da07dc1478119016e0fdc02984db03ba1b3c06f82e305fe318c58688bb06160fa424c8909002e1604127803b0aae1204034405b89b60322029c28f016e022410c8f2e809b006c1b9804d01de0fda026c0df18f500861478009016e148c09e813b0196211c0c084b907ea03540b8401b851e002405b83630282068c0ad805d04d6098c25c828b00a208ac11386cf0766022c5378f2f018603041868190800f00441478009023202dc02980068023006c00480111de600844998007035a0534463821d070e316a010c6f7003600240088ef3000e278c31d400791da001a00dc0110cee0022008c01b120e25543698021123e0e3400888b3009a26ac476404d80120096070804c8023002403a801080431b4c004801d920e27fc17182e51e5623b2008c8ed05ca27fa004c0110012005605b85e905ee028c25c84db020a08c40c082d70025002603b801510e2004400480f3123e218c459801d00420fac1f68937022a03a200ec015002221c400480f3123e218c45983eb07da009428880e9126d002600a8871002223b4004801c802b01dc00a404f83ba02e200ac015016100860198149027a147c0b780dd01de008409140158022005407c85fa802b001c079863b000e009400a804f01de1222027c96b0022218c46385e9016e26b41178c3307f6104405c81dd0302044c439820b05f6168426d86cf0c8a1222014c2fb096e037c0868e470122031200acc03000e009400885e9016e0bdc0278527083a0dbc00a84bb01b21b3c09984d2802b0bdc43180150bd202dc05c83f3013208c4014404f8022001c17b8863004a12dc1b7804f002a03640868151018900560c081dd100600543fe8c49073a003c656404f816e0bdc5af81330171009600885e9004a221409e8149016e01e406e80ef10f600845aa814a804b03cc31d801106de04ec0c084db029203bc06e813d0bd202dc01081f901a6108419786ce80230094008807712a9009603b804f000e0094008888501e624cc189830100b6068c1b4809280b7004444280f312660c4c18080db06d20ad41704025802222140278087013625ac003891b05ca0a3c4d6832b093200944638d4f18660124672805b00c203c419883a7113e0b7204dc28f013604ea027c077009d03ae456886b11e208bc47f40e98c4a338a008c0b10022241c43883ef07da02dc4df89430be612dc07481ed0d9e055417f83e881d31b6438889ff05ca016447640118e22004405840db816e050429e805c802300441644025831a00940b74011800e00440fb8007060206b431d806b83fa31840fa4011800e006c147830100d6068c1b4809b01be032c074837301b60fdc00840db8302068c0ee881d10061ff43d1807a819706040d1828f016e211c1fa812f01a20444144831102f203da064c9bb014707b4367409b834602dc0a4813d01ba03bc0108846810f13fc4da8bff096e3204085406b800e006c09d8bff051e02dc03580c7064203640e781b700de026c04380a3022203ac1f98289062209e2051c0b9026e19343fe880300e2032c5708d4f017a113a043c28b007a3cba035c3bf051e02dc04381b70136037c0358373013a044407583f6813b02e426989d301de3bda035c0b7027601bc0408bff03ee0dcc26580b90c9a03bc0388c7b161a12340248d4f017a01ac67281088137017414584b90699021e1df80b70c8602e41fb817c8037001c00d8087123621741238932810f006c0038c5d0c75013e00d85fb000e03cc31d401b8036013c48d8007010e070429080b7013607740c089d110e6136c06382ff01fe1514269853d1cfa2d7c239801101b6122c05183a101ea) (q (ReplayFast.packedGroup 6 0x24fc009c0ad017100460058001096e146426980df06e604cc49f821700ad003e000800b000e22c40a38922801b0464005c00b009600640c7819b07aa3afa005c077001a002c058400d801e2212005c001003201dc0068021001621c440d886b023e11546d28d8b0022219c1b682c510ee0072008c45510e2362c039879b0f0a003411e801506120c1c00f855d01c5002e00080070032008403b8757001a03cc1ea819f001622b461c838703da0ddc1bc82b30665002e0008019004201dc3ab800d0022002c00980970129004e00080070a2200640cf8d6f0aae03cc41588ed0c0e003401f83c903da070c0098166802300040d18011004e049c0b64021800206b200ec095000e0a140f68380803719b40034019800218ea009c18700ad003602c80010bf600340588001000e1b6c0d6867f0c0e2b5c288863b01e62f547628069115900360588007000217ec03b800f0dee06b433f814b0792004c07983d51a8a23a40d480270019004e000800700ee003c33f814b079212dc37b860715d6158c2ab823d106623ac00989050de2006401b800b09fa126407386a3113e00744ae4019800202a41d5810a8027001c00088330dee144466d86db0cfe181c56b8aeb0ac6126c5ec839300c2194461f8f3f0ef5003637884b7024a003408281c90025003e000890101e624ca005c00111e203cc491400180b20002001c007005600b4095883e800302c400081b10006000400580290016000c0008007050a0abc00c81ed05ee075c1f284cf009a0f6c0d3810d032a11cc031805f1e7612a4055400b800601b40054003800e0c9c00080190046000c018803503ee003c01c80070932360c0fb8607003200dc1df802106e600ec0178911010a0fec06880df003500be0e18519097e0a32010c021000d003e003860700320efc48588b7005e085473f8b830d0205d44028481011a238412481a70c9a077436580ce8007001c0118327000200641df8bff03ee23640018369006a010c24c800f000e21b44338d830043085473f8b8311ae011a007c00703ee006446c800300860ad4003849903ee006401088af09be08bc6bf83fb1222001c0e1860703da003c32680dd01de1a7c0248c62801f02bc00781dd07ba0aec6244021800e126400c860711b200fc01088bd038607b403d82bb08e61a8c160825c8087006443a890b004222da001c15b0346010c02280510536000c03183b280a303bc0ab400383da000a022c0070932056c0d1823d0c0e07dc00c83bf008a0ecc04681b900c60a6c32680dd0d4a0a8c67884a912ba02ac0cb817713dd0126167825c808b07dc02281ed0006037407780df18c501160038499047a181c1df81ed0006193426e80710d3e19e4678855705be0cf44ae86c1011a069a001c4cf0346019400183f30171010e15a801903da010c06e80ef01be2c32021c4cf034601943fe4023800e0c9c3038001003223c4474850d0932008c02188ad1b06085408c882b077e162409085808087006447884990a1a16240c9809e8063001c0ad81a306c606d423f83b300a2018c13085ad04d1008e00383270daa006447884990a1a23a441588ed0c0e0004435803f11ee00c445680eb1b06012410a88d70ad63394126802309020cda018c0070002070c0d1815b0062010c06e816901de02d41bf4043800e0a6c149806300ce0acc1d980b5066900c6000803101be05a2018c00702b6068c0e1801902860a6c14983d300c6019c15980b5067a0b3c1608275188900a61ac8052803b001c14f82a10379000603b800102fe00741938001000e1b6c33f81bb0032182456b8bff005221744b58885118e0174024818501060622014c0070db619fc00c860915ae1bdc0a58e3919b600a407e89611096353475386511b0d00a600386db0cfe38e42ab836f00322ffc71483870dee336c01b84b70de213f4073810f08e60f8c0c98195053a242400386db0cfe38e42b181bb0c122b5c43a883f116e017473a86510ef500360038037001a0dcc06f8c450052118a00ec00106ae0dbc0fc400180ee0002004c05502c2118a000c0310012016c00386db003218ac08c83bf003a25ac48d88c70a1a0b94000401d800e1b6c00c862b003a07dc0da86f7008a19fc7148c7706de0e1c02180070932096c45b4045859a006408c891900fa037c022800706e6006431586db077e023c000806f98f60154401405b80b623fa018c00906d2029c169819506de166a004c16b0011005e209817a80130c9c003836f0032056c0d1800912d6361c32680168013001c71483870062068c0ca800902be15b2034c25f0d45006603b801880b7016c003406180e2069202dc8ad047e23a2027cda7015a013a029c007055e0a140f68854803302c400c80330a4603940d0817113a6369c1b980df0d9a12ec6e2804f81ae0272005c39d01420d5c12b819506de002a023c1751009010e65686a28023068c01380dd0021008600386d50c1e353c05e8215005e2e0c73f8bc3054e113c3af8043033a3764126401980b2006200dc6bd009d006600d8047004200cc029803316ba02b4077887300320e52010c05b00410176003825f151d016e019805382c604da026c007158a2c9c0eb4021800e1b54010831f077e013406380d9064231a426d8f3b10063cbc1fa860f1896014c37b8d1700b6208437885170235) (ReplayFast.packedGroup 4 0x58800b004a001c010800100320b14307800300ee0024002860312d50026005807701ca00cc2918d3901be12241b984bb009d0016003800b001a00dc000860f0daa000c03b890110ba25544b581fd0a1a0b9c00d891b1bd22644002800907f6333c0ec848903ba004a004c007001a104c215842f0afe01042ff824103b10016003800d0daa07f4307850d05ce006c6cf83cf07960af46ba40018016001c01086070002000c03b890110ba231c0a3803712d61434002891b03960d6c2ef8158800b00340fe8287035e2754059801f0f0a1e6c0668005028900060008b3b0007016400580e5000e008430386d5000608f400c8bd5001207f410e8287152a066400783ed15ae0474492867f042a1132007c007001a2a540cc82871b4a11546c5823d17aa0b14039877b0ee21a0410985f903a9000e00380210c0e000c281850d002a003c47888b7126e20fc0fe8029041207d2001c02100220024005800703fa369422a8d8b0c0e007401188d900061d6c03587cd002e009c45b4017800e126400b40298016001c013c1311215008e00580330176148c4e980df007a0dcc037401d800e002c00a803711b2072c0fb806b05910056005810b017622f2004c0df06e6002462240118002003c45881a3000e00040088929010a0fec1b980df026a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2468409 : (runProg 6 (evenMask 217) (s2468409,get4 s2468409 0) p2468409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h14 h22 h28 h58 h60 h64 h66 h93 h94 h106 h110 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2468409 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,(R u1 Z5 1),(R u1 Z5 1)⟩,Z903,(R Z1734 u42 42),(R u60 Z2649 60)⟩,⟨⟨(R u71 Z322 71),Z3955,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u93 Z1067 93),(R u37 (R u7 Z1971 7) 37),Z2813⟩,⟨⟨Z522,Z4032,Z522,Z522⟩,Z1288,Z2228,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z739 71),Z4128,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1513,(R (R (R Z2456 u46 46) u64 64) u176 176),Z3412⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3898 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,Z943,Z1817,(R u60 Z2665 60)⟩,⟨⟨(R u71 Z365 71),(R Z3974 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1137 7),Z2033,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z555,Z4066,Z555,Z555⟩,Z1353,(R u106 Z2262 106),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z778,(R Z4154 u120 120),Z778,Z778⟩,(R u93 Z1582 93),(R u121 Z2516 121),Z3501⟩⟩,⟨⟨⟨Z157,Z3916,Z157,Z157⟩,Z973,Z1868,(R u101 Z2732 101)⟩,⟨⟨(R u65 Z427 65),Z3993,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1191,(R u121 Z2109 121),(R u121 Z2938 121)⟩,⟨⟨Z595,Z4084,Z595,Z595⟩,Z1386,(R u110 (R u106 Z2362 106) 110),Z3260⟩,⟨Z803,Z1608,Z2579,Z3608⟩⟩,⟨⟨⟨Z247,Z3937,Z247,Z247⟩,Z1017,(R u101 Z1898 101),(R Z2778 u22 22)⟩,⟨⟨(R u106 Z482 106),(R Z4012 u22 22),(R u106 Z482 106),(R u106 Z482 106)⟩,(R Z1233 u120 120),Z2188,(R u57 Z3013 57)⟩,⟨⟨(R u110 Z682 110),Z4106,(R u110 Z682 110),(R u110 Z682 110)⟩,Z1434,Z2389,Z3322⟩,⟨Z868,(R Z1655 u94 94),(R Z2615 u179 179),Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3817,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z915 u66 66),Z1750,Z2653⟩,⟨⟨(R u71 Z332 71),(R Z3960 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1108,(R u101 (R u71 Z1997 71) 101),Z2829⟩,⟨⟨Z529,Z4037,Z529,Z529⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2232,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z746 71),Z4140,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1558,(R (R (R Z2461 u46 46) u64 64) u176 176),Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3902 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z948,Z1831,Z2677⟩,⟨⟨(R u71 Z369 71),(R Z3979 u14 14),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1149 7),(R Z2058 u120 120),(R u57 Z2920 57)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4071,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R (R Z1364 u28 28) u155 155),Z2276,Z3231⟩,⟨⟨Z785,Z4160,Z785,Z785⟩,Z1586,(R u121 Z2529 121),Z3522⟩⟩,⟨⟨⟨Z161,Z3920,Z161,Z161⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1875 37),(R u101 Z2745 101)⟩,⟨⟨Z443,Z3998,Z443,Z443⟩,Z1202,(R u106 Z2152 106),(R u121 Z2942 121)⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u29 29),Z4091,(R (R (R Z620 u5 5) u14 14) u29 29),(R (R (R Z620 u5 5) u14 14) u29 29)⟩,Z1390,(R u110 (R u106 Z2368 106) 110),Z3293⟩,⟨(R u1 Z814 1),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2588 u122 122),Z3612⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z3941 u22 22),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1021,Z1905,Z2796⟩,⟨⟨Z496,Z4017,Z496,Z496⟩,(R u57 Z1245 57),(R Z2195 u171 171),(R u121 Z3037 121)⟩,⟨⟨Z705,(R Z4110 u120 120),Z705,Z705⟩,(R Z1444 u124 124),Z2408,Z3327⟩,⟨Z880,Z1659,Z2625,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,Z922,Z1765,Z2657⟩,⟨⟨(R u7 Z340 7),(R Z3965 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1123 u94 94),Z2022,Z2850⟩,⟨⟨Z540,Z4042,Z540,Z540⟩,Z1317,(R u60 Z2242 60),Z3158⟩,⟨⟨Z754,Z4145,Z754,Z754⟩,Z1563,Z2486,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3906,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z958,(R Z1843 u164 164),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u1 Z396 1),Z3984,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1169 71),(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨⟨Z577,(R Z4075 u120 120),Z577,Z577⟩,Z1373,(R u110 (R u101 Z2307 101) 110),(R (R Z3235 u64 64) u191 191)⟩,⟨⟨Z794,Z4167,Z794,Z794⟩,(R u93 Z1591 93),Z2547,Z3550⟩⟩,⟨⟨⟨Z184,Z3926,Z184,Z184⟩,Z997,(R u37 Z1882 37),Z2755⟩,⟨⟨Z467,(R Z4003 u22 22),Z467,Z467⟩,Z1209,(R u110 (R u106 Z2161 106) 110),Z2999⟩,⟨⟨(R u93 Z631 93),(R Z4095 u120 120),(R u93 Z631 93),(R u93 Z631 93)⟩,Z1421,(R u110 (R u106 Z2374 106) 110),(R (R Z3311 u120 120) u124 124)⟩,⟨(R u65 Z843 65),Z1637,(R Z2593 u122 122),Z3635⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3946,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1050,(R u110 (R u101 Z1933 101) 110),(R Z2800 u120 120)⟩,⟨⟨Z503,Z4022,Z503,Z503⟩,(R u121 (R u93 Z1268 93) 121),Z2214,(R u121 Z3041 121)⟩,⟨⟨(R u7 Z716 7),Z4117,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u93 Z1489 93),Z2418,Z3353⟩,⟨(R Z889 u22 22),(R u37 (R u1 Z1678 1) 37),Z2641,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,Z932,Z1791,(R u60 Z2661 60)⟩,⟨⟨(R u7 Z344 7),(R Z3969 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1127 u94 94),Z2028,Z2862⟩,⟨⟨Z546,(R Z4046 u120 120),Z546,Z546⟩,(R Z1338 u122 122),(R u106 Z2253 106),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨Z768,(R Z4149 u120 120),Z768,Z768⟩,(R Z1577 u29 29),(R u57 Z2497 57),Z3489⟩⟩,⟨⟨⟨Z141,Z3912,Z141,Z141⟩,Z968,Z1856,(R u37 Z2708 37)⟩,⟨⟨(R u65 Z415 65),Z3988,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1175 71),(R u121 (R u106 Z2096 106) 121),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z582,Z4080,Z582,Z582⟩,Z1378,(R u101 Z2320 101),Z3251⟩,⟨Z798,Z1597,(R (R Z2565 u58 58) u178 178),Z3601⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3931 u120 120),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1005,(R u101 Z1891 101),Z2767⟩,⟨⟨(R u106 Z473 106),(R Z4007 u22 22),(R u106 Z473 106),(R u106 Z473 106)⟩,Z1220,Z2179,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u93 Z644 93),Z4101,(R u93 Z644 93),(R u93 Z644 93)⟩,Z1426,Z2383,Z3317⟩,⟨(R u65 Z856 65),Z1650,Z2606,Z3645⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3950,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1056,(R u110 (R u101 Z1939 101) 110),Z2806⟩,⟨⟨Z514,Z4027,Z514,Z514⟩,(R u121 Z1276 121),Z2220,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z725 7),Z4121,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R u93 Z1496 93) u94 94),Z2430,Z3385⟩,⟨Z895,(R u101 (R u65 Z1704 65) 101),Z2645,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3811,(R u1 Z7 1),(R u1 Z7 1)⟩,Z905,(R Z1736 u42 42),Z2650⟩,⟨⟨(R u71 Z327 71),(R Z3956 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1973 7) 37),Z2815⟩,⟨⟨Z523,Z4033,Z523,Z523⟩,Z1293,(R u60 Z2229 60),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z740 71),Z4129,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R (R Z1521 u14 14) u22 22) u29 29),(R (R (R Z2458 u46 46) u64 64) u176 176),Z3413⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3899,(R u1 Z45 1),(R u1 Z45 1)⟩,Z944,Z1818,Z2666⟩,⟨⟨(R u71 Z366 71),(R Z3975 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1139 7),Z2034,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z557,Z4067,Z557,Z557⟩,Z1358,(R u106 Z2264 106),Z3211⟩,⟨⟨(R Z779 u14 14),Z4156,(R Z779 u14 14),(R Z779 u14 14)⟩,(R u93 Z1583 93),(R u121 Z2519 121),Z3505⟩⟩,⟨⟨⟨Z158,Z3917,Z158,Z158⟩,Z974,Z1869,(R u101 Z2736 101)⟩,⟨⟨(R u65 Z430 65),Z3994,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1199,(R u110 (R u106 Z2144 106) 110),(R u121 Z2939 121)⟩,⟨⟨Z596,Z4087,Z596,Z596⟩,Z1387,(R u110 Z2365 110),Z3261⟩,⟨Z804,Z1609,Z2580,Z3609⟩⟩,⟨⟨⟨Z287,Z3938,Z287,Z287⟩,Z1018,(R u101 Z1899 101),Z2784⟩,⟨⟨(R u106 Z485 106),(R (R Z4013 u22 22) u120 120),(R u106 Z485 106),(R u106 Z485 106)⟩,Z1235,(R Z2191 u171 171),(R u57 Z3014 57)⟩,⟨⟨Z683,Z4107,Z683,Z683⟩,Z1437,Z2392,Z3323⟩,⟨Z873,(R Z1656 u94 94),(R Z2616 u179 179),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,(R u106 Z1752 106),Z2654⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z3961 u14 14) u22 22),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1109,(R u101 (R u71 Z1999 71) 101),Z2830⟩,⟨⟨Z531,Z4038,Z531,Z531⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u60 Z2233 60),(R u121 (R u93 Z3144 93) 121)⟩,⟨⟨(R u71 Z748 71),Z4141,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1559,(R u110 Z2465 110),Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3903,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z950,(R Z1839 u164 164),Z2683⟩,⟨⟨Z386,(R Z3980 u22 22),Z386,Z386⟩,(R u71 Z1163 71),(R Z2061 u120 120),(R u57 Z2922 57)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4072,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R (R Z1365 u28 28) u155 155),(R u37 Z2290 37),(R (R Z3232 u64 64) u191 191)⟩,⟨⟨Z787,Z4161,Z787,Z787⟩,Z1588,(R u121 Z2532 121),Z3545⟩⟩,⟨⟨⟨Z162,Z3923,Z162,Z162⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1876 37),Z2748⟩,⟨⟨Z454,(R Z3999 u22 22),Z454,Z454⟩,(R Z1203 u22 22),(R u110 (R u106 Z2154 106) 110),(R u121 Z2943 121)⟩,⟨⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z4092,(R (R (R Z623 u5 5) u14 14) u29 29),(R (R (R Z623 u5 5) u14 14) u29 29)⟩,Z1391,(R u110 Z2371 110),Z3294⟩,⟨(R u1 Z827 1),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z3613⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3942,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1022,(R u37 Z1906 37),Z2797⟩,⟨⟨Z497,Z4019,Z497,Z497⟩,(R u57 Z1250 57),Z2202,(R u121 Z3038 121)⟩,⟨⟨(R u7 Z710 7),Z4112,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1445 u124 124),Z2409,Z3328⟩,⟨Z884,(R u37 (R u1 Z1666 1) 37),Z2626,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3825,(R u65 Z33 65),(R u65 Z33 65)⟩,Z924,Z1773,(R u60 Z2658 60)⟩,⟨⟨(R u7 Z341 7),(R Z3966 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1124 u94 94),Z2023,(R Z2855 u120 120)⟩,⟨⟨Z541,Z4043,Z541,Z541⟩,Z1328,(R u60 Z2243 60),Z3167⟩,⟨⟨Z758,Z4146,Z758,Z758⟩,Z1571,Z2488,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3909,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z961,(R Z1844 u164 164),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u1 Z401 1),Z3985,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1171 71),(R u57 Z2083 57),(R u57 Z2926 57)⟩,⟨⟨Z579,Z4077,Z579,Z579⟩,Z1374,(R u110 (R u101 Z2310 101) 110),(R (R Z3236 u64 64) u191 191)⟩,⟨Z795,(R u93 Z1592 93),Z2560,Z3551⟩⟩,⟨⟨⟨Z185,Z3927,Z185,Z185⟩,Z999,(R u37 Z1885 37),Z2758⟩,⟨⟨Z469,(R Z4004 u22 22),Z469,Z469⟩,Z1210,(R (R u106 Z2167 106) u122 122),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u93 Z635 93),(R Z4096 u120 120),(R u93 Z635 93),(R u93 Z635 93)⟩,Z1422,(R u110 Z2375 110),(R (R Z3312 u120 120) u124 124)⟩,⟨(R u65 Z845 65),Z1639,Z2594,Z3639⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3947,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u93 Z1051 93),(R u110 (R u101 Z1936 101) 110),(R Z2801 u120 120)⟩,⟨⟨Z505,Z4023,Z505,Z505⟩,(R u121 Z1270 121),Z2217,(R Z3050 u124 124)⟩,⟨⟨(R u7 Z720 7),Z4118,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u93 Z1493 93),Z2420,Z3359⟩,⟨Z891,(R u101 (R u65 Z1692 65) 101),Z2642,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3895,(R u1 Z39 1),(R u1 Z39 1)⟩,Z935,Z1799,(R u60 Z2662 60)⟩,⟨⟨(R Z360 u136 136),(R Z3970 u14 14),(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z1128 u94 94),Z2029,Z2863⟩,⟨⟨Z547,Z4048,Z547,Z547⟩,(R (R Z1339 u94 94) u122 122),Z2256,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨⟨Z775,Z4151,Z775,Z775⟩,(R Z1579 u29 29),(R u57 Z2499 57),Z3491⟩⟩,⟨⟨⟨Z153,Z3913,Z153,Z153⟩,Z969,Z1865,(R u37 Z2712 37)⟩,⟨⟨(R u65 Z418 65),Z3989,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1182,(R u121 (R u106 Z2100 106) 121),(R u121 Z2935 121)⟩,⟨⟨Z591,Z4081,Z591,Z591⟩,Z1381,(R u101 Z2322 101),Z3253⟩,⟨Z800,Z1598,(R (R Z2567 u58 58) u178 178),Z3602⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z3932 u120 120),(R Z189 u66 66),(R Z189 u66 66)⟩,Z1008,(R u101 Z1892 101),Z2770⟩,⟨⟨(R u106 Z476 106),(R Z4009 u22 22),(R u106 Z476 106),(R u106 Z476 106)⟩,Z1222,Z2181,(R u57 Z3010 57)⟩,⟨⟨(R Z647 u69 69),Z4102,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1428,Z2385,Z3318⟩,⟨Z859,Z1652,Z2607,Z3649⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3952,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u93 Z1058 93),(R u110 (R u101 Z1940 101) 110),Z2807⟩,⟨⟨Z515,Z4028,Z515,Z515⟩,(R u121 Z1277 121),Z2221,(R u57 Z3111 57)⟩,⟨⟨(R Z728 u143 143),Z4123,(R Z728 u143 143),(R Z728 u143 143)⟩,(R (R u93 Z1497 93) u94 94),Z2432,Z3386⟩,⟨Z897,Z1712,Z2646,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3813,(R u1 Z15 1),(R u1 Z15 1)⟩,Z908,(R Z1737 u42 42),Z2651⟩,⟨⟨(R u71 Z330 71),Z3958,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1103,(R u37 (R u7 Z1974 7) 37),Z2817⟩,⟨⟨Z525,Z4035,Z525,Z525⟩,Z1305,Z2230,(R u121 (R u93 Z3138 93) 121)⟩,⟨⟨(R u71 Z742 71),Z4130,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R (R Z1524 u14 14) u22 22) u29 29),(R (R (R Z2459 u46 46) u64 64) u176 176),Z3415⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3900,(R Z61 u130 130),(R Z61 u130 130)⟩,Z945,Z1822,(R u60 Z2667 60)⟩,⟨⟨(R u71 Z367 71),(R (R Z3976 u14 14) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1146 7),Z2050,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4068,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R (R Z1362 u28 28) u155 155),Z2267,Z3225⟩,⟨⟨(R Z780 u14 14),Z4157,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1584,(R u121 Z2523 121),Z3506⟩⟩,⟨⟨⟨Z159,Z3918,Z159,Z159⟩,Z976,(R u37 Z1873 37),(R u101 Z2740 101)⟩,⟨⟨Z436,(R Z3995 u120 120),Z436,Z436⟩,Z1200,(R u110 (R u106 Z2148 106) 110),(R u121 Z2940 121)⟩,⟨⟨Z597,Z4088,Z597,Z597⟩,Z1388,(R u110 (R u106 Z2366 106) 110),Z3262⟩,⟨Z808,Z1614,Z2583,Z3610⟩⟩,⟨⟨⟨Z289,(R Z3939 u14 14),Z289,Z289⟩,Z1019,(R u101 Z1901 101),Z2786⟩,⟨⟨(R Z487 u66 66),(R Z4015 u22 22),(R Z487 u66 66),(R Z487 u66 66)⟩,(R u57 Z1239 57),(R Z2193 u171 171),(R u57 Z3015 57)⟩,⟨⟨(R u110 Z685 110),Z4108,(R u110 Z685 110),(R u110 Z685 110)⟩,(R Z1442 u124 124),Z2394,Z3324⟩,⟨Z878,Z1657,(R Z2618 u179 179),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3821,(R u65 Z26 65),(R u65 Z26 65)⟩,Z919,(R u106 Z1755 106),(R u60 Z2655 60)⟩,⟨⟨Z334,(R Z3962 u14 14),Z334,Z334⟩,Z1115,(R u101 (R u71 Z2000 71) 101),Z2832⟩,⟨⟨Z535,Z4039,Z535,Z535⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u60 Z2240 60),(R u121 (R u93 Z3149 93) 121)⟩,⟨⟨(R u71 Z749 71),Z4142,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1560,(R u110 Z2473 110),Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3904,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z952,(R Z1840 u164 164),Z2689⟩,⟨⟨Z387,Z3981,Z387,Z387⟩,(R u71 Z1165 71),Z2064,(R u57 Z2923 57)⟩,⟨⟨Z574,Z4073,Z574,Z574⟩,(R (R Z1366 u28 28) u155 155),(R (R Z2299 u46 46) u173 173),(R (R Z3233 u64 64) u191 191)⟩,⟨⟨Z790,(R Z4163 u120 120),Z790,Z790⟩,Z1589,Z2537,Z3546⟩⟩,⟨⟨⟨Z163,Z3924,Z163,Z163⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1879 37),Z2753⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4000 u22 22),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,(R Z1205 u22 22),(R u110 (R u106 Z2156 106) 110),(R u121 Z2944 121)⟩,⟨⟨Z626,Z4093,Z626,Z626⟩,Z1392,(R u110 (R u106 Z2372 106) 110),Z3300⟩,⟨(R Z833 u145 145),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2591 u122 122),Z3632⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3943,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),(R u37 Z1908 37),Z2798⟩,⟨⟨Z499,Z4020,Z499,Z499⟩,(R u57 Z1251 57),Z2203,(R u121 Z3039 121)⟩,⟨⟨(R u7 Z713 7),Z4113,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1446 u124 124),Z2411,Z3351⟩,⟨(R Z885 u22 22),(R u37 (R u1 Z1672 1) 37),Z2630,Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3854,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z926,Z1787,Z2659⟩,⟨⟨(R u7 Z342 7),(R Z3967 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1125,Z2025,(R Z2856 u120 120)⟩,⟨⟨Z544,Z4044,Z544,Z544⟩,(R (R Z1336 u94 94) u122 122),(R u106 Z2250 106),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨Z764,Z4147,Z764,Z764⟩,Z1572,(R u57 Z2490 57),Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3910,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z964,Z1848,Z2700⟩,⟨⟨(R u1 Z402 1),Z3986,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1172 71),(R Z2086 u42 42),(R u57 Z2927 57)⟩,⟨⟨Z580,Z4078,Z580,Z580⟩,Z1376,(R u110 (R u101 Z2311 101) 110),Z3240⟩,⟨Z796,(R u93 Z1594 93),(R (R Z2562 u58 58) u178 178),Z3598⟩⟩,⟨⟨⟨Z186,Z3928,Z186,Z186⟩,Z1001,(R u37 (R Z1888 u5 5) 37),Z2764⟩,⟨⟨(R u106 Z470 106),(R Z4005 u22 22),(R u106 Z470 106),(R u106 Z470 106)⟩,Z1213,Z2170,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u93 Z637 93),Z4099,(R u93 Z637 93),(R u93 Z637 93)⟩,Z1423,(R u110 Z2379 110),(R (R Z3315 u120 120) u124 124)⟩,⟨(R u65 Z847 65),Z1641,Z2600,Z3641⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3948,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1053,(R u101 Z1937 101),(R Z2803 u120 120)⟩,⟨⟨Z509,Z4024,Z509,Z509⟩,(R u121 Z1271 121),Z2218,Z3105⟩,⟨⟨(R u7 Z722 7),Z4119,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R u93 Z1494 93) u94 94),Z2424,Z3382⟩,⟨Z892,(R u101 (R u65 Z1698 65) 101),Z2643,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3896,(R u1 Z40 1),(R u1 Z40 1)⟩,Z938,Z1813,Z2663⟩,⟨⟨(R u71 Z361 71),(R Z3972 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1129,Z2030,Z2875⟩,⟨⟨Z548,Z4049,Z548,Z548⟩,(R (R Z1340 u94 94) u122 122),Z2258,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨Z776,Z4152,Z776,Z776⟩,(R u93 Z1580 93),(R u57 Z2503 57),Z3495⟩⟩,⟨⟨⟨Z155,Z3914,Z155,Z155⟩,Z970,Z1866,(R Z2722 u181 181)⟩,⟨⟨(R u65 Z421 65),Z3991,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1187,(R u121 Z2102 121),(R u121 Z2936 121)⟩,⟨⟨Z593,Z4082,Z593,Z593⟩,Z1384,(R u110 (R u106 Z2356 106) 110),Z3258⟩,⟨Z801,Z1604,Z2571,Z3603⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3935,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1009,(R u101 Z1895 101),(R Z2776 u22 22)⟩,⟨⟨Z478,(R Z4010 u22 22),Z478,Z478⟩,Z1225,Z2183,(R u57 Z3011 57)⟩,⟨⟨Z679,Z4103,Z679,Z679⟩,Z1431,Z2386,Z3319⟩,⟨Z864,(R Z1653 u94 94),Z2610,Z3651⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3953,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u93 Z1060 93),Z1958,Z2808⟩,⟨⟨Z519,Z4029,Z519,Z519⟩,(R u121 (R u93 Z1279 93) 121),Z2222,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z733 71),(R Z4124 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R u93 Z1498 93) u94 94),Z2435,Z3388⟩,⟨Z899,Z1724,Z2647,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3816,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z913 u66 66),(R u106 Z1749 106),(R u60 Z2652 60)⟩,⟨⟨(R u71 Z331 71),Z3959,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1106,(R u101 (R u71 Z1988 71) 101),Z2824⟩,⟨⟨Z526,Z4036,Z526,Z526⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u60 Z2231 60),(R u121 Z3142 121)⟩,⟨⟨(R u71 Z745 71),Z4131,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1553,(R (R Z2460 u64 64) u176 176),Z3417⟩⟩,⟨⟨⟨Z88,(R Z3901 u22 22),Z88,Z88⟩,Z947,Z1825,Z2676⟩,⟨⟨(R u71 Z368 71),(R Z3978 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1148 7),Z2055,(R u57 Z2919 57)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4069,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R (R Z1363 u28 28) u155 155),(R Z2274 u124 124),Z3226⟩,⟨⟨(R Z782 u14 14),(R Z4158 u120 120),(R Z782 u14 14),(R Z782 u14 14)⟩,Z1585,(R u121 Z2525 121),Z3519⟩⟩,⟨⟨⟨Z160,Z3919,Z160,Z160⟩,Z982,(R u37 Z1874 37),(R u101 Z2742 101)⟩,⟨⟨Z440,Z3997,Z440,Z440⟩,Z1201,(R u110 (R u106 Z2150 106) 110),(R u121 Z2941 121)⟩,⟨⟨Z598,Z4090,Z598,Z598⟩,Z1389,(R u110 (R u106 Z2367 106) 110),Z3263⟩,⟨Z811,Z1620,Z2586,Z3611⟩⟩,⟨⟨⟨Z293,Z3940,Z293,Z293⟩,Z1020,(R u101 (R Z1904 u69 69) 101),Z2788⟩,⟨⟨Z493,(R Z4016 u22 22),Z493,Z493⟩,(R u57 Z1244 57),(R Z2194 u171 171),(R u121 Z3036 121)⟩,⟨⟨(R Z699 u94 94),Z4109,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1443 u124 124),Z2401,Z3325⟩,⟨Z879,(R Z1658 u94 94),(R Z2619 u179 179),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,Z921,(R Z1761 u66 66),(R u60 Z2656 60)⟩,⟨⟨(R u7 Z339 7),(R Z3963 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1121,Z2011,Z2843⟩,⟨⟨Z538,Z4040,Z538,Z538⟩,Z1316,Z2241,(R u121 (R u93 Z3150 93) 121)⟩,⟨⟨(R u71 Z751 71),(R Z4143 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1562,(R u110 Z2475 110),Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3905,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z954,(R Z1842 u164 164),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u1 Z389 1),Z3982,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1167 71),(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨⟨Z575,Z4074,Z575,Z575⟩,Z1369,(R u110 (R u101 Z2304 101) 110),(R (R Z3234 u64 64) u191 191)⟩,⟨⟨Z791,(R Z4164 u120 120),Z791,Z791⟩,(R u93 Z1590 93),Z2541,Z3547⟩⟩,⟨⟨⟨Z164,Z3925,Z164,Z164⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1880 37),Z2754⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4002 u22 22),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,(R Z1206 u22 22),(R u106 Z2158 106),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u93 Z628 93),Z4094,(R u93 Z628 93),(R u93 Z628 93)⟩,Z1393,(R u110 (R u106 Z2373 106) 110),Z3306⟩,⟨(R u65 Z840 65),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2592 u122 122),Z3633⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3945,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R u37 Z1911 37),Z2799⟩,⟨⟨Z500,Z4021,Z500,Z500⟩,(R u121 Z1265 121),Z2206,(R u121 Z3040 121)⟩,⟨⟨(R u7 Z714 7),Z4116,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u93 Z1487 93),Z2414,Z3352⟩,⟨(R Z887 u22 22),(R u37 (R u1 Z1677 1) 37),Z2633,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,Z928,Z1788,Z2660⟩,⟨⟨(R u7 Z343 7),(R Z3968 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1126 u94 94),Z2026,(R Z2857 u120 120)⟩,⟨⟨Z545,Z4045,Z545,Z545⟩,(R (R Z1337 u94 94) u122 122),(R u106 Z2251 106),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z765,Z4148,Z765,Z765⟩,(R Z1574 u29 29),(R u57 Z2493 57),Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3911,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z966,Z1852,(R u37 Z2703 37)⟩,⟨⟨(R Z410 u137 137),Z3987,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u71 Z1174 71),(R u121 (R u106 Z2093 106) 121),(R u57 Z2928 57)⟩,⟨⟨Z581,Z4079,Z581,Z581⟩,Z1377,(R u101 Z2317 101),Z3245⟩,⟨Z797,(R u93 Z1595 93),(R (R Z2563 u58 58) u178 178),Z3599⟩⟩,⟨⟨⟨Z187,Z3930,Z187,Z187⟩,Z1002,(R u101 Z1889 101),Z2765⟩,⟨⟨Z472,(R Z4006 u22 22),Z472,Z472⟩,Z1219,Z2177,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u93 Z641 93),Z4100,(R u93 Z641 93),(R u93 Z641 93)⟩,Z1425,Z2382,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u65 Z849 65),Z1642,Z2604,Z3644⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3949,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u93 Z1054 93),(R u101 Z1938 101),(R Z2805 u120 120)⟩,⟨⟨Z512,Z4026,Z512,Z512⟩,(R u121 (R u93 Z1274 93) 121),Z2219,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z723 7),Z4120,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R u93 Z1495 93) u94 94),Z2427,Z3384⟩,⟨Z894,(R u101 (R u65 Z1703 65) 101),Z2644,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3897 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,Z940,Z1814,(R u60 Z2664 60)⟩,⟨⟨(R u71 Z363 71),(R Z3973 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1135 7),Z2031,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z551,Z4065,Z551,Z551⟩,Z1341,(R u106 Z2260 106),(R u110 Z3198 110)⟩,⟨⟨Z777,Z4153,Z777,Z777⟩,(R u93 Z1581 93),Z2511,Z3500⟩⟩,⟨⟨⟨Z156,Z3915,Z156,Z156⟩,Z971,Z1867,(R u101 Z2729 101)⟩,⟨⟨(R u65 Z424 65),Z3992,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1189,(R u121 Z2106 121),(R u121 Z2937 121)⟩,⟨⟨Z594,Z4083,Z594,Z594⟩,Z1385,(R u110 (R u106 Z2361 106) 110),Z3259⟩,⟨Z802,Z1606,Z2573,Z3604⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3936,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1014,(R u101 Z1896 101),(R Z2777 u22 22)⟩,⟨⟨(R u106 Z479 106),(R Z4011 u22 22),(R u106 Z479 106),(R u106 Z479 106)⟩,(R Z1231 u120 120),Z2185,(R u57 Z3012 57)⟩,⟨⟨Z680,Z4104,Z680,Z680⟩,Z1432,Z2388,Z3321⟩,⟨Z866,(R Z1654 u94 94),Z2613,Z3661⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3954,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u93 Z1064 93),(R u37 (R u7 Z1962 7) 37),Z2811⟩,⟨⟨Z520,(R Z4030 u120 120),Z520,Z520⟩,(R u121 (R u93 Z1280 93) 121),Z2223,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z736 71),(R Z4125 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u93 Z1499 93),Z2444,Z3390⟩,⟨Z901,Z1728,Z2648,Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2468409 ok2468409)
